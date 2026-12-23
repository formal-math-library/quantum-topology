import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Pi

/-!
# Monic polynomials with coefficients in an algebra of functions

For a subalgebra `S` of the functions on a set with values in a commutative ring, a family of
polynomials indexed by the set is a monic family over `S` if it is the specialisation of one
monic polynomial over `S`.  Such families are closed under products, translations and exact
division; this is how symmetric expressions in varying finite sets of weights are shown to be
polynomial.

* `HodgeRiemann.IsMonicFamily`: the monic families.
* `HodgeRiemann.IsMonicFamily.of_mul_eq`: exact division.
* `HodgeRiemann.prod_erase_mem`: products over a fixed set less a varying member.
-/

open Polynomial

namespace HodgeRiemann

variable {P R : Type*} [CommRing R] (S : Subalgebra R (P → R))

/-- The evaluation of a function of the subalgebra at a point. -/
def evalAt (p : P) : S →+* R := (Pi.evalRingHom (fun _ => R) p).comp S.val.toRingHom

@[simp]
theorem evalAt_apply (p : P) (f : S) : evalAt S p f = (f : P → R) p := rfl

/-- A family of polynomials that is the specialisation of a monic polynomial over `S`. -/
def IsMonicFamily (Q : P → R[X]) : Prop :=
  ∃ T : S[X], T.Monic ∧ ∀ p, T.map (evalAt S p) = Q p

variable {S}

namespace IsMonicFamily

theorem congr {Q Q' : P → R[X]} (h : IsMonicFamily S Q) (e : ∀ p, Q p = Q' p) :
    IsMonicFamily S Q' := by
  obtain ⟨T, hT, hTQ⟩ := h
  exact ⟨T, hT, fun p => (hTQ p).trans (e p)⟩

theorem one : IsMonicFamily S (1 : P → R[X]) :=
  ⟨1, monic_one, fun _ => Polynomial.map_one _⟩

theorem X_add_C {f : P → R} (hf : f ∈ S) : IsMonicFamily S fun p => X + C (f p) :=
  ⟨X + C ⟨f, hf⟩, monic_X_add_C _, fun p => by simp⟩

theorem mul {Q Q' : P → R[X]} (h : IsMonicFamily S Q) (h' : IsMonicFamily S Q') :
    IsMonicFamily S fun p => Q p * Q' p := by
  obtain ⟨T, hT, hTQ⟩ := h
  obtain ⟨T', hT', hTQ'⟩ := h'
  exact ⟨T * T', hT.mul hT', fun p => by rw [Polynomial.map_mul, hTQ, hTQ']⟩

theorem prod {ι : Type*} {s : Finset ι} {Q : ι → P → R[X]}
    (h : ∀ i ∈ s, IsMonicFamily S (Q i)) : IsMonicFamily S fun p => ∏ i ∈ s, Q i p := by
  classical
  induction s using Finset.induction with
  | empty => exact (one (S := S)).congr fun p => by simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem comp_X_add_C {Q : P → R[X]} (h : IsMonicFamily S Q) {f : P → R} (hf : f ∈ S) :
    IsMonicFamily S fun p => (Q p).comp (X + C (f p)) := by
  obtain ⟨T, hT, hTQ⟩ := h
  refine ⟨T.comp (X + C ⟨f, hf⟩), hT.comp_X_add_C _, fun p => ?_⟩
  simp [Polynomial.map_comp, hTQ]

/-- Exact division of monic families. -/
theorem of_mul_eq {F G H : P → R[X]} (hF : IsMonicFamily S F) (hG : IsMonicFamily S G)
    (e : ∀ p, F p * H p = G p) : IsMonicFamily S H := by
  obtain ⟨TF, hTF, hF⟩ := hF
  obtain ⟨TG, hTG, hG⟩ := hG
  have hdiv : ∀ p, (TG /ₘ TF).map (evalAt S p) = H p ∧ (TG %ₘ TF).map (evalAt S p) = 0 := by
    intro p
    rw [map_divByMonic _ hTF, map_modByMonic _ hTF, hF, hG]
    have hm : (F p).Monic := hF p ▸ hTF.map _
    rcases subsingleton_or_nontrivial R with hs | hs
    · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · exact div_modByMonic_unique (H p) 0 hm
        ⟨by rw [zero_add, e p], by simp [hm.ne_zero, bot_lt_iff_ne_bot]⟩
  have hr : TG %ₘ TF = 0 := by
    ext n p
    simpa [coeff_map] using congrArg (Polynomial.coeff · n) (hdiv p).2
  refine ⟨TG /ₘ TF, hTF.of_mul_monic_left ?_, fun p => (hdiv p).1⟩
  have := modByMonic_add_div TG TF
  rw [hr, zero_add] at this
  rwa [this]

theorem eval_mem {Q : P → R[X]} (h : IsMonicFamily S Q) {f : P → R} (hf : f ∈ S) :
    (fun p => (Q p).eval (f p)) ∈ S := by
  obtain ⟨T, -, hTQ⟩ := h
  convert (T.eval ⟨f, hf⟩).2 using 1
  funext p
  rw [← hTQ, eval_map]
  exact Polynomial.eval₂_at_apply (evalAt S p) ⟨f, hf⟩

end IsMonicFamily

/-- A product over a fixed finite set less a varying member is in `S` when its factors and the
omitted factor are. -/
theorem prod_erase_mem {ι : Type*} [DecidableEq ι] (s : Finset ι) {w : ι → P → R}
    (hw : ∀ i ∈ s, w i ∈ S) {t : P → ι} (ht : ∀ p, t p ∈ s)
    (htw : (fun p => w (t p) p) ∈ S) {f : P → R} (hf : f ∈ S) :
    (fun p => ∏ i ∈ s.erase (t p), (f p + w i p)) ∈ S := by
  have h := ((IsMonicFamily.X_add_C htw).of_mul_eq
    (IsMonicFamily.prod (s := s) fun i hi => IsMonicFamily.X_add_C (hw i hi))
    fun p => Finset.mul_prod_erase s (fun i => X + C (w i p)) (ht p)).eval_mem hf
  simpa [Polynomial.eval_prod] using h

end HodgeRiemann
