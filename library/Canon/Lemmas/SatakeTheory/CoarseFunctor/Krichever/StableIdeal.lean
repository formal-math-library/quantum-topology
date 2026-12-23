import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Resolutions of the identity of a bundle with connection

Let a derivation in characteristic zero keep an ideal.  If the ideal contains a power of a function,
it contains a power of its derivative.  The functions `s` for which `s` times the identity is a sum
of products of dual sections and sections of a bundle form such an ideal when the bundle has a
connection.  So the identity is such a sum as soon as the ideal contains a power of a coordinate.

## Main definitions

* `SatakeTheory.CoarseFunctor.products`: sums of products of dual sections and sections.

## Main results

* `SatakeTheory.CoarseFunctor.map_mem_radical`: powers of a function and of its derivative.
* `SatakeTheory.CoarseFunctor.one_mem_span_of_derivation`: resolutions of the identity.
* `SatakeTheory.CoarseFunctor.exists_sum_vecMulVec_eq`: sums of products as finite families.
-/

open Matrix

namespace SatakeTheory.CoarseFunctor

variable {S : Type*} [CommRing S]

/-- **Powers of a function and of its derivative**: if a derivation keeps an ideal that contains a
power of `f`, the ideal contains a power of the derivative of `f`. -/
theorem map_mem_radical [Algebra ℚ S] (d : Derivation ℤ S S) {I : Ideal S} (hI : ∀ x ∈ I, d x ∈ I)
    {f : S} (hf : f ∈ I.radical) : d f ∈ I.radical := by
  suffices h : ∀ N M : ℕ, d f ^ M * f ^ N ∈ I → d f ∈ I.radical by
    obtain ⟨N, hN⟩ := hf
    exact h N 0 (by simpa using hN)
  intro N
  induction N with
  | zero => exact fun M hM => ⟨M, by simpa using hM⟩
  | succ N ih =>
    intro M hM
    refine ih (M + 2) ?_
    have h₁ : d f * d (d f ^ M * f ^ (N + 1)) ∈ I := I.mul_mem_left _ (hI _ hM)
    have h₂ : (M : S) * d (d f) * (d f ^ M * f ^ (N + 1)) ∈ I := I.mul_mem_left _ hM
    have h₃ : ((N + 1 : ℕ) : S) * (d f ^ (M + 2) * f ^ N) ∈ I := by
      convert I.sub_mem h₁ h₂ using 1
      rw [d.leibniz, d.leibniz_pow, d.leibniz_pow]
      rcases M with _ | M <;> simp [pow_succ] <;> ring
    have h₄ := I.mul_mem_left (algebraMap ℚ S ((N + 1 : ℕ) : ℚ)⁻¹) h₃
    rwa [← mul_assoc, ← map_natCast (algebraMap ℚ S), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 N.succ_ne_zero), map_one, one_mul] at h₄

variable {A : Type*} [CommRing A] [Algebra S A] {n : Type*}

/-- The sums of products of dual sections and sections. -/
def products (W V : Submodule S (n → A)) : Submodule S (Matrix n n A) :=
  Submodule.span S (Set.image2 vecMulVec (W : Set (n → A)) (V : Set (n → A)))

variable {V W : Submodule S (n → A)}

/-- A sum of products of dual sections and sections is a sum over finite families. -/
theorem exists_sum_vecMulVec_eq {x : Matrix n n A} (hx : x ∈ products W V) :
    ∃ (m : ℕ) (w v : Fin m → n → A), (∀ a, w a ∈ W) ∧ (∀ a, v a ∈ V) ∧
      ∑ a, vecMulVec (w a) (v a) = x := by
  obtain ⟨m, s, y, rfl⟩ := Submodule.mem_span_set'.1 hx
  choose w hw v hv hwv using fun a => (y a).2
  refine ⟨m, fun a => s a • w a, v, fun a => W.smul_mem _ (hw a), hv, ?_⟩
  exact Finset.sum_congr rfl fun a _ => by rw [← hwv, smul_vecMulVec]

variable [DecidableEq n]

/-- **Resolutions of the identity of a bundle with connection**: `V` and `W` are modules of sections
and dual sections kept by a derivation `D` over `d`.  If products of them sum up to `s i` times the
identity, for functions `s i` whose ideal contains a power of a function with invertible derivative,
others sum up to the identity. -/
theorem one_mem_span_of_derivation [Algebra ℚ S] {d : Derivation ℤ S S} {D : Derivation ℤ A A}
    (hD : ∀ s, D (algebraMap S A s) = algebraMap S A (d s)) (hV : ∀ v ∈ V, D ∘ v ∈ V)
    (hW : ∀ w ∈ W, D ∘ w ∈ W) {ι : Type*} {s : ι → S}
    (hs : ∀ i, s i • (1 : Matrix n n A) ∈ products W V) {g : S}
    (hg : g ∈ (Ideal.span (Set.range s)).radical) (hdg : IsUnit (d g)) :
    (1 : Matrix n n A) ∈ products W V := by
  set P := products W V
  have hP : ∀ x ∈ P, x.map D ∈ P := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, v, hv, rfl⟩ := hx
      have : (vecMulVec w v).map D = vecMulVec w (D ∘ v) + vecMulVec (D ∘ w) v := by
        ext i j
        simp [vecMulVec_apply, mul_comm]
      rw [this]
      exact add_mem (Submodule.subset_span ⟨w, hw, _, hV v hv, rfl⟩)
        (Submodule.subset_span ⟨_, hW w hw, v, hv, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.map_add _ (map_add D)]; exact add_mem hx hy
    | smul s x hx' hx =>
      have : (s • x).map D = s • x.map D + d s • x := by
        ext i j
        simp [Algebra.smul_def, hD, mul_comm, add_comm]
      rw [this]
      exact add_mem (P.smul_mem _ hx) (P.smul_mem _ hx')
  let I : Ideal S := P.comap (LinearMap.toSpanSingleton S _ (1 : Matrix n n A))
  have hI : ∀ s, s ∈ I ↔ s • (1 : Matrix n n A) ∈ P := fun s => Iff.rfl
  have hId : ∀ s ∈ I, d s ∈ I := fun s hs => by
    have : (s • (1 : Matrix n n A)).map D = d s • 1 := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [Algebra.smul_def, hD]
      · simp [Matrix.one_apply_ne hij]
    rw [hI, ← this]
    exact hP _ hs
  have hsI : Ideal.span (Set.range s) ≤ I := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hs i
  have h1 : (1 : S) ∈ I := by
    rw [← Ideal.eq_top_iff_one, ← Ideal.radical_eq_top]
    exact Ideal.eq_top_of_isUnit_mem _ (map_mem_radical d hId (Ideal.radical_mono hsI hg)) hdg
  rwa [hI, one_smul] at h1

end SatakeTheory.CoarseFunctor
