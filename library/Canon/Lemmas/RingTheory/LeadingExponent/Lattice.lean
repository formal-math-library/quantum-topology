/-
Coordinates over a central lattice of an algebra with a leading basis.
-/
import Canon.Lemmas.RingTheory.LeadingExponent.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.UniqueProds.Basic

/-!
# Central lattices

In an algebra with a basis `b` indexed by a monoid `P`, suppose that the vectors `b (l • s)` are
central and multiply the basis exactly, and that `P` splits as `l • P` plus a finite set of
representatives of a finite group `G`.  Then the algebra is free over the monoid algebra `k[P]`
on the representatives, and has a symmetric trace with values in `k[P]`.

## Main definitions

* `LeadingExponent.IsCentralLattice`: the conditions on `l • P` and the representatives.
* `LeadingExponent.IsCentralLattice.latticeHom`: the map `k[P] → A`, `s ↦ b (l • s)`.
* `LeadingExponent.classCoord`: the coordinates over `k[P]`.
* `LeadingExponent.classTrace`: the trace over `k[P]`.

## Main results

* `LeadingExponent.IsCentralLattice.classTrace_mul_comm`: the trace is symmetric.
* `LeadingExponent.IsCentralLattice.latticeHom_classTrace_sub_mem`: the leading term of the trace.
-/

open AddMonoidAlgebra

namespace LeadingExponent

variable {k A P G : Type*} [Field k] [Ring A] [Algebra k A] [AddCommMonoid P] [AddCommGroup G]

/-- The vectors `b (l • s)` are central and multiply the basis exactly, and every index is
uniquely `l • s` plus the representative `ρ g` of its class `g`. -/
structure IsCentralLattice (b : Module.Basis P k A) (l : ℕ) (cl : P →+ G) (ρ : G → P)
    (div : P → P) : Prop where
  /-- The multiples of `l` have class zero. -/
  cl_nsmul : ∀ s, cl (l • s) = 0
  /-- The representative of a class has that class. -/
  cl_rep : ∀ g, cl (ρ g) = g
  /-- The decomposition of an index. -/
  nsmul_div_add : ∀ p, l • div p + ρ (cl p) = p
  /-- The decomposition is unique. -/
  div_nsmul_add : ∀ s g, div (l • s + ρ g) = s
  /-- The vector of index zero is `1`. -/
  basis_zero : b 0 = 1
  /-- The lattice vectors multiply the basis exactly on the left. -/
  nsmul_mul : ∀ s p, b (l • s) * b p = b (l • s + p)
  /-- The lattice vectors multiply the basis exactly on the right. -/
  mul_nsmul : ∀ s p, b p * b (l • s) = b (l • s + p)

open Classical in
/-- The coordinate over `k[P]` at the representative of the class `g`. -/
noncomputable def classCoord (b : Module.Basis P k A) (cl : P →+ G) (div : P → P) (g : G) :
    A →ₗ[k] AddMonoidAlgebra k P :=
  b.constr k fun p => if cl p = g then single (div p) 1 else 0

/-- The trace over `k[P]` of left multiplication, in the coordinates `classCoord`. -/
noncomputable def classTrace [Fintype G] (b : Module.Basis P k A) (cl : P →+ G) (ρ : G → P)
    (div : P → P) : A →ₗ[k] AddMonoidAlgebra k P :=
  ∑ g, (classCoord b cl div g).comp (LinearMap.mulRight k (b (ρ g)))

/-- The trace, unfolded. -/
theorem classTrace_apply [Fintype G] {b : Module.Basis P k A} {cl : P →+ G} {ρ : G → P}
    {div : P → P} (x : A) :
    classTrace b cl ρ div x = ∑ g, classCoord b cl div g (x * b (ρ g)) := by
  simp [classTrace]

namespace IsCentralLattice

variable {b : Module.Basis P k A} {l : ℕ} {cl : P →+ G} {ρ : G → P} {div : P → P}
  (h : IsCentralLattice b l cl ρ div)
include h

/-- The map `k[P] → A` that sends `s` to `b (l • s)`. -/
noncomputable def latticeHom : AddMonoidAlgebra k P →ₐ[k] A :=
  AddMonoidAlgebra.lift k A P
    { toFun := fun s => b (l • s.toAdd)
      map_one' := by rw [toAdd_one, smul_zero, h.basis_zero]
      map_mul' := fun s t => by rw [toAdd_mul, smul_add, h.nsmul_mul] }

/-- The map `k[P] → A` on a monomial. -/
theorem latticeHom_single (s : P) (a : k) : h.latticeHom (single s a) = a • b (l • s) := by
  rw [latticeHom, AddMonoidAlgebra.lift_single]
  rfl

/-- The image of `k[P]` commutes with the algebra. -/
theorem latticeHom_commute (f : AddMonoidAlgebra k P) (x : A) : Commute (h.latticeHom f) x := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Commute.zero_left x
  | add f g hf hg => rw [map_add]; exact hf.add_left hg
  | single s a =>
    rw [latticeHom_single]
    refine Commute.smul_left ?_ a
    have hb : ∀ p, Commute (b (l • s)) (b p) := fun p =>
      (h.nsmul_mul s p).trans (h.mul_nsmul s p).symm
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
    exact Commute.sum_right _ _ _ fun p _ => (hb p).smul_right _

/-- The lattice vectors are central. -/
theorem latticeHom_mem_center (f : AddMonoidAlgebra k P) :
    h.latticeHom f ∈ Subring.center A :=
  Subring.mem_center_iff.mpr fun x => (h.latticeHom_commute f x).eq.symm

/-- The map `k[P] → A` is injective. -/
theorem latticeHom_injective : Function.Injective h.latticeHom := by
  have hinj : Function.Injective fun s : P => l • s := fun s t hst => by
    have e : l • s + ρ 0 = l • t + ρ 0 := congrArg (· + ρ 0) hst
    rw [← h.div_nsmul_add s 0, e, h.div_nsmul_add]
  intro f g hfg
  have key : ∀ e : AddMonoidAlgebra k P, ∀ s, b.repr (h.latticeHom e) (l • s) = e.coeff s := by
    classical
    intro e s
    induction e using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single t a =>
      rw [latticeHom_single, LinearEquiv.map_smul, b.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul]
      by_cases e : t = s
      · simp [e]
      · rw [if_neg e, if_neg (fun e' => e (hinj e')), mul_zero]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun s => ?_)
  rw [← key, hfg, key]

omit h in
/-- The coordinate of a basis vector. -/
theorem classCoord_basis [DecidableEq G] (g : G) (p : P) :
    classCoord b cl div g (b p) = if cl p = g then single (div p) 1 else 0 := by
  rw [classCoord, b.constr_basis]
  congr

/-- The coordinates are linear over `k[P]`. -/
theorem classCoord_latticeHom_mul (g : G) (f : AddMonoidAlgebra k P) (x : A) :
    classCoord b cl div g (h.latticeHom f * x) = f * classCoord b cl div g x := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f f' hf hf' => rw [map_add, add_mul, map_add, hf, hf', add_mul]
  | single s a =>
    rw [latticeHom_single, smul_mul_assoc, map_smul]
    suffices e : classCoord b cl div g (b (l • s) * x) = single s 1 * classCoord b cl div g x by
      rw [e, ← smul_mul_assoc, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have hlin : (classCoord b cl div g).comp (LinearMap.mulLeft k (b (l • s))) =
        (LinearMap.mulLeft k (single s 1)).comp (classCoord b cl div g) := b.ext fun p => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [h.nsmul_mul, classCoord_basis, classCoord_basis, map_add, h.cl_nsmul, zero_add]
      split_ifs with hp
      · rw [AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1
        conv_lhs => rw [← h.nsmul_div_add p, ← add_assoc, ← smul_add]
        rw [h.div_nsmul_add]
      · rw [mul_zero]
    exact LinearMap.congr_fun hlin x

/-- The coordinates of a representative. -/
theorem classCoord_rep [DecidableEq G] (g g' : G) :
    classCoord b cl div g (b (ρ g')) = if g' = g then 1 else 0 := by
  rw [classCoord_basis, h.cl_rep]
  refine if_congr Iff.rfl ?_ rfl
  have e := h.div_nsmul_add 0 g'
  rw [smul_zero, zero_add] at e
  rw [e, AddMonoidAlgebra.one_def]

variable [Fintype G]

/-- An element is the combination of the representatives with its coordinates. -/
theorem sum_latticeHom_classCoord_mul (x : A) :
    ∑ g, h.latticeHom (classCoord b cl div g x) * b (ρ g) = x := by
  classical
  have hlin : ∑ g, (LinearMap.mulRight k (b (ρ g))).comp
      (h.latticeHom.toLinearMap.comp (classCoord b cl div g)) = LinearMap.id := b.ext fun p => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      AlgHom.toLinearMap_apply, LinearMap.id_apply, classCoord_basis]
    rw [Finset.sum_eq_single (cl p)]
    · rw [if_pos rfl, h.latticeHom_single, one_smul, h.nsmul_mul, h.nsmul_div_add]
    · intro g _ hg
      rw [if_neg (Ne.symm hg), map_zero, zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  have := LinearMap.congr_fun hlin x
  simpa [LinearMap.sum_apply] using this

/-- The trace is linear over `k[P]`. -/
theorem classTrace_latticeHom_mul (f : AddMonoidAlgebra k P) (x : A) :
    classTrace b cl ρ div (h.latticeHom f * x) = f * classTrace b cl ρ div x := by
  simp only [classTrace_apply, mul_assoc, classCoord_latticeHom_mul, Finset.mul_sum]

/-- **The trace is symmetric.** -/
theorem classTrace_mul_comm (x y : A) : classTrace b cl ρ div (x * y) = classTrace b cl ρ div (y * x) := by
  have key : ∀ x y : A, classTrace b cl ρ div (x * y) =
      ∑ g, ∑ g', classCoord b cl div g' (y * b (ρ g)) * classCoord b cl div g (x * b (ρ g')) := by
    intro x y
    rw [classTrace_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    conv_lhs => rw [mul_assoc, ← h.sum_latticeHom_classCoord_mul (y * b (ρ g)), Finset.mul_sum,
      map_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [← mul_assoc, ← (h.latticeHom_commute _ x).eq, mul_assoc, classCoord_latticeHom_mul]
  rw [key, key, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

section Lead

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {ord : P →+ Γ}
  {c : P → P → k} (hb : IsLeadingBasis b ord c)
include hb

omit [Fintype G] hb in
/-- The lattice part of a smaller product with a representative is smaller. -/
theorem latticeHom_classCoord_mem_below {γ : Γ} (g : G) {x : A}
    (hx : x ∈ below b ord (γ + ord (ρ g))) :
    h.latticeHom (classCoord b cl div g x) ∈ below b ord γ := by
  classical
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨p, hp, rfl⟩ := hu
    rw [classCoord_basis]
    split_ifs with hg
    · rw [h.latticeHom_single, one_smul]
      refine basis_mem_below ?_
      have e := congrArg ord (h.nsmul_div_add p)
      rw [map_add, hg] at e
      exact lt_of_add_lt_add_right (e.le.trans_lt hp)
    · rw [map_zero]; exact zero_mem _
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add]; exact add_mem hu hv
  | smul a u _ hu => rw [map_smul, map_smul]; exact Submodule.smul_mem _ a hu

/-- The trace does not raise the order. -/
theorem latticeHom_classTrace_mem_below {γ : Γ} {x : A} (hx : x ∈ below b ord γ) :
    h.latticeHom (classTrace b cl ρ div x) ∈ below b ord γ := by
  rw [classTrace_apply, map_sum]
  exact Submodule.sum_mem _ fun g _ =>
    h.latticeHom_classCoord_mem_below g (hb.mul_mem_below hx (basis_mem_atMost le_rfl))

open Classical in
/-- **The leading term of the trace**: the number of classes times that of the element if its
class is zero, and nothing otherwise. -/
theorem latticeHom_classTrace_sub_mem {p : P} {x : A} (hx : x ∈ atMost b ord (ord p)) :
    h.latticeHom (classTrace b cl ρ div x) -
      (if cl p = 0 then ((Fintype.card G : k) * b.repr x p) • b p else 0) ∈
      below b ord (ord p) := by
  set α := b.repr x p
  have e1 : h.latticeHom (classTrace b cl ρ div x) = α • h.latticeHom (classTrace b cl ρ div (b p)) +
      h.latticeHom (classTrace b cl ρ div (x - α • b p)) := by
    rw [map_sub (classTrace b cl ρ div), map_sub, map_smul (classTrace b cl ρ div), map_smul]
    abel
  have key : h.latticeHom (classTrace b cl ρ div (b p)) -
      (if cl p = 0 then (Fintype.card G : k) • b p else 0) ∈ below b ord (ord p) := by
    by_cases hp : cl p = 0
    · obtain ⟨s, hs⟩ : ∃ s, l • s = p := by
        refine ⟨div (p + ρ 0), hb.ord_injective (add_right_cancel (b := ord (ρ 0)) ?_)⟩
        have e := h.nsmul_div_add (p + ρ 0)
        rw [map_add cl, hp, h.cl_rep, zero_add] at e
        rw [← map_add, ← map_add, e]
      have hone : classTrace b cl ρ div 1 = (Fintype.card G : AddMonoidAlgebra k P) := by
        rw [classTrace_apply]
        simp [h.classCoord_rep]
      have e : h.latticeHom (classTrace b cl ρ div (b p)) = (Fintype.card G : k) • b p := by
        have hbp : b p = h.latticeHom (single s 1) := by rw [h.latticeHom_single, one_smul, hs]
        conv_lhs => rw [hbp, ← mul_one (h.latticeHom (single s 1)), h.classTrace_latticeHom_mul, hone]
        rw [map_mul, map_natCast, ← hbp, ← nsmul_eq_mul', Nat.cast_smul_eq_nsmul]
      rw [if_pos hp, e, sub_self]
      exact zero_mem _
    · rw [if_neg hp, sub_zero, classTrace_apply, map_sum]
      refine Submodule.sum_mem _ fun g _ => ?_
      have e : classCoord b cl div g (b p * b (ρ g)) =
          classCoord b cl div g (b p * b (ρ g) - c p (ρ g) • b (p + ρ g)) := by
        rw [map_sub, map_smul, classCoord_basis, map_add, h.cl_rep,
          if_neg (fun e => hp (add_eq_right.mp e)), smul_zero, sub_zero]
      rw [e]
      exact h.latticeHom_classCoord_mem_below g (hb.mul_sub_mem p (ρ g))
  rw [e1, show (if cl p = 0 then ((Fintype.card G : k) * α) • b p else 0) =
    α • (if cl p = 0 then (Fintype.card G : k) • b p else 0) by
      split_ifs <;> simp [smul_smul, mul_comm], add_sub_right_comm, ← smul_sub]
  exact add_mem (Submodule.smul_mem _ _ key)
    (h.latticeHom_classTrace_mem_below hb (sub_smul_mem_below hb.ord_injective hx))

end Lead

end IsCentralLattice

end LeadingExponent
