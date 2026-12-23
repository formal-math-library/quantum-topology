/-
Central elements with prescribed leading exponents from the trace form of a central lattice.
-/
import Canon.Lemmas.RingTheory.LeadingExponent.Lattice
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The Casimir map of the trace form

For an algebra with a leading basis and a central lattice the trace form over `k[P]` is
nondegenerate.  Its Gram matrix gives dual elements, and the map `x ↦ ∑ b_g x y_g` has central
values.  If the leading coefficient `c` is symmetric at the lead `p` of `x`, the value at `x` has
lead `p + δ`, with `δ` a lead of class zero.

## Main results

* `LeadingExponent.IsCentralLattice.eq_zero_of_classTrace_eq_zero`: nondegeneracy.
* `LeadingExponent.IsCentralLattice.exists_central_hasLead`: central elements with every lead
  at which `c` is symmetric, up to an index of class zero.
-/

namespace LeadingExponent

namespace IsCentralLattice

variable {k A P G Γ : Type*} [Field k] [Ring A] [Algebra k A] [AddCommMonoid P] [AddCommGroup G]
  [Fintype G] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {b : Module.Basis P k A} {l : ℕ} {cl : P →+ G} {ρ : G → P} {div : P → P} {ord : P →+ Γ}
  {c : P → P → k} (h : IsCentralLattice b l cl ρ div) (hb : IsLeadingBasis b ord c)
  (hcard : (Fintype.card G : k) ≠ 0)

omit [Fintype G] [IsOrderedAddMonoid Γ] in
include h hb in
/-- A nonzero multiple by a lattice element has a lead of the same class. -/
theorem exists_hasLead_latticeHom {f : AddMonoidAlgebra k P} (hf : f ≠ 0) :
    ∃ p, HasLead b ord (h.latticeHom f) p ∧ cl p = 0 := by
  have hne : h.latticeHom f ≠ 0 := fun e => hf (h.latticeHom_injective (by rw [e, map_zero]))
  obtain ⟨p, hp⟩ := exists_hasLead (b := b) hb.ord_injective hne
  refine ⟨p, hp, ?_⟩
  by_contra hcl
  classical
  have key : ∀ e : AddMonoidAlgebra k P, b.repr (h.latticeHom e) p = 0 := by
    intro e
    induction e using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add e e' he he' => simp [he, he']
    | single s a =>
      rw [h.latticeHom_single, LinearEquiv.map_smul, b.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply, if_neg (fun e => hcl (by rw [← e]; exact h.cl_nsmul s)), smul_zero]
  exact hp.repr_ne_zero (key f)

include h hb hcard in
/-- An element with a lead of class zero has nonzero trace, with the same lead. -/
theorem hasLead_classTrace {p : P} {x : A} (hx : HasLead b ord x p) (hp : cl p = 0) :
    HasLead b ord (h.latticeHom (classTrace b cl ρ div x)) p := by
  classical
  have e := h.latticeHom_classTrace_sub_mem hb hx.mem_atMost
  rw [if_pos hp] at e
  refine hasLead_of_mem_atMost hb.ord_injective ?_ ?_
  · rw [← sub_add_cancel (h.latticeHom (classTrace b cl ρ div x))
      (((Fintype.card G : k) * b.repr x p) • b p)]
    exact add_mem (below_le_atMost _ e) (Submodule.smul_mem _ _ (basis_mem_atMost le_rfl))
  · have e1 := repr_eq_zero_of_mem_below e le_rfl
    rw [map_sub, LinearEquiv.map_smul, b.repr_self, Finsupp.sub_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero] at e1
    rw [e1]
    exact mul_ne_zero hcard hx.repr_ne_zero

include h hb hcard in
/-- **The trace form is nondegenerate.** -/
theorem eq_zero_of_classTrace_eq_zero {z : A}
    (hz : ∀ g, classTrace b cl ρ div (b (ρ g) * z) = 0) : z = 0 := by
  by_contra hne
  obtain ⟨q, hq⟩ := exists_hasLead (b := b) hb.ord_injective hne
  have hg : HasLead b ord (b (ρ (-cl q))) (ρ (-cl q)) :=
    hasLead_of_mem_atMost hb.ord_injective (basis_mem_atMost le_rfl)
      (by rw [b.repr_self, Finsupp.single_eq_same]; exact one_ne_zero)
  have h1 := h.hasLead_classTrace hb hcard (hg.mul hb hq)
    (by rw [map_add, h.cl_rep, neg_add_cancel])
  exact h1.ne_zero (by rw [hz, map_zero])

include h hb hcard in
/-- The Gram matrix of the trace form on the representatives has nonzero determinant, and its
adjugate gives dual elements. -/
theorem exists_dual : ∃ D : AddMonoidAlgebra k P, ∃ y : G → A, D ≠ 0 ∧
    (∀ g, classTrace b cl ρ div (b (ρ g) * y g) = D) ∧
    ∀ g g', g ≠ g' → classTrace b cl ρ div (b (ρ g') * y g) = 0 := by
  classical
  have := hb.isDomain
  have : IsDomain (AddMonoidAlgebra k P) :=
    Function.Injective.isDomain h.latticeHom h.latticeHom_injective
  set M : Matrix G G (AddMonoidAlgebra k P) :=
    Matrix.of fun g g' => classTrace b cl ρ div (b (ρ g) * b (ρ g')) with hM
  have hlin : ∀ (g : G) (v : G → AddMonoidAlgebra k P),
      classTrace b cl ρ div (b (ρ g) * ∑ g', h.latticeHom (v g') * b (ρ g')) = M.mulVec v g := by
    intro g v
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [← mul_assoc, ← (h.latticeHom_commute _ _).eq, mul_assoc, h.classTrace_latticeHom_mul]
    exact mul_comm _ _
  refine ⟨M.det, fun g => ∑ g', h.latticeHom (M.adjugate g' g) * b (ρ g'), ?_, fun g => ?_,
    fun g g' hg => ?_⟩
  · intro hdet
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    refine hv (funext fun g => ?_)
    have hz := h.eq_zero_of_classTrace_eq_zero hb hcard
      (z := ∑ g', h.latticeHom (v g') * b (ρ g')) fun g => by rw [hlin, hMv]; rfl
    have e := congrArg (classCoord b cl div g) hz
    rw [map_sum, map_zero] at e
    simp only [h.classCoord_latticeHom_mul, h.classCoord_rep] at e
    simpa using e
  · rw [hlin]
    have e := congrFun (congrFun M.mul_adjugate g) g
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
    exact e
  · rw [hlin]
    have e := congrFun (congrFun M.mul_adjugate g') g
    rw [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hg), smul_zero] at e
    exact e

include h hb hcard in
/-- **Central elements with prescribed leads.**  There is an index `δ` of class zero such that
for every index `p` at which `c` is symmetric some central element has lead `p + δ`. -/
theorem exists_central_hasLead : ∃ δ : P, cl δ = 0 ∧
    ∀ p, (∀ q, c p q = c q p) → ∃ z ∈ Subring.center A, HasLead b ord z (p + δ) := by
  classical
  obtain ⟨D, y, hD, hdiag, hoff⟩ := h.exists_dual hb hcard
  obtain ⟨δ, hδ, hδ0⟩ := h.exists_hasLead_latticeHom hb hD
  -- the leads of the dual elements
  have hy : ∀ g, ∃ q, HasLead b ord (y g) q ∧ ρ g + q = δ := by
    intro g
    have hyne : y g ≠ 0 := fun e => hD (by rw [← hdiag g, e, mul_zero, map_zero])
    obtain ⟨q, hq⟩ := exists_hasLead (b := b) hb.ord_injective hyne
    have hg' : HasLead b ord (b (ρ (-cl q))) (ρ (-cl q)) :=
      hasLead_of_mem_atMost hb.ord_injective (basis_mem_atMost le_rfl)
        (by rw [b.repr_self, Finsupp.single_eq_same]; exact one_ne_zero)
    have h1 := h.hasLead_classTrace hb hcard (hg'.mul hb hq)
      (by rw [map_add, h.cl_rep, neg_add_cancel])
    have hgq : -cl q = g := by
      by_contra hne
      exact h1.ne_zero (by rw [hoff g _ (Ne.symm hne), map_zero])
    rw [hgq, hdiag] at h1
    exact ⟨q, hq, h1.eq hb.ord_injective hδ⟩
  choose q hq hqδ using hy
  let Φ : A → A := fun x => ∑ g, b (ρ g) * x * y g
  have hΦcomm : ∀ x a, Commute (Φ x) a := by
    intro x a
    have key : ∀ g', ∑ g, h.latticeHom (classCoord b cl div g' (a * b (ρ g))) * y g = y g' * a := by
      intro g'
      refine sub_eq_zero.mp (h.eq_zero_of_classTrace_eq_zero hb hcard fun m => ?_)
      have hl : classTrace b cl ρ div (b (ρ m) *
          ∑ g, h.latticeHom (classCoord b cl div g' (a * b (ρ g))) * y g) =
          classCoord b cl div g' (a * b (ρ m)) * D := by
        rw [Finset.mul_sum, map_sum, Finset.sum_eq_single m]
        · rw [← mul_assoc, ← (h.latticeHom_commute _ _).eq, mul_assoc,
            h.classTrace_latticeHom_mul, hdiag]
        · intro g _ hg
          rw [← mul_assoc, ← (h.latticeHom_commute _ _).eq, mul_assoc,
            h.classTrace_latticeHom_mul, hoff g m hg, mul_zero]
        · exact fun hn => absurd (Finset.mem_univ m) hn
      have hr : classTrace b cl ρ div (b (ρ m) * (y g' * a)) =
          classCoord b cl div g' (a * b (ρ m)) * D := by
        rw [← mul_assoc, h.classTrace_mul_comm, ← mul_assoc]
        conv_lhs => rw [← h.sum_latticeHom_classCoord_mul (a * b (ρ m)), Finset.sum_mul, map_sum]
        rw [Finset.sum_eq_single g']
        · rw [mul_assoc, h.classTrace_latticeHom_mul, hdiag]
        · intro g _ hg
          rw [mul_assoc, h.classTrace_latticeHom_mul, hoff g' g (Ne.symm hg), mul_zero]
        · exact fun hn => absurd (Finset.mem_univ g') hn
      rw [mul_sub, map_sub, hl, hr, sub_self]
    have e1 : a * Φ x = ∑ g, ∑ g', h.latticeHom (classCoord b cl div g' (a * b (ρ g))) *
        (b (ρ g') * x * y g) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      conv_lhs => rw [← mul_assoc, ← mul_assoc,
        ← h.sum_latticeHom_classCoord_mul (a * b (ρ g)), Finset.sum_mul, Finset.sum_mul]
      simp only [mul_assoc]
    have e2 : Φ x * a = ∑ g', b (ρ g') * x * (y g' * a) := by
      rw [Finset.sum_mul]
      simp only [mul_assoc]
    show Φ x * a = a * Φ x
    rw [e1, e2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [← key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← mul_assoc, ← mul_assoc (h.latticeHom _), (h.latticeHom_commute _ (b (ρ g') * x)).eq]
  have hsum : ∀ g, b (ρ g) * y g ∈ atMost b ord (ord δ) := fun g => by
    rw [← hqδ g, map_add]
    exact hb.mul_mem_atMost (basis_mem_atMost le_rfl) (hq g).mem_atMost
  have hΦ1 : HasLead b ord (Φ 1) δ := by
    have hmem : Φ 1 ∈ atMost b ord (ord δ) := Submodule.sum_mem _ fun g _ => by
      rw [mul_one]; exact hsum g
    refine hasLead_of_mem_atMost hb.ord_injective hmem ?_
    have e := h.latticeHom_classTrace_sub_mem hb hmem
    rw [if_pos hδ0, show classTrace b cl ρ div (Φ 1) = (Fintype.card G : AddMonoidAlgebra k P) * D
      by simp [Φ, map_sum, hdiag]] at e
    have e1 := repr_eq_zero_of_mem_below e le_rfl
    rw [map_mul, map_natCast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k, map_sub,
      LinearEquiv.map_smul, LinearEquiv.map_smul, b.repr_self, Finsupp.sub_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul,
      mul_one, ← mul_sub, mul_eq_zero, or_iff_right hcard, sub_eq_zero] at e1
    rw [← e1]
    exact hδ.repr_ne_zero
  refine ⟨δ, hδ0, fun p hp => ⟨Φ (b p),
    Subring.mem_center_iff.mpr fun a => (hΦcomm (b p) a).eq.symm, ?_⟩⟩
  have hbp : HasLead b ord (b p) p := hasLead_of_mem_atMost hb.ord_injective
    (basis_mem_atMost le_rfl) (by rw [b.repr_self, Finsupp.single_eq_same]; exact one_ne_zero)
  have hdiff : Φ (b p) - b p * Φ 1 ∈ below b ord (ord (p + δ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun g _ => ?_
    rw [mul_one, ← mul_assoc, ← sub_mul, show ord (p + δ) = ord (p + ρ g) + ord (q g) by
      rw [← map_add, add_assoc, hqδ]]
    refine hb.mul_mem_below ?_ (hq g).mem_atMost
    have e : b (ρ g) * b p - b p * b (ρ g) =
        (b (ρ g) * b p - c (ρ g) p • b (ρ g + p)) - (b p * b (ρ g) - c p (ρ g) • b (p + ρ g)) := by
      rw [hp (ρ g), add_comm (ρ g) p]
      abel
    rw [e, map_add]
    refine sub_mem ?_ (hb.mul_sub_mem p (ρ g))
    rw [add_comm (ord p)]
    exact hb.mul_sub_mem (ρ g) p
  have hlead := hbp.mul hb hΦ1
  refine hasLead_of_mem_atMost hb.ord_injective ?_ ?_
  · rw [← sub_add_cancel (Φ (b p)) (b p * Φ 1)]
    exact add_mem (below_le_atMost _ hdiff) hlead.mem_atMost
  · rw [← sub_add_cancel (Φ (b p)) (b p * Φ 1), LinearEquiv.map_add, Finsupp.add_apply,
      repr_eq_zero_of_mem_below hdiff le_rfl, zero_add]
    exact hlead.repr_ne_zero

end IsCentralLattice

end LeadingExponent
