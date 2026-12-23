import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Pairing
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.TopDeRhamCover

/-!
# The residue criterion for splitting a form between two sets of poles

The trace of residues identifies the first cohomology of the forms of a curve field with the
constants.  So a form regular off two disjoint sets of places whose residues at the first set add
up to zero is a form regular off the first set plus one regular off the second.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: Montessinos, Algebraic algorithms for vector bundles over curves, arXiv:2403.09449,
Remark 2.5.5; Looijenga, Riemann Surfaces, Proposition 6.3; McMullen, Riemann Surfaces, Theorem
15.15.

## Main results

* `LanglandsSpectral.isLatticeFamily_regularForms`: the regular forms are a lattice family.
* `LanglandsSpectral.sum_placeResidue_eq_zero_iff_exists_add`: the criterion.
-/

noncomputable section

open AlgebraicSet KaehlerDifferential Module CurveField SatakeTheory.RankOne.CurveField

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [CharZero k]

/-- **The forms regular at the places are a lattice family.** -/
theorem isLatticeFamily_regularForms :
    IsLatticeFamily (regularForms : Place k K → Submodule k Ω[K⁄k]) := by
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨x₀, -⟩ := exists_notMem_ring (K := K) ht
  obtain ⟨π₀, -, hπ₀⟩ := exists_ord_eq_one x₀
  have hline : ∀ {η : Ω[K⁄k]}, η ≠ 0 →
      ∃ b : Basis (Fin (finrank K Ω[K⁄k])) K Ω[K⁄k], ∀ x : Place k K,
        (∀ f, f • η ∈ regularForms x ↔ f ∈ x.ring) → regularForms x = basisLattice b x := by
    intro η hη
    let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K Ω[K⁄k] η)
      ⟨smul_left_injective K hη, fun ω => exists_smul_eq_of_ne_zero hη ω⟩
    let b₀ : Basis (Fin 1) K Ω[K⁄k] := (Basis.singleton (Fin 1) K).map e
    let σ : Fin 1 ≃ Fin (finrank K Ω[K⁄k]) :=
      finCongr (by rw [finrank_eq_card_basis b₀, Fintype.card_fin])
    refine ⟨b₀.reindex σ, fun x hx => Submodule.ext fun ω => ?_⟩
    obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero hη ω
    rw [hx, mem_basisLattice]
    have hrep : ∀ i, (b₀.reindex σ).repr (f • η) i = f := fun i => by
      rw [Basis.repr_reindex_apply, Basis.map_repr, LinearEquiv.trans_apply,
        show e.symm (f • η) = f from e.symm_apply_apply f]
      simp
    exact ⟨fun h i => (hrep i).symm ▸ h, fun h => hrep (σ 0) ▸ h (σ 0)⟩
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x
    obtain ⟨b, hb⟩ := hline (D_ne_zero_of_ord_eq_one x hπ)
    exact ⟨b, hb x (smul_D_mem_regularForms_iff x hπ)⟩
  · obtain ⟨b, hb⟩ := hline (D_ne_zero_of_ord_eq_one x₀ hπ₀)
    refine ⟨b, (finite_setOf_formOrder_ne_zero (D k K π₀)).subset fun x hx => ?_⟩
    by_contra h
    refine hx (hb x fun f => ?_)
    rw [smul_mem_regularForms_iff x (D_ne_zero_of_ord_eq_one x₀ hπ₀),
      not_not.1 h, neg_zero, ordGE_zero, mem_regular]

/-- **The residue criterion.** A form regular off two disjoint sets of places is a sum of forms
regular off each exactly when its residues at the first add up to zero. -/
theorem sum_placeResidue_eq_zero_iff_exists_add [DecidableEq (Place k K)]
    {S₁ S₂ : Finset (Place k K)} (hd : Disjoint S₁ S₂) {ω : Ω[K⁄k]}
    (hω : ω ∈ formsOff (S₁ ∪ S₂)) :
    (∑ x ∈ S₁, placeResidue x ω = 0) ↔ ∃ a ∈ formsOff S₁, ∃ b ∈ formsOff S₂, ω = a + b := by
  constructor
  swap
  · rintro ⟨a, ha, b, hb, rfl⟩
    simp only [map_add, Finset.sum_add_distrib, sum_placeResidue_eq_zero_of_mem_formsOff ha,
      zero_add]
    exact Finset.sum_eq_zero fun x hx =>
      placeResidue_eq_zero (mem_formsOff.1 hb x (Finset.disjoint_left.1 hd hx))
  intro hsum
  have hL := isLatticeFamily_regularForms (k := k) (K := K)
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨x₀, -⟩ := exists_notMem_ring (K := K) ht
  obtain ⟨π₀, -, hπ₀⟩ := exists_ord_eq_one x₀
  have : Nontrivial Ω[K⁄k] := nontrivial_of_ne _ _ (D_ne_zero_of_ord_eq_one x₀ hπ₀)
  let α : adeles (regularForms : Place k K → Submodule k Ω[K⁄k]) :=
    ⟨fun x => if x ∈ S₁ then ω else 0, S₁.finite_toSet.subset fun x hx => by
      by_contra h
      exact hx (by simp [show x ∉ S₁ from h])⟩
  let φ : Ω[K⁄k] ≃ₗ[K] Ω[K⁄k] := LinearEquiv.refl K _
  have hφ : ∀ (x : Place k K) v, v ∈ regularForms x ↔ φ v ∈ regularForms x := fun _ _ => Iff.rfl
  have htr : residueTrace hL φ hφ (Submodule.Quotient.mk α) = 0 := by
    rw [residueTrace_mk, finsum_eq_sum_of_support_subset _ (s := S₁) fun x hx => ?_]
    · exact (Finset.sum_congr rfl fun x hx => by simp [α, φ, hx]).trans hsum
    · by_contra h
      exact hx (by simp [α, φ, show x ∉ S₁ from h])
  have hq : (Submodule.Quotient.mk α : H1 regularForms) = 0 :=
    (LinearEquiv.map_eq_zero_iff (residueTrace hL φ hφ)).1 htr
  have hα : (α : Place k K → Ω[K⁄k]) ∈ principalPart regularForms :=
    Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 hq)
  obtain ⟨c, hc, _, ⟨v, rfl⟩, hcv⟩ := Submodule.mem_sup.1 hα
  have hcx : ∀ x, (α.1 x) - v = c x := fun x => by
    rw [← hcv, Pi.add_apply, diag_apply, add_sub_cancel_right]
  have hc' := mem_boundedAdeles.1 hc
  refine ⟨v, mem_formsOff.2 fun x hx => ?_, ω - v, mem_formsOff.2 fun x hx => ?_, by abel⟩
  · have h := neg_mem (hc' x)
    rw [← hcx, show α.1 x = 0 from if_neg hx, zero_sub, neg_neg] at h
    exact h
  · by_cases hx₁ : x ∈ S₁
    · have h := hc' x
      rwa [← hcx, show α.1 x = ω from if_pos hx₁] at h
    · refine sub_mem (mem_formsOff.1 hω x (by simp [hx, hx₁])) ?_
      have h := neg_mem (hc' x)
      rwa [← hcx, show α.1 x = 0 from if_neg hx₁, zero_sub, neg_neg] at h

end SatakeTheory.RankOne.LanglandsSpectral

end
