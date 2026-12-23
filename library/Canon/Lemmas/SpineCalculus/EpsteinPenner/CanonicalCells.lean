/-
The canonical cells of a system of horoballs as cells of sites.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.CuspSiteCells

/-!
# Canonical cells

For an oriented complete hyperbolic structure with a system of horoballs of equal volume, the
canonical cells are the cells of the system of sites at the cusps. So they have finitely many
vertices, at least four, all parabolic fixed points, and two of them are separated in the Klein
model by a plane through their common vertices.

## Main results

* `SpineCalculus.EpsteinPenner.exists_eq_cellPoints`: a cell in the language of sites.
* `SpineCalculus.EpsteinPenner.exists_separating_canonicalCell`: two cells are separated.
-/

noncomputable section

open Set Matrix Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure
open scoped MatrixGroups Pointwise OnePoint

namespace SpineCalculus.EpsteinPenner

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {P P' : Set (OnePoint ℂ)}

/-- A structure with a canonical cell has a cusp. -/
theorem pos_of_isCanonicalCell (hP : S.IsCanonicalCell g P) : 0 < k := by
  by_contra hk
  obtain rfl : k = 0 := by omega
  obtain ⟨-, L, -, rfl, hspan⟩ := hP
  have : {p : OnePoint ℂ | ∃ g' ∈ S.horoballOrbit g,
      moebiusAtInfinity g' ∞ = p ∧ L (lightConePoint g') = 1} = ∅ :=
    eq_empty_of_forall_notMem fun p ⟨_, ⟨i, _⟩, _⟩ => i.elim0
  rw [this, image_empty, AffineSubspace.span_empty] at hspan
  exact bot_ne_top hspan

variable (hS : S.Γ ≤ orientationPreserving)
include hS

/-- A cell in the language of sites. -/
theorem exists_eq_cellPoints (hP : S.IsCanonicalCell g P) {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
    (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k) :
    ∃ x, IsVertex (cuspSites (hΓ := hS) hk h) x ∧ P = cellPoints (hΓ := hS) h hk x :=
  (isCanonicalCell_iff_exists_isVertex (hΓ := hS) h _ hP.1 P).1 hP

/-- A cell has finitely many vertices, at least four. -/
theorem finite_canonicalCell (hP : S.IsCanonicalCell g P) : P.Finite ∧ 4 ≤ P.ncard := by
  obtain ⟨m, l, a, b, h⟩ := exists_isCuspCoordinates hP.1
  have hk := pos_of_isCanonicalCell hP
  obtain ⟨x, hx, rfl⟩ := exists_eq_cellPoints hS hP h hk
  exact ⟨hx.1.finite_contact.image _,
    hx.four_le_card.trans_eq (ncard_image_of_injective _ (cuspPoint_injective h)).symm⟩

/-- The vertices of a cell are parabolic fixed points. -/
theorem isParabolicFixedPoint_of_mem_canonicalCell (hP : S.IsCanonicalCell g P) {p : OnePoint ℂ}
    (hp : p ∈ P) : IsParabolicFixedPoint S.Γ p := by
  obtain ⟨m, l, a, b, h⟩ := exists_isCuspCoordinates hP.1
  have hk := pos_of_isCanonicalCell hP
  obtain ⟨x, -, rfl⟩ := exists_eq_cellPoints hS hP h hk
  obtain ⟨v, -, rfl⟩ := hp
  exact isParabolicFixedPoint_cuspPoint h v

/-- **Two cells are separated by a plane of the Klein model through their common vertices.** -/
theorem exists_separating_canonicalCell (hP : S.IsCanonicalCell g P)
    (hP' : S.IsCanonicalCell g P') (hne : P ≠ P') :
    ∃ f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, (∀ p ∈ P, 0 ≤ f (kleinPoint p)) ∧
      (∀ p ∈ P', f (kleinPoint p) ≤ 0) ∧ {p ∈ P | f (kleinPoint p) = 0} = P ∩ P' ∧
      ∃ p ∈ P, 0 < f (kleinPoint p) := by
  obtain ⟨m, l, a, b, h⟩ := exists_isCuspCoordinates hP.1
  have hk := pos_of_isCanonicalCell hP
  obtain ⟨x, hx, rfl⟩ := exists_eq_cellPoints hS hP h hk
  obtain ⟨x', hx', rfl⟩ := exists_eq_cellPoints hS hP' h hk
  obtain ⟨hd, hpos, hneg, hzero⟩ := hx.exists_separating hx' fun e => hne (by rw [e])
  refine ⟨polarAffine (x' - x), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hh, -⟩ := height_smul_ofKlein_kleinPoint v
    rw [← klein_vec]
    refine nonneg_of_mul_nonneg_right ?_ hh
    rw [height_mul_polarAffine_klein _ hh.ne', polar_comm]
    exact hpos v hv
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hh, -⟩ := height_smul_ofKlein_kleinPoint v
    rw [← klein_vec]
    refine nonpos_of_mul_nonpos_right ?_ hh
    rw [height_mul_polarAffine_klein _ hh.ne', polar_comm]
    exact hneg v hv
  · rw [cellPoints, cellPoints, ← image_inter (cuspPoint_injective h), ← hzero]
    ext p
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hf⟩
      refine ⟨v, ⟨hv, ?_⟩, rfl⟩
      obtain ⟨hh, -⟩ := height_smul_ofKlein_kleinPoint v
      show polar v.vec (x' - x) = 0
      rw [polar_comm, ← height_mul_polarAffine_klein _ hh.ne', klein_vec, hf, mul_zero]
    · rintro ⟨v, ⟨hv, hf⟩, rfl⟩
      refine ⟨mem_image_of_mem _ hv, ?_⟩
      obtain ⟨hh, -⟩ := height_smul_ofKlein_kleinPoint v
      rw [← klein_vec]
      refine (mul_eq_zero.1 ?_).resolve_left hh.ne'
      rw [height_mul_polarAffine_klein _ hh.ne', polar_comm]
      exact hf
  · have : ∃ v ∈ contact (cuspSites (hΓ := hS) hk h) x,
        (cuspSites (hΓ := hS) hk h).value v (x' - x) ≠ 0 := by
      by_contra! hall
      refine hne (congrArg _ (hx.eq_of_contact_subset (y := x') fun v hv => ?_))
      have := hall v hv
      rw [map_sub, sub_eq_zero] at this
      exact this.trans hv
    obtain ⟨v, hv, hvne⟩ := this
    refine ⟨_, mem_image_of_mem _ hv, ?_⟩
    obtain ⟨hh, -⟩ := height_smul_ofKlein_kleinPoint v
    rw [← klein_vec]
    refine pos_of_mul_pos_right ?_ hh.le
    rw [height_mul_polarAffine_klein _ hh.ne', polar_comm]
    exact (hpos v hv).lt_of_ne (Ne.symm hvne)

end SpineCalculus.EpsteinPenner
