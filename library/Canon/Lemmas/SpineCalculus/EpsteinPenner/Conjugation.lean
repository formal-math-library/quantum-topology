/-
The Epstein–Penner decomposition under conjugation by a Möbius transformation.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.EqualVolume

/-!
# Naturality of the canonical cells

If the group of a second structure is the conjugate of that of a first one by a Möbius
transformation, the images of cusp neighbourhoods of equal volume have equal volume and the
canonical cells of the second structure are the images of those of the first.

## Main results

* `SpineCalculus.EpsteinPenner.isEqualVolumeSystem_of_conj`
* `SpineCalculus.EpsteinPenner.isCanonicalCell_image_iff_of_conj`
-/

noncomputable section

open Set Matrix Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure
open scoped MatrixGroups OnePoint

namespace SpineCalculus.EpsteinPenner

/-- A conjugate translation is a translation in the moved coordinate. -/
theorem conj_smul_shift {A : SL(2, ℂ)} {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {G : SL(2, ℂ)} {w : ℂ}
    (hw : ∀ p, γ (G • p) = G • UpperHalfSpace.shift w p) (p : UpperHalfSpace) :
    (moebius A * γ * (moebius A)⁻¹) ((A * G) • p) = (A * G) • UpperHalfSpace.shift w p := by
  rw [mul_smul, mul_smul, ← hw p]
  show moebius A (γ ((moebius A)⁻¹ (moebius A (G • p)))) = _
  rw [show (moebius A)⁻¹ (moebius A (G • p)) = G • p from (moebius A).symm_apply_apply _]
  rfl

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {Y : Type*}
  [TopologicalSpace Y] {T : CompleteStructure Y} {A : SL(2, ℂ)} {k : ℕ} {g : Fin k → SL(2, ℂ)}
  (hA : T.Γ = S.Γ.map (MulAut.conj (moebius A)).toMonoidHom)
include hA

/-- The conjugate of an element of the first group lies in the second. -/
theorem conj_mem {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) :
    moebius A * γ * (moebius A)⁻¹ ∈ T.Γ :=
  (mem_conj_iff hA).2 (by simpa [mul_assoc] using hγ)

/-- The first group is the conjugate of the second by the inverse. -/
theorem conj_symm : S.Γ = T.Γ.map (MulAut.conj (moebius A⁻¹)).toMonoidHom := by
  refine Subgroup.ext fun γ => ?_
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, map_inv, inv_inv, mem_conj_iff hA]
  simp [mul_assoc]

/-- The second group preserves orientation if the first does. -/
theorem conj_le_orientationPreserving (hS : S.Γ ≤ orientationPreserving) :
    T.Γ ≤ orientationPreserving := by
  rw [hA]
  rintro _ ⟨γ, hγ, rfl⟩
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ⟨A, rfl⟩ (hS hγ)) (Subgroup.inv_mem _ ⟨A, rfl⟩)

/-- A compact set and horoballs covering the orbits are moved to such a set and horoballs. -/
theorem conj_exists_cover (hcov : ∃ K : Set UpperHalfSpace, IsCompact K ∧
      ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪ ⋃ i, horoball (g i)) :
    ∃ K : Set UpperHalfSpace, IsCompact K ∧
      ∀ p, ∃ γ ∈ T.Γ, γ p ∈ K ∪ ⋃ i, horoball (A * g i) := by
  obtain ⟨K, hK, hcov⟩ := hcov
  refine ⟨moebius A '' K, hK.image (moebius A).continuous, fun p => ?_⟩
  obtain ⟨γ, hγ, hp⟩ := hcov ((moebius A)⁻¹ p)
  refine ⟨_, conj_mem hA hγ, hp.imp (fun h => mem_image_of_mem _ h) fun h => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨i, moebius_image_horoball A (g i) ▸ mem_image_of_mem _ hi⟩

/-- Precisely invariant families of horoballs, open or closed, are moved to such families. -/
theorem conj_separated {m l : Fin k → UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (H : SL(2, ℂ) → Set UpperHalfSpace) (hH : ∀ G, moebius A '' H G = H (A * G))
    (hsep : ∀ i j, ∀ γ ∈ S.Γ, (γ '' H (g i) ∩ H (g j)).Nonempty →
      i = j ∧ γ ∈ Subgroup.closure {m i, l i}) (i j : Fin k)
    (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (hδ : δ ∈ T.Γ)
    (hne : (δ '' H (A * g i) ∩ H (A * g j)).Nonempty) :
    i = j ∧ δ ∈ Subgroup.closure
      {moebius A * m i * (moebius A)⁻¹, moebius A * l i * (moebius A)⁻¹} := by
  rw [← hH, ← hH] at hne
  obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, q, hq, hqe⟩ := hne
  obtain ⟨hij, hcl⟩ := hsep i j _ ((mem_conj_iff hA).1 hδ) ⟨q, ⟨p, hp, by
    show (moebius A)⁻¹ (δ (moebius A p)) = q
    rw [← hqe]
    exact (moebius A).symm_apply_apply q⟩, hq⟩
  refine ⟨hij, ?_⟩
  have := Subgroup.mem_map_of_mem (MulAut.conj (moebius A)).toMonoidHom hcl
  rw [MonoidHom.map_closure, image_pair] at this
  simpa [MulEquiv.toMonoidHom_eq_coe, mul_assoc] using this

/-- **Conjugation moves systems of equal volume to systems of equal volume.** -/
theorem isEqualVolumeSystem_of_conj (hg : S.IsEqualVolumeSystem g) :
    T.IsEqualVolumeSystem fun i => A * g i := by
  obtain ⟨⟨B, h1, h2, h3⟩, hvol⟩ := hg
  let m : Fin k → T.Γ := fun i => ⟨_, conj_mem hA (B.meridian i).2⟩
  let l : Fin k → T.Γ := fun i => ⟨_, conj_mem hA (B.longitude i).2⟩
  have hB : T.IsCuspBasis m l := by
    obtain ⟨g₀, a, b, hab, hm, hl, hsep, hcov⟩ := B.isCuspBasis
    exact ⟨fun i => A * g₀ i, a, b, hab, fun i => conj_smul_shift (hm i),
      fun i => conj_smul_shift (hl i),
      conj_separated hA horoball (moebius_image_horoball A) hsep, conj_exists_cover hA hcov⟩
  refine ⟨⟨⟨m, l, hB⟩, fun i => ?_,
    conj_separated hA closedHoroball (image_closedHoroball A) h2, conj_exists_cover hA h3⟩,
    fun i j => ?_⟩
  · obtain ⟨a, b, hab, hm, hl⟩ := h1 i
    exact ⟨a, b, hab, conj_smul_shift hm, conj_smul_shift hl⟩
  · rw [horoballVolume_conj hA, horoballVolume_conj hA, hvol i j]

variable (hS : S.Γ ≤ orientationPreserving)
include hS

/-- The Möbius transformation maps cells to cells. -/
theorem isCanonicalCell_of_conj {P : Set (OnePoint ℂ)} (hP : S.IsCanonicalCell g P) :
    T.IsCanonicalCell (fun i => A * g i) (moebiusAtInfinity A '' P) := by
  obtain ⟨m, l, a, b, h⟩ := exists_isCuspCoordinates hP.1
  have hk := pos_of_isCanonicalCell hP
  obtain ⟨x, hx, rfl⟩ := exists_eq_cellPoints hS hP h hk
  have hgT := isEqualVolumeSystem_of_conj hA hP.1
  obtain ⟨m', l', a', b', h'⟩ := exists_isCuspCoordinates hgT
  have hT := conj_le_orientationPreserving hA hS
  -- the sites of the second structure are the images of those of the first
  have hfwd : ∀ v : CuspSite hS g, ∃ w : CuspSite hT (fun i => A * g i),
      w.vec = congruence A v.vec ∧
        cuspPoint hT _ w = moebiusAtInfinity A (cuspPoint hS g v) := fun v => by
    obtain ⟨i, B, hB, hv⟩ := exists_eq_horoballVector v
    obtain ⟨w, hw⟩ := exists_vec_eq (hΓ := hT) (g := fun i => A * g i) i (A := A * B * A⁻¹)
      (by rw [map_mul, map_mul, map_inv]; exact conj_mem hA hB)
    have e : A * B * A⁻¹ * (A * g i) = A * (B * g i) := by group
    rw [e] at hw
    refine ⟨w, ?_, ?_⟩
    · rw [hw, hv, horoballVector, horoballVector, map_mul congruence A, Module.End.mul_apply]
    · rw [cuspPoint_eq hw, cuspPoint_eq hv, moebiusAtInfinity_mul]
  choose φ hφvec hφpt using hfwd
  have hsurj : Function.Surjective φ := fun w => by
    obtain ⟨i, D, hD, hw⟩ := exists_eq_horoballVector w
    obtain ⟨v, hv⟩ := exists_vec_eq (hΓ := hS) (g := g) i (A := A⁻¹ * D * A)
      (by rw [map_mul, map_mul, map_inv]; exact (mem_conj_iff hA).1 hD)
    refine ⟨v, Orbit.vec_injective ?_⟩
    rw [hφvec, hv, hw, horoballVector, horoballVector, ← Module.End.mul_apply, ← map_mul]
    rw [show A * (A⁻¹ * D * A * g i) = D * (A * g i) by group]
  have hval : ∀ v, (cuspSites (hΓ := hT) hk h').value (φ v) (congruence A x) =
      (cuspSites (hΓ := hS) hk h).value v x := fun v => by
    show polar (φ v).vec _ = polar v.vec _
    rw [hφvec, polar_congruence]
  have hcontact : contact (cuspSites (hΓ := hT) hk h') (congruence A x) =
      φ '' contact (cuspSites (hΓ := hS) hk h) x := by
    refine Set.ext fun w => ⟨fun hw => ?_, ?_⟩
    · obtain ⟨v, rfl⟩ := hsurj w
      exact ⟨v, (hval v).symm.trans hw, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact (hval v).trans hv
  refine (isCanonicalCell_iff_exists_isVertex (hΓ := hT) h' hk hgT _).2
    ⟨congruence A x, ⟨fun w => ?_, ?_⟩, ?_⟩
  · obtain ⟨v, rfl⟩ := hsurj w
    rw [hval]
    exact hx.1 v
  · rw [hcontact, image_image, image_congr fun v _ => (show
      (cuspSites (hΓ := hT) hk h').site (φ v) = congruence A v.vec from hφvec v),
      ← image_image (congruence A), Submodule.span_image]
    rw [show Orbit.vec '' contact (cuspSites (hΓ := hS) hk h) x =
      (cuspSites (hΓ := hS) hk h).site '' contact (cuspSites (hΓ := hS) hk h) x from rfl, hx.2,
      Submodule.map_top, LinearMap.range_eq_top]
    intro z
    exact ⟨congruence A⁻¹ z, by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  · rw [cellPoints, cellPoints, hcontact, image_image, image_image]
    exact image_congr fun v _ => (hφpt v).symm

/-- **The canonical cells of a conjugate structure are the images of the cells.** -/
theorem isCanonicalCell_image_iff_of_conj {k' : ℕ} {g' : Fin k' → SL(2, ℂ)}
    (hg : S.IsEqualVolumeSystem g) (hg' : T.IsEqualVolumeSystem g') (P : Set (OnePoint ℂ)) :
    T.IsCanonicalCell g' (moebiusAtInfinity A '' P) ↔ S.IsCanonicalCell g P := by
  have hT := conj_le_orientationPreserving hA hS
  rw [isCanonicalCell_iff_of_isEqualVolumeSystem hT (isEqualVolumeSystem_of_conj hA hg) hg']
  refine ⟨fun h => ?_, isCanonicalCell_of_conj hA hS⟩
  have := isCanonicalCell_of_conj (conj_symm hA) hT h
  simp only [inv_mul_cancel_left, image_image, ← moebiusAtInfinity_mul, inv_mul_cancel,
    moebiusAtInfinity_one, image_id'] at this
  exact this

end SpineCalculus.EpsteinPenner
