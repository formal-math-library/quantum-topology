/-
The group of the exterior of an exceptional fibre of a small fibration.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.TwoConeCentraliser
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.CurvePeripheral

/-!
# The exterior of an exceptional fibre

The image of an exceptional fibre of a small fibration under a homeomorphism has a path connected
complement, whose group has no torsion and is not commutative.

## Main results

* `Manifold3.SeifertFibration.pathConnectedSpace_compl_image_core`
* `Manifold3.SeifertFibration.eq_one_of_zpow_compl_image_core`
* `Manifold3.SeifertFibration.exists_not_commute_compl_image_core`
-/

open Set Function Topology FundamentalGroup NormalSurfaces.SeifertClass
open scoped Manifold

noncomputable section

universe u

namespace Manifold3.SeifertFibration

open SeifertIsotopy

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I : SeifertSymbol}

omit [IsManifold (𝓡 3) 1 M] in
/-- A connected manifold off the core of an open solid torus is path connected. -/
theorem isPathConnected_compl_tubeCore {e : ℂ × Circle → M} (he : IsOpenEmbedding e) {K : Set M}
    (hKc : IsClosed K) (hK : K = e '' {a | a.1 = 0}) : IsPathConnected Kᶜ := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hP : IsPathConnected puncturedTorus := isPathConnected_puncturedTorus
  have hoff : ∀ a, e a ∈ Kᶜ ↔ a ∈ puncturedTorus := fun a => by
    rw [hK, mem_compl_iff, he.injective.mem_set_image]
    rfl
  have h1 : (((1 : ℂ), (1 : Circle)) : ℂ × Circle) ∈ puncturedTorus := one_ne_zero
  set x₀ := e ((1 : ℂ), (1 : Circle)) with hx₀
  have hmem : x₀ ∈ Kᶜ := (hoff _).2 h1
  set C := pathComponentIn Kᶜ x₀ with hC
  have hin : ∀ a, e a ∈ Kᶜ → e a ∈ C := fun a ha =>
    ((hP.image he.continuous).joinedIn _ (mem_image_of_mem e h1) _
      (mem_image_of_mem e ((hoff a).1 ha))).mono (by rintro _ ⟨b, hb, rfl⟩; exact (hoff b).2 hb)
  have hU : C ∪ range e = univ := by
    refine IsClopen.eq_univ ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_),
      (hKc.isOpen_compl.pathComponentIn x₀).union he.isOpen_range⟩ ⟨x₀, Or.inr ⟨_, rfl⟩⟩
    rw [mem_compl_iff, mem_union, not_or] at hy
    have hyK : y ∈ Kᶜ := fun h => hy.2 (by rw [hK] at h; exact image_subset_range _ _ h)
    refine Filter.mem_of_superset ((hKc.isOpen_compl.pathComponentIn y).mem_nhds
      (mem_pathComponentIn_self hyK)) fun z hz hz' => ?_
    rcases hz' with hz' | ⟨a, rfl⟩
    · exact hy.1 (hz'.trans hz.symm)
    · exact hy.1 ((hin a (hz.target_mem)).trans hz.symm)
  refine ⟨x₀, hmem, fun {y} hy => ?_⟩
  rcases hU.ge (mem_univ y) with h | ⟨a, rfl⟩
  · exact h
  · exact hin a hy

variable [T2Space M] [CompactSpace M]

omit [IsManifold (𝓡 3) 1 M] [CompactSpace M] in
/-- The complement of the moved fibre is path connected. -/
theorem pathConnectedSpace_compl_image_core (W : S.FibredTube) (g : M ≃ₜ M) :
    PathConnectedSpace ↥(g '' W.core)ᶜ := by
  have ht := W.isTube_openTube.isOpenEmbedding
  have hK : W.core = W.openTube '' {a | a.1 = 0} := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(0, a.2), rfl, congrArg W.toFun
        (Prod.ext (Subtype.ext ((discMap_zero 0 1).trans (Eq.symm ha))) rfl)⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, show discMap 0 1 a.1 = 0 by rw [show a.1 = 0 from ha, discMap_zero], rfl⟩
  have hKc : IsCompact W.core := by
    rw [hK, show {a : ℂ × Circle | a.1 = 0} = ({0} : Set ℂ) ×ˢ (univ : Set Circle) by ext; simp]
    exact (isCompact_singleton.prod isCompact_univ).image ht.continuous
  exact isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_tubeCore
    (g.isOpenEmbedding.comp ht) (hKc.image g.continuous).isClosed (by rw [image_comp, ← hK]))

/-- A two-cone presentation of the group of the complement, at any base point. -/
private theorem exists_twoCone (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (hsmall : I.IsSmallBase) {W : S.FibredTube} (hW : 2 ≤ W.α) (g : M ≃ₜ M)
    (z : ↥(g '' W.core)ᶜ) :
    ∃ (P : ExteriorPresentation o S I W.core),
      Nonempty (FundamentalGroup ↥W.coreᶜ (boundaryMap P.tube P.boundary_mem (1, 1)) ≃*
        FundamentalGroup ↥(g '' W.core)ᶜ z) ∧
      2 ≤ P.q ∧ 2 ≤ P.r ∧ IsCoprime (P.q : ℤ) P.a ∧ IsCoprime (P.r : ℤ) P.b := by
  obtain ⟨P⟩ := nonempty_exteriorPresentation hS hsmall W hW
  obtain ⟨hq, hr, -⟩ := P.two_le hI
  have := pathConnectedSpace_compl_image_core W g
  let E : ↥W.coreᶜ ≃ₜ ↥(g '' W.core)ᶜ :=
    g.subtype fun x => by rw [mem_compl_iff, mem_compl_iff, g.injective.mem_set_image]
  exact ⟨P, ⟨(MulEquiv.ofBijective _
      (map_homeomorph_bijective E (boundaryMap P.tube P.boundary_mem (1, 1)))).trans
    (fundamentalGroupMulEquivOfPathConnected _ z)⟩, hq, hr,
    (hI (P.q, P.a) (by rw [P.pairs_eq]; simp)).2.2,
    (hI (P.r, P.b) (by rw [P.pairs_eq]; simp)).2.2⟩

/-- **The group of the exterior has no torsion.** -/
theorem eq_one_of_zpow_compl_image_core (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (hsmall : I.IsSmallBase) {W : S.FibredTube} (hW : 2 ≤ W.α) (g : M ≃ₜ M)
    {z : ↥(g '' W.core)ᶜ} {c : FundamentalGroup ↥(g '' W.core)ᶜ z} {n : ℤ} (hn : n ≠ 0)
    (hc : c ^ n = 1) : c = 1 := by
  obtain ⟨P, ⟨e⟩, hq, hr, hqa, hrb⟩ := exists_twoCone hI hS hsmall hW g z
  refine e.symm.injective ((P.isTwoConeGroup.eq_one_of_zpow_eq_one_of_isCoprime hq hr hqa hrb hn
    (g := e.symm c) ?_).trans (map_one _).symm)
  rw [← map_zpow, hc, map_one]

/-- **The group of the exterior is not commutative.** -/
theorem exists_not_commute_compl_image_core (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (hsmall : I.IsSmallBase) {W : S.FibredTube} (hW : 2 ≤ W.α) (g : M ≃ₜ M)
    (z : ↥(g '' W.core)ᶜ) :
    ∃ c d : FundamentalGroup ↥(g '' W.core)ᶜ z, ¬Commute c d := by
  obtain ⟨P, ⟨e⟩, hq, hr, -, -⟩ := exists_twoCone hI hS hsmall hW g z
  obtain ⟨c, d, hcd⟩ := P.isTwoConeGroup.exists_not_commute hq hr
  exact ⟨e c, e d, fun h => hcd (by simpa using h.map e.symm.toMonoidHom)⟩

end Manifold3.SeifertFibration

end
