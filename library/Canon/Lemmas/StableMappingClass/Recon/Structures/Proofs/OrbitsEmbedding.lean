/-
Complex structures on a capped surface along an embedding of the bordered surface.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Invariance
import Canon.Lemmas.StableMappingClass.Gluing.InducedHom
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.Orbits

/-!
# Orbits along an embedding of bordered surfaces

Let two cappings in one closed surface be related by an embedding of the first bordered surface in
the interior of the second.  A family of diffeomorphisms of the first that is the identity near
the boundary extends by the identity to one of the second, with the same extension to the closed
surface.  So the orbits for the first map to the orbits for the second, and on cohomology this is
the homomorphism of mapping class groups given by extension by the identity.

## Main definitions

* `StableMappingClass.Recon.embedFamily`: the extended family.
* `StableMappingClass.Recon.orbitsMap`: the map of orbits.

## Main results

* `StableMappingClass.Recon.nonempty_homotopy_orbitsMap`: it is over the extension of classes.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord
open StableMappingClass.Classifying
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
  {o' : Manifold.Orientation (𝓡∂ 2) S'} {e : S → S'} {l : ℕ}
  (hes : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e) (hei : Injective e) (heo : o.Preserves o' e)
  (hd : Disjoint (range e) ((𝓡∂ 2).boundary S'))

include hes hd in
omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S'] [CompactSpace S'] in
/-- Off the image of a compact surface in the interior a boundary point has a neighbourhood. -/
theorem compl_range_mem_nhds {b : S'} (hb : b ∈ (𝓡∂ 2).boundary S') : (range e)ᶜ ∈ 𝓝 b :=
  (isCompact_range hes.continuous).isClosed.isOpen_compl.mem_nhds
    fun h => disjoint_left.1 hd h hb

/-- The extension by the identity, near the boundary of the target the identity. -/
def embedNearFixing (k : nearFixing o) : nearFixing o' :=
  ⟨extendHomeo hes hei (bijective_mfderiv_of_preserves heo) k,
    (extendHom hes hei (bijective_mfderiv_of_preserves heo) heo k).2, fun _ hb => by
      filter_upwards [compl_range_mem_nhds hes hd hb] with y hy
      exact extendMap_of_notMem e _ hy⟩

omit [CompactSpace S'] in
include hes hei in
/-- **Extending by the identity keeps families smooth.** -/
theorem isDiffeoFamily_embed (a : diffeoFamilies o l) :
    IsDiffeoFamily o' fun s => embedNearFixing hes hei heo hd (a.1 s) := by
  have hec := hes.continuous
  have hed := bijective_mfderiv_of_preserves heo
  refine ⟨fun w => ?_, fun b hb s => ?_⟩
  · obtain ⟨y, v⟩ := w
    by_cases hy : y ∈ range e
    · obtain ⟨x, rfl⟩ := hy
      by_cases hx : x ∈ (𝓡∂ 2).boundary S
      · refine contMDiffAt_fst.congr_of_eventuallyEq ?_
        obtain ⟨W, hW, O, hO, hWO⟩ := mem_nhds_prod_iff.1 (a.2.near x hx (simplexPoint v))
        obtain ⟨W', hW'W, hW'o, hxW'⟩ := mem_nhds_iff.1 hW
        have hK : IsClosed (e '' W'ᶜ) := (hW'o.isClosed_compl.isCompact.image hec).isClosed
        have hb : e x ∉ e '' W'ᶜ := fun ⟨z, hz, h⟩ => hz (hei h ▸ hxW')
        filter_upwards [((continuous_simplexPoint.comp continuous_snd).continuousAt
          (x := (e x, v))).preimage_mem_nhds hO,
          continuous_fst.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hb)]
          with z hz hz'
        change StableMappingClass.extendMap e ⇑(a.1 (simplexPoint z.2) : S ≃ₜ S) z.1 = z.1
        by_cases hr : z.1 ∈ range e
        · obtain ⟨x', hx'⟩ := hr
          have hin : x' ∈ W' := by_contra fun h => hz' ⟨x', h, hx'⟩
          rw [← hx', extendMap_apply hei]
          exact congrArg e
            (hWO (show (x', simplexPoint z.2) ∈ W ×ˢ O from ⟨hW'W hin, hz⟩))
        · exact extendMap_of_notMem _ _ hr
      · rw [← (𝓡∂ 2).compl_interior, notMem_compl_iff] at hx
        have hloc := isLocalDiffeomorphAt_of_interior hes hed hx
        have h₁ : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ))
            ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ)) ∞
            (fun w : S' × (Fin (l + 1) → ℝ) => (hloc.localInverse w.1, w.2)) (e x, v) :=
          (hloc.localInverse_contMDiffAt.comp (f := Prod.fst) (e x, v)
            contMDiffAt_fst).prodMk contMDiffAt_snd
        refine ((hes _).comp (e x, v)
          ((a.2.contMDiff _).comp (e x, v) h₁)).congr_of_eventuallyEq ?_
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          (hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source)] with z hz
        change StableMappingClass.extendMap e ⇑(a.1 (simplexPoint z.2) : S ≃ₜ S) z.1 = _
        conv_lhs => rw [← hloc.localInverse_right_inv hz]
        rw [extendMap_apply hei]
        rfl
    · refine contMDiffAt_fst.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((isCompact_range hec).isClosed.isOpen_compl.mem_nhds hy)] with z hz
      exact extendMap_of_notMem _ _ hz
  · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (x := (b, s))
      (compl_range_mem_nhds hes hd hb)] with w hw
    exact extendMap_of_notMem e _ hw

/-- A family of the first surface extended by the identity to the second. -/
def embedFamily (a : diffeoFamilies o l) : diffeoFamilies o' l :=
  ⟨fun s => embedNearFixing hes hei heo hd (a.1 s), isDiffeoFamily_embed hes hei heo hd a⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] {n n' : ℕ} (κ : QuantumRep.Capping S X n)
  (κ' : QuantumRep.Capping S' X n')

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S'] [CompactSpace S']
  [IsManifold (𝓡∂ 2) ∞ S'] [CompactSpace X] [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- Extending twice is extending once. -/
theorem extendMap_extendMap_of_comp (he : ∀ x, κ'.map (e x) = κ.map x) (hei : Injective e)
    (f : S → S) :
    StableMappingClass.extendMap κ'.map (StableMappingClass.extendMap e f) =
      StableMappingClass.extendMap κ.map f := funext fun y => by
  by_cases hy : y ∈ range κ.map
  · obtain ⟨x, rfl⟩ := hy
    rw [extendMap_apply κ.injective_map, ← he x, extendMap_apply κ'.injective_map,
      extendMap_apply hei, he]
  · rw [extendMap_of_notMem _ _ hy]
    by_cases hy' : y ∈ range κ'.map
    · obtain ⟨x', rfl⟩ := hy'
      rw [extendMap_apply κ'.injective_map, extendMap_of_notMem e f]
      exact fun ⟨x, hx⟩ => hy ⟨x, (he x).symm.trans (congrArg κ'.map hx)⟩
    · exact extendMap_of_notMem _ _ hy'

variable (he : ∀ x, κ'.map (e x) = κ.map x) {g₀ : MetricField X}
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)

include he in
omit [CompactSpace X] [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- The extended family acts on families of metrics as the family. -/
theorem pullFamily_embedFamily (a : diffeoFamilies o l) (g : X → ExtSimplex l → PlaneForm) :
    pullFamily κ' g₀ (embedFamily hes hei heo hd a) g = pullFamily κ g₀ a g := by
  have h : ∀ s, extendedFamily κ' (embedFamily hes hei heo hd a)⁻¹ s = extendedFamily κ a⁻¹ s :=
    fun s => by
      change StableMappingClass.extendMap κ'.map
          ⇑(embedNearFixing hes hei heo hd (a.1 s) : S' ≃ₜ S').symm =
        StableMappingClass.extendMap κ.map ⇑(a.1 s : S ≃ₜ S).symm
      exact extendMap_extendMap_of_comp κ κ' he hei _
  funext x s
  change normalise g₀ (pullbackField (extendedFamily κ' _ s) fun y => g y s) x = _
  rw [h]
  rfl

include hes hei heo hd he in
/-- **The map of orbits.** -/
def orbitsMap : metricOrbits o κ hg₀ ⟶ metricOrbits o' κ' hg₀ where
  app d := ↾(Quotient.map id fun g _ ⟨a, h⟩ =>
    ⟨embedFamily hes hei heo hd a,
      (pullFamily_embedFamily hes hei heo hd κ κ' he a g.1).trans h⟩)
  naturality d d' θ := by
    ext q
    induction q using Quotient.inductionOn with
    | h g => rfl

variable [PreconnectedSpace X] {oX : Manifold.Orientation (𝓡 2) X}
  (hκ : o.Preserves oX κ.map) (hκ' : o'.Preserves oX κ'.map)
  (hne : (range κ.map)ᶜ.Nonempty) (hne' : (range κ'.map)ᶜ.Nonempty)

omit [CompactSpace X] in
include hne hne' in
/-- **The map of orbits is over the extension of mapping classes**, up to homotopy. -/
theorem nonempty_homotopy_orbitsMap (φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set S'))
    (hφ : ∀ k : nearFixing o, φ (QuotientGroup.mk ⟨k, nearFixing_le k.2⟩) =
      QuotientGroup.mk (extendHom hes hei (bijective_mfderiv_of_preserves heo) heo k))
    {f : metricOrbits o κ hg₀ ⟶ barSSet (Surface.Mod o (∅ : Set S))}
    (hf : (metricAction κ hg₀ hκ hne).freeQuotient.IsClassifying f)
    {f' : metricOrbits o' κ' hg₀ ⟶ barSSet (Surface.Mod o' (∅ : Set S'))}
    (hf' : (metricAction κ' hg₀ hκ' hne').freeQuotient.IsClassifying f') :
    Nonempty (SSet.Homotopy (f ≫ barMap φ) (orbitsMap hes hei heo hd κ κ' he hg₀ ≫ f')) :=
  (metricAction κ hg₀ hκ hne).nonempty_homotopy_natural (metricAction κ' hg₀ hκ' hne') φ
    (fun d a => (show diffeoFamilies o' d.unop.len from
      embedFamily hes hei heo hd a))
    (fun _ _ => (hφ _).symm) (𝟙 _) (orbitsMap hes hei heo hd κ κ' he hg₀) rfl
    (fun _ a g => Subtype.ext (pullFamily_embedFamily hes hei heo hd κ κ' he a g.1).symm) hf hf'

end StableMappingClass.Recon
