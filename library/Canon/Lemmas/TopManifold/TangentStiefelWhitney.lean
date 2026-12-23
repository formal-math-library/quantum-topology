/-
The second Stiefel–Whitney class of a smooth manifold is that of its tangent bundle.
-/
import Canon.AlgebraicTopology.StiefelWhitneyClass
import Canon.Lemmas.Manifold.TangentOfPair
import Canon.Lemmas.RelativeCohomology.RelativeCupProduct
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.SpinStiefelWhitney

/-!
# The second Stiefel–Whitney class of the tangent bundle

* `TopManifold.isSecondStiefelWhitneyClass_of_tangentBundle`: the second Stiefel–Whitney class of
  the tangent bundle of a closed smooth manifold is that of the topological manifold.
* `TopManifold.isSpinFourManifold_iff_tangentBundle`: a closed orientable smooth four-manifold is
  spin exactly when the second Stiefel–Whitney class of its tangent bundle is zero.
-/

open AlgebraicTopology Bundle Topology

open scoped Manifold ContDiff

namespace TopManifold

section Bundle

variable {B : Type} [TopologicalSpace B] {F : Type} {E : B → Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The product with a class of the base, on cocycles. -/
theorem modTwoCupMap_mk {n k : ℕ}
    (u : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) n)
    (φ : relativeCocycles (ZMod 2) B (ZMod 2) ∅ k) :
    modTwoCupMap F E u k (Submodule.Quotient.mk φ) =
      cupLeft (singularCocycleMap (ZMod 2) (ZMod 2) k (projection F E) ⟨φ.1, φ.2.2⟩)
        (deletedSpace F E) n u := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  let φ' := relativeCocycleMap (ZMod 2) (ZMod 2) k (projection F E) (Set.mapsTo_empty _ ∅) φ
  have h : cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) k n φ'.1 ψ.1 ∈
      relativeCochains (ZMod 2) (TotalSpace F E) (ZMod 2) (∅ ∪ deletedSpace F E) (k + n) := by
    rw [Set.empty_union]
    exact cochainCupAux_mem_relativeCochains_right _ ψ.2.1 k (k + n) _
  refine (congrArg (relativeCohomology.map (ZMod 2) (ZMod 2) (k + n) (ContinuousMap.id _)
    (mapsTo_id_union_right ∅ (deletedSpace F E)))
      (triadCupProduct_mk_of_mem (LinearMap.mul (ZMod 2) (ZMod 2))
        (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
        φ' ψ h)).trans ?_
  exact congrArg Submodule.Quotient.mk (Subtype.ext
    (LinearMap.congr_fun (singularCochainMap_id (ZMod 2) (ZMod 2) (k + n)) _))

end Bundle

variable {n : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- **The second Stiefel–Whitney class of the tangent bundle** of a closed smooth manifold is the
second Stiefel–Whitney class of the topological manifold. -/
theorem isSecondStiefelWhitneyClass_of_tangentBundle {w : singularCohomologyB (ZMod 2) M (ZMod 2) 2}
    (h : IsStiefelWhitneyClass n (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type) 2 w) :
    IsSecondStiefelWhitneyClass n M w := by
  obtain ⟨u, y, hu, -, hy, -, rfl⟩ := h
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨g, g0, hgc, hW⟩ := Manifold.exists_tangent_of_pair (n := n) M
  choose W hWo hxW hWe using hW
  let G : C(↥(⋃ x, W x ×ˢ W x), TangentBundle (𝓡 n) M) :=
    ⟨fun p => ⟨p.1.1, g p.1.1 p.1.2⟩, hgc.comp continuous_subtype_val⟩
  rw [modTwoCupMap_mk] at hy
  refine isSecondStiefelWhitneyClass_of_map (φ := ⟨φ.1, φ.2.2⟩)
    (isOpen_iUnion fun x => (hWo x).prod (hWo x)) ?_ G (T := deletedSpace _ _) ?_ ?_ hy fun x => ?_
  · rintro ⟨a, b⟩ h
    obtain rfl : a = b := h
    exact Set.mem_iUnion.2 ⟨a, hxW a, hxW a⟩
  · rintro ⟨⟨a, b⟩, hp⟩ hab h0
    obtain ⟨z, ha, hb⟩ := Set.mem_iUnion.1 hp
    have h1 : g a b = g a a := h0.trans (g0 a).symm
    have h2 : ((⟨a, ha⟩, ⟨b, hb⟩) : ↥(W z) × ↥(W z)) = (⟨a, ha⟩, ⟨a, ha⟩) :=
      (hWe z).injective (congrArg (TotalSpace.mk a) h1)
    exact hab (congrArg (fun q : ↥(W z) × ↥(W z) => (q.2 : M)) h2).symm
  · exact (LinearMap.congr_fun (singularCochainMap_comp (R := ZMod 2) (A := ZMod 2) 2
      (projection (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type)) G) φ.1).symm
  · -- the map of a neighbourhood of `x` to the tangent space at `x`
    let j : C(↥(W x), M) := ⟨Subtype.val, continuous_subtype_val⟩
    let i := fiberInclusion (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type) x
    let k : C(↥(W x), TangentSpace (𝓡 n) x) := ⟨fun y => g x y,
      (FiberBundle.totalSpaceMk_isInducing (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
        x).continuous_iff.2 (hgc.comp (by fun_prop : Continuous fun y : ↥(W x) => (x, (y : M))))⟩
    have hke : IsEmbedding k := IsEmbedding.of_comp k.continuous i.continuous
      ((hWe x).isEmbedding.comp (isEmbedding_prodMkRight (⟨x, hxW x⟩ : ↥(W x))))
    have hkr : IsOpen (Set.range k) := by
      convert (hWe x).isOpen_range.preimage i.continuous
      ext v
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨(⟨x, hxW x⟩, y), rfl⟩
      · rintro ⟨⟨⟨a, ha⟩, b⟩, hab⟩
        obtain rfl : a = x := congrArg TotalSpace.proj hab
        exact ⟨b, TotalSpace.mk_injective a hab⟩
    have hkx : k ⟨x, hxW x⟩ = 0 := g0 x
    have hk0 : ∀ y, k y = 0 ↔ (y : M) = x := fun y => by
      rw [← hkx, hke.injective.eq_iff, Subtype.ext_iff]
    have : T1Space (TangentSpace (𝓡 n) x) := inferInstanceAs (T1Space (EuclideanSpace ℝ (Fin n)))
    have hS : j ⁻¹' {x}ᶜ = k ⁻¹' ({0}ᶜ : Set (TangentSpace (𝓡 n) x)) :=
      Set.ext fun y => not_congr (hk0 y).symm
    have key : ∀ hm, Function.Injective (relativeCohomology.map (ZMod 2) (ZMod 2) n k
        (S := j ⁻¹' {x}ᶜ) (T := ({0}ᶜ : Set (TangentSpace (𝓡 n) x))) hm) := by
      rw [hS]
      exact fun hm => (relativeCohomology.bijective_map_excision (ZMod 2) (ZMod 2) k hke _ (by
        rw [hkr.interior_eq, isOpen_compl_singleton.interior_eq, Set.eq_univ_iff_forall]
        intro v
        by_cases hv : v = 0
        · exact Or.inl ⟨⟨x, hxW x⟩, hkx.trans hv.symm⟩
        · exact Or.inr hv) n hm).1
    refine ⟨↥(W x), inferInstance, j,
      fun y => Set.mem_iUnion.2 ⟨x, hxW x, y.2⟩, fun hm h0 => hu x ?_⟩
    have hkm : Set.MapsTo k (j ⁻¹' {x}ᶜ) ({0}ᶜ : Set (TangentSpace (𝓡 n) x)) := hS.le
    exact key hkm ((relativeCohomology.map_map (ZMod 2) (ZMod 2) n i k
      (mapsTo_fiberInclusion _ _ x) hkm u hm).trans (h0.trans (map_zero _).symm))

/-- A closed orientable topological four-manifold is spin exactly when its second Stiefel–Whitney
class is zero. -/
theorem IsClosedManifold.isSpinFourManifold_iff {M : Type} [TopologicalSpace M]
    (hM : IsClosedManifold 4 M) (o : Orientation 4 M)
    {w : singularCohomologyB (ZMod 2) M (ZMod 2) 2} (hw : IsSecondStiefelWhitneyClass 4 M w) :
    IsSpinFourManifold M ↔ w = 0 := by
  obtain ⟨hM', hc, hb⟩ := isClosedManifold_iff_isTopologicalManifold.1 hM
  have := hM'.1
  have := hM'.2.1
  have hu : ∀ x : M, x ∈ manifoldInterior 4 M := fun x _ hx => (hb ▸ hx : x ∈ (∅ : Set M))
  let f : C(↥(manifoldInterior 4 M), M) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(M, ↥(manifoldInterior 4 M)) := ⟨fun x => ⟨x, hu x⟩, by fun_prop⟩
  have ho : IsOpen (manifoldInterior 4 M) := Set.eq_univ_of_forall hu ▸ isOpen_univ
  have hf : IsOpenEmbedding f := ho.isOpenEmbedding_subtypeVal
  rw [isSpinFourManifold_iff_stiefelWhitney]
  constructor
  · rintro ⟨-, -, -, h⟩
    have h1 := (existsUnique_isSecondStiefelWhitneyClass hM'.exists_chart_manifoldInterior).unique
      (hw.map hf) h
    have h2 := congrArg (singularCohomologyB.map (ZMod 2) (ZMod 2) 2 g) h1
    rw [singularCohomologyB.map_map, show f.comp g = ContinuousMap.id M from rfl,
      singularCohomologyB.map_id, map_zero] at h2
    exact h2
  · rintro rfl
    exact ⟨hM', hc, ⟨o⟩, by simpa using hw.map hf⟩

/-- **Spin means that the tangent bundle has zero second Stiefel–Whitney class**, for a closed
oriented smooth four-manifold. -/
theorem isSpinFourManifold_iff_tangentBundle {M : Type} [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (o : Orientation 4 M) {w : singularCohomologyB (ZMod 2) M (ZMod 2) 2}
    (h : IsStiefelWhitneyClass 4 (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡 4) : M → Type) 2 w) :
    IsSpinFourManifold M ↔ w = 0 :=
  IsClosedManifold.of_chartedSpace.isSpinFourManifold_iff o
    (isSecondStiefelWhitneyClass_of_tangentBundle h)

end TopManifold
