/-
Floer data of balanced diagrams under biholomorphisms of their surfaces.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.NearlySymmetric
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Sutured.FloerModTwo

/-!
# Sutured Floer homology under a biholomorphism of surfaces

A biholomorphism of the surfaces of two balanced diagrams that carries the circles to the circles
and the outer regions to the outer regions carries data and generic paths of the first diagram to
data and generic paths of the second with conjugate differentials modulo two.  So a diagram may
be given any complex structure pulled back from one that is diffeomorphic to it.

## Main results

* `Sutured.SurfaceFloerData.exists_map`: the image data.
* `Sutured.SurfaceFloerData.holdsForGenericPath_map`: generic paths go to generic paths.
* `Sutured.BalancedDiagram.exists_biholomorphism_equiv`: the homologies modulo two agree, also
  over every set of generators and its image.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Transport

noncomputable section

namespace Sutured

namespace SurfaceFloerData

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d : ℕ} {σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a b : Fin d → Set S} {a' b' : Fin d → Set S'}
  {π ρ : Equiv.Perm (Fin d)}

/-- A biholomorphism carries data to data. -/
theorem exists_map (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k))
    (T : SurfaceFloerData a b) :
    ∃ T' : SurfaceFloerData a' b', T'.marked = σ '' T.marked ∧
      T'.nearDiagonal = symMap σ '' T.nearDiagonal ∧ IsImageMetric σ T.metric T'.metric := by
  obtain ⟨g, hg⟩ := exists_isImageMetric σ T.metric
  have hU : (⋃ k, a' k ∪ b' k) = σ '' ⋃ k, a k ∪ b k := by
    simp only [iUnion_union_distrib, image_union, image_iUnion, ha, hb]
    exact congrArg₂ (· ∪ ·) (π.iSup_comp (g := fun k => σ '' a k))
      (ρ.iSup_comp (g := fun k => σ '' b k))
  refine ⟨⟨σ '' T.marked, symMap σ '' T.nearDiagonal, g,
    exists_isNearlySymmetric_symMap ha hb rfl rfl hg T.exists_isNearlySymmetric,
    fun x hx => ?_, ?_, ?_⟩, rfl, rfl, hg⟩
  · obtain ⟨y, rfl⟩ := σ.surjective x
    obtain ⟨q, hq, hqy⟩ := T.meetsEveryRegion y fun hy => hx (hU ▸ mem_image_of_mem σ hy)
    refine ⟨σ q, mem_image_of_mem σ hq, ?_⟩
    have hy : y ∈ (⋃ k, a k ∪ b k)ᶜ := fun hy => hx (hU ▸ mem_image_of_mem σ hy)
    have h := σ.toHomeomorph.image_connectedComponentIn (s := (⋃ k, a k ∪ b k)ᶜ) hy
    rw [image_compl_eq σ.toHomeomorph.bijective] at h
    rw [hU]
    exact h.subset (mem_image_of_mem σ hqy)
  · obtain ⟨K, hK, hKV⟩ := T.exists_compact
    refine ⟨σ '' K, hK.image σ.continuous, fun p ⟨k, hk⟩ => ⟨_, hKV (fun j => σ.symm (p j))
      ⟨k, fun h => hk ⟨_, h, σ.apply_symm_apply (p k)⟩⟩, ?_⟩⟩
    simp
  · rw [show closure (symMap σ '' T.nearDiagonal) = symMap σ '' closure T.nearDiagonal from
      ((symMap (d := d) σ).toHomeomorph.image_closure _).symm, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ (hxT | hxT)
    · exact Set.disjoint_left.1 T.disjoint_closure hx
        (Or.inl ((symMap σ).symm_apply_apply x ▸ mapsTo_symMap_symm ha hxT))
    · exact Set.disjoint_left.1 T.disjoint_closure hx
        (Or.inr ((symMap σ).symm_apply_apply x ▸ mapsTo_symMap_symm hb hxT))

variable (σ) in
/-- The preimage of an open set of fields under the transport is the trace of an open set on the
smooth almost complex structures. -/
theorem exists_open_fields {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hU : IsOpen U) (hI : complexStructure (SymmetricProductSpace S d) ∈ U) :
    ∃ U' : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)), IsOpen U' ∧
      complexStructure (SymmetricProductSpace S' d) ∈ U' ∧
      ∀ F F', IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (fun _ => F') →
        Intertwines (realDiffeomorph (symMap (d := d) σ)) (fun _ => F) (fun _ => F') →
          (F' ∈ U' ↔ F ∈ U) := by
  set Φ := realDiffeomorph (symMap (d := d) σ) with hΦ
  set A : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) :=
    {F' | IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (fun _ => F')}
  let f : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) →
      EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) := fun F' =>
    pullbackPath Φ (fun _ => F') 0
  let c : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) →
      EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) := fun F' _ => F'
  have hc : Continuous c := continuous_induced_dom
  have hf : ContinuousOn f A := by
    intro F' hF'
    let cS : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) →
        EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) := fun F _ => F
    refine (show Topology.IsInducing cS from ⟨rfl⟩).continuousWithinAt_iff.2 ?_
    exact (tendsto_pullbackPath Φ hF').comp (tendsto_nhdsWithin_iff.2
      ⟨(hc.tendsto F').mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun _ h => h⟩)
  obtain ⟨O, hO, hOA⟩ := continuousOn_iff'.1 hf U hU
  have hIA : complexStructure (SymmetricProductSpace S' d) ∈ A :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  have hmem : ∀ F F', F' ∈ A → Intertwines Φ (fun _ => F) (fun _ => F') →
      (F' ∈ O ↔ F ∈ U) := fun F F' hA hFF => by
    have hfF : F = f F' := congrFun (eq_pullbackPath hFF) 0
    rw [hfF]
    exact ⟨fun h => (hOA.symm.subset ⟨h, hA⟩).1, fun h => (hOA.subset ⟨h, hA⟩).1⟩
  exact ⟨O, hO, (hmem _ _ hIA (intertwines_smul_I (symMap (d := d) σ))).2 hI,
    fun F F' h => hmem F F' h⟩

/-- **Generic paths go to generic paths.**  If `P` holds for a generic path of the data near the
complex structure, then for a generic path of the image data near the complex structure some path
with `P` is intertwined with it. -/
theorem holdsForGenericPath_map (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k))
    {T : SurfaceFloerData a b} {T' : SurfaceFloerData a' b'}
    (hm : T'.marked = σ '' T.marked) (hV : T'.nearDiagonal = symMap σ '' T.nearDiagonal)
    (hg : IsImageMetric σ T.metric T'.metric) {P : T.Path → Prop}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))} (hU : IsOpen U)
    (hI : complexStructure (SymmetricProductSpace S d) ∈ U)
    (hgen : HoldsForGenericPath.model SymmetricProductSpace.mk T.nearDiagonal T.metric
      (T.structures ∩ U) fun J => ∃ p : T.Path, EqOn p.1 J (Icc 0 1) ∧ P p) :
    ∃ U' : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)), IsOpen U' ∧
      complexStructure (SymmetricProductSpace S' d) ∈ U' ∧
      HoldsForGenericPath.model SymmetricProductSpace.mk T'.nearDiagonal T'.metric
        (T'.structures ∩ U') fun J => ∃ p' : T'.Path, EqOn p'.1 J (Icc 0 1) ∧
          ∃ p : T.Path, P p ∧
            Intertwines (realDiffeomorph (symMap (d := d) σ)) p.1 p'.1 := by
  obtain ⟨U', hU', hI', hmem⟩ := exists_open_fields σ hU hI
  refine ⟨U', hU', hI', ?_⟩
  set Φ := realDiffeomorph (symMap (d := d) σ) with hΦ
  have hback : ∀ k, a k = σ.symm '' a' (π.symm k) := eq_symm_image ha
  have hback' : ∀ k, b k = σ.symm '' b' (ρ.symm k) := eq_symm_image hb
  have hBb : T.marked = σ.symm '' T'.marked := by rw [hm]; simp [image_image]
  have hVb : T.nearDiagonal = symMap σ.symm '' T'.nearDiagonal := by
    rw [hV, image_image]
    exact ((image_congr fun x _ => (symMap σ).symm_apply_apply x).trans
      (image_id' T.nearDiagonal)).symm
  have hstr : ∀ F F', Intertwines Φ (fun _ => F) (fun _ => F') →
      (F' ∈ T'.structures ∩ U' ↔ F ∈ T.structures ∩ U) := fun F F' hFF => by
    refine ⟨fun h => ⟨?_, (hmem F F' h.1.2.1 hFF).1 h.2⟩, fun h => ?_⟩
    · exact isNearlySymmetric_symMap (σ := σ.symm) hback hback' hBb hVb hg.symm hFF.symm h.1
    · have h1 : IsNearlySymmetric a' b' T'.marked T'.nearDiagonal T'.metric F' :=
        isNearlySymmetric_symMap ha hb hm hV hg hFF h.1
      exact ⟨h1, (hmem F F' h1.2.1 hFF).2 h.2⟩
  -- the two spaces of paths are homeomorphic
  let f : nearlySymmetricPaths SymmetricProductSpace.mk T'.nearDiagonal T'.metric
      (T'.structures ∩ U') →
      nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric
        (T.structures ∩ U) := fun J =>
    ⟨pullbackPath Φ J.1, hVb ▸ isNearlySymmetricPathFor_symMap (σ := σ.symm) hg.symm
        (intertwines_pullbackPath Φ J.1).symm J.2.1,
      fun s hs => (hstr _ _ fun _ => intertwines_pullbackPath Φ J.1 s).1 (J.2.2 s hs)⟩
  let k : nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric
      (T.structures ∩ U) →
      nearlySymmetricPaths SymmetricProductSpace.mk T'.nearDiagonal T'.metric
        (T'.structures ∩ U') := fun J =>
    ⟨pullbackPath Φ.symm J.1, hV ▸ isNearlySymmetricPathFor_symMap hg
        (intertwines_pullbackPath Φ.symm J.1).symm J.2.1,
      fun s hs => (hstr _ _ fun _ => (intertwines_pullbackPath Φ.symm J.1).symm s).2 (J.2.2 s hs)⟩
  let e : nearlySymmetricPaths SymmetricProductSpace.mk T'.nearDiagonal T'.metric
      (T'.structures ∩ U') ≃ₜ
      nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric
        (T.structures ∩ U) :=
    { toFun := f
      invFun := k
      left_inv := fun J => Subtype.ext
        (eq_pullbackPath (intertwines_pullbackPath Φ J.1).symm).symm
      right_inv := fun J => Subtype.ext
        (eq_pullbackPath (intertwines_pullbackPath Φ.symm J.1).symm).symm
      continuous_toFun := by
        rw [continuous_induced_rng, continuous_iff_continuousAt]
        exact fun J => (tendsto_pullbackPath Φ J.2.1.1).comp (tendsto_nhdsWithin_iff.2
          ⟨continuous_subtype_val.continuousAt, Eventually.of_forall fun A => A.2.1.1⟩)
      continuous_invFun := by
        rw [continuous_induced_rng, continuous_iff_continuousAt]
        exact fun J => (tendsto_pullbackPath Φ.symm J.2.1.1).comp (tendsto_nhdsWithin_iff.2
          ⟨continuous_subtype_val.continuousAt, Eventually.of_forall fun A => A.2.1.1⟩) }
  obtain ⟨G, hGδ, hGd, hG⟩ := hgen
  refine ⟨e ⁻¹' G, hGδ.preimage e.continuous, hGd.preimage e.isOpenMap, fun J hJ => ?_⟩
  obtain ⟨p, hpJ, hP⟩ := hG _ hJ
  have hint : Intertwines Φ p.1 (pullbackPath Φ.symm p.1) :=
    (intertwines_pullbackPath Φ.symm p.1).symm
  refine ⟨⟨pullbackPath Φ.symm p.1, mem_nearlySymmetricPaths_symMap ha hb hm hV hg hint p.2.1,
    fun s => ?_⟩, fun s hs => ?_, p, hP, hint⟩
  · show pullbackPath Φ.symm (fun _ => p.1 s) 0 =
      pullbackPath Φ.symm (fun _ => p.1 (projIcc 0 1 zero_le_one s : ℝ)) 0
    rw [← p.2.2 s]
  · have hJ' : (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) =
        pullbackPath Φ.symm (pullbackPath Φ J.1) :=
      eq_pullbackPath (intertwines_pullbackPath Φ J.1).symm
    rw [hJ']
    show pullbackPath Φ.symm (fun _ => p.1 s) 0 = pullbackPath Φ.symm (fun _ => (e J).1 s) 0
    rw [hpJ hs]

/-- Corresponding generators have the same number, modulo two, of rigid discs of index one that
avoid corresponding sets of points. -/
theorem diskCount_map (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k))
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J' : ℝ → ∀ x : SymmetricProductSpace S' d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : Intertwines (realDiffeomorph (symMap (d := d) σ)) J J') {O : Set S} {O' : Set S'}
    (hO : σ '' O = O') (x y : ↥(torus a ∩ torus b)) :
    diskCount SymmetricProductSpace.mk a' b' J' (generatorMap ha hb x).1 (generatorMap ha hb y).1
        (fun φ => (∀ μ : ℤ, HasClassMaslovIndex SymmetricProductSpace.mk a' b' φ μ ↔ μ = 1) ∧
          ∀ p ∈ O', ∀ n : ℤ,
            HasClassMultiplicity SymmetricProductSpace.mk a' b' p φ n ↔ n = 0) =
      diskCount SymmetricProductSpace.mk a b J x.1 y.1
        (fun φ => (∀ μ : ℤ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 1) ∧
          ∀ p ∈ O, ∀ n : ℤ, HasClassMultiplicity SymmetricProductSpace.mk a b p φ n ↔ n = 0) := by
  have hmatch := matchesDisks_classMap ha hb hJ
  refine ComplexTransport.diskCount_eq_of_matchesDisks hmatch x y fun φ =>
    and_congr (forall_congr' fun μ => iff_congr ((hmatch x y φ).1 μ) Iff.rfl) ?_
  rw [← hO, forall_mem_image]
  exact forall₂_congr fun p _ => forall_congr' fun n =>
    iff_congr (isClassMultiplicity_classMap_iff ha hb p φ n) Iff.rfl

/-- The image data with their generic paths, for numberings of the two families by sets of as
many elements. -/
theorem exists_map_generic {d' : ℕ} {a' b' : Fin d' → Set S'} (π ρ : Fin d ≃ Fin d')
    (hl : ∀ i, σ '' a i = a' (π i)) (hu : ∀ i, σ '' b i = b' (ρ i)) {O : Set S} {O' : Set S'}
    (hO : σ '' O = O') (T : SurfaceFloerData a b) :
    ∃ (T' : SurfaceFloerData a' b') (G : ↥(torus a ∩ torus b) ≃ ↥(torus a' ∩ torus b')),
      (∀ (x : ↥(torus a ∩ torus b)) (p : Fin d → S), SymmetricProductSpace.mk p = x.1 →
        (G x).1 = SymmetricProductSpace.mk fun k => σ (p (π.symm k))) ∧
      ∀ (P : T.Path → Prop)
        (U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))),
        IsOpen U → complexStructure (SymmetricProductSpace S d) ∈ U →
        (HoldsForGenericPath.model SymmetricProductSpace.mk T.nearDiagonal T.metric
          (T.structures ∩ U) fun J => ∃ p : T.Path, EqOn p.1 J (Icc 0 1) ∧ P p) →
        ∃ U' : Set (EndomorphismField 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')), IsOpen U' ∧
          complexStructure (SymmetricProductSpace S' d') ∈ U' ∧
          HoldsForGenericPath.model SymmetricProductSpace.mk T'.nearDiagonal T'.metric
            (T'.structures ∩ U') fun J => ∃ p' : T'.Path, EqOn p'.1 J (Icc 0 1) ∧
              ∃ p : T.Path, P p ∧ ∀ x y,
                diskCount SymmetricProductSpace.mk a' b' p'.1 (G x).1 (G y).1
                  (fun φ => (∀ μ : ℤ,
                    HasClassMaslovIndex SymmetricProductSpace.mk a' b' φ μ ↔ μ = 1) ∧
                    ∀ q ∈ O', ∀ n : ℤ,
                      HasClassMultiplicity SymmetricProductSpace.mk a' b' q φ n ↔ n = 0) =
                diskCount SymmetricProductSpace.mk a b p.1 x.1 y.1
                  (fun φ => (∀ μ : ℤ,
                    HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 1) ∧
                    ∀ q ∈ O, ∀ n : ℤ,
                      HasClassMultiplicity SymmetricProductSpace.mk a b q φ n ↔ n = 0) := by
  obtain rfl : d = d' := Fin.equiv_iff_eq.1 ⟨π⟩
  have ha : ∀ k, a' k = σ '' a (π.symm k) := fun k => by rw [hl, π.apply_symm_apply]
  have hb : ∀ k, b' k = σ '' b (ρ.symm k) := fun k => by rw [hu, ρ.apply_symm_apply]
  obtain ⟨T', hm, hV, hg⟩ := exists_map ha hb T
  refine ⟨T', generatorMap ha hb, fun x p hp => ?_, fun P U hU hI hP => ?_⟩
  · rw [coe_generatorMap, ← hp, symMap_mk]
    exact (mk_comp_perm (fun k => σ (p k)) π.symm).symm
  obtain ⟨U', hU', hI', K, hKδ, hKd, hK⟩ := holdsForGenericPath_map ha hb hm hV hg hU hI hP
  refine ⟨U', hU', hI', K, hKδ, hKd, fun J hJ => ?_⟩
  obtain ⟨p', hp', p, hp, hint⟩ := hK J hJ
  exact ⟨p', hp', p, hp, fun x y => diskCount_map ha hb hint hO x y⟩

end SurfaceFloerData

namespace BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **A biholomorphism of surfaces keeps the homology modulo two.**  It carries each choice of
data to data such that every generic property of paths of the first gives, for a generic path of
the second, a path with this property and the same homology, on all generators and on any set of
generators and its image. -/
theorem exists_biholomorphism_equiv (D D' : BalancedDiagram γ) [Nonempty D.Surface]
    [Nonempty D'.Surface] (σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (π ρ : Fin D.size ≃ Fin D'.size) (hl : ∀ i, σ '' range (D.lower i) = range (D'.lower (π i)))
    (hu : ∀ i, σ '' range (D.upper i) = range (D'.upper (ρ i)))
    (ho : σ '' D.outerRegions = D'.outerRegions)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper))
      (G : D.Generator ≃ D'.Generator),
      (∀ (x : D.Generator) (p : Fin D.size → D.Surface),
        SymmetricProductSpace.mk p = (x : D.SymProduct) →
          (G x : D'.SymProduct) = SymmetricProductSpace.mk fun k => σ (p (π.symm k))) ∧
      ∀ P : T.Path → Prop, T.HoldsForGenericPath P → T'.HoldsForGenericPath fun J' =>
        ∃ J, P J ∧ Nonempty (D.homologyModTwo T J ≃ₗ[ZMod 2] D'.homologyModTwo T' J') ∧
          ∀ A : Set D.Generator,
            Nonempty (D.homologyModTwoOn T J A ≃ₗ[ZMod 2] D'.homologyModTwoOn T' J' (G '' A)) := by
  obtain ⟨T', G, hG, hgen⟩ := SurfaceFloerData.exists_map_generic
    (a := range ∘ D.lower) (b := range ∘ D.upper) (a' := range ∘ D'.lower)
    (b' := range ∘ D'.upper) π ρ hl hu ho T
  refine ⟨T', G, hG, fun P ⟨U, hU, hI, hP⟩ => ?_⟩
  obtain ⟨U', hU', hI', K, hKδ, hKd, hK⟩ := hgen P U hU hI hP
  refine ⟨U', hU', hI', K, hKδ, hKd, fun J₀ hJ₀ => ?_⟩
  obtain ⟨J', hJ'₀, J, hPJ, hcount⟩ := hK J₀ hJ₀
  refine ⟨J', hJ'₀, J, hPJ, ?_, fun A => ?_⟩
  · exact ComplexTransport.nonempty_differentialHomology_equiv
      (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) G)
      (ComplexTransport.linearCombination_domLCongr G hcount)
  · exact ComplexTransport.nonempty_differentialHomology_equiv
      (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) (Equiv.Set.image G A G.injective))
      (ComplexTransport.linearCombination_domLCongr (Equiv.Set.image G A G.injective)
        fun x y => hcount x y)

end BalancedDiagram

end Sutured
