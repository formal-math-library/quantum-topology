/-
Cores that match outside balls give homeomorphic manifolds.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BlueprintMatch
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CanonicalBlueprint
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.ColourCount
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.Absorption
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.Match
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.Slide
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Boundary
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Cores that match outside balls

Two connected manifolds with boundary are cut along systems of discs.  Suppose that some open and
closed parts of the cores are homeomorphic with one sign, keeping the colours, that the other
components are balls, and that corresponding colours have equal Euler characteristics.  Then the
manifolds are homeomorphic.

## Main results

* `LowDimensionalTopology.DiscSystem.isBallPart_blueprint`: a component of the core that is a ball.
* `LowDimensionalTopology.DiscSystem.nonempty_homeomorph_of_matched`.
-/

open AlgebraicTopology Set Topology Function Metric
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology.DiscSystem

variable {X Y ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y] {col : ι → Set X}
  {col' : κ → Set Y} [CompactSpace X] [CompactSpace Y]

omit [CompactSpace X] in
/-- **A component of the core that is a ball is the part of one label.** -/
theorem isBallPart_blueprint (D : DiscSystem X) [LocallyConnectedSpace D.core]
    (hX : IsTopologicalManifoldWithBoundary 3 X)
    (O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop)
    (colour : D.BoundaryPart → ι) {x : D.core} (hx : x ∈ manifoldBoundary 3 D.core)
    (e : Nonempty (connectedComponent x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    (D.blueprint hX O colour).IsBallPart (ConnectedComponents.mk ⟨x, hx⟩)
      (connectedComponent x) := by
  obtain ⟨e⟩ := e
  refine ⟨⟨isClosed_connectedComponent, isOpen_connectedComponent⟩, ⟨e⟩, ?_⟩
  have hsphere : IsPreconnected
      (manifoldBoundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    have heq : Subtype.val '' manifoldBoundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) =
        sphere 0 1 := by
      ext y
      simp only [mem_image, mem_sphere_zero_iff_norm, Canon.mem_manifoldBoundary_closedBall_iff]
      exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ hz, fun hy => ⟨⟨y, by simp [hy]⟩, hy, rfl⟩⟩
    rw [heq]
    exact isPreconnected_sphere
      (by rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]; simp) 0 1
  have himg : connectedComponent x ∩ manifoldBoundary 3 D.core = Subtype.val ''
      (e.symm '' manifoldBoundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
    rw [Canon.image_manifoldBoundary]
    ext y
    refine ⟨fun ⟨h1, h2⟩ => ⟨⟨y, h1⟩,
      (Canon.mem_manifoldBoundary_subtype_iff isOpen_connectedComponent _).2 h2, rfl⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, (Canon.mem_manifoldBoundary_subtype_iff isOpen_connectedComponent _).1 hz⟩
  have hpre : IsPreconnected (connectedComponent x ∩ manifoldBoundary 3 D.core) := by
    rw [himg]
    exact (hsphere.image _ e.symm.continuous.continuousOn).image _
      continuous_subtype_val.continuousOn
  refine Subset.antisymm (fun y ⟨hy, hyb⟩ => ⟨⟨y, hyb⟩, ?_, rfl⟩) ?_
  · refine ConnectedComponents.coe_eq_coe'.2 ?_
    refine (IsPreconnected.subset_connectedComponent ?_ (x := (⟨x, hx⟩ : manifoldBoundary 3 D.core))
      (show (⟨x, hx⟩ : manifoldBoundary 3 D.core) ∈ Subtype.val ⁻¹' connectedComponent x from
        mem_connectedComponent)) hy
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rwa [image_preimage_eq_inter_range, Subtype.range_coe]
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨continuous_subtype_val.image_connectedComponent_subset _
      ⟨y, ConnectedComponents.coe_eq_coe'.1 hy, rfl⟩, y.2⟩

/-- **Cores that match outside balls give homeomorphic manifolds.** -/
theorem nonempty_homeomorph_of_matched [PreconnectedSpace X] [PreconnectedSpace Y]
    [Finite ι] [Finite κ] [DecidableEq ι] [DecidableEq κ]
    (hX : IsTopologicalManifoldWithBoundary 3 X) (hY : IsTopologicalManifoldWithBoundary 3 Y)
    {O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop}
    {O' : singularChain (manifoldInterior 3 Y) 3 → manifoldInterior 3 Y → Prop}
    (hO : IsOrientation O) (hO' : IsOrientation O')
    (hc : IsBoundaryColouring col) (hcon : ∀ j, IsPreconnected (col j))
    (hc' : IsBoundaryColouring col') (hcon' : ∀ j, IsPreconnected (col' j))
    (hbX : (manifoldBoundary 3 X).Nonempty) (hbY : (manifoldBoundary 3 Y).Nonempty)
    (D : DiscSystem X) (E : DiscSystem Y)
    [LocallyConnectedSpace D.core] [LocallyConnectedSpace E.core]
    (hK : IsTopologicalManifoldWithBoundary 3 D.core)
    (hL : IsTopologicalManifoldWithBoundary 3 E.core)
    (colour : D.BoundaryPart → ι) (hcolour : ∀ v, D.partSet v ⊆ D.coreColour col (colour v))
    (colour' : E.BoundaryPart → κ) (hcolour' : ∀ w, E.partSet w ⊆ E.coreColour col' (colour' w))
    {C : Set D.core} (hC : IsClopen C) (hball : ∀ x ∉ C,
      Nonempty (connectedComponent x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {C' : Set E.core} (hC' : IsClopen C') (hball' : ∀ y ∉ C',
      Nonempty (connectedComponent y ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (h : C ≃ₜ C') {e : ℤˣ}
    (hsign : HasOrientationSign (interiorMap h)
      (pullbackOrientation (subInteriorMap hC.isOpen)
        (pullbackOrientation (D.coreInteriorMap hX) O))
      (pullbackOrientation (subInteriorMap hC'.isOpen)
        (pullbackOrientation (E.coreInteriorMap hY) O')) e)
    (τ : ι ≃ κ)
    (hkeep : ∀ (x : C) (j : ι), (x : D.core) ∈ D.coreColour col j →
      (h x : E.core) ∈ E.coreColour col' (τ j))
    (hχ : ∀ i, eulerCharacteristic (col i) = eulerCharacteristic (col' (τ i))) :
    Nonempty (X ≃ₜ Y) := by
  classical
  have hP := D.isProper_blueprint hX hcolour hK hO hc
  have hQ := E.isProper_blueprint hY hcolour' hL hO' hc'
  have hbP := D.isBuilt_blueprint hX hcolour hO
  have hbQ := E.isBuilt_blueprint hY hcolour' hO'
  have := D.finite_boundaryPart hK
  have := E.finite_boundaryPart hL
  have hDcov := D.exists_mem_boundary_component hX hbX
  have hEcov := E.exists_mem_boundary_component hY hbY
  obtain ⟨x₀, hx₀⟩ := hbX
  have hne : (manifoldBoundary 3 D.core).Nonempty := by
    by_cases hm : x₀ ∈ D.core
    · exact ⟨⟨x₀, hm⟩, (D.mem_manifoldBoundary_core_iff hX).2 (Or.inl hx₀)⟩
    · obtain ⟨p, -, -⟩ := not_not.1 hm
      exact ⟨_, (D.endPoint hX p.1 true rimPoint).2⟩
  have : Nonempty D.BoundaryPart := ⟨ConnectedComponents.mk ⟨_, hne.choose_spec⟩⟩
  obtain ⟨y₀, hy₀⟩ := hbY
  have hne' : (manifoldBoundary 3 E.core).Nonempty := by
    by_cases hm : y₀ ∈ E.core
    · exact ⟨⟨y₀, hm⟩, (E.mem_manifoldBoundary_core_iff hY).2 (Or.inl hy₀)⟩
    · obtain ⟨p, -, -⟩ := not_not.1 hm
      exact ⟨_, (E.endPoint hY p.1 true rimPoint).2⟩
  have : Nonempty E.BoundaryPart := ⟨ConnectedComponents.mk ⟨_, hne'.choose_spec⟩⟩
  -- a point of each label
  choose pt hpt using fun v : D.BoundaryPart => ConnectedComponents.surjective_coe v
  choose qt hqt using fun w : E.BoundaryPart => ConnectedComponents.surjective_coe w
  let S : Set D.BoundaryPart := {v | (pt v : D.core) ∉ C}
  let T : Set E.BoundaryPart := {w | (qt w : E.core) ∉ C'}
  let B : D.BoundaryPart → Set D.core := fun v => connectedComponent (pt v : D.core)
  let B' : E.BoundaryPart → Set E.core := fun w => connectedComponent (qt w : E.core)
  have hBall : ∀ v ∈ S, (D.blueprint hX O colour).IsBallPart v (B v) := fun v hv => by
    have := D.isBallPart_blueprint hX O colour (pt v).2 (hball _ hv)
    rwa [hpt] at this
  have hBall' : ∀ w ∈ T, (E.blueprint hY O' colour').IsBallPart w (B' w) := fun w hw => by
    have := E.isBallPart_blueprint hY O' colour' (qt w).2 (hball' _ hw)
    rwa [hqt] at this
  have hmem : ∀ (x : D.core) (hx : x ∈ manifoldBoundary 3 D.core),
      x ∈ connectedComponent (pt (ConnectedComponents.mk ⟨x, hx⟩) : D.core) := fun x hx =>
    continuous_subtype_val.image_connectedComponent_subset _
      ⟨⟨x, hx⟩, ConnectedComponents.coe_eq_coe'.1 (hpt _).symm, rfl⟩
  have hmem' : ∀ (x : E.core) (hx : x ∈ manifoldBoundary 3 E.core),
      x ∈ connectedComponent (qt (ConnectedComponents.mk ⟨x, hx⟩) : E.core) := fun x hx =>
    continuous_subtype_val.image_connectedComponent_subset _
      ⟨⟨x, hx⟩, ConnectedComponents.coe_eq_coe'.1 (hqt _).symm, rfl⟩
  have hclC : ∀ {x y : D.core}, y ∈ connectedComponent x → (y ∈ C ↔ x ∈ C) := fun {x y} hy =>
    ⟨fun hyC => by_contra fun hxC => hC.compl.connectedComponent_subset hxC hy hyC,
      fun hxC => hC.connectedComponent_subset hxC hy⟩
  have hclC' : ∀ {x y : E.core}, y ∈ connectedComponent x → (y ∈ C' ↔ x ∈ C') := fun {x y} hy =>
    ⟨fun hyC => by_contra fun hxC => hC'.compl.connectedComponent_subset hxC hy hyC,
      fun hxC => hC'.connectedComponent_subset hxC hy⟩
  have hCeq : (⋃ v ∈ S, B v)ᶜ = C := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun hx => by_contra fun hxC => ?_, fun hxC v hv hxv => hv ((hclC hxv).1 hxC)⟩
    obtain ⟨v, y, hy, z, hz, rfl⟩ := hDcov x
    have hzC : (z : D.core) ∉ C := fun hm => hxC ((hclC hy).1 hm)
    refine hx (ConnectedComponents.mk z) (fun hm => hzC ((hclC (hmem _ z.2)).2 hm)) ?_
    show x ∈ connectedComponent _
    rw [connectedComponent_eq (hmem _ z.2), ← connectedComponent_eq hy]
    exact mem_connectedComponent
  have hCeq' : (⋃ w ∈ T, B' w)ᶜ = C' := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun hx => by_contra fun hxC => ?_, fun hxC v hv hxv => hv ((hclC' hxv).1 hxC)⟩
    obtain ⟨v, y, hy, z, hz, rfl⟩ := hEcov x
    have hzC : (z : E.core) ∉ C' := fun hm => hxC ((hclC' hy).1 hm)
    refine hx (ConnectedComponents.mk z) (fun hm => hzC ((hclC' (hmem' _ z.2)).2 hm)) ?_
    show x ∈ connectedComponent _
    rw [connectedComponent_eq (hmem' _ z.2), ← connectedComponent_eq hy]
    exact mem_connectedComponent
  -- the homeomorphism on the boundary points of the parts that match
  have hbd : ∀ x : C, (h x : E.core) ∈ manifoldBoundary 3 E.core ↔
      (x : D.core) ∈ manifoldBoundary 3 D.core := fun x => by
    rw [← Canon.mem_manifoldBoundary_subtype_iff hC.isOpen x,
      ← Canon.mem_manifoldBoundary_subtype_iff hC'.isOpen (h x), ← Canon.image_manifoldBoundary h,
      h.injective.mem_set_image]
  have hptC : ∀ v ∉ S, (pt v : D.core) ∈ C := fun v hv => not_not.1 hv
  let f : D.BoundaryPart → E.BoundaryPart := fun v => if hv : v ∈ S then Classical.arbitrary _ else
    ConnectedComponents.mk ⟨(h ⟨pt v, hptC v hv⟩ : E.core), (hbd _).2 (pt v).2⟩
  -- boundary points of the matched part keep their components
  let toE : ↥(Subtype.val ⁻¹' manifoldBoundary 3 D.core : Set C) → manifoldBoundary 3 E.core :=
    fun x => ⟨(h x.1 : E.core), (hbd x.1).2 x.2⟩
  let ofE : ↥(Subtype.val ⁻¹' manifoldBoundary 3 E.core : Set C') → manifoldBoundary 3 D.core :=
    fun y => ⟨(h.symm y.1 : D.core), (hbd _).1 (by rw [Homeomorph.apply_symm_apply]; exact y.2)⟩
  have hsame : ∀ (x : C) (hx : (x : D.core) ∈ manifoldBoundary 3 D.core) (v : D.BoundaryPart),
      ConnectedComponents.mk ⟨(x : D.core), hx⟩ = v → v ∉ S ∧
        ConnectedComponents.mk ⟨(h x : E.core), (hbd x).2 hx⟩ = f v := by
    rintro x hx v rfl
    have hv : ConnectedComponents.mk ⟨(x : D.core), hx⟩ ∉ S := fun hm =>
      hCeq.ge x.2 (mem_iUnion₂.2 ⟨_, hm, hmem _ hx⟩)
    refine ⟨hv, ?_⟩
    simp only [f, dif_neg hv]
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    set z := pt (ConnectedComponents.mk ⟨(x : D.core), hx⟩) with hz
    have hsub : Subtype.val '' connectedComponent z ⊆ C := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hclC (continuous_subtype_val.image_connectedComponent_subset _
        ⟨w, hw, rfl⟩)).2 (hptC _ hv)
    let F : ↥(connectedComponent z) → manifoldBoundary 3 E.core := fun w =>
      toE ⟨⟨(w.1 : D.core), hsub ⟨w.1, w.2, rfl⟩⟩, w.1.2⟩
    have hF : Continuous F := by fun_prop
    have : PreconnectedSpace ↥(connectedComponent z) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
    refine (isPreconnected_range hF).subset_connectedComponent
      ⟨⟨z, mem_connectedComponent⟩, rfl⟩ ⟨⟨⟨x, hx⟩, ?_⟩, rfl⟩
    exact ConnectedComponents.coe_eq_coe'.1 (hpt _).symm
  have hfT : ∀ v ∉ S, f v ∉ T := fun v hv hm => by
    simp only [f, dif_neg hv] at hm
    exact hm ((hclC' (hmem' _ _)).1 (h ⟨pt v, hptC v hv⟩).2)
  have hback : ∀ w ∉ T, ∃ x : C, ∃ hx : (x : D.core) ∈ manifoldBoundary 3 D.core,
      ConnectedComponents.mk ⟨(h x : E.core), (hbd x).2 hx⟩ = w := fun w hw => by
    refine ⟨h.symm ⟨qt w, not_not.1 hw⟩, (hbd _).1 ?_, ?_⟩
    · rw [Homeomorph.apply_symm_apply]
      exact (qt w).2
    · refine Eq.trans (congrArg ConnectedComponents.mk (Subtype.ext ?_)) (hqt w)
      exact (congrArg Subtype.val (h.apply_symm_apply ⟨(qt w : E.core), not_not.1 hw⟩) :)
  have hinj : ∀ (x x' : C) (hx : (x : D.core) ∈ manifoldBoundary 3 D.core)
      (hx' : (x' : D.core) ∈ manifoldBoundary 3 D.core),
      ConnectedComponents.mk (⟨(h x : E.core), (hbd x).2 hx⟩ : manifoldBoundary 3 E.core) =
        ConnectedComponents.mk ⟨(h x' : E.core), (hbd x').2 hx'⟩ →
      ConnectedComponents.mk (⟨(x : D.core), hx⟩ : manifoldBoundary 3 D.core) =
        ConnectedComponents.mk ⟨(x' : D.core), hx'⟩ := by
    intro x x' hx hx' heq
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    set z : manifoldBoundary 3 E.core := ⟨(h x' : E.core), (hbd x').2 hx'⟩ with hz
    have hsub : Subtype.val '' connectedComponent z ⊆ C' := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hclC' (continuous_subtype_val.image_connectedComponent_subset _
        ⟨w, hw, rfl⟩)).2 (h x').2
    let F : ↥(connectedComponent z) → manifoldBoundary 3 D.core := fun w =>
      ofE ⟨⟨(w.1 : E.core), hsub ⟨w.1, w.2, rfl⟩⟩, w.1.2⟩
    have hF : Continuous F := by fun_prop
    have : PreconnectedSpace ↥(connectedComponent z) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
    refine (isPreconnected_range hF).subset_connectedComponent
      ⟨⟨z, mem_connectedComponent⟩, ?_⟩
      ⟨⟨⟨(h x : E.core), (hbd x).2 hx⟩, ConnectedComponents.coe_eq_coe'.1 heq⟩, ?_⟩
    · exact Subtype.ext (congrArg Subtype.val (h.symm_apply_apply x') :)
    · exact Subtype.ext (congrArg Subtype.val (h.symm_apply_apply x) :)
  have hf : BijOn f Sᶜ Tᶜ := by
    refine ⟨hfT, fun v hv v' hv' heq => ?_, fun w hw => ?_⟩
    · have h1 := (hsame ⟨pt v, hptC v hv⟩ (pt v).2 v (hpt v)).2
      have h2 := (hsame ⟨pt v', hptC v' hv'⟩ (pt v').2 v' (hpt v')).2
      rw [← hpt v, ← hpt v']
      exact hinj ⟨pt v, hptC v hv⟩ ⟨pt v', hptC v' hv'⟩ _ _ (h1.trans (heq.trans h2.symm))
    · obtain ⟨x, hx, hxw⟩ := hback w hw
      obtain ⟨hv, he⟩ := hsame x hx _ rfl
      exact ⟨_, hv, he.symm.trans hxw⟩
  have hmain : ∀ (U : Set D.core) (U' : Set E.core) (hU : IsOpen U) (hU' : IsOpen U')
      (k : U ≃ₜ U'), U = (⋃ v ∈ S, B v)ᶜ → U' = (⋃ w ∈ T, B' w)ᶜ →
      HasOrientationSign (interiorMap k)
        (pullbackOrientation (subInteriorMap hU) (D.blueprint hX O colour).orient)
        (pullbackOrientation (subInteriorMap hU') (E.blueprint hY O' colour').orient) e →
      (∀ v ∉ S, ∀ x, (k x : E.core) ∈ E.partSet (f v) ↔ (x : D.core) ∈ D.partSet v) →
      (∀ v ∉ S, colour' (f v) = τ (colour v)) → Nonempty (X ≃ₜ Y) := by
    rintro U U' hU hU' k rfl rfl hs hv hcol
    exact Blueprint.nonempty_homeomorph_of_matching (Blueprint.slides hO hc)
      (Blueprint.absorbs hO hc) (Blueprint.slides hO' hc') (Blueprint.absorbs hO' hc')
      (Blueprint.glues hO hO') hc hcon hc' hcon' hP hbP hQ hbQ hBall
      hDcov hBall' hEcov hU hU' k hs f hf hv τ hcol
      (Blueprint.countP_add_card_eq hc hc' hP hbP hQ hbQ hBall hBall' k f hf hv τ hcol hχ)
  refine hmain C C' hC.isOpen hC'.isOpen h hCeq.symm hCeq'.symm hsign (fun v hv x => ?_)
    fun v hv => ?_
  · refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, hxy⟩
      have hx : (x : D.core) ∈ manifoldBoundary 3 D.core := (hbd x).1 (hxy ▸ y.2)
      obtain ⟨hu, he⟩ := hsame x hx _ rfl
      refine ⟨⟨x, hx⟩, hf.injOn hu hv (he.symm.trans ?_), rfl⟩
      rw [← hy]
      exact congrArg _ (Subtype.ext hxy.symm)
    · rintro ⟨y, hy, hxy⟩
      have hx : (x : D.core) ∈ manifoldBoundary 3 D.core := hxy ▸ y.2
      refine ⟨⟨(h x : E.core), (hbd x).2 hx⟩, (hsame x hx v ?_).2, rfl⟩
      rw [← hy]
      exact congrArg _ (Subtype.ext hxy.symm)
  · have h1 := hkeep ⟨pt v, hptC v hv⟩ (colour v) (hcolour v ⟨pt v, hpt v, rfl⟩)
    have h2 : (h ⟨pt v, hptC v hv⟩ : E.core) ∈ E.coreColour col' (colour' (f v)) :=
      hcolour' _ ⟨⟨_, (hbd ⟨pt v, hptC v hv⟩).2 (pt v).2⟩,
        (hsame _ (pt v).2 v (hpt v)).2, rfl⟩
    by_contra hne
    exact disjoint_left.1 ((E.isBoundaryColouring_coreColour hY hc').disjoint hne) h2 h1

end LowDimensionalTopology.DiscSystem
