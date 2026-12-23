/-
The pieces of an irreducible manifold cut along a connected witness surface.
-/
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.IrreducibleComplement
import Canon.Lemmas.NormalSurfaces.CutAlongCollar
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Manifold3.CutAlong
import Canon.Manifold3.TopologicalHaken
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Torus
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification

/-!
# Cutting along a witness surface gives a stage

A compact connected orientable irreducible 3-manifold cut along a connected witness surface is an
orientable manifold, with corners straightened, each component of which meets its boundary, and it
is irreducible: the closed band is connected, so it lies inside or outside the ball of a sphere in
the cut manifold, and an injective surface inside would be a sphere.

## Main results

* `NormalSurfaces.Haken.Hierarchy.isOrientableManifold_of_isCutAlong`
* `NormalSurfaces.Haken.Hierarchy.isIrreducible_compl_band_or_component_subset_ball`,
  `isIrreducible_compl_band_or_subset_ball`
* `NormalSurfaces.Haken.Hierarchy.isIrreducible_of_isCutAlong_of_isPi1Injective`,
  `isIrreducible_of_isCutAlong`, `nonempty_component_inter_boundary`
* `NormalSurfaces.Haken.Hierarchy.stage_of_cut`
-/

open Set Metric Topology Function

namespace NormalSurfaces.Haken.Hierarchy

variable {M : Type} [TopologicalSpace M] {X : Set M}

/-- An interior point of a part of a manifold, taken as a manifold, is one of its interior. -/
theorem mem_interior_of_mem_manifoldInterior
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) {y : X}
    (hy : y ∈ Canon.manifoldInterior 3 X) : (y : M) ∈ interior X := by
  obtain ⟨e, he⟩ := hy
  have hopen := (Canon.isOpen_image_and_subset_manifoldInterior hM e.open_target
    (f := fun v => (e.symm v : M))
    (continuous_subtype_val.comp_continuousOn e.continuousOn_symm)
    (Subtype.val_injective.comp_injOn e.symm.injOn)).1
  refine mem_interior.2 ⟨_, ?_, hopen, e y, e.map_source he, congrArg Subtype.val (e.left_inv he)⟩
  rintro _ ⟨v, -, rfl⟩
  exact (e.symm v).2

/-- A point in the image of an open embedding of a space with Euclidean charts is interior. -/
private theorem mem_manifoldInterior_of_embedding {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {φ : Y → Z} (hφ : IsOpenEmbedding φ) {y : Y}
    (hy : y ∈ Canon.manifoldInterior 3 Y) : φ y ∈ Canon.manifoldInterior 3 Z := by
  obtain ⟨e, he⟩ := hy
  exact ⟨e.lift_openEmbedding hφ, y, he, rfl⟩

variable {S : Set M} {c : S × ℝ → M}

/-- What a band with two-sided product neighbourhood leaves of a manifold is a manifold. -/
private theorem isTopologicalManifold_compl_band (hS : TopManifold.IsTopologicalManifold 2 S)
    (hM : TopManifold.IsTopologicalManifold 3 M) (hc : IsOpenEmbedding c)
    (hcl : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1})) :
    TopManifold.IsTopologicalManifold 3 ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
  set X := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ with hX
  have := hM.secondCountableTopology
  have := hM.t2Space
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun x => ?_
  by_cases hx : (x : M) ∈ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
  swap
  · have hsub : (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1})ᶜ ⊆ X := compl_subset_compl.2
      (image_mono fun p hp => Ioo_subset_Icc_self hp)
    obtain ⟨e, he⟩ := (hM.of_isOpen hcl.isOpen_compl).exists_halfSpace_chart ⟨x, hx⟩
    refine ⟨e.lift_openEmbedding (f := Set.inclusion hsub) ?_, ⟨x, hx⟩, he, rfl⟩
    refine IsOpenEmbedding.mk (IsEmbedding.inclusion hsub) ?_
    rw [range_inclusion]
    exact hcl.isOpen_compl.preimage continuous_subtype_val
  obtain ⟨⟨s, σ⟩, hσ, hp⟩ := hx
  have hσσ : σ = 1 ∨ σ = -1 := by
    by_contra h
    exact x.2 ⟨(s, σ), ⟨hσ.1.lt_of_ne fun e => h (Or.inr e.symm),
      hσ.2.lt_of_ne fun e => h (Or.inl e)⟩, hp⟩
  have hsq : σ * σ = 1 := by rcases hσσ with rfl | rfl <;> norm_num
  let u : EuclideanHalfSpace 1 → ℝ := fun v => σ * (1 + v.1 0)
  have hu : IsEmbedding u := by
    let g : ℝ → EuclideanHalfSpace 1 := fun r => ⟨!₂[max (σ * r - 1) 0], by simp⟩
    refine LeftInverse.isEmbedding (f := g) (fun v => Subtype.ext (PiLp.ext fun i => ?_))
      (Continuous.subtype_mk (by fun_prop) _) (by fun_prop)
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hv : (0 : ℝ) ≤ v.1 0 := v.2
    simp only [g, u, ← mul_assoc, hsq, one_mul]
    simp [max_eq_left hv]
  have hin : ∀ q : S × EuclideanHalfSpace 1, c (q.1, u q.2) ∈ X := by
    rintro ⟨s', v⟩ ⟨p, hp', e⟩
    rw [hc.injective e] at hp'
    have hv : (0 : ℝ) ≤ v.1 0 := v.2
    rcases hσσ with rfl | rfl <;> simp only [u, mem_Ioo, mem_ofPred_eq] at hp' <;>
      linarith [hp'.1, hp'.2]
  let j : S × EuclideanHalfSpace 1 → X := fun q => ⟨c (q.1, u q.2), hin q⟩
  have hj : IsOpenEmbedding j := by
    refine IsOpenEmbedding.mk (IsEmbedding.subtypeVal.of_comp_iff.1
      (hc.isEmbedding.comp (IsEmbedding.id.prodMap hu))) ?_
    have : range j = Subtype.val ⁻¹' (c '' {p | 0 < σ * p.2}) := by
      ext y
      constructor
      · rintro ⟨⟨s', v⟩, rfl⟩
        refine ⟨(s', u v), ?_, rfl⟩
        have hv : (0 : ℝ) ≤ v.1 0 := v.2
        show 0 < σ * (σ * (1 + v.1 0))
        rw [← mul_assoc, hsq, one_mul]
        linarith
      · rintro ⟨⟨s', t⟩, ht, hty⟩
        have ht' : 1 ≤ σ * t := by
          by_contra h
          refine y.2 ⟨(s', t), ?_, hty⟩
          rcases hσσ with rfl | rfl <;> simp only [mem_ofPred_eq, mem_Ioo] at ht ⊢ <;>
            constructor <;> linarith
        refine ⟨(s', ⟨!₂[σ * t - 1], by simp; linarith⟩), Subtype.ext ?_⟩
        show c (s', σ * (1 + (!₂[σ * t - 1] : EuclideanSpace ℝ (Fin 1)) 0)) = y
        rw [show σ * (1 + (!₂[σ * t - 1] : EuclideanSpace ℝ (Fin 1)) 0) = t by
          simp [← mul_assoc, hsq], hty]
    rw [this]
    exact (hc.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))).preimage
      continuous_subtype_val
  obtain ⟨e, he⟩ := (hS.prod_one TopManifold.isTopologicalManifold_halfSpace).exists_halfSpace_chart
    ((s, ⟨0, le_rfl⟩) : S × EuclideanHalfSpace 1)
  refine ⟨e.lift_openEmbedding hj, (s, ⟨0, le_rfl⟩), he, Subtype.ext ?_⟩
  show c (s, σ * (1 + (0 : EuclideanSpace ℝ (Fin 1)) 0)) = x
  rw [← hp]
  simp

/-- A surface that is injective on fundamental groups and lies in the open part of a ball is a
sphere. -/
private theorem nonempty_homeomorph_sphere_of_subset_ball (hS : IsConnected S) (hcS : IsCompact S)
    (hS2 : TopManifold.IsTopologicalManifold 2 S)
    (hbd : ∀ x : S, x ∈ TopManifold.boundary 2 S → (x : M) ∈ TopManifold.boundary 3 M)
    (hM : TopManifold.IsTopologicalManifold 3 M) (hinj : Canon.IsPi1Injective S)
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M} (hf : IsEmbedding f)
    (ho : IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}))
    (hSO : S ⊆ f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hcS
  have := hM.t2Space
  have : ConnectedSpace S := Subtype.connectedSpace hS
  let φ : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → M :=
    f ∘ Set.inclusion ball_subset_closedBall
  have hφ : IsOpenEmbedding φ := by
    refine IsOpenEmbedding.mk (hf.comp (IsEmbedding.inclusion ball_subset_closedBall)) ?_
    have : range φ = f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
      rw [range_comp, range_inclusion]
      exact congrArg (f '' ·) (Set.ext fun v => mem_ball_zero_iff)
    rwa [this]
  have hint : ∀ x : S, (x : M) ∈ Canon.manifoldInterior 3 M := fun x => by
    obtain ⟨v, hv, hx⟩ := hSO x.2
    rw [← hx]
    refine mem_manifoldInterior_of_embedding hφ (y := ⟨v, mem_ball_zero_iff.2 hv⟩) ?_
    have : Nonempty (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨⟨v, mem_ball_zero_iff.2 hv⟩⟩
    exact ⟨isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val, by simp⟩
  have hS0 : Canon.manifoldInterior 2 S = univ := eq_univ_of_forall fun x => by
    by_contra hx
    have := hbd x (hS2.boundary_eq_other ▸ hx)
    rw [hM.boundary_eq_other] at this
    exact this (hint x)
  have := hS2.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
    (nonempty_closedBall.2 zero_le_one)
  have hmem : ∀ x : S, (x : M) ∈ range f := fun x =>
    let ⟨v, _, hv⟩ := hSO x.2; ⟨v, hv⟩
  let i : C(S, closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun x => hf.toHomeomorph.symm ⟨x, hmem x⟩,
      hf.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hfi : ∀ x, f (i x) = x := fun x =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨(x : M), hmem x⟩)
  have : SimplyConnectedSpace S := by
    refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun a p => ?_⟩
    refine Path.Homotopic.Quotient.eq.1 (hinj a ?_)
    refine Path.Homotopic.Quotient.eq.2 ?_
    have hr : ∀ r : Path a a, ((r.map i.continuous).map hf.continuous).cast (hfi a).symm
        (hfi a).symm = r.map continuous_subtype_val := fun r => Path.ext (funext fun t => hfi (r t))
    show (p.map continuous_subtype_val).Homotopic ((Path.refl a).map continuous_subtype_val)
    rw [← hr p, ← hr (Path.refl a)]
    exact ((SimplyConnectedSpace.paths_homotopic (p.map i.continuous)
      ((Path.refl a).map i.continuous)).map ⟨f, hf.continuous⟩).pathCast _ _
  exact Canon.nonempty_homeomorph_sphere_of_simplyConnected hS0

/-- The centre of the bicollar of a sphere in a cut manifold is made of interior points. -/
private theorem mem_manifoldInterior_bicollar {Z : Type*} [TopologicalSpace Z]
    {b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → Z} (hb : IsOpenEmbedding b)
    (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    b q ∈ Canon.manifoldInterior 3 Z := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  refine mem_manifoldInterior_of_embedding hb ?_
  exact TopManifold.exists_chart_prod (k := 2) (m := 1)
    ⟨chartAt (EuclideanSpace ℝ (Fin 2)) q.1, mem_chart_source _ _⟩
    ⟨((ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin 1))
      (by simp)).toHomeomorph).toOpenPartialHomeomorph, mem_univ _⟩

/-- **An orientable manifold cut along a surface is an orientable manifold.** -/
theorem isOrientableManifold_of_isCutAlong (hM : Canon.IsOrientableManifold 3 M)
    (hS : TopManifold.IsTopologicalManifold 2 S) (hcut : Manifold3.IsCutAlong S X) :
    Canon.IsOrientableManifold 3 X := by
  obtain ⟨c, hc, -, hcl, rfl⟩ := exists_collar_of_isCutAlong hcut
  have hM' := hM.1
  set X := (c '' {p : S × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  have hXt := isTopologicalManifold_compl_band hS (.ofOther hM') hc hcl
  have hint : ∀ {y : X}, y ∈ Canon.manifoldInterior 3 X → (y : M) ∈ interior X :=
    fun h => mem_interior_of_mem_manifoldInterior hM' h
  classical
  rcases isEmpty_or_nonempty X with hX0 | ⟨⟨p⟩⟩
  · exact ⟨hXt.toOther, ∅, fun x => isEmptyElim x, fun _ he => he.elim⟩
  let ι : OpenPartialHomeomorph X M :=
    { toFun := Subtype.val
      invFun := fun z => if h : z ∈ X then ⟨z, h⟩ else p
      source := Subtype.val ⁻¹' interior X
      target := interior X
      map_source' := fun y hy => hy
      map_target' := fun z hz => by
        show ((if h : z ∈ X then (⟨z, h⟩ : X) else p : X) : M) ∈ interior X
        rwa [dif_pos (interior_subset hz)]
      left_inv' := fun y _ => dif_pos y.2
      right_inv' := fun z hz => by rw [dif_pos (interior_subset hz)]
      open_source := isOpen_interior.preimage continuous_subtype_val
      open_target := isOpen_interior
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
        (continuousOn_id.congr fun z hz => by simp [interior_subset hz]) }
  exact Canon.isOrientableManifold_of_partialHomeomorph hXt.toOther hM ι fun y hy => hint hy

/-- **What an open band about a surface leaves of an irreducible manifold is irreducible, or a ball
holds the closed band over a component of the surface in its open part.** -/
theorem isIrreducible_compl_band_or_component_subset_ball
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) (hirr : Manifold3.IsIrreducible M)
    (hc : IsOpenEmbedding c) :
    Manifold3.IsIrreducible ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ∨
      ∃ (s : S) (f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M), IsEmbedding f ∧
        IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        c '' (connectedComponent s ×ˢ Icc (-1 : ℝ) 1) ⊆
          f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
  have := hM.1
  set X := (c '' {p : S × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ with hX
  have hint : ∀ {y : X}, y ∈ Canon.manifoldInterior 3 X → (y : M) ∈ interior X :=
    fun h => mem_interior_of_mem_manifoldInterior hM h
  refine or_iff_not_imp_right.2 fun hball b hb => ?_
  have hmem : ∀ q, (b q : M) ∈ interior X := fun q => hint (mem_manifoldInterior_bicollar hb q)
  have hb' : IsOpenEmbedding fun q => (b q : M) := by
    refine IsOpenEmbedding.mk (IsEmbedding.subtypeVal.comp hb.isEmbedding) ?_
    obtain ⟨O, hO, hO'⟩ := IsInducing.subtypeVal.isOpen_iff.1 hb.isOpen_range
    have : range (fun q => (b q : M)) = O ∩ interior X := by
      ext z
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨(hO'.ge ⟨q, rfl⟩ :), hmem q⟩
      · rintro ⟨hzO, hzX⟩
        obtain ⟨q, hq⟩ := hO'.subset (show (⟨z, interior_subset hzX⟩ : X) ∈ _ from hzO)
        exact ⟨q, congrArg Subtype.val hq⟩
    rw [this]
    exact hO.inter isOpen_interior
  obtain ⟨f, hf, hfo, hfS⟩ := hirr _ hb'
  have hBX : ∀ z ∈ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}, z ∉ interior X := by
    rintro _ ⟨⟨s, t⟩, ht, rfl⟩ hin
    have hcont : Continuous fun r : ℝ => c (s, r) := hc.continuous.comp (by fun_prop)
    have hn : (fun r => c (s, r)) ⁻¹' interior X ∈ 𝓝 t :=
      (isOpen_interior.preimage hcont).mem_nhds hin
    have hcl' : t ∈ closure (Ioo (-1 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num)]
      exact ht
    obtain ⟨r, hr, hr'⟩ := mem_closure_iff_nhds.1 hcl' _ hn
    exact interior_subset hr ⟨(s, r), hr', rfl⟩
  have hfX : ∀ p, f p ∈ X := by
    rintro p ⟨⟨s, t⟩, ht, he⟩
    have hst : c (s, t) ∈ c '' (connectedComponent s ×ˢ Icc (-1 : ℝ) 1) :=
      ⟨_, ⟨mem_connectedComponent, Ioo_subset_Icc_self ht⟩, rfl⟩
    rcases Manifold3.subset_image_or_disjoint_range hf hfo
        ((isPreconnected_connectedComponent.prod isPreconnected_Icc).image c
          hc.continuous.continuousOn) (disjoint_left.2 fun z hz h => by
        rw [hfS] at h
        obtain ⟨q, rfl⟩ := h
        exact hBX _ (image_mono (fun _ hp => hp.2) hz) (hmem (q, 0))) with hin | hout
    · exact hball ⟨s, f, hf, hfo, hin⟩
    · exact disjoint_left.1 hout hst ⟨p, he.symm⟩
  refine ⟨fun p => ⟨f p, hfX p⟩, hf.codRestrict _ hfX, ?_, ?_⟩
  · convert hfo.preimage (continuous_subtype_val (p := (· ∈ X))) using 1
    ext z
    exact ⟨fun ⟨p, hp, e⟩ => ⟨p, hp, congrArg Subtype.val e⟩,
      fun ⟨p, hp, e⟩ => ⟨p, hp, Subtype.ext e⟩⟩
  · refine image_injective.2 Subtype.val_injective ?_
    rw [image_image, ← range_comp]
    exact hfS

/-- **What an open band about a connected surface leaves of an irreducible manifold is
irreducible, or a ball holds the closed band in its open part.** -/
theorem isIrreducible_compl_band_or_subset_ball
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) (hirr : Manifold3.IsIrreducible M)
    (hconn : IsPreconnected S) (hc : IsOpenEmbedding c) :
    Manifold3.IsIrreducible ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ∨
      ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding f ∧
        IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} ⊆ f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
  refine (isIrreducible_compl_band_or_component_subset_ball hM hirr hc).imp_right ?_
  rintro ⟨s, f, hf, hfo, hin⟩
  have : PreconnectedSpace S := Subtype.preconnectedSpace hconn
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hin
  exact ⟨f, hf, hfo, Subset.trans (image_mono fun p hp => mk_mem_prod (mem_univ p.1) hp) hin⟩

/-- **An irreducible manifold cut along an injective surface without spheres is irreducible.**
Surface and cut manifold need not be connected. -/
theorem isIrreducible_of_isCutAlong_of_isPi1Injective [CompactSpace M]
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) (hirr : Manifold3.IsIrreducible M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hinj : Canon.IsPi1Injective S)
    (hsph : ∀ x ∈ S, ¬ Nonempty
      (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hcut : Manifold3.IsCutAlong S X) : Manifold3.IsIrreducible X := by
  obtain ⟨c, hc, hc0, -, rfl⟩ := exists_collar_of_isCutAlong hcut
  refine (isIrreducible_compl_band_or_component_subset_ball hM hirr hc).resolve_right ?_
  rintro ⟨s, f, hf, hfo, hin⟩
  obtain ⟨hMt, hC, hbd, hcl⟩ := Manifold3.IsSurfaceIn.of_isProperSubmanifold (.ofOther hM)
    (hS.connectedComponentIn (s : M))
  refine hsph s s.2 (nonempty_homeomorph_sphere_of_subset_ball
    (isConnected_connectedComponentIn_iff.2 s.2) hcl.isCompact hC hbd hMt
    (hinj.connectedComponentIn s) hf hfo fun x hx => hin ?_)
  rw [connectedComponentIn_eq_image s.2] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨(y, 0), ⟨hy, by norm_num⟩, hc0 y⟩

/-- **An irreducible manifold cut along a connected witness surface is irreducible**: it need
not be connected. -/
theorem isIrreducible_of_isCutAlong [CompactSpace M] (hM : Canon.IsOrientableManifold 3 M)
    (hirr : Manifold3.IsIrreducible M) (hconn : IsConnected S)
    (hw : Manifold3.IsTopologicalHaken.IsWitness S) (hcut : Manifold3.IsCutAlong S X) :
    Manifold3.IsIrreducible X :=
  have ⟨_, _, _, _, _, hsph, _⟩ := hw.2.2
  isIrreducible_of_isCutAlong_of_isPi1Injective hM.1 hirr hw.1
    (hw.2.2.toOther hw.2.1 hconn).isPi1Injective hsph hcut

/-- **A component of the cut manifold meets its boundary** when its component of the manifold meets
the surface or the boundary. -/
theorem nonempty_component_inter_boundary (hM : Canon.IsTopologicalManifoldWithBoundary 3 M)
    (hS : TopManifold.IsTopologicalManifold 2 S) (hcut : Manifold3.IsCutAlong S X) (x : X)
    (hx : (connectedComponent (x : M) ∩ (S ∪ Canon.manifoldBoundary 3 M)).Nonempty) :
    (connectedComponent x ∩ Canon.manifoldBoundary 3 X).Nonempty := by
  revert x hx
  obtain ⟨c, hc, hc0, hcl, rfl⟩ := exists_collar_of_isCutAlong hcut
  set X := (c '' {p : S × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  have hXt := isTopologicalManifold_compl_band hS (.ofOther hM) hc hcl
  have hXc : IsClosed X := (hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  have hint : ∀ {y : X}, y ∈ Canon.manifoldInterior 3 X → (y : M) ∈ interior X :=
    fun h => mem_interior_of_mem_manifoldInterior hM h
  intro x hx
  by_contra h
  have := hXt.locallyPathConnectedSpace
  have hsub : ∀ y ∈ connectedComponent x, (y : M) ∈ interior X := fun y hy =>
    hint (not_not.1 fun hy' => h ⟨y, hy, hy'⟩)
  have hopen : IsOpen (Subtype.val '' connectedComponent x) := by
    obtain ⟨O, hO, hO'⟩ := IsInducing.subtypeVal.isOpen_iff.1
      (isOpen_connectedComponent (x := x))
    convert hO.inter (isOpen_interior (s := X)) using 1
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hO'.ge hy :), hsub y hy⟩
    · exact fun ⟨hzO, hzX⟩ => ⟨⟨z, interior_subset hzX⟩, hO'.le hzO, rfl⟩
  obtain ⟨z, hz, hz'⟩ := hx
  have hclopen : IsClopen (Subtype.val '' connectedComponent x) :=
    ⟨hXc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent, hopen⟩
  obtain ⟨y, hy, rfl⟩ :=
    hclopen.connectedComponent_subset ⟨x, mem_connectedComponent, rfl⟩ hz
  rcases hz' with hs | hb
  · exact y.2 ⟨(⟨y, hs⟩, 0), by norm_num, hc0 ⟨y, hs⟩⟩
  · obtain ⟨e, he⟩ := not_not.1 fun hy' => h ⟨y, hy, hy'⟩
    have himg := (Canon.isOpen_image_and_subset_manifoldInterior hM e.open_target
      (f := fun v => (e.symm v : M))
      (continuous_subtype_val.comp_continuousOn e.continuousOn_symm)
      (Subtype.val_injective.comp_injOn e.symm.injOn)).2
    exact hb (himg ⟨e y, e.map_source he, congrArg Subtype.val (e.left_inv he)⟩)

/-- **The pieces of an irreducible manifold cut along a connected witness surface form a stage**:
an orientable irreducible manifold whose components meet their boundaries. -/
theorem stage_of_cut [CompactSpace M] [ConnectedSpace M] (hM : Canon.IsOrientableManifold 3 M)
    (hirr : Manifold3.IsIrreducible M) (hconn : IsConnected S)
    (hw : Manifold3.IsTopologicalHaken.IsWitness S) (hcut : Manifold3.IsCutAlong S X) :
    Canon.IsOrientableManifold 3 X ∧ Manifold3.IsIrreducible X ∧
      ∀ x : X, (connectedComponent x ∩ Canon.manifoldBoundary 3 X).Nonempty := by
  refine ⟨isOrientableManifold_of_isCutAlong hM hw.2.2.2.1 hcut,
    isIrreducible_of_isCutAlong hM hirr hconn hw hcut,
    fun x => nonempty_component_inter_boundary hM.1 hw.2.2.2.1 hcut x ?_⟩
  obtain ⟨s, hs⟩ := hconn.nonempty
  exact ⟨s, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, Or.inl hs⟩

end NormalSurfaces.Haken.Hierarchy
