/-
A surface whose two sides pass the loop condition is incompressible.
-/
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.CircleCompl
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.CompressingBand
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Closed

/-!
# The loop condition on the two sides of a band gives a witness

A two-sided connected surface, no sphere, is a witness of Haken when the boundary of the manifold
off its band has no disc piece and no essential loop of its two sides dies in the cut manifold.
The rim of a compressing disc, pushed to the side from which the disc comes, dies in the cut
manifold, and it is essential in the boundary there, as the rims of the band bound no disc.

## Main results

* `NormalSurfaces.Haken.Hierarchy.isWitness_of_loops`
-/

open Set Function Topology Metric

namespace NormalSurfaces.Haken.Hierarchy

variable {M : Type} [TopologicalSpace M]

/-- A preconnected set of old boundary and band ends that misses their common part lies in the
old boundary or in one end. -/
private theorem subset_side [T2Space M] (C : Canon.TwoSidedCut M) {A : Set M}
    (hA : IsPreconnected A)
    (hsub : A ⊆ Canon.manifoldBoundary 3 M ∪ C.collar '' (univ ×ˢ {-1, 1}))
    (hoff : ∀ x ∈ A, x ∈ Canon.manifoldBoundary 3 M → x ∉ C.collar '' (univ ×ˢ {-1, 1})) :
    A ⊆ Canon.manifoldBoundary 3 M ∨
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ A ⊆ C.collar '' (univ ×ˢ {σ}) := by
  have key : ∀ {t t' : Set M}, IsClosed t → IsClosed t' → A ⊆ t ∪ t' →
      (∀ x ∈ A, x ∈ t → x ∉ t') → A ⊆ t ∨ A ⊆ t' := fun {t t'} ht ht' hA' hd =>
    or_iff_not_imp_left.2 fun h x hx => (hA' hx).resolve_left fun hxt => by
      obtain ⟨y, hy, hyt⟩ := not_subset.1 h
      obtain ⟨z, hz, hzt, hzt'⟩ := isPreconnected_closed_iff.1 hA t t' ht ht' hA' ⟨x, hx, hxt⟩
        ⟨y, hy, (hA' hy).resolve_left hyt⟩
      exact hd z hz hzt hzt'
  refine (key Canon.isClosed_manifoldBoundary
    (isClosed_collar_image C ((finite_singleton (1 : ℝ)).insert (-1)).isCompact) hsub hoff).imp id
      fun h => ?_
  refine (key (t := C.collar '' (univ ×ˢ {(-1 : ℝ)})) (t' := C.collar '' (univ ×ˢ {1}))
    (isClosed_collar_image C isCompact_singleton) (isClosed_collar_image C isCompact_singleton)
    ?_ ?_).elim (fun h' => ⟨-1, .inr rfl, h'⟩) fun h' => ⟨1, .inl rfl, h'⟩
  · rw [← image_union, ← prod_union, singleton_union]
    exact h
  · rintro x - ⟨q, ⟨-, hq⟩, rfl⟩ ⟨q', ⟨-, hq'⟩, e⟩
    rw [C.isOpenEmbedding.injective e, hq] at hq'
    norm_num at hq'

/-- When the surface is no disc, no disc of the boundary of the cut manifold has a circle of the
band as rim and its interior off those circles. -/
private theorem false_of_cut_disc [CompactSpace M]
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) (C : Canon.TwoSidedCut M)
    [ConnectedSpace C.surface] (hS : TopManifold.IsProperSubmanifold 3 2 C.surface)
    (hdisc : ∀ y : ↥(Canon.manifoldBoundary 3 M \ C.collar '' (univ ×ˢ Ioo (-1) 1)),
      IsEmpty (connectedComponent y ≃ₜ closedBall (0 : ℂ) 1))
    (hS3 : ¬ Nonempty (C.surface ≃ₜ closedBall (0 : ℂ) 1))
    {g : closedBall (0 : ℂ) 1 → M} (hg : IsEmbedding g)
    (hband : ∀ z, g z ∉ C.collar '' (univ ×ˢ Ioo (-1) 1))
    (hsub : ∀ z, g z ∈ Canon.manifoldBoundary 3 M ∪ C.collar '' (univ ×ˢ {-1, 1}))
    (hfree : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → g z ∈ Canon.manifoldBoundary 3 M →
      g z ∉ C.collar '' (univ ×ˢ {-1, 1}))
    (b : Canon.manifoldBoundary 2 C.surface) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hrim : g '' {z | ‖(z : ℂ)‖ = 1} =
      (fun x : Canon.manifoldBoundary 2 C.surface => C.collar (x.1, τ)) '' connectedComponent b) :
    False := by
  have := hM.t2Space
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  rcases subset_side C (isPreconnected_dense_inner.1.image g hg.continuous.continuousOn)
      (by rintro _ ⟨z, -, rfl⟩; exact hsub z) (by rintro _ ⟨z, hz, rfl⟩; exact hfree z hz) with
    h | ⟨σ, -, h⟩
  · exact false_of_disc_outside hM C hS hdisc hg (fun z => ⟨mapsTo_of_inner hg.continuous
      Canon.isClosed_manifoldBoundary (fun w hw => h ⟨w, hw, rfl⟩) z, hband z⟩) b hτ hrim
  have hall : ∀ z, g z ∈ C.collar '' (univ ×ˢ {σ}) := fun z =>
    mapsTo_of_inner hg.continuous (isClosed_collar_image C isCompact_singleton)
      (fun w hw => h ⟨w, hw, rfl⟩) z
  choose p hp hpe using hall
  let g' : closedBall (0 : ℂ) 1 → C.surface := fun z => (p z).1
  have hg'e : ∀ z, C.collar (g' z, σ) = g z := fun z => by
    rw [← hpe z]
    exact congrArg (fun t => C.collar (g' z, t)) (hp z).2.symm
  have hg' : IsEmbedding g' :=
    (C.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft σ)).of_comp_iff.1 (by
      rw [show (C.collar ∘ fun s => (s, σ)) ∘ g' = g from funext hg'e]
      exact hg)
  refine hS3 (nonempty_homeomorph_disc_of_rim (hS.isTopologicalManifold (.ofOther hM)).toOther hg' b
    (image_injective.2 (fun s t e => (Prod.ext_iff.1 (C.isOpenEmbedding.injective e)).1 :
      Injective fun s : C.surface => C.collar (s, σ)) ?_))
  rw [image_image, image_image, show (fun z => C.collar (g' z, σ)) = g from funext hg'e, hrim]
  obtain ⟨z, -, hz⟩ := hrim.ge ⟨b, mem_connectedComponent, rfl⟩
  obtain rfl : σ = τ := (Prod.ext_iff.1 (C.isOpenEmbedding.injective ((hg'e z).trans hz))).2
  rfl

/-- The manifold off the band is a manifold. -/
private theorem isTopologicalManifoldWithBoundary_band_compl [CompactSpace M]
    (hor : Canon.IsOrientableManifold 3 M) (C : Canon.TwoSidedCut M)
    (hS : TopManifold.IsProperSubmanifold 3 2 C.surface) :
    Canon.IsTopologicalManifoldWithBoundary 3 ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ := by
  have := hor.1.1
  have hband : ∀ J : Set ℝ, {p : C.surface × ℝ | p.2 ∈ J} = univ ×ˢ J := fun J => by ext; simp
  have hcut : Manifold3.IsCutAlong C.surface (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ := by
    rw [← hband]
    refine isCutAlong_of_collar C.isOpenEmbedding C.collar_zero ?_
    rw [hband]
    exact isClosed_collar_image C isCompact_Icc
  exact (isOrientableManifold_of_isCutAlong hor
    (hS.isTopologicalManifold (.ofOther hor.1)) hcut).1

/-- The two copies of the rim of the surface at the ends of the band are embedded. -/
private theorem continuous_injective_rims (C : Canon.TwoSidedCut M) :
    Continuous (fun p : Canon.manifoldBoundary 2 C.surface × Bool =>
        C.collar (p.1.1, cond p.2 (1 : ℝ) (-1))) ∧
      Injective fun p : Canon.manifoldBoundary 2 C.surface × Bool =>
        C.collar (p.1.1, cond p.2 (1 : ℝ) (-1)) := by
  refine ⟨C.isOpenEmbedding.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_of_discreteTopology (f := fun σ => cond σ (1 : ℝ) (-1))).comp continuous_snd)),
    fun p q h => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding.injective h)
  refine Prod.ext (Subtype.ext h1) ?_
  rcases hp : p.2 <;> rcases hq : q.2 <;> simp [hp, hq] at h2 ⊢ <;> norm_num at h2

/-- An embedded interior loop of the surface is null-homotopic in it when its copy on a side is
null-homotopic in the boundary of the cut manifold. -/
private theorem nullhomotopic_of_null_in_boundary [CompactSpace M]
    (hor : Canon.IsOrientableManifold 3 M) (C : Canon.TwoSidedCut M)
    (hconn : IsConnected C.surface) (hS : TopManifold.IsProperSubmanifold 3 2 C.surface)
    (hdisc : ∀ y : ↥(Canon.manifoldBoundary 3 M \ C.collar '' (univ ×ˢ Ioo (-1) 1)),
      IsEmpty (connectedComponent y ≃ₜ closedBall (0 : ℂ) 1))
    (γ' : C(Circle, C.surface)) (hi : Injective γ')
    (hint : ∀ u, γ' u ∉ Canon.manifoldBoundary 2 C.surface) {τ : ℝ}
    (j : C(Circle, Canon.manifoldBoundary 3 ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ))
    (hj : ∀ u, ((j u).1 : M) = C.collar (γ' u, τ)) (hnull : j.Nullhomotopic) :
    γ'.Nullhomotopic := by
  have := hor.1.1
  have hM' := TopManifold.IsTopologicalManifold.ofOther hor.1
  have hS2 := (hS.isTopologicalManifold hM').toOther
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have : ConnectedSpace C.surface := Subtype.connectedSpace hconn
  have hKb := mem_manifoldBoundary_band_compl C hor.1
  revert j hj hnull
  set K := (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ with hK
  intro j hj hnull
  have hKm : Canon.IsTopologicalManifoldWithBoundary 3 K :=
    isTopologicalManifoldWithBoundary_band_compl hor C hS
  have hKc : IsClosed K :=
    (C.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  have : CompactSpace (Canon.manifoldBoundary 3 K) :=
    isCompact_iff_compactSpace.1 Canon.isClosed_manifoldBoundary.isCompact
  have : CompactSpace (Canon.manifoldBoundary 2 C.surface) :=
    isCompact_iff_compactSpace.1 Canon.isClosed_manifoldBoundary.isCompact
  have hPm := hKm.isClosedTopologicalManifold_boundary (m := 1)
  -- the rims
  let lev : Bool → ℝ := fun σ => cond σ (1 : ℝ) (-1)
  have hlev : ∀ σ, lev σ ∈ ({-1, 1} : Set ℝ) := fun σ => by cases σ <;> simp [lev]
  have hlevK : ∀ (s : C.surface) σ, C.collar (s, lev σ) ∈ K := fun s σ h => by
    have := (collar_mem_levels_iff C s _).1 h
    rcases σ <;> simp [lev] at this
  let rims : Canon.manifoldBoundary 2 C.surface × Bool → Canon.manifoldBoundary 3 K := fun p =>
    ⟨⟨C.collar (p.1.1, lev p.2), hlevK _ _⟩,
      (hKb _).2 (.inr ⟨(p.1.1, lev p.2), ⟨mem_univ _, hlev _⟩, rfl⟩)⟩
  have hrc : Continuous rims := ((continuous_injective_rims C).1.subtype_mk _).subtype_mk _
  have hri : Injective rims := fun p q h => (continuous_injective_rims C).2
    (congrArg (fun w : Canon.manifoldBoundary 3 K => ((w : K) : M)) h)
  let val : Canon.manifoldBoundary 3 K → M := fun w => (w : K)
  have hval : Continuous val := continuous_subtype_val.comp continuous_subtype_val
  have hvale : IsEmbedding val := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hfree : ∀ w ∉ range rims, val w ∈ Canon.manifoldBoundary 3 M →
      val w ∉ C.collar '' (univ ×ˢ {-1, 1}) := by
    rintro w hw hb ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩
    have hs := (collar_mem_boundary_iff C hS s t).1 (hst ▸ hb)
    refine hw ⟨(⟨s, hs⟩, decide (t = 1)), Subtype.ext (Subtype.ext ?_)⟩
    rcases ht with rfl | rfl <;> simp [rims, lev] <;> norm_num <;> exact hst
  -- the side holds the disc
  by_contra hne
  have hS3 : ¬ Nonempty (C.surface ≃ₜ closedBall (0 : ℂ) 1) := fun ⟨φ⟩ => by
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    have := φ.contractibleSpace
    exact hne ((id_nullhomotopic C.surface).comp_left γ')
  have := hS2.boundary_circles.1
  have hcirc := circles_range_prod hS2.boundary_circles.2 hrc hri
  obtain ⟨f, hf, hfK, hfj⟩ := exists_disc_compl_circles hPm (K := range rims)
    (isCompact_range hrc).isClosed hcirc.1 hcirc.2
    (fun g hg hgrim hgfree => by
      obtain ⟨b, σ, hbσ⟩ := exists_eq_component_of_rim hS2.boundary_circles.2 hrc hri hg hgrim
      refine false_of_cut_disc hor.1 C hS hdisc hS3 (hvale.comp hg) (fun z => (g z).1.2)
        (fun z => (hKb _).1 (g z).2) (fun z hz => hfree _ (hgfree z hz)) b
        (by cases σ <;> simp [lev] : lev σ = 1 ∨ lev σ = -1) ?_
      rw [image_comp, hbσ, image_image])
    (j := j) (fun u v h => hi (by
      have := congrArg (fun w : Canon.manifoldBoundary 3 K => ((w : K) : M)) h
      simp only [hj] at this
      exact (Prod.ext_iff.1 (C.isOpenEmbedding.injective this)).1))
    (fun u ⟨p, hp⟩ => hint u (by
      have := congrArg (fun w : Canon.manifoldBoundary 3 K => ((w : K) : M)) hp
      simp only [hj] at this
      have e : p.1.1 = γ' u := (Prod.ext_iff.1 (C.isOpenEmbedding.injective this)).1
      exact e ▸ p.1.2)) hnull
  have hjf : range j ⊆ range f := hfj ▸ image_subset_range _ _
  have hfτ : range (val ∘ f) ⊆ C.collar '' (univ ×ˢ {τ}) := by
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    obtain ⟨z, hz⟩ := hjf (mem_range_self 1)
    have hjz : val (f z) = C.collar (γ' 1, τ) := (congrArg val hz).trans (hj 1)
    rcases subset_side C (isPreconnected_range (hval.comp hf.continuous))
        (by rintro _ ⟨w, rfl⟩; exact (hKb _).1 (f w).2)
        (by rintro _ ⟨w, rfl⟩; exact hfree _ (hfK (mem_range_self w))) with h | ⟨σ, -, h⟩
    · exact absurd ((collar_mem_boundary_iff C hS _ _).1
        (hjz ▸ (h ⟨z, rfl⟩ : val (f z) ∈ _))) (hint 1)
    · obtain ⟨q, ⟨-, hq⟩, hqz⟩ := h ⟨z, rfl⟩
      rw [C.isOpenEmbedding.injective (hqz.trans hjz)] at hq
      rwa [show τ = σ from hq]
  choose p hp hpe using fun z => hfτ ⟨z, rfl⟩
  choose r hr using fun u => hjf (mem_range_self u)
  let g : C(closedBall (0 : ℂ) 1, C.surface) := ⟨fun z => (p z).1, continuous_fst.comp
    (C.isOpenEmbedding.isInducing.continuous_iff.2 (by
      rw [show C.collar ∘ p = val ∘ f from funext hpe]
      exact hval.comp hf.continuous))⟩
  let r' : C(Circle, closedBall (0 : ℂ) 1) := ⟨r, hf.isInducing.continuous_iff.2 (by
    rw [show f ∘ r = j from funext hr]
    exact j.continuous)⟩
  refine hne ?_
  rw [show γ' = g.comp r' from ContinuousMap.ext fun u => ?_]
  · exact nullhomotopic_of_factor g r'
  · refine ((Prod.ext_iff.1 (C.isOpenEmbedding.injective (?_ : C.collar (p (r u)) = C.collar
      (γ' u, τ)))).1).symm
    rw [hpe, comp_apply, hr, ← hj]

/-- A disc has boundary. -/
private theorem nonempty_boundary_disc {S : Type*} [TopologicalSpace S]
    (hS : TopManifold.IsTopologicalManifold 2 S) (φ : S ≃ₜ closedBall (0 : ℂ) 1) :
    Nonempty (Canon.manifoldBoundary 2 S) := by
  have hz : (⟨1, by simp⟩ : closedBall (0 : ℂ) 1) ∈
      TopManifold.boundary 2 (closedBall (0 : ℂ) 1) := by
    rw [← TopManifold.preimage_boundary Complex.closedBallHomeomorphEuclidean, mem_preimage,
      TopManifold.boundary_closedBall, mem_ofPred_eq,
      Complex.norm_closedBallHomeomorphEuclidean]
    simp
  rw [← TopManifold.preimage_boundary φ.symm, mem_preimage, hS.boundary_eq_other] at hz
  exact ⟨⟨_, hz⟩⟩

/-- A loop of a disc that a motion takes into a set dies in the set where the disc ends. -/
private theorem nullhomotopic_of_pushed {S P : Set M} (φ : S ≃ₜ closedBall (0 : ℂ) 1)
    {h : S × unitInterval → M} (hc : Continuous h) (h0 : ∀ s : S, h (s, 0) = s)
    (h1 : ∀ s, h (s, 1) ∈ P) (j : C(Circle, P)) (j₀ : C(Circle, S))
    (hj : ∀ u, (j u : M) = j₀ u) (hb : ∀ u t, h (j₀ u, t) ∈ P) : j.Nullhomotopic := by
  let H : C(S, P) := ⟨fun s => ⟨h (s, 1), h1 s⟩,
    (hc.comp (Continuous.prodMk_left 1)).subtype_mk _⟩
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have := φ.contractibleSpace
  obtain ⟨y, hy⟩ := ((id_nullhomotopic S).comp_left j₀).comp_right H
  exact ⟨y, ContinuousMap.Homotopic.trans ⟨{
    toFun := fun q => ⟨h (j₀ q.2, q.1), hb q.2 q.1⟩
    continuous_toFun := (hc.comp (by fun_prop)).subtype_mk _
    map_zero_left := fun u => Subtype.ext ((h0 _).trans (hj u).symm)
    map_one_left := fun u => rfl }⟩ hy⟩

/-- A disc surface is not isotopic into the boundary. -/
private theorem not_isIsotopicIntoBoundary_disc [CompactSpace M]
    (hor : Canon.IsOrientableManifold 3 M) (C : Canon.TwoSidedCut M)
    (hS : TopManifold.IsProperSubmanifold 3 2 C.surface)
    (hdisc : ∀ y : ↥(Canon.manifoldBoundary 3 M \ C.collar '' (univ ×ˢ Ioo (-1) 1)),
      IsEmpty (connectedComponent y ≃ₜ closedBall (0 : ℂ) 1))
    (φ : C.surface ≃ₜ closedBall (0 : ℂ) 1) :
    ¬ Manifold3.IsIsotopicIntoBoundary C.surface := by
  rintro ⟨h, hc, -, h0, h1, hb⟩
  have := hor.1.1
  have hM' := TopManifold.IsTopologicalManifold.ofOther hor.1
  have hS' := hS.isTopologicalManifold hM'
  have hS2 := hS'.toOther
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have : CompactSpace (Canon.manifoldBoundary 2 C.surface) :=
    isCompact_iff_compactSpace.1 Canon.isClosed_manifoldBoundary.isCompact
  have hPm := hor.1.isClosedTopologicalManifold_boundary (m := 1)
  have : CompactSpace (Canon.manifoldBoundary 3 M) := hPm.compactSpace
  set P := Canon.manifoldBoundary 3 M
  obtain ⟨b⟩ := nonempty_boundary_disc hS' φ
  obtain ⟨ψ⟩ := (hS2.boundary_circles.2 b).2
  let j₀ : C(Circle, C.surface) := ⟨fun u => (ψ.symm u).1.1, by fun_prop⟩
  have hj₀ : ∀ u, j₀ u ∈ Canon.manifoldBoundary 2 C.surface := fun u => (ψ.symm u).1.2
  have hj0b : ∀ u, (j₀ u : M) ∈ P := fun u => by
    rw [← C.collar_zero]
    exact (collar_mem_boundary_iff C hS _ _).2 (hj₀ u)
  let j : C(Circle, P) := ⟨fun u => ⟨j₀ u, hj0b u⟩, by fun_prop⟩
  have hnull : j.Nullhomotopic := nullhomotopic_of_pushed φ hc h0
    (fun s => hM'.boundary_eq_other.le (h1 s)) j j₀ (fun _ => rfl) fun u t =>
      hM'.boundary_eq_other.le (hb (j₀ u) (hS'.boundary_eq_other.ge (hj₀ u)) t)
  let lev : Bool → ℝ := fun σ => cond σ (1 : ℝ) (-1)
  let rims : Canon.manifoldBoundary 2 C.surface × Bool → P := fun p =>
    ⟨C.collar (p.1.1, lev p.2), (collar_mem_boundary_iff C hS _ _).2 p.1.2⟩
  have hrc : Continuous rims := (continuous_injective_rims C).1.subtype_mk _
  have hri : Injective rims := fun p q h =>
    (continuous_injective_rims C).2 (congrArg Subtype.val h)
  let band : Set P := Subtype.val ⁻¹' (C.collar '' (univ ×ˢ Ioo (-1) 1))
  let off : Set P := Subtype.val ⁻¹' (C.collar '' (univ ×ˢ Icc (-1) 1))ᶜ
  have hbo : IsOpen band :=
    (C.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).preimage continuous_subtype_val
  have hoo : IsOpen off :=
    (isClosed_collar_image C isCompact_Icc).isOpen_compl.preimage continuous_subtype_val
  have hdj : Disjoint band off := disjoint_left.2 fun w hw ho =>
    ho (image_mono (prod_mono_right Ioo_subset_Icc_self) hw)
  have hcov : ∀ w ∉ range rims, w ∈ band ∪ off := fun w hw => by
    refine or_iff_not_imp_right.2 fun h => ?_
    obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩ := not_not.1 h
    refine ⟨(s, t), ⟨mem_univ _, lt_of_le_of_ne ht.1 fun (h1 : -1 = t) => hw ?_,
      lt_of_le_of_ne ht.2 fun (h1 : t = 1) => hw ?_⟩, hst⟩ <;>
      subst h1 <;>
      have hs := (collar_mem_boundary_iff C hS s _).1 (hst ▸ w.2)
    · exact ⟨(⟨s, hs⟩, false), Subtype.ext hst⟩
    · exact ⟨(⟨s, hs⟩, true), Subtype.ext hst⟩
  have := hS2.boundary_circles.1
  have hcirc := circles_range_prod hS2.boundary_circles.2 hrc hri
  obtain ⟨f, hf, hfK, hfj⟩ := exists_disc_compl_circles hPm (K := range rims)
    (isCompact_range hrc).isClosed hcirc.1 hcirc.2
    (fun g hg hgrim hgfree => by
      obtain ⟨b, σ, hbσ⟩ := exists_eq_component_of_rim hS2.boundary_circles.2 hrc hri hg hgrim
      have hgM : IsEmbedding (Subtype.val ∘ g) := IsEmbedding.subtypeVal.comp hg
      have hrimM : (Subtype.val ∘ g) '' {z | ‖(z : ℂ)‖ = 1} =
          (fun x : Canon.manifoldBoundary 2 C.surface => C.collar (x.1, lev σ)) ''
            connectedComponent b := by
        rw [image_comp, hbσ, image_image]
      rcases (isPreconnected_dense_inner.1.image g hg.continuous.continuousOn).subset_or_subset
        hbo hoo hdj (by rintro _ ⟨z, hz, rfl⟩; exact hcov _ (hgfree z hz)) with h | h
      · exact false_of_disc_band hor.1 C hS hgM (fun z => (g z).2) (J := Icc (-1) 1)
          (fun z => mapsTo_of_inner hgM.continuous (isClosed_collar_image C isCompact_Icc)
            (fun z hz => image_mono (prod_mono_right Ioo_subset_Icc_self) (h ⟨z, hz, rfl⟩)) z)
          b hrimM
      · refine false_of_disc_outside hor.1 C hS hdisc hgM (fun z => ⟨(g z).2, ?_⟩) b
          (by cases σ <;> simp [lev]) hrimM
        exact mapsTo_of_inner hgM.continuous
          (C.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl
          (fun z hz hb => h ⟨z, hz, rfl⟩ (image_mono (prod_mono_right Ioo_subset_Icc_self) hb)) z)
    (j := j) (fun u v h => ψ.symm.injective (Subtype.ext (Subtype.ext (Subtype.ext
      (congrArg (fun w : P => (w : M)) h) : (ψ.symm u).1.1 = (ψ.symm v).1.1))))
    (fun u ⟨p, hp⟩ => by
      have h' : C.collar (p.1.1, lev p.2) = C.collar (j₀ u, 0) :=
        (congrArg Subtype.val hp).trans (C.collar_zero _).symm
      have := (Prod.ext_iff.1 (C.isOpenEmbedding.injective h')).2
      rcases hp2 : p.2 <;> simp [lev, hp2] at this) hnull
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hband : range f ⊆ band := ((isPreconnected_range hf.continuous).subset_or_subset hbo hoo hdj
    fun w hw => hcov w fun h => hfK hw h).resolve_right fun h =>
      h (show j 1 ∈ range f from (hfj ▸ image_subset_range _ _) (mem_range_self 1))
        ⟨(j₀ 1, 0), ⟨mem_univ _, by norm_num⟩, C.collar_zero _⟩
  refine false_of_disc_band hor.1 C hS (IsEmbedding.subtypeVal.comp hf) (fun z => (f z).2)
    (J := Ioo (-1) 1) (fun z => hband (mem_range_self z)) b (t := 0) ?_
  rw [image_comp, hfj, ← range_comp]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(ψ.symm u).1, (ψ.symm u).2, C.collar_zero _⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨ψ ⟨y, hy⟩, by simp [j, j₀, C.collar_zero]⟩

/-- **No disc piece and no dying loop on the sides make a witness.** -/
theorem isWitness_of_loops [CompactSpace M] (hor : Canon.IsOrientableManifold 3 M)
    (C : Canon.TwoSidedCut M) (hconn : IsConnected C.surface)
    (hS : TopManifold.IsProperSubmanifold 3 2 C.surface)
    (hsph : IsEmpty (C.surface ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hdisc : ∀ y : ↥(Canon.manifoldBoundary 3 M \ C.collar '' (univ ×ˢ Ioo (-1) 1)),
      IsEmpty (connectedComponent y ≃ₜ closedBall (0 : ℂ) 1))
    (hloop : ∀ γ : C(Circle,
        Canon.manifoldBoundary 3 ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ),
      (∀ t, (((γ t).1 : ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ) : M) ∈
        C.collar '' (univ ×ˢ {-1, 1}) \ Canon.manifoldBoundary 3 M) →
      ¬ γ.Nullhomotopic → ¬ ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(Canon.manifoldBoundary 3 ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ,
          ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ)).comp γ).Nullhomotopic) :
    Manifold3.IsTopologicalHaken.IsWitness C.surface := by
  have := hor.1.1
  have hM' := TopManifold.IsTopologicalManifold.ofOther hor.1
  have hS' := hS.isTopologicalManifold hM'
  have h2 : Manifold3.IsTwoSided C.surface := by
    have h := Manifold3.isTwoSided_range_of_isOpenEmbedding_real C.isOpenEmbedding
    rwa [show (range fun s : C.surface => C.collar (s, 0)) = C.surface by
      rw [show (fun s : C.surface => C.collar (s, 0)) = Subtype.val from funext C.collar_zero,
        Subtype.range_coe]] at h
  refine ⟨hS, h2, (Manifold3.isIncompressible_iff_of_isConnected hconn).2
    ⟨.of_isProperSubmanifold hM' hS, not_nonempty_iff.2 hsph, fun hq => ?_,
      fun ⟨⟨φ⟩, hi⟩ => not_isIsotopicIntoBoundary_disc hor C hS hdisc φ hi, fun d hd hdS => ?_⟩⟩
  · obtain ⟨e⟩ := Canon.nonempty_homeomorph_realProjectivePlane_iff.2 hq
    exact ((h2.toOther hM' hS').isEmpty_homeomorph_projectivePlane hS'.toOther hor).false e
  have : Nonempty C.surface := hconn.nonempty.to_subtype
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have hrim : ∀ u, d (discRim u) ∈ C.surface := fun u => hdS.ge u.norm_coe
  let γ₀ : C(Circle, C.surface) :=
    ⟨fun u => ⟨d (discRim u), hrim u⟩, (hd.continuous.comp discRim.continuous).subtype_mk _⟩
  have hγ₀ : Injective γ₀ := fun u v h => injective_discRim (hd.injective (congrArg Subtype.val h))
  suffices hnull : γ₀.Nullhomotopic by
    obtain ⟨F, hF, -, hFγ⟩ := Canon.Chartwise.exists_disc_of_nullhomotopic
      ((⟨fun s => ⟨s, mem_univ s⟩, by fun_prop⟩ : C(C.surface, (univ : Set C.surface))).comp γ₀)
      (hnull.comp_right _)
    have := Canon.boundsDiscIn_univ_of_injOn_sphere hS'.toOther hF fun a ha b hb e => by
      have : γ₀ ⟨a, ha⟩ = γ₀ ⟨b, hb⟩ := (hFγ ⟨a, ha⟩).symm.trans (e.trans (hFγ ⟨b, hb⟩))
      exact congrArg Subtype.val (hγ₀ this)
    obtain ⟨g, hg, -, hgr⟩ := this
    let e := Complex.closedBallHomeomorphEuclidean
    refine ⟨g ∘ e, hg.comp e.isEmbedding, ?_⟩
    rw [image_comp, show e '' {z | ‖(z : ℂ)‖ = 1} =
      {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1}
      from ?_, hgr]
    · ext s
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨discRim ⟨z, hz⟩, Circle.norm_coe ⟨z, hz⟩,
          (congrArg Subtype.val (hFγ ⟨z, hz⟩)).symm⟩
      · rintro ⟨z, hz, hzs⟩
        exact ⟨z, mem_sphere_zero_iff_norm.2 hz,
          (hFγ ⟨z, mem_sphere_zero_iff_norm.2 hz⟩).trans (Subtype.ext hzs)⟩
    · ext p
      refine ⟨fun ⟨z, hz, e'⟩ => e' ▸ (Complex.norm_closedBallHomeomorphEuclidean z).trans hz,
        fun hp => ⟨e.symm p, ?_, e.apply_symm_apply p⟩⟩
      show ‖(e.symm p : ℂ)‖ = 1
      rw [← Complex.norm_closedBallHomeomorphEuclidean, e.apply_symm_apply]
      exact hp
  obtain ⟨τ, G, hτ, hGK, hGrim⟩ := exists_disc_in_cut C hd.continuous hdS
  obtain ⟨γ', hi, hhom, hint⟩ := exists_pushed_loop hS'.toOther γ₀ hγ₀
  have hKb := mem_manifoldBoundary_band_compl C hor.1
  set K := (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ with hK
  have hτK : ∀ s : C.surface, C.collar (s, τ) ∈ K := fun s h => by
    have := (collar_mem_levels_iff C s τ).1 h
    rcases hτ with rfl | rfl <;> simp at this
  have hτlev : ∀ s : C.surface, C.collar (s, τ) ∈ C.collar '' (univ ×ˢ {-1, 1}) := fun s =>
    ⟨(s, τ), ⟨mem_univ _, by rcases hτ with rfl | rfl <;> simp⟩, rfl⟩
  let lift : C(C.surface, K) := ⟨fun s => ⟨C.collar (s, τ), hτK s⟩,
    (C.isOpenEmbedding.continuous.comp (Continuous.prodMk_left τ)).subtype_mk _⟩
  let j : C(Circle, Canon.manifoldBoundary 3 K) :=
    ⟨fun u => ⟨lift (γ' u), (hKb _).2 (.inr (hτlev _))⟩, by fun_prop⟩
  have hj : ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(Canon.manifoldBoundary 3 K, K)).comp j).Nullhomotopic := by
    let GK : C(closedBall (0 : ℂ) 1, K) := ⟨fun z => ⟨G z, hGK z⟩, G.continuous.subtype_mk _⟩
    obtain ⟨y, hy⟩ := nullhomotopic_of_factor GK discRim
    refine ⟨y, ?_⟩
    have h0 : GK.comp discRim = lift.comp γ₀ :=
      ContinuousMap.ext fun u => Subtype.ext (hGrim u (hrim u))
    rw [h0] at hy
    exact ((ContinuousMap.Homotopic.refl lift).comp hhom.symm).trans hy
  obtain ⟨y, hy⟩ : γ'.Nullhomotopic := by
    refine nullhomotopic_of_null_in_boundary hor C hconn hS hdisc γ' hi hint j (fun u => rfl)
      (by_contra fun h => hloop j (fun u => ⟨hτlev _, fun hb => ?_⟩) h hj)
    exact hint u ((collar_mem_boundary_iff C hS _ _).1 hb)
  exact ⟨y, hhom.trans hy⟩

end NormalSurfaces.Haken.Hierarchy
