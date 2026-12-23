import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Links3.Proofs.Manifold3.CornerSphere
import Canon.Lemmas.Links3.Proofs.Manifold3.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat

/-!
# Discs isotopic into the boundary and discs parallel to it

`Manifold3.IsIsotopicIntoBoundary` moves a surface into the boundary of a 3-manifold through
embeddings, and `Canon.IsBoundaryParallel` asks for an embedded product region between the surface
and the boundary.  For a properly embedded disc of an irreducible 3-manifold, compact or not, the
two agree: the rim bounds a disc in the boundary, the two discs form a sphere that bounds a ball,
and the ball is the product region.

## Main results

* `Published3.Links.boundsBall_of_isProperSubmanifold_incl`: spheres that touch the boundary bound
  balls as well.
* `Published3.Links.isIsotopicIntoBoundary_iff_isBoundaryParallel`: the comparison for discs.
-/

noncomputable section

open Set Metric Topology

namespace Published3.Links

open Canon

/-- The inside of an embedded ball in a 3-manifold is open. -/
theorem isOpen_image_openBall {X : Type*} [TopologicalSpace X]
    (hX : IsTopologicalManifoldWithBoundary 3 X)
    {B : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} (hB : IsEmbedding B) :
    IsOpen (B '' {p | ‖p.1‖ < 1}) := by
  classical
  let F : EuclideanSpace ℝ (Fin 3) → X := fun v =>
    if h : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then B ⟨v, h⟩ else B ⟨0, by simp⟩
  have hF : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, F p = B p := fun p => dif_pos p.2
  have hFc : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hB.continuous.congr fun p => (hF p).symm
  have hb : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have h := (isOpen_image_and_subset_manifoldInterior hX isOpen_ball (hFc.mono hb)
    fun v hv w hw h => by
      rw [hF ⟨v, hb hv⟩, hF ⟨w, hb hw⟩] at h
      exact congrArg Subtype.val (hB.injective h)).1
  convert h using 1
  ext y
  exact ⟨fun ⟨p, hp, hy⟩ => ⟨p.1, mem_ball_zero_iff.2 hp, (hF p).trans hy⟩,
    fun ⟨v, hv, hy⟩ => ⟨⟨v, hb hv⟩, mem_ball_zero_iff.1 hv, (hF ⟨v, hb hv⟩).symm.trans hy⟩⟩

variable {M : Type*} [TopologicalSpace M]

open OpenCollarExtension in
/-- In an irreducible 3-manifold a sphere that is flat in the manifold with an open collar attached
bounds a ball, even if it touches the boundary. -/
theorem boundsBall_of_isProperSubmanifold_incl (hirr : IsIrreducible M) {K : Set M}
    (θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ K)
    (hflat : TopManifold.IsProperSubmanifold 3 2 (incl 3 M '' K)) : BoundsBall K := by
  have hM := hirr.1
  have := hM.t2Space
  have := hM.secondCountable
  have := hM.locallyCompactSpace
  have : SecondCountableTopology (OpenCollarExtension 3 M) :=
    IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  have hX : IsTopologicalManifoldWithBoundary 3 (OpenCollarExtension 3 M) :=
    letI := chartedSpace hM
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace
  have hincl : IsEmbedding (incl 3 M) :=
    IsEmbedding.of_leftInverse (f := fun z : OpenCollarExtension 3 M => z.1.1) (fun _ => rfl)
      (continuous_fst.comp continuous_subtype_val) (incl 3 M).continuous
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hK : IsCompact K := isCompact_iff_compactSpace.2 θ.compactSpace
  -- a bicollar of the sphere in the extension
  let ψ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ incl 3 M '' K :=
    θ.trans (hincl.homeomorphImage K)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (incl 3 M '' K) := ψ.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨c, hc, hc0⟩ := NormalSurfaces.Haken.Hierarchy.isTwoSided_of_simplyConnected hX
    (hK.image (incl 3 M).continuous) (isProperlyEmbeddedSurface_iff.2 hflat)
  -- the part of it near the sphere, pushed into the manifold
  obtain ⟨k, hk, hKk⟩ := exists_compact_superset hK
  obtain ⟨u, hu1, -, huc, hu01⟩ := exists_continuous_one_zero_of_isCompact hk isClosed_empty
    (disjoint_empty k)
  obtain ⟨Ψ, -, -, hΨr⟩ := exists_push hM u.continuous (fun x => (hu01 x).1) huc
  let O : Set (OpenCollarExtension 3 M) := {z | z.1.1 ∈ interior k ∧ z.1.2 < 1}
  have hO : IsOpen O := (isOpen_interior.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)
  have hOr : ∀ z ∈ O, ∃ x, incl 3 M x = Ψ.symm z := fun z hz => by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hΨr.superset (show z ∈ below 3 u from by
      show z.1.2 ≤ u z.1.1
      rw [hu1 (interior_subset hz.1)]
      exact hz.2.le)
    exact ⟨x, by rw [← hx, Ψ.symm_apply_apply]⟩
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    (Homeomorph.addRight ((orderIsoIooNegOneOne ℝ).symm ⟨0, by simp⟩)).trans
      (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hφ : φ 0 = ⟨0, by simp⟩ := by simp [φ]
  let b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → OpenCollarExtension 3 M := fun p =>
    c (ψ p.1, φ p.2)
  have hb : IsOpenEmbedding b := hc.comp (ψ.prodCongr φ).isOpenEmbedding
  have hb0 : ∀ x, b (x, 0) = ψ x := fun x => by
    rw [← hc0]
    exact congrArg c (Prod.ext rfl hφ)
  obtain ⟨_, V, -, hV, hU, h0V, hUV⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hO.preimage hb.continuous) (s := univ) (t := {(0 : ℝ)}) (by
      rintro ⟨x, _⟩ ⟨-, rfl⟩
      obtain ⟨y, hy, hyx⟩ := (ψ x).2
      show b (x, 0) ∈ O
      rw [hb0, ← hyx]
      exact ⟨hKk hy, one_pos⟩)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  let r : ℝ → ℝ := fun t => ε * (φ t : ℝ)
  have hr : IsOpenEmbedding r := (Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding)
  have hr0 : r 0 = 0 := by simp [r, hφ]
  have hrε : ∀ t, r t ∈ V := fun t => hεV (by
    have := abs_lt.2 (φ t).2
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
    nlinarith)
  have hbr : IsOpenEmbedding fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
      Ψ.symm (b (p.1, r p.2)) :=
    Ψ.symm.isOpenEmbedding.comp (hb.comp (IsOpenEmbedding.id.prodMap hr))
  choose a ha using fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
    hOr (b (p.1, r p.2)) (hUV ⟨hU trivial, hrε p.2⟩)
  have hae : IsOpenEmbedding a := by
    have hcomp : incl 3 M ∘ a = fun p => Ψ.symm (b (p.1, r p.2)) := funext ha
    refine ⟨(IsEmbedding.of_comp_iff hincl).1 (hcomp ▸ hbr.isEmbedding), ?_⟩
    have : range a = incl 3 M ⁻¹' range (incl 3 M ∘ a) := by
      rw [range_comp, preimage_image_eq _ hincl.injective]
    rw [this, hcomp]
    exact hbr.isOpen_range.preimage (incl 3 M).continuous
  obtain ⟨B, hB, -, hBs⟩ := hirr.toManifold3 a hae
  -- the ball, pushed back, stays in the manifold
  let G : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → OpenCollarExtension 3 M := fun p =>
    Ψ (incl 3 M (B p))
  have hG : IsEmbedding G := Ψ.isEmbedding.comp (hincl.comp hB)
  have hGs : G '' {p | ‖p.1‖ = 1} = incl 3 M '' K := by
    show (Ψ ∘ incl 3 M ∘ B) '' _ = _
    rw [image_comp, image_comp, hBs, ← range_comp, ← range_comp]
    have : Ψ ∘ incl 3 M ∘ (fun x => a (x, 0)) = fun x => (ψ x : OpenCollarExtension 3 M) :=
      funext fun x => by
        show Ψ (incl 3 M (a (x, 0))) = _
        rw [ha, Ψ.apply_symm_apply, hr0, hb0]
    rw [this]
    exact (ψ.surjective.range_comp Subtype.val).trans Subtype.range_coe
  have hG0 : ∀ p, (G p).1.2 = 0 := by
    intro p
    by_contra hp
    obtain ⟨hpb, hp0⟩ := (G p).2.resolve_left hp
    let γ : ℝ → OpenCollarExtension 3 M := fun s =>
      ⟨((G p).1.1, (G p).1.2 + |s|), .inr ⟨hpb, add_nonneg hp0 (abs_nonneg s)⟩⟩
    have hγ : Continuous γ := by fun_prop
    have hγ0 : ∀ s, γ s ∉ G '' {p | ‖p.1‖ = 1} := fun s hs => by
      rw [hGs] at hs
      obtain ⟨y, -, hy⟩ := hs
      have h0 : (0 : ℝ) = (G p).1.2 + |s| := congrArg (fun z : OpenCollarExtension 3 M => z.1.2) hy
      exact hp (le_antisymm (by linarith [abs_nonneg s]) hp0)
    have hsub := (isPreconnected_range hγ).subset_left_of_subset_union (isOpen_image_openBall hX hG)
      (isCompact_range hG.continuous).isClosed.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' (image_subset_range _ _ hx)) (by
        rintro _ ⟨s, rfl⟩
        refine (em (γ s ∈ range G)).imp ?_ id
        rintro ⟨q, hq⟩
        exact ⟨q, (mem_closedBall_zero_iff.1 q.2).lt_of_ne fun h => hγ0 s ⟨q, h, hq⟩, hq⟩)
      (by
        have h0 : γ 0 = G p := Subtype.ext (Prod.ext rfl (by simp [γ]))
        exact ⟨γ 0, mem_range_self 0, p, (mem_closedBall_zero_iff.1 p.2).lt_of_ne fun h =>
          hγ0 0 ⟨p, h, h0.symm⟩, h0.symm⟩)
    obtain ⟨C, hC⟩ := ((isCompact_range hG.continuous).image
      (continuous_snd.comp continuous_subtype_val)).bddAbove
    have h1 := hC ⟨γ (|C| + 1), image_subset_range _ _ (hsub ⟨_, rfl⟩), rfl⟩
    have h2 : (G p).1.2 + |(|C| + 1)| ≤ C := h1
    linarith [le_abs_self C, le_abs_self (|C| + 1)]
  let B' : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M := fun p => (G p).1.1
  have hB' : incl 3 M ∘ B' = G := funext fun p => Subtype.ext (Prod.ext rfl (hG0 p).symm)
  refine ⟨B', (IsEmbedding.of_comp_iff hincl).1 (hB' ▸ hG), image_injective.2 hincl.injective ?_⟩
  rw [← image_comp, hB', hGs]

/-- The boundary of a 3-manifold is a surface without boundary. -/
theorem isTopologicalManifoldWithBoundary_boundary_and
    (hM : IsTopologicalManifoldWithBoundary 3 M) :
    IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 M) ∧
      ∀ a : manifoldBoundary 3 M, a ∈ manifoldInterior 2 (manifoldBoundary 3 M) := by
  obtain ⟨h, h0⟩ := (TopManifold.IsTopologicalManifold.ofOther hM).boundary
  have hB := TopManifold.boundary_eq_other_of_other hM
  have key : ∀ B : Set M, TopManifold.IsTopologicalManifold 2 B ∧ TopManifold.boundary 2 B = ∅ →
      IsTopologicalManifoldWithBoundary 2 B ∧ ∀ a : B, a ∈ manifoldInterior 2 B := fun B hB =>
    ⟨hB.1.toOther, fun a => by rw [← hB.1.compl_boundary_eq_other, hB.2]; simp⟩
  exact key _ (hB ▸ ⟨h, h0⟩)

/-- If a properly embedded disc is isotopic into the boundary, its rim is the rim of a disc in the
boundary. -/
theorem exists_isBoundaryDisc_of_isIsotopicIntoBoundary {S : Set M}
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hS : IsProperlyEmbeddedSurface S)
    (φ : S ≃ₜ closedBall (0 : ℂ) 1) (h : Manifold3.IsIsotopicIntoBoundary S) :
    ∃ g : planeDisc → M, IsBoundaryDisc S g ∧ discRim g = S ∩ manifoldBoundary 3 M := by
  have := hM.t2Space
  have := hM.secondCountable
  have hB : TopManifold.boundary 3 M = manifoldBoundary 3 M :=
    TopManifold.boundary_eq_other_of_other hM
  have hBS : TopManifold.boundary 2 S = manifoldBoundary 2 S :=
    TopManifold.boundary_eq_other_of_other hS.isSurface
  let G : C(closedBall (0 : ℂ) 1, S) := φ.symm
  have him : φ.symm '' TopManifold.boundary 2 (closedBall (0 : ℂ) 1) =
      TopManifold.boundary 2 S := TopManifold.image_boundary φ.symm
  rw [TopManifold.boundary_complexClosedBall] at him
  have hrim : ∀ u : Circle, G (Circle.toClosedBall u) ∈ TopManifold.boundary 2 S := fun u =>
    him.le ⟨_, Circle.norm_coe u, rfl⟩
  let γ : C(Circle, manifoldBoundary 3 M) := ⟨fun u => ⟨G (Circle.toClosedBall u),
      (hS.mem_boundary_iff _).1 (hBS ▸ hrim u)⟩,
    (continuous_subtype_val.comp (G.continuous.comp Circle.toClosedBall.continuous)).subtype_mk _⟩
  have hγ : Function.Injective γ := fun u v huv => Subtype.ext <|
    congrArg (fun p : closedBall (0 : ℂ) 1 => (p : ℂ))
      (φ.symm.injective (a₁ := Circle.toClosedBall u) (a₂ := Circle.toClosedBall v)
        (Subtype.ext (congrArg (fun p : manifoldBoundary 3 M => (p : M)) huv)))
  obtain ⟨f, hf, hfB, hfγ⟩ :=
    Chartwise.exists_disc_of_nullhomotopic γ (h.nullhomotopic hB G hrim γ fun _ => rfl)
  let F : ℂ → manifoldBoundary 3 M := fun z =>
    ⟨f (Chartwise.discRetraction z), hfB (Chartwise.discRetraction_mem z)⟩
  have hF : Continuous F := (hf.comp_continuous Chartwise.continuous_discRetraction
    Chartwise.discRetraction_mem).subtype_mk _
  have hFγ : ∀ u : Circle, F u = γ u := fun u => Subtype.ext <| by
    show f (Chartwise.discRetraction u) = _
    rw [Chartwise.discRetraction_of_mem (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le), hfγ]
  have hinj : InjOn F (sphere 0 1) := fun z hz w hw h => congrArg ((↑) : Circle → ℂ)
    (hγ (((hFγ ⟨z, hz⟩).symm.trans h).trans (hFγ ⟨w, hw⟩)))
  obtain ⟨d, hd, -, hdrim⟩ := boundsDiscIn_univ_of_injOn_sphere
    (isTopologicalManifoldWithBoundary_boundary_and hM).1 hF.continuousOn hinj
  have hrimS : discRim (fun p => (d p : M)) = S ∩ manifoldBoundary 3 M := by
    rw [← hS.boundary_eq, ← hBS, ← him]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨z, hz, hzp⟩ := hdrim.subset ⟨p, hp, rfl⟩
      exact ⟨_, ⟨Circle.toClosedBall ⟨z, hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩,
        congrArg Subtype.val ((hFγ ⟨z, hz⟩).symm.trans hzp)⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have hw' : (w : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hw
      obtain ⟨p, hp, hpw⟩ := hdrim.superset ⟨(w : ℂ), hw', rfl⟩
      exact ⟨p, hp, congrArg Subtype.val (hpw.trans (hFγ ⟨w, hw'⟩))⟩
  refine ⟨fun p => d p, ⟨IsEmbedding.subtypeVal.comp hd, range_subset_iff.2 fun p => (d p).2, ?_⟩,
    hrimS⟩
  ext p
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨q, hq, hqp⟩ := hrimS.superset ⟨hp, (d p).2⟩
    exact hd.injective (Subtype.ext hqp) ▸ hq
  · exact (hrimS.subset ⟨p, hp, rfl⟩).1

/-- If the rim of a properly embedded disc of an irreducible 3-manifold is the rim of a disc in the
boundary, the disc is parallel into the boundary. -/
theorem isBoundaryParallel_of_isBoundaryDisc {S : Set M} (hirr : Canon.IsIrreducible M)
    (hS : IsProperlyEmbeddedSurface S) (φ : S ≃ₜ closedBall (0 : ℂ) 1) {g : planeDisc → M}
    (hg : IsBoundaryDisc S g) (hgrim : discRim g = S ∩ manifoldBoundary 3 M) :
    IsBoundaryParallel S := by
  have hM := hirr.1
  have := hM.t2Space
  have := hM.secondCountable
  obtain ⟨hsur, hint⟩ := isTopologicalManifoldWithBoundary_boundary_and hM
  let e : planeDisc ≃ₜ S := Complex.closedBallHomeomorphEuclidean.symm.trans φ.symm
  let f : planeDisc → M := fun p => e p
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hfS : range f = S := (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
  have hfb : ∀ p, f p ∈ manifoldBoundary 3 M ↔ ‖p.1‖ = 1 := fun p => by
    rw [← hS.mem_boundary_iff (e p), ← image_manifoldBoundary (n := 2) e,
      e.injective.mem_set_image, mem_manifoldBoundary_closedBall_iff]
  have hfrim : f '' {p | ‖p.1‖ = 1} = discRim g := by
    rw [hgrim, ← hfS]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, (hfb p).2 hp⟩
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, (hfb p).1 hp, rfl⟩
  have hSc : IsCompact S := hfS ▸ isCompact_range hf.continuous
  have : SimplyConnectedSpace S := by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    exact φ.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨c, hc, hc0, hout⟩ := hS.exists_bicollar_outside
    (NormalSurfaces.Haken.Hierarchy.isTwoSided_of_simplyConnected hM hSc hS) hsur hint hf hfS hfb
    hg hfrim
  have hflat := isProperSubmanifold_image_incl hM hS hsur hf hfS hfb hg hfrim hc hc0 hout
  have hinter : range f ∩ range g ⊆ f '' {p | ‖p.1‖ = 1} := by
    rw [hfrim, hgrim, hfS]
    exact inter_subset_inter_right _ hg.range_subset
  obtain ⟨θ⟩ := nonempty_homeomorph_sphere_of_discs hf hg.isEmbedding hfrim hinter
  rw [← hfS] at hflat ⊢
  exact isBoundaryParallel_range_of_boundsBall hf hg.isEmbedding hfrim hinter hg.range_subset
    (boundsBall_of_isProperSubmanifold_incl hirr θ.symm hflat)

/-- **Discs parallel to the boundary.** In an irreducible 3-manifold a properly embedded disc is
isotopic into the boundary, through embeddings under which its rim stays in the boundary, exactly
when it is parallel into the boundary through an embedded product region. -/
theorem isIsotopicIntoBoundary_iff_isBoundaryParallel {S : Set M} (hirr : Canon.IsIrreducible M)
    (hS : IsProperlyEmbeddedSurface S) (φ : S ≃ₜ closedBall (0 : ℂ) 1) :
    Manifold3.IsIsotopicIntoBoundary S ↔ IsBoundaryParallel S := by
  refine ⟨fun h => ?_, fun h => h.isIsotopicIntoBoundary (.ofOther hirr.1) hS.isSurface⟩
  obtain ⟨g, hg, hgrim⟩ := exists_isBoundaryDisc_of_isIsotopicIntoBoundary hirr.1 hS φ h
  exact isBoundaryParallel_of_isBoundaryDisc hirr hS φ hg hgrim

end Published3.Links
