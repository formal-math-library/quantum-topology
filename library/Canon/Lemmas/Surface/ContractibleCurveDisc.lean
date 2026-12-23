/-
Surfaces on which every contractible simple closed curve bounds a disc: the closed disc, the
punctured plane and the annuli.
-/
import Canon.Lemmas.Surface.SphereSchoenflies
import Canon.Lemmas.Manifold3.StandardTorus

/-!
# Contractible curves that bound discs

On a surface a simple closed curve that is null-homotopic bounds a disc.  The Schoenflies theorem
of `Canon.Lemmas.Jordan` gives this for the plane, the torus
(`Surface.IsContractibleCurve.boundsDisk_torus`) and the sphere
(`Surface.IsSimpleClosedCurve.boundsDisk_sphere`); this file adds the surfaces that embed in the
plane as a closed disc or as an annulus.

* `Surface.boundsDisk_of_isEmbedding`: a disc of `Y` inside the image of an embedding `j : X → Y`
  whose boundary circle is `j '' C` shows that `C` bounds a disc in `X`.
* `Surface.IsSimpleClosedCurve.boundsDisk_of_cell_subset`: a simple closed curve of a space
  embedded in the plane bounds a disc as soon as the cell of its image lies in the image.
* `Surface.IsSimpleClosedCurve.boundsDisk_closedBall`: every simple closed curve of the closed
  unit disc bounds a disc in it.
* `Surface.IsContractibleCurve.boundsDisk_punctured_plane`,
  `Surface.BoundsDisk.zero_notMem_inside`: a contractible curve of the punctured plane bounds a
  disc there, and the puncture is not inside a curve that bounds a disc.
* `Surface.IsContractibleCurve.boundsDisk_circle_prod`: a contractible curve of an annulus
  `Circle × J`, for an order-connected set `J` of real numbers, bounds a disc; for instance of
  the closed annulus `Circle × [0, 1]`.
* `Surface.IsContractibleCurve.boundsDisk_of_homeomorph`,
  `Surface.IsContractibleCurve.boundsDisk_sum`,
  `Surface.IsContractibleCurve.boundsDisk_connectedComponent`: the property passes to
  homeomorphic spaces, to disjoint sums and to connected components.
-/

open Metric Set Topology

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If contractible curves of `Y` bound discs, so do those of a space homeomorphic to `Y`. -/
theorem IsContractibleCurve.boundsDisk_of_homeomorph (e : X ≃ₜ Y)
    (h : ∀ D : Set Y, IsContractibleCurve D → BoundsDisk D) {C : Set X}
    (hC : IsContractibleCurve C) : BoundsDisk C :=
  (boundsDisk_image_homeomorph e C).1 (h _ ((isContractibleCurve_image_homeomorph e C).2 hC))

/-- If the contractible curves of `X` and of `Y` bound discs, so do those of the disjoint sum
`X ⊕ Y`: a curve lies in one summand, and so does a null-homotopy of it, after the other summand
is collapsed to a point. -/
theorem IsContractibleCurve.boundsDisk_sum
    (hX : ∀ D : Set X, IsContractibleCurve D → BoundsDisk D)
    (hY : ∀ D : Set Y, IsContractibleCurve D → BoundsDisk D) {C : Set (X ⊕ Y)}
    (hC : IsContractibleCurve C) : BoundsDisk C := by
  obtain ⟨γ, hγ, rfl, hn⟩ := hC
  have hconn : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  rcases h1 : γ 1 with x | y
  · -- the curve lies in the first summand
    have hsub : range γ ⊆ range (Sum.inl : X → X ⊕ Y) :=
      hconn.subset_isClopen ⟨isClosed_range_inl, isOpen_range_inl⟩
        ⟨γ 1, mem_range_self 1, x, h1.symm⟩
    let r : C(X ⊕ Y, X) := ⟨Sum.elim id fun _ => x, continuous_id.sumElim continuous_const⟩
    have hr : ∀ z, Sum.inl (r (γ z)) = γ z := fun z => by
      obtain ⟨a, ha⟩ := hsub (mem_range_self z)
      rw [← ha]
      rfl
    have hcomp : (Sum.inl : X → X ⊕ Y) ∘ (r.comp γ) = γ := funext hr
    have hemb : IsEmbedding (r.comp γ) :=
      IsEmbedding.of_comp (r.comp γ).continuous continuous_inl (hcomp ▸ hγ)
    have h := (hX _ ⟨r.comp γ, hemb, rfl, hn.comp_right r⟩).image
      (IsEmbedding.inl : IsEmbedding (Sum.inl : X → X ⊕ Y))
    rwa [← range_comp, hcomp] at h
  · -- the curve lies in the second summand
    have hsub : range γ ⊆ range (Sum.inr : Y → X ⊕ Y) :=
      hconn.subset_isClopen ⟨isClosed_range_inr, isOpen_range_inr⟩
        ⟨γ 1, mem_range_self 1, y, h1.symm⟩
    let r : C(X ⊕ Y, Y) := ⟨Sum.elim (fun _ => y) id, continuous_const.sumElim continuous_id⟩
    have hr : ∀ z, Sum.inr (r (γ z)) = γ z := fun z => by
      obtain ⟨a, ha⟩ := hsub (mem_range_self z)
      rw [← ha]
      rfl
    have hcomp : (Sum.inr : Y → X ⊕ Y) ∘ (r.comp γ) = γ := funext hr
    have hemb : IsEmbedding (r.comp γ) :=
      IsEmbedding.of_comp (r.comp γ).continuous continuous_inr (hcomp ▸ hγ)
    have h := (hY _ ⟨r.comp γ, hemb, rfl, hn.comp_right r⟩).image
      (IsEmbedding.inr : IsEmbedding (Sum.inr : Y → X ⊕ Y))
    rwa [← range_comp, hcomp] at h

/-- A disc of `Y` that lies in the image of an embedding `j : X → Y` and whose boundary circle is
`j '' C` comes from a disc of `X` bounded by `C`. -/
theorem boundsDisk_of_isEmbedding {j : X → Y} (hj : IsEmbedding j) {C : Set X}
    {f : closedBall (0 : ℂ) 1 → Y} (hf : IsEmbedding f) (hfr : range f ⊆ range j)
    (hfC : f '' {z | ‖(z : ℂ)‖ = 1} = j '' C) : BoundsDisk C := by
  have hmem : ∀ z, f z ∈ range j := fun z => hfr (mem_range_self z)
  let g : closedBall (0 : ℂ) 1 → X := fun z => hj.toHomeomorph.symm ⟨f z, hmem z⟩
  have hg : Continuous g := hj.toHomeomorph.symm.continuous.comp (hf.continuous.subtype_mk _)
  have hjg : ∀ z, j (g z) = f z := fun z =>
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨f z, hmem z⟩)
  refine ⟨g, IsEmbedding.of_comp hg hj.continuous ?_, ?_⟩
  · have hcomp : j ∘ g = f := funext hjg
    rw [hcomp]
    exact hf
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hx : j (g z) ∈ j '' C := by
        rw [hjg, ← hfC]
        exact ⟨z, hz, rfl⟩
      obtain ⟨x', hx', hxx⟩ := hx
      rwa [← hj.injective hxx]
    · intro hx
      have hx' : j x ∈ f '' {z | ‖(z : ℂ)‖ = 1} := by
        rw [hfC]
        exact ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hx'
      exact ⟨z, hz, hj.injective (by rw [hjg, hzx])⟩

/-- If the contractible curves of `X` bound discs, so do those of each connected component of
`X`: the disc is connected and contains the curve, so it lies in the component. -/
theorem IsContractibleCurve.boundsDisk_connectedComponent
    (hX : ∀ D : Set X, IsContractibleCurve D → BoundsDisk D) (x : X)
    {C : Set (connectedComponent x)} (hC : IsContractibleCurve C) : BoundsDisk C := by
  obtain ⟨γ, hγ, rfl, hn⟩ := hC
  let ι : C(connectedComponent x, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨f, hf, hfC⟩ :=
    hX _ ⟨ι.comp γ, IsEmbedding.subtypeVal.comp hγ, rfl, hn.comp_right ι⟩
  refine boundsDisk_of_isEmbedding IsEmbedding.subtypeVal hf ?_ ?_
  · rw [Subtype.range_coe]
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
    let z₁ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
    have hz₁ : f z₁ ∈ f '' {z | ‖(z : ℂ)‖ = 1} := ⟨z₁, by simp [z₁], rfl⟩
    rw [hfC] at hz₁
    obtain ⟨u, hu⟩ := hz₁
    have hmem : f z₁ ∈ connectedComponent x := by
      rw [← hu]
      exact (γ u).2
    rw [connectedComponent_eq hmem]
    exact (isPreconnected_range hf.continuous).subset_connectedComponent (mem_range_self z₁)
  · rw [hfC]
    exact range_comp Subtype.val γ

/-- A simple closed curve `C` of a space embedded in the plane by `j` bounds a disc as soon as
the cell of the Jordan curve `j '' C`, the curve with its inside, lies in the image of `j`. -/
theorem IsSimpleClosedCurve.boundsDisk_of_cell_subset {j : X → ℂ} (hj : IsEmbedding j)
    {C : Set X} (hC : IsSimpleClosedCurve C) (h : Jordan.cell (j '' C) ⊆ range j) :
    BoundsDisk C := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  obtain ⟨f, hf, himg, hrange⟩ := Jordan.exists_isEmbedding_closedBall
    (hj.continuous.comp hγ.continuous) (hj.injective.comp hγ.injective)
  have hr : range (j ∘ γ) = j '' range γ := range_comp _ _
  refine boundsDisk_of_isEmbedding hj hf ?_ ?_
  · rw [hrange, hr]
    exact h
  · rw [himg, hr]

/-- **Every simple closed curve of the closed unit disc bounds a disc in it.** -/
theorem IsSimpleClosedCurve.boundsDisk_closedBall {C : Set (closedBall (0 : ℂ) 1)}
    (hC : IsSimpleClosedCurve C) : BoundsDisk C := by
  refine hC.boundsDisk_of_cell_subset IsEmbedding.subtypeVal ?_
  rw [Subtype.range_coe]
  have hK : Subtype.val '' C ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  rintro w (hw | hw)
  · by_contra hw'
    exact (Jordan.disjoint_inside_outside _).le_bot
      ⟨hw, Jordan.compl_closedBall_subset_outside hK hw'⟩
  · exact hK hw

/-- **A contractible curve of the punctured plane bounds a disc there**: otherwise it would be
ambient isotopic to the unit circle, which is not contractible. -/
theorem IsContractibleCurve.boundsDisk_punctured_plane {C : Set {z : ℂ // z ≠ 0}}
    (hC : IsContractibleCurve C) : BoundsDisk C := by
  by_contra h
  obtain ⟨H, -, -, h1⟩ := hC.isSimpleClosedCurve.ambientIsotopic_punctured_plane_unit_circle h
  exact not_isContractibleCurve_punctured_plane_unit_circle
    (h1 ▸ (isContractibleCurve_image_homeomorph (H 1) C).2 hC)

/-- The puncture does not lie inside a curve of the punctured plane that bounds a disc there:
the inside of the curve is the image of the open disc. -/
theorem BoundsDisk.zero_notMem_inside {C : Set {z : ℂ // z ≠ 0}} (hC : BoundsDisk C) :
    (0 : ℂ) ∉ Jordan.inside (Subtype.val '' C) := by
  obtain ⟨f, hf, rfl⟩ := hC
  classical
  let γ : ℂ → ℂ := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then (f ⟨z, h⟩ : ℂ) else 0
  have hγ : ∀ z : closedBall (0 : ℂ) 1, γ z = f z := fun z => dif_pos z.2
  have hc : ContinuousOn γ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (closedBall (0 : ℂ) 1).domRestrict γ = fun z => (f z : ℂ) := funext hγ
    rw [hres]
    exact continuous_subtype_val.comp hf.continuous
  have hinj : InjOn γ (closedBall 0 1) := by
    intro z hz w hw hzw
    have h1 : f ⟨z, hz⟩ = f ⟨w, hw⟩ :=
      Subtype.ext ((hγ ⟨z, hz⟩).symm.trans (hzw.trans (hγ ⟨w, hw⟩)))
    exact congrArg Subtype.val (hf.injective h1)
  have himg : Subtype.val '' (f '' {z | ‖(z : ℂ)‖ = 1}) = γ '' sphere 0 1 := by
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, hγ z⟩
    · rintro ⟨z, hz, rfl⟩
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz1.le
      exact ⟨f ⟨z, hz'⟩, ⟨⟨z, hz'⟩, hz1, rfl⟩, (hγ ⟨z, hz'⟩).symm⟩
  rw [himg, Jordan.inside_image_sphere hc hinj]
  rintro ⟨z, hz, hz0⟩
  have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  exact (f ⟨z, hz'⟩).2 (by rw [← hγ ⟨z, hz'⟩]; exact hz0)

/-- **A contractible curve of an annulus bounds a disc.** The annulus is `Circle × J` for an
order-connected set `J` of real numbers: an interval, with or without its end points, a ray or
the whole line.  In polar coordinates the annulus lies in the punctured plane; the puncture is
not inside the curve, so the norms of the points inside lie between the least and the greatest
norm on the curve, and the Schoenflies disc of the curve stays in the annulus. -/
theorem IsContractibleCurve.boundsDisk_circle_prod {J : Set ℝ} (hJ : J.OrdConnected)
    {C : Set (Circle × J)} (hC : IsContractibleCurve C) : BoundsDisk C := by
  -- the annulus in the punctured plane and in the plane
  let ι : Circle × J → {z : ℂ // z ≠ 0} := fun p => Manifold3.StandardTorus.polar (p.1, (p.2 : ℝ))
  have hι : IsEmbedding ι := Manifold3.StandardTorus.polar.isEmbedding.comp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  let j : Circle × J → ℂ := fun p => (ι p : ℂ)
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp hι
  have hnorm : ∀ p : Circle × J, ‖j p‖ = Real.exp (p.2 : ℝ) := by
    intro p
    change ‖(Real.exp (p.2 : ℝ) : ℂ) * (p.1 : ℂ)‖ = Real.exp (p.2 : ℝ)
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  refine hC.isSimpleClosedCurve.boundsDisk_of_cell_subset hj ?_
  -- the Jordan curve and the puncture
  have hKι : j '' C = Subtype.val '' (ι '' C) := (image_image Subtype.val ι C).symm
  have h0in : (0 : ℂ) ∉ Jordan.inside (j '' C) := by
    rw [hKι]
    exact ((hC.image hι).boundsDisk_punctured_plane).zero_notMem_inside
  have hKc : IsCompact (j '' C) := hC.isSimpleClosedCurve.isCompact.image hj.continuous
  have hKne : (j '' C).Nonempty := hC.isSimpleClosedCurve.isConnected.nonempty.image j
  have h0K : (0 : ℂ) ∉ j '' C := by
    rintro ⟨p, -, hp⟩
    exact (ι p).2 hp
  have h0out : (0 : ℂ) ∈ Jordan.outside (j '' C) :=
    (Jordan.mem_inside_or_mem_outside h0K).resolve_left h0in
  -- the least and the greatest norm on the curve
  obtain ⟨z₁, hz₁, hmin⟩ := hKc.exists_isMinOn hKne continuous_norm.continuousOn
  obtain ⟨z₂, hz₂, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
  rintro w (hw | hw)
  · have hle : ‖w‖ ≤ ‖z₂‖ := by
      by_contra hlt
      have hsub : j '' C ⊆ closedBall (0 : ℂ) ‖z₂‖ := fun z hz =>
        mem_closedBall_zero_iff.2 (hmax hz)
      exact (Jordan.disjoint_inside_outside _).le_bot
        ⟨hw, Jordan.compl_closedBall_subset_outside hsub
          (fun h => hlt (mem_closedBall_zero_iff.1 h))⟩
    have hge : ‖z₁‖ ≤ ‖w‖ := by
      by_contra hlt
      have hB : ball (0 : ℂ) ‖z₁‖ ⊆ (j '' C)ᶜ := fun z hz hzK =>
        absurd (hmin hzK) (not_le.2 (mem_ball_zero_iff.1 hz))
      have h0B : (0 : ℂ) ∈ ball (0 : ℂ) ‖z₁‖ :=
        mem_ball_self (norm_pos_iff.2 fun h => h0K (h ▸ hz₁))
      have hBout : ball (0 : ℂ) ‖z₁‖ ⊆ Jordan.outside (j '' C) := by
        rw [Jordan.outside_eq_connectedComponentIn hKc h0out]
        exact (convex_ball (0 : ℂ) ‖z₁‖).isPreconnected.subset_connectedComponentIn h0B hB
      exact (Jordan.disjoint_inside_outside _).le_bot
        ⟨hw, hBout (mem_ball_zero_iff.2 (not_le.1 hlt))⟩
    obtain ⟨p₁, -, rfl⟩ := hz₁
    obtain ⟨p₂, -, rfl⟩ := hz₂
    rw [hnorm] at hle hge
    have hw0 : w ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le hge)
    have hlog : Real.log ‖w‖ ∈ J :=
      hJ.out p₁.2.2 p₂.2.2
        ⟨(Real.le_log_iff_exp_le (norm_pos_iff.2 hw0)).2 hge,
          (Real.log_le_iff_le_exp (norm_pos_iff.2 hw0)).2 hle⟩
    refine ⟨((Manifold3.StandardTorus.polar.symm ⟨w, hw0⟩).1, ⟨Real.log ‖w‖, hlog⟩), ?_⟩
    exact congrArg Subtype.val (Manifold3.StandardTorus.polar.apply_symm_apply ⟨w, hw0⟩)
  · obtain ⟨p, -, rfl⟩ := hw
    exact mem_range_self p

end Surface
