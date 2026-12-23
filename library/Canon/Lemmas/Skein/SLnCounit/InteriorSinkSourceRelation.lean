/-
The relation of a sink next to a source for the values of webs of the half-plane.
-/
import Canon.Lemmas.Skein.SLnCounit.InteriorBallMoves
import Canon.Lemmas.Skein.SLnCounit.InteriorBraidBend
import Canon.Lemmas.Skein.SLnCounit.InteriorHorsePush
import Canon.Lemmas.Skein.SLnCounit.InteriorSpiders

/-!
# The relation of a sink next to a source

In changed coordinates of the ball the legs of the two vertices end in straight rays, so the
resolved drawings consist in the box of the cut picture and two coupons.  The bent cube contains
all of this but the same far parts of level lines, and in it the pictures are those of diagrams
whose values satisfy the relation.

## Main results

* `Skein.SLnCounit.isInsideFraming_vertical`: the vertical field frames such pictures.
* `Skein.SLnCounit.eventually_cross_away_eq_zero`: a curve that starts in finitely many lines is
  straight.
* `Skein.SLnCounit.sum_webVal_eq_zero_of_sinkSource`: the relation.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {n : ℕ}

/-- A web that is framed along the first coordinate in the box is framed there by that constant
field. -/
theorem isInsideFraming_vertical {r : ℝ} {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (hframes : ∀ z ∈ cubeFrames W, z.1 ∈ box r → ∃ w, SameFrame w (1, 0, 0) z.2.1 z.2.2)
    (hstates : ∀ p ∈ cubeCoord '' (⋃ k, W.states k), p ∉ box r)
    (hspec : ∀ p ∈ specialPoints W, p ∈ box r → p ∈ interior (box r)) :
    IsInsideFraming (box r) W fun _ => (1, 0, 0) := by
  refine ⟨contDiff_const, fun z hz hzB => ?_, fun p hp hpB => absurd hpB (hstates p hp),
    fun _ _ _ => Eventually.of_forall fun _ => rfl, fun p hp hf => ?_⟩
  · obtain ⟨w, hw⟩ := hframes z hz hzB
    obtain ⟨a, b, c, ha, -, e, -⟩ := id hw
    exact hw.symm.trans ⟨a, 1, 0, ha, one_pos, e, by simp⟩
  · exact hf.2 (hspec p hp ((isClosed_box r).frontier_subset hf))

/-- A multiple can be taken out of the first factor of a vector product. -/
theorem cross_smul_left (s : ℝ) (a b : ℝ × ℝ × ℝ) : cross (s • a) b = s • cross a b := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- **An edge that starts in finitely many lines through its end starts straight.** -/
theorem eventually_cross_away_eq_zero {N : Net n} {γ : Reading N} (hγ : γ.IsWeb)
    (x : Fin N.edges × Bool) {ι : Type*} [Finite ι] (d : ι → ℝ × ℝ × ℝ)
    (h : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 0,
      ∃ k, ∃ s : ℝ, γ.edge x.1 (intoTime x.2 u) - γ.pos x = s • d k) :
    ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 0,
      cross (γ.edge x.1 (intoTime x.2 u) - γ.pos x) (γ.away x) = 0 := by
  set f : ℝ → ℝ × ℝ × ℝ := fun u => γ.edge x.1 (intoTime x.2 u) with hf
  have h0 : intoTime x.2 0 = endTime x.2 := by simp [intoTime]
  have hf0 : f 0 = γ.pos x := by rw [hf]; simp only [h0]; rfl
  have hd : HasDerivWithinAt f (γ.away x) (Icc 0 1) 0 := by
    have := hγ.hasDerivWithinAt_intoTime x (left_mem_Icc.2 zero_le_one)
    rw [h0] at this
    exact this
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hd
  have hk : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1 \ {0}] 0,
      ∀ k, cross (d k) (γ.away x) ≠ 0 → cross (d k) (slope f 0 u) ≠ 0 := by
    refine eventually_all.2 fun k => ?_
    by_cases hne : cross (d k) (γ.away x) = 0
    · exact Eventually.of_forall fun u h' => absurd hne h'
    · have hc : Continuous fun p => cross (d k) p := by unfold cross; fun_prop
      exact (((hc.tendsto _).comp hslope).eventually_ne hne).mono fun u hu _ => hu
  filter_upwards [h, eventually_nhdsWithin_of_eventually_nhds (eventually_nhdsWithin_iff.1 hk),
    self_mem_nhdsWithin] with u ⟨k, s, hs⟩ hu huI
  rcases eq_or_ne u 0 with rfl | hne
  · show cross (f 0 - γ.pos x) (γ.away x) = 0
    rw [hf0, sub_self]
    simp [cross]
  · rw [hs, cross_smul_left]
    by_contra hcne
    refine hu ⟨huI, hne⟩ k (fun h' => hcne (by rw [h', smul_zero])) ?_
    rw [slope_def_module, hf0, hf]
    simp only [hs, smul_smul]
    generalize (u - 0)⁻¹ * s = c
    simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> ring

variable {R : Type u} [CommRing R] [NeZero n] (v : Rˣ)

/-- **The relation of a sink next to a source.** -/
theorem sum_webVal_eq_zero_of_sinkSource (hn : 2 ≤ n)
    {W₀ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {W : Equiv.Perm (Fin n) → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (h : FramedWeb.IsBallMove Skein.halfPlaneOrientation
      (fun i : Option (Equiv.Perm (Fin n)) => i.elim W₀ W)
      (fun i => i.elim (WebPicture.sinkSource n) WebPicture.braid)
      fun i => i.elim WebPicture.sinkSourceVertices fun _ => ∅) :
    webVal v W₀ - ∑ σ : Equiv.Perm (Fin n),
      ((-(((v ^ 2) ^ n : Rˣ) : R)) ^ n.choose 2 *
        (-(((v ^ 2) ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) *
      webVal v (W σ) = 0 := by
  classical
  obtain ⟨Φ, hΦ, hdet, hball⟩ := exists_diffeomorph_pictureMap n (by omega)
  obtain ⟨φ, r, W', hr, hr', hφ, hcoord, hiso, hpic, hagree⟩ :=
    (h.precomp Φ hdet hball).exists_standard
  have hp0 := hpic none
  have hpσ := fun σ => hpic (some σ)
  simp only [Option.elim_none, Option.elim_some, hΦ, image_empty] at hp0 hpσ
  have hfig0 : cubeFrames (W' none) ∩ {z | z.1 ∈ box r} = pairFrames n r := by
    rw [cubeFrames_inter_box hφ.1 hcoord hp0, boxFrame_image_sinkSource n hr]
  have hfigσ : ∀ σ, cubeFrames (W' (some σ)) ∩ {z | z.1 ∈ box r} = braidFrames n r σ := fun σ => by
    rw [cubeFrames_inter_box hφ.1 hcoord (hpσ σ), boxFrame_image_braid n hr]
  have hspecσ : ∀ σ, ∀ p ∈ specialPoints (W' (some σ)), p ∉ box r := fun σ =>
    notMem_box_of_hasPicture hcoord (hpσ σ)
  -- the special points inside
  have hnostate : ∀ i, ∀ p ∈ cubeCoord '' (⋃ k, (W' i).states k), p ∉ box r := by
    rintro i _ ⟨q, hq, rfl⟩ hb
    obtain ⟨k, hk⟩ := mem_iUnion.1 hq
    have hq' : q ∈ (W' i).states k ∩ φ '' standardBall :=
      ⟨hk, image_standardBall_eq hcoord ▸ hb⟩
    rw [(hpic i).2.2 k] at hq'
    simp at hq'
  have hzeq : ∀ b, turnLift (pairCentre b) 0 ∈ standardBall ∧
      cubeCoord (φ (turnLift (pairCentre b) 0)) = boxPoint r (pairCentre b) 0 := fun b => by
    have hm : turnLift (pairCentre b) 0 ∈ standardBall := by
      rw [turnLift_mem_standardBall_iff]
      cases b <;> norm_num [pairCentre, abs_le]
    refine ⟨hm, (hcoord _ hm).trans ?_⟩
    simp [boxPoint, turnLift]
  have hvert : pictureMap n '' WebPicture.sinkSourceVertices =
      range fun b => turnLift (pairCentre b) 0 := by
    rw [pictureMap_image_sinkSourceVertices, Bool.range_eq]
    simp [pairCentre]
  have hpt : specialPoints (W' none) ∩ box r = range fun b => boxPoint r (pairCentre b) 0 := by
    ext p
    constructor
    · rintro ⟨hp, hb⟩
      rw [specialPoints, image_union] at hp
      rcases hp with ⟨q, hq, rfl⟩ | hp
      · have hq' : q ∈ (W' none).vertices ∩ φ '' standardBall :=
          ⟨hq, image_standardBall_eq hcoord ▸ hb⟩
        rw [hp0.2.1, hvert] at hq'
        obtain ⟨_, ⟨⟨b, rfl⟩, -⟩, rfl⟩ := hq'
        exact ⟨b, (hzeq b).2.symm⟩
      · exact absurd hb (hnostate none p hp)
    · rintro ⟨b, rfl⟩
      refine ⟨⟨φ (turnLift (pairCentre b) 0), Or.inl ?_, (hzeq b).2⟩,
        interior_subset (boxPoint_pairCentre_mem_interior_box hr b)⟩
      have : φ (turnLift (pairCentre b) 0) ∈ φ '' (range (fun b => turnLift (pairCentre b) 0) ∩
          standardBall) := mem_image_of_mem _ ⟨⟨b, rfl⟩, (hzeq b).1⟩
      rw [← hvert, ← hp0.2.1] at this
      exact this.1
  have hframing : ∀ i, IsInsideFraming (box r) (W' i) fun _ => (1, 0, 0) := by
    intro i
    refine isInsideFraming_vertical (fun z hz hzB => ?_) (hnostate i) fun p hp hpB => ?_
    · cases i with
      | none =>
        have hz' := hfig0.subset ⟨hz, hzB⟩
        simp only [pairFrames, mem_iUnion] at hz'
        obtain ⟨_, _, _, -, -, hs⟩ := hz'
        exact ⟨_, hs⟩
      | some σ =>
        have hz' := (hfigσ σ).subset ⟨hz, hzB⟩
        simp only [braidFrames, mem_iUnion] at hz'
        obtain ⟨_, _, -, -, hs⟩ := hz'
        exact ⟨_, hs⟩
    · cases i with
      | none =>
        obtain ⟨b, rfl⟩ := hpt.subset ⟨hp, hpB⟩
        exact boxPoint_pairCentre_mem_interior_box hr b
      | some σ => exact absurd hpB (hspecσ σ p hp)
  -- the rays at the centres
  obtain ⟨ρ, hρ, hρball⟩ : ∃ ρ > 0, ∀ b,
      Metric.ball (boxPoint r (pairCentre b) 0) ρ ⊆ box r := by
    choose ρ hρ hρball using fun b => Metric.mem_nhds_iff.1
      (mem_interior_iff_mem_nhds.1 (boxPoint_pairCentre_mem_interior_box hr b))
    exact ⟨min (ρ false) (ρ true), lt_min (hρ _) (hρ _), fun b =>
      (Metric.ball_subset_ball (by cases b <;> simp)).trans (hρball b)⟩
  have hrε : 0 < min ρ (r * twistScale) := lt_min hρ (mul_pos hr twistScale_pos)
  have hray : ∀ z ∈ cubeFrames (W' none), ∀ b : Bool,
      dist z.1 (boxPoint r (pairCentre b) 0) < min ρ (r * twistScale) →
      ∃ k, ∃ s a : ℝ, 0 ≤ s ∧
        z.1 = boxPoint r (pairCentre b) 0 + s • spiderRay (spiderSlope n k) ∧ 0 < a ∧
        z.2.1 = (-outward (!b) * a) • spiderRay (spiderSlope n k) := by
    intro z hz b hzd
    obtain ⟨k, s, a, hs, hz1, ha, hz2⟩ := exists_ray_of_mem_pairFrames n hr
      (hfig0.subset ⟨hz, hρball b (hzd.trans_le (min_le_left _ _))⟩) b
      (hzd.trans_le (min_le_right _ _))
    refine ⟨k, s, a, hs, hz1, ha, hz2.trans ?_⟩
    cases b <;> simp [outward, spiderRay]
  -- inside
  set F : Option (Equiv.Perm (Fin n)) → ℝ → Figure (VectorCat R n v) := fun i η =>
    i.elim (cutFigure v (fun b => boxPoint r (pairCentre b) 0) (fun b => !b) (pairFrames n r) η)
      fun σ => ((fun z => (z.1, z.2.1, z.2.2, colour v)) '' braidFrames n r σ, ∅) with hFdef
  have hlev : ∀ p ∈ box r, p.2.2 < 1 / 2 := fun p hp => box_lt_half hr hr' hp
  have hF : ∀ i, PictureInside v (box r) (W' i) (fun _ => (1, 0, 0)) (F i) := by
    intro i
    cases i with
    | none =>
      have := pictureInside_straightSpiders v (isClosed_box r) hlev
        (pt := fun b => boxPoint r (pairCentre b) 0) (kind := fun b => !b)
        (G := fun _ => (1, 0, 0)) hpt (boxPoint_pairCentre_mem_interior_box hr)
        (fun _ => rfl) hrε hray
      rw [hfig0] at this
      exact this
    | some σ =>
      have := pictureInside_of_notMem (n := n) v (fun _ => (1, 0, 0)) (isClosed_box r) hlev
        (hspecσ σ)
      rw [hfigσ σ] at this
      exact this
  -- the vertices are straight
  have hstraight : ∀ i, (∀ p ∈ specialPoints (W' i), p ∉ box r) ∨
      ∀ ⦃N : Net n⦄ ⦃γ : Reading N⦄ ⦃σ : Fin N.ends → Fin n⦄, γ.Presents σ (W' i) →
        ∀ x, γ.pos x ∈ box r → ∀ᶠ u in 𝓝[Icc 0 1] 0,
          cross (γ.edge x.1 (intoTime x.2 u) - γ.pos x) (γ.away x) = 0 := by
    intro i
    cases i with
    | some σ => exact Or.inl (hspecσ σ)
    | none =>
      refine Or.inr fun N γ σ hγ x hx => ?_
      obtain ⟨b, hb⟩ := hpt.subset ⟨hγ.specialPoints_eq ▸ mem_range_self x, hx⟩
      refine eventually_cross_away_eq_zero hγ.isWeb x (fun k => spiderRay (spiderSlope n k)) ?_
      have h0 : γ.edge x.1 (intoTime x.2 0) = γ.pos x := by simp [intoTime, Reading.pos]
      have hc := (hγ.isWeb.hasDerivWithinAt_intoTime x
        (left_mem_Icc.2 zero_le_one)).continuousWithinAt (Metric.ball_mem_nhds _ hrε)
      filter_upwards [hc, self_mem_nhdsWithin] with u hu huI
      simp only [mem_preimage, Metric.mem_ball, h0, ← hb] at hu
      obtain ⟨k, s, -, -, hs, -, -⟩ := hray _ (hγ.framedPoints_eq ▸ γ.edge_mem_framedPoints x.1
        (intoTime_mem_Icc x.2 huI) (SameFrame.refl _ _)) b hu
      exact ⟨k, s, by simp only at hs; rw [hs, ← hb]; exact add_sub_cancel_left _ _⟩
  -- the diagrams in the bent cube
  obtain ⟨D, hD, hDsum⟩ := exists_braidBend_diagrams (R := R) (n := n) v
  set c : Option (Equiv.Perm (Fin n)) → R := fun i => i.elim 1 fun σ =>
    -((-(((v ^ 2) ^ n : Rˣ) : R)) ^ n.choose 2 *
      (-(((v ^ 2) ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) with hcdef
  have hsum0 : ∀ E₀ : Diagram (horseBoundary (R := R) n v) (∅ : Boundary (VectorCat R n v)),
      (∀ g k : Fin n → Fin n, entry (E₀.presentedVal (VectorCat.isRibbon_twist v)
          (isCentred_horseBoundary n v) Boundary.isCentred_empty)
          (List.ofFn g ++ List.ofFn k) [] = vertexOut v g * vertexOut v k) →
      ∑ i, c i • ((fun i : Option (Equiv.Perm (Fin n)) => i.elim E₀ D) i).presentedVal
        (VectorCat.isRibbon_twist v) (isCentred_horseBoundary n v) Boundary.isCentred_empty =
        0 := by
    intro E₀ hE₀
    refine hom_ext_entry fun a b => ?_
    rw [← entryLinear_apply, ← entryLinear_apply, map_sum, map_zero]
    simp only [map_smul, entryLinear_apply, smul_eq_mul]
    have hY : strandCount (∅ : Boundary (VectorCat R n v)).evalObj.word = 0 := by
      rw [strandCount_evalObj (x := false) fun p hp => absurd hp (Set.notMem_empty p),
        show (∅ : Boundary (VectorCat R n v)).pointList = [] from
          List.eq_nil_iff_forall_not_mem.2 fun p hp =>
            absurd ((Boundary.mem_pointList _).1 hp) (Set.notMem_empty p)]
      rfl
    by_cases ha : a.length = n + n
    swap
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [entry_eq_zero_left _ (by rwa [strandCount_horseBoundary]), mul_zero]
    by_cases hb : b = []
    swap
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [entry_eq_zero_right _ _ (by rw [hY]; simpa using hb), mul_zero]
    subst hb
    obtain ⟨f, rfl⟩ : ∃ f : Fin (n + n) → Fin n, List.ofFn f = a :=
      ⟨_, (List.ofFn_congr ha a.get).symm.trans (List.ofFn_get a)⟩
    obtain ⟨⟨g, k⟩, rfl⟩ := (Fin.appendEquiv n n).surjective f
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, List.ofFn_fin_append]
    simp only [hcdef, Fintype.sum_option, Option.elim_none, Option.elim_some, one_mul, hE₀,
      neg_mul, Finset.sum_neg_distrib]
    rw [hDsum g k, add_neg_cancel]
  -- small sizes
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), (η ^ 2 / r) ^ 2 <
      min (twistScale / 8) (min flatScale (1 / 100)) := by
    refine eventually_nhdsWithin_of_eventually_nhds
      (Filter.Tendsto.eventually_lt_const ?_ (Continuous.tendsto (by fun_prop) 0))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact lt_min (div_pos twistScale_pos (by norm_num)) (lt_min flatScale_pos (by norm_num))
  set e := (Fintype.equivFin (Option (Equiv.Perm (Fin n)))).symm with hedef
  have hkey := sum_webVal_eq_zero_of_pictureInside v (fun j => c (e j))
    (W := fun j => W' (e j)) (isClosed_box r) hlev
    (fun i j => by rw [← image_standardBall_eq hcoord]; exact hagree _ _)
    (G := fun _ _ => (1, 0, 0)) (fun j => hframing (e j))
    (O := univ) isOpen_univ (fun _ _ _ _ => trivial) (fun _ _ _ _ => rfl)
    (fun j => hstraight (e j))
    (isSurfaceCube_horseCube hr hr' (U := openSquareOpens) subset_rfl)
    ((image_horseCube_Icc r).subset.trans (image_mono (horseSolid_subset_box hr)))
    (isCentred_horseBoundary n v) Boundary.isCentred_empty (fun j => F (e j))
    (fun j => hF (e j)) ?_
  swap
  · filter_upwards [hsmall, self_mem_nhdsWithin] with η hη (hη0 : 0 < η)
    simp only [lt_min_iff] at hη
    obtain ⟨hη1, hη2, hη3⟩ := hη
    have he0 : 0 < η ^ 2 / r := by positivity
    have he1 : η ^ 2 / r ≤ 1 / 10 := by nlinarith
    have hη1' : 8 * (η ^ 2 / r) ^ 2 ≤ twistScale := by linarith
    obtain ⟨E₀, hE₀s, hE₀c, hE₀e⟩ :=
      exists_sinkSource_diagram (R := R) (n := n) v (by omega) he0 hη2.le
    have hsq : ∀ b : Bool, (horseCubeMap r ∘ unitSquare.domRestrict fun q =>
          horseCoord flatProfile 0 0 (pairSquare b (η ^ 2 / r) q)) =
        unitSquare.domRestrict (rayPlaque (boxPoint r (pairCentre b) 0) η) ∧
        ∀ q : unitSquare, rayPlaque (boxPoint r (pairCentre b) 0) η q.1 ∈ horseSolid r := by
      intro b
      have := fun q : unitSquare => horseCubeMap_sinkSourceSquare hr he1 b q.2
      refine ⟨funext fun q => (this q).1, fun q => ?_⟩
      have h := (this q).2
      rwa [(this q).1] at h
    have h00 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
    have hin : ∀ i, (F i η).toSurface.inside (horseCube r '' Icc 0 1) =
        ((fun i : Option (Equiv.Perm (Fin n)) => i.elim E₀ D) i).figure.push (horseCube r) := by
      intro i
      rw [image_horseCube_Icc, inside_toSurface_image, push_horseCube]
      refine congrArg Figure.toSurface ?_
      cases i with
      | none =>
        refine Prod.ext ?_ ?_
        · show _ = _ '' E₀.strandFigure
          rw [hE₀s]
          refine Eq.trans ?_ (map_sinkSourceEdges v hr hη0 hη1').symm
          ext z
          constructor
          · rintro ⟨⟨w, ⟨hw, hc⟩, rfl⟩, hs⟩
            exact ⟨w, ⟨hw, hc, hs⟩, rfl⟩
          · rintro ⟨w, ⟨hw, hc, hs⟩, rfl⟩
            exact ⟨⟨w, ⟨hw, hc⟩, rfl⟩, hs⟩
        · show _ = _ '' E₀.couponFigure
          rw [hE₀c, ← range_comp]
          refine Set.Subset.antisymm ?_ ?_
          · rintro w ⟨⟨b, rfl⟩, -⟩
            exact ⟨b, Prod.ext (hsq b).1 (congrArg (fun k => Arrow.mk
              ((listPowIso n v k n).hom ≫ vertexColour (R := R) v k)) (Bool.not_not b).symm)⟩
          · rintro _ ⟨b, rfl⟩
            refine ⟨⟨b, Prod.ext (hsq b).1.symm (congrArg (fun k => Arrow.mk
              ((listPowIso n v k n).hom ≫ vertexColour (R := R) v k)) (Bool.not_not b))⟩,
              rayPlaque (boxPoint r (pairCentre b) 0) η (0, 0), ?_, (hsq b).2 ⟨_, h00⟩⟩
            exact ⟨⟨_, h00⟩, congrFun (hsq b).1 ⟨_, h00⟩⟩
      | some σ =>
        refine Prod.ext ?_ ?_
        · show _ = _ '' (D σ).strandFigure
          rw [(hD σ).1, map_braidEdges v hr σ]
          ext z
          constructor
          · rintro ⟨⟨w, hw, rfl⟩, hs⟩
            exact ⟨w, ⟨hw, hs⟩, rfl⟩
          · rintro ⟨w, ⟨hw, hs⟩, rfl⟩
            exact ⟨⟨w, hw, rfl⟩, hs⟩
        · show _ = _ '' (D σ).couponFigure
          rw [(hD σ).2, image_empty]
          exact eq_empty_iff_forall_notMem.2 fun w hw => hw.1
    have hout : ∀ i, (F i η).toSurface.outside (horseCube r '' Icc 0 1) = Figure.toSurface
        ((fun z => (z.1, z.2.1, z.2.2, (colour v : VectorCat R n v))) '' armFrames n r, ∅) := by
      intro i
      rw [image_horseCube_Icc, outside_toSurface_image]
      refine congrArg Figure.toSurface ?_
      cases i with
      | none =>
        refine Prod.ext ?_ ?_
        · rw [← pairFrames_diff_horse hr hη1']
          ext z
          constructor
          · rintro ⟨⟨w, ⟨hw, hc⟩, rfl⟩, hs⟩
            exact ⟨w, ⟨hw, hc, hs⟩, rfl⟩
          · rintro ⟨w, ⟨hw, hc, hs⟩, rfl⟩
            exact ⟨⟨w, ⟨hw, hc⟩, rfl⟩, hs⟩
        · refine eq_empty_iff_forall_notMem.2 ?_
          rintro w ⟨⟨b, rfl⟩, hdis⟩
          exact disjoint_left.1 hdis ⟨⟨_, h00⟩, rfl⟩ ((hsq b).2 ⟨_, h00⟩)
      | some σ =>
        refine Prod.ext ?_ (eq_empty_iff_forall_notMem.2 fun w hw => hw.1)
        rw [← braidFrames_diff_horse hr.ne' σ]
        ext z
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hs⟩
          exact ⟨w, ⟨hw, hs⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hs⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, hs⟩
    exact ⟨fun j => (fun i : Option (Equiv.Perm (Fin n)) => i.elim E₀ D) (e j),
      fun j => hin (e j), fun i j => (hout (e i)).trans (hout (e j)).symm,
      (e.sum_comp fun i => c i • ((fun i : Option (Equiv.Perm (Fin n)) => i.elim E₀ D) i
        ).presentedVal (VectorCat.isRibbon_twist v) (isCentred_horseBoundary n v)
        Boundary.isCentred_empty).trans (hsum0 E₀ hE₀e)⟩
  rw [e.sum_comp fun i => c i * webVal v (W' i)] at hkey
  simp only [hcdef, Fintype.sum_option, Option.elim_none, Option.elim_some, one_mul, neg_mul,
    Finset.sum_neg_distrib, ← fun i => webVal_eq_of_isotopic v hn (hiso i)] at hkey
  rw [sub_eq_add_neg]
  exact hkey

end Skein.SLnCounit

end
