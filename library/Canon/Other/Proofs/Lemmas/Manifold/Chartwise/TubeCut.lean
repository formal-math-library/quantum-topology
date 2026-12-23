import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneDiscs
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneLevel
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSphere
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Shell
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelPlane
import Canon.Other.Proofs.Lemmas.Analysis.MorseSard

/-!
# Cutting a sphere in the tube of an edge

A tube disc of an edge is a smooth family of discs in its tube, with rims above a height `c`,
which separate the two ends of the tube below that height. A level sphere below height `c` is
made vertical over one regular level of the family, where it is over finitely many circles.

## Main definitions

* `Canon.GraphThickening.IsTubeDisc`
* `Canon.GraphThickening.TubeCut`, with `IsVertical` and `Separates`

## Main results

* `Canon.GraphThickening.IsTubeDisc.exists_tubeCut`
-/

noncomputable section

open Set Metric Filter Function Topology MeasureTheory
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

namespace GraphThickening

/-- A smooth product of a disc and an interval in a tube, with the rims above height `c`, every
level of which separates the two ends of the tube below that height. -/
structure IsTubeDisc (T : GraphThickening N) (i : Fin T.edgeCount) (c : ℝ)
    (ι : OpenPartialHomeomorph (ℂ × ℝ) N) (δ : ℝ) : Prop where
  /-- It is smooth. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι ι.source
  /-- So is its inverse. -/
  smooth_symm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ ι.symm ι.target
  source_eq : ι.source = ball 0 2 ×ˢ Ioo (-1) 1
  target_subset : ι.target ⊆ (T.tube i).target
  /-- The rims are high. -/
  lt_height : ∀ p ∈ ι.source, 1 ≤ ‖p.1‖ → c < T.height (ι p)
  pos : 0 < δ
  lt_half : δ < 1 / 2
  /-- Each level separates the ends below height `c`. -/
  separates : ∀ a ∈ Ioo (-1 : ℝ) 1, ∀ W : Set N, IsPreconnected W →
    W ⊆ (T.tube i).target ∩ T.height ⁻¹' Iio c → Disjoint W (ι '' closedBall 0 1 ×ˢ {a}) →
    ∀ x ∈ W, T.progress i x ≤ δ → ∀ y ∈ W, T.progress i y < 1 - δ

/-- A coordinate box in the middle of a tube with finitely many disjoint circles in its disc. -/
structure TubeCut (T : GraphThickening N) (i : Fin T.edgeCount) where
  /-- The box. -/
  chart : OpenPartialHomeomorph (ℂ × ℝ) N
  smooth : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ chart chart.source
  smooth_symm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ chart.symm chart.target
  /-- Its half height. -/
  width : ℝ
  width_pos : 0 < width
  box_subset : closedBall 0 1 ×ˢ Icc (-width) width ⊆ chart.source
  target_subset : chart.target ⊆ (T.tube i).target
  /-- The number of circles. -/
  numCircles : ℕ
  /-- The circles, as images of the unit circle. -/
  circle : Fin numCircles → ℂ ≃ₘ[ℝ] ℂ
  disjoint_circle : Pairwise (Disjoint on fun j => circle j '' sphere 0 1)
  circle_subset : ∀ j, circle j '' closedBall 0 1 ⊆ ball 0 1
  /-- The width of the two ends of the tube. -/
  margin : ℝ
  margin_pos : 0 < margin
  margin_lt : margin < 1 / 2
  progress_mem : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-width) width,
    T.progress i (chart p) ∈ Ioo margin (1 - margin)

namespace TubeCut

variable {T : GraphThickening N} {i : Fin T.edgeCount}

/-- The set is vertical over the circles in `J` up to height `w`. -/
def IsVertical (C : TubeCut T i) (Z : Set N) (J : Finset (Fin C.numCircles)) (w : ℝ) : Prop :=
  0 < w ∧ w ≤ C.width ∧ ∀ x ∈ closedBall (0 : ℂ) 1, ∀ z ∈ Icc (-w) w,
    C.chart (x, z) ∈ Z ↔ ∃ j ∈ J, x ∈ C.circle j '' sphere 0 1

/-- No connected part of the set in the tube off the disc reaches both ends of the tube. -/
def Separates (C : TubeCut T i) (Z : Set N) : Prop :=
  ∀ W : Set N, IsPreconnected W → W ⊆ Z ∩ (T.tube i).target →
    Disjoint W (C.chart '' closedBall 0 1 ×ˢ {0}) →
    ∀ x ∈ W, T.progress i x ≤ C.margin → ∀ y ∈ W, T.progress i y < 1 - C.margin

end TubeCut

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

omit [T2Space N] in
/-- Almost every level of a box is regular on a compact regular zero set. -/
theorem exists_regularLevel {Z U : Set N} {f : N → ℝ} (hZc : IsCompact Z) (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U)
    (hr : ∀ x ∈ U, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hZ : Z = {x | x ∈ U ∧ f x = 0})
    {ι : OpenPartialHomeomorph (ℂ × ℝ) N} (hι : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι ι.source)
    (hι' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ ι.symm ι.target) :
    ∃ a ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ∀ p ∈ ι.source, ι p ∈ Z → p.2 = a →
      ∃ b : ℂ, fderiv ℝ (f ∘ ι) p (b, 0) ≠ 0 := by
  have hcoord : ∀ x ∈ Z, ∃ ψ : OpenPartialHomeomorph N (ℂ × ℝ), x ∈ ψ.source ∧ ψ.source ⊆ U ∧
      (∀ y ∈ ψ.source, (ψ y).2 = f y) ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ψ.symm ψ.target := fun x hx => by
    rw [hZ] at hx
    obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ) := by
      by_contra! h
      exact hr x hx.1 hx.2 (ContinuousLinearMap.ext h)
    exact Chartwise.exists_levelCoordinates hU hf hx.1 hv
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by norm_num, fun p _ hpZ => absurd hpZ (notMem_empty _)⟩
  have : Nonempty (OpenPartialHomeomorph N (ℂ × ℝ)) := (hcoord x₀ hx₀).nonempty
  choose! ψ hψx hψU hψf hψ hψ' using hcoord
  obtain ⟨t, htZ, htfin, hcov⟩ := hZc.elim_finite_subcover_image
    (b := Z) (c := fun x => (ψ x).source) (fun x _ => (ψ x).open_source)
    fun x hx => mem_iUnion₂.2 ⟨x, hx, hψx x hx⟩
  let c : N → ℂ → ℂ × ℝ := fun x w => ι.symm ((ψ x).symm (w, 0))
  let O : N → Set ℂ := fun x => (fun w => ((w, 0) : ℂ × ℝ)) ⁻¹'
    ((ψ x).target ∩ (ψ x).symm ⁻¹' ι.target)
  have hO : ∀ x, IsOpen (O x) := fun x =>
    ((ψ x).isOpen_inter_preimage_symm ι.open_target).preimage (by fun_prop)
  have hc : ∀ x ∈ Z, ContDiffOn ℝ ∞ (c x) (O x) := fun x hx => contMDiffOn_iff_contDiffOn.1
    (hι'.comp ((hψ' x hx).comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
      fun w hw => hw.1) fun w hw => hw.2)
  set C : Set ℝ := ⋃ x ∈ t, (fun w => (c x w).2) '' {w ∈ O x | fderiv ℝ (fun w => (c x w).2) w = 0}
  have hC : volume C = 0 := (measure_biUnion_null_iff htfin.countable).2 fun x hx =>
    volume_image_critical_eq_zero (hO x) (contDiff_snd.comp_contDiffOn (hc x (htZ hx)))
  obtain ⟨a, ha, haC⟩ : ∃ a ∈ Ioo (-1 / 2 : ℝ) (1 / 2), a ∉ C := by
    by_contra! h
    have h1 : volume (Ioo (-1 / 2 : ℝ) (1 / 2)) ≤ 0 := hC ▸ measure_mono h
    rw [Real.volume_Ioo] at h1
    norm_num at h1
  refine ⟨a, ha, fun p hp hpZ hpa => ?_⟩
  by_contra! hcrit
  obtain ⟨x, hxt, hxp⟩ := mem_iUnion₂.1 (hcov hpZ)
  have hxZ := htZ hxt
  have hpU : ι p ∈ U := hψU x hxZ hxp
  have hp0 : f (ι p) = 0 := (hZ.subset hpZ).2
  set g : ℂ × ℝ → ℝ := f ∘ ι
  set w₀ := (ψ x (ι p)).1
  have hw₀ : ((w₀, 0) : ℂ × ℝ) = ψ x (ι p) :=
    Prod.ext rfl (((hψf x hxZ _ hxp).trans hp0).symm)
  have hwO : w₀ ∈ O x := by
    change ((w₀, 0) : ℂ × ℝ) ∈ (ψ x).target ∩ (ψ x).symm ⁻¹' ι.target
    rw [hw₀]
    refine ⟨(ψ x).map_source hxp, ?_⟩
    rw [mem_preimage, (ψ x).left_inv hxp]
    exact ι.map_source hp
  have hcw : c x w₀ = p := by
    change ι.symm ((ψ x).symm (w₀, 0)) = p
    rw [hw₀, (ψ x).left_inv hxp, ι.left_inv hp]
  have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (ι p) :=
    (hf.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp)
  have hgf : HasFDerivAt g (fderiv ℝ g p) p :=
    (mdifferentiableAt_iff_differentiableAt.1 (hgd.comp p
      ((hι.contMDiffAt (ι.open_source.mem_nhds hp)).mdifferentiableAt (by simp)))).hasFDerivAt
  have hvert : fderiv ℝ g p (0, 1) ≠ 0 := fun h0 => by
    have hne := mfderiv_comp_ne_zero hι hι' hp (EventuallyEq.refl _ g) hgd (hr _ hpU hp0)
    rw [mfderiv_eq_fderiv] at hne
    refine hne (ContinuousLinearMap.ext fun v => ?_)
    have e : v = (v.1, 0) + v.2 • ((0 : ℂ), (1 : ℝ)) := by simp
    change fderiv ℝ g p v = 0
    rw [e, map_add, map_smul, hcrit, h0]
    simp
  have hcd := (((hc x hxZ).contDiffAt ((hO x).mem_nhds hwO)).differentiableAt
    (by simp)).hasFDerivAt
  refine haC (mem_iUnion₂.2 ⟨x, hxt, w₀, ⟨hwO, ?_⟩, by change (c x w₀).2 = a; rw [hcw, hpa]⟩)
  have hcd2 : HasFDerivAt (fun w => (c x w).2)
      ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (fderiv ℝ (c x) w₀)) w₀ :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp w₀ hcd
  rw [hcd2.fderiv]
  have hzero : HasFDerivAt (g ∘ c x) (0 : ℂ →L[ℝ] ℝ) w₀ := by
    refine (hasFDerivAt_const (0 : ℝ) w₀).congr_of_eventuallyEq ?_
    filter_upwards [(hO x).mem_nhds hwO] with w hw
    change f (ι (c x w)) = 0
    simp only [c, ι.right_inv hw.2]
    rw [← hψf x hxZ _ ((ψ x).map_target hw.1), (ψ x).right_inv hw.1]
  have hchain := ((hcw.symm ▸ hgf : HasFDerivAt g (fderiv ℝ g p) (c x w₀)).comp w₀ hcd).unique hzero
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : fderiv ℝ g p (fderiv ℝ (c x) w₀ v) = 0 := DFunLike.congr_fun hchain v
  set u := fderiv ℝ (c x) w₀ v
  have e : u = (u.1, 0) + u.2 • ((0 : ℂ), (1 : ℝ)) := by simp
  rw [e, map_add, map_smul, hcrit, zero_add, smul_eq_mul] at hv
  exact (mul_eq_zero.1 hv).resolve_right hvert

/-- A level sphere below height `c` is made vertical over one level of a tube disc. -/
theorem IsTubeDisc.exists_tubeCut {T : GraphThickening N} {i : Fin T.edgeCount} {c δ : ℝ}
    {ι : OpenPartialHomeomorph (ℂ × ℝ) N} (hD : T.IsTubeDisc i c ι δ) {Z : Set N}
    (hZ : IsLevelSphere Z) (hZc : ∀ x ∈ Z, T.height x < c) :
    ∃ (C : TubeCut T i) (w : ℝ), C.IsVertical Z Finset.univ w ∧ C.Separates Z := by
  have hZk := hZ.isCompact
  obtain ⟨-, U, f, hU, hf, hr, hZe⟩ := hZ
  obtain ⟨a, ha, hreg⟩ := exists_regularLevel hZk hU hf hr hZe hD.smooth hD.smooth_symm
  have hsrc : ∀ {p : ℂ × ℝ}, p ∈ ι.source ↔ ‖p.1‖ < 2 ∧ p.2 ∈ Ioo (-1 : ℝ) 1 := fun {p} => by
    rw [hD.source_eq]; simp [mem_prod]
  have hfar : ∀ p ∈ ι.source, ι p ∈ Z → ‖p.1‖ < 1 := fun p hp hpZ =>
    not_le.1 fun h => (hD.lt_height p hp h).not_gt (hZc _ hpZ)
  -- the sphere read in the box
  set S : Set (ℂ × ℝ) := {p | p ∈ ι.source ∧ ι p ∈ Z}
  have hg : ContDiffOn ℝ ∞ (f ∘ ι) (ι.source ∩ ι ⁻¹' U) := contMDiffOn_iff_contDiffOn.1
    (hf.comp (hD.smooth.mono inter_subset_left) fun p hp => hp.2)
  let u : Alexander.DefiningFunction S :=
    { toFun := f ∘ ι
      dom := ι.source ∩ ι ⁻¹' U
      isOpen_dom := ι.isOpen_inter_preimage hU
      subset_dom := fun p hp => ⟨hp.1, (hZe.subset hp.2).1⟩
      contDiffOn := hg
      mem_iff := fun p hp => ⟨fun h => (hZe.subset h.2).2, fun h => ⟨hp.1, hZe ▸ ⟨hp.2, h⟩⟩⟩
      fderiv_ne_zero := fun p hp h0 => by
        have hpU := (hZe.subset hp.2).1
        have := mfderiv_comp_ne_zero hD.smooth hD.smooth_symm hp.1
          (EventuallyEq.refl (𝓝 p) (f ∘ ι))
          ((hf.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp))
          (hr _ hpU (hZe.subset hp.2).2)
        rw [mfderiv_eq_fderiv] at this
        exact this h0 }
  have hband : IsCompact (S ∩ Prod.snd ⁻¹' Icc (a - 1 / 4) (a + 1 / 4)) := by
    have hB : closedBall (0 : ℂ) 1 ×ˢ Icc (a - 1 / 4) (a + 1 / 4) ⊆ ι.source := fun p hp =>
      hsrc.2 ⟨by linarith [mem_closedBall_zero_iff.1 hp.1], by linarith [hp.2.1, ha.1],
        by linarith [hp.2.2, ha.2]⟩
    have e : S ∩ Prod.snd ⁻¹' Icc (a - 1 / 4) (a + 1 / 4) =
        closedBall (0 : ℂ) 1 ×ˢ Icc (a - 1 / 4) (a + 1 / 4) ∩ ι ⁻¹' Z := by
      ext p
      exact ⟨fun h => ⟨⟨mem_closedBall_zero_iff.2 (hfar p h.1.1 h.1.2).le, h.2⟩, h.1.2⟩,
        fun h => ⟨⟨hB h.1, h.2⟩, h.1.2⟩⟩
    rw [e]
    exact ((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset
      ((ι.continuousOn.mono hB).preimage_isClosed_of_isClosed
        (isClosed_closedBall.prod isClosed_Icc) hZk.isClosed) inter_subset_left
  obtain ⟨L, δ', hδ', -, hLfix, hLS⟩ := u.exists_straighten {a}
    (fun b hb => ⟨1 / 4, by norm_num, (Finset.mem_singleton.1 hb).symm ▸ hband⟩)
    fun p hp hpa hcrit => by
      obtain ⟨b, hb⟩ := hreg p hp.1 hp.2 (Finset.mem_singleton.1 hpa)
      exact hb (hcrit b)
  -- the circles of the level
  set K : Set ℂ := {x | (x, a) ∈ S}
  have hsrca : ∀ x : ℂ, ‖x‖ ≤ 1 → (x, a) ∈ ι.source := fun x hx =>
    hsrc.2 ⟨by change ‖x‖ < 2; linarith, by linarith [ha.1], by linarith [ha.2]⟩
  have hKball : K ⊆ ball 0 1 := fun x hx => mem_ball_zero_iff.2 (hfar _ hx.1 hx.2)
  have hK : IsCompact K := by
    have e : K = Prod.fst '' ((S ∩ Prod.snd ⁻¹' Icc (a - 1 / 4) (a + 1 / 4)) ∩
        Prod.snd ⁻¹' {a}) := by
      ext x
      exact ⟨fun hx => ⟨(x, a), ⟨⟨hx, (by constructor <;> linarith)⟩, rfl⟩, rfl⟩,
        fun ⟨p, ⟨⟨hp, _⟩, hpa⟩, e⟩ => show (x, a) ∈ S by
          rwa [show ((x, a) : ℂ × ℝ) = p from Prod.ext e.symm (show p.2 = a from hpa).symm]⟩
    rw [e]
    exact (hband.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst
  have hcont : Continuous fun x : ℂ => ((x, a) : ℂ × ℝ) := by fun_prop
  obtain ⟨n, φ, hφd, hφK⟩ := Alexander.exists_circles (h := fun x => (f ∘ ι) (x, a))
    (N := (fun x => ((x, a) : ℂ × ℝ)) ⁻¹' u.dom) (u.isOpen_dom.preimage hcont) hK
    (fun x hx => u.subset_dom hx)
    (hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx => hx)
    (fun x hx => u.mem_iff _ hx) fun x hx h0 => by
      obtain ⟨b, hb⟩ := hreg _ hx.1 hx.2 rfl
      refine hb ?_
      have h2 : HasFDerivAt (f ∘ ι) (fderiv ℝ (f ∘ ι) (x, a)) ((fun y : ℂ => (y, a)) x) :=
        ((u.contDiffAt (u.subset_dom hx)).differentiableAt (by simp)).hasFDerivAt
      have h1 : HasFDerivAt (fun y => (f ∘ ι) (y, a))
          ((fderiv ℝ (f ∘ ι) (x, a)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) x := by
        have h3 : HasFDerivAt (fun y : ℂ => (y, a)) (ContinuousLinearMap.inl ℝ ℂ ℝ) x :=
          (hasFDerivAt_id x).prodMk (hasFDerivAt_const a x)
        exact h2.comp x h3
      rw [h1.fderiv] at h0
      exact DFunLike.congr_fun h0 b
  -- the box
  let τ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    ⟨⟨fun p => (p.1, p.2 + a), fun p => (p.1, p.2 - a), fun p => by simp, fun p => by simp⟩,
      (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff,
      (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff⟩
  let σ := τ.trans L.symm
  have hσ0 : ∀ x, σ (x, 0) = (x, a) := fun x => by
    change L.symm (x, 0 + a) = (x, a)
    rw [zero_add]
    conv_lhs => rw [← hLfix a (Finset.mem_singleton_self a) x]
    exact L.symm_apply_apply _
  let κ : OpenPartialHomeomorph (ℂ × ℝ) N := σ.toHomeomorph.toOpenPartialHomeomorph.trans ι
  have hκs : ∀ p, p ∈ κ.source ↔ σ p ∈ ι.source := fun p =>
    ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hκt : κ.target ⊆ (T.tube i).target := fun y hy => hD.target_subset hy.1
  have hD0 : κ '' closedBall 0 1 ×ˢ {0} = ι '' closedBall 0 1 ×ˢ {a} := by
    ext y
    constructor
    · rintro ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
      obtain rfl : z = 0 := hz
      exact ⟨(x, a), ⟨hx, rfl⟩, congrArg ι (hσ0 x).symm⟩
    · rintro ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
      obtain rfl : z = a := hz
      exact ⟨(x, 0), ⟨hx, rfl⟩, congrArg ι (hσ0 x)⟩
  -- a height of the box inside the source, where the progress stays away from the ends
  have hBc : IsCompact (closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ)) :=
    (isCompact_closedBall _ _).prod isCompact_singleton
  obtain ⟨η, hη, hηs⟩ := hBc.exists_cthickening_subset_open κ.open_source fun p hp => by
    obtain ⟨hx, hz⟩ := hp
    exact (hκs _).2 (by
      rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl hz, hσ0]
      exact hsrca _ (mem_closedBall_zero_iff.1 hx))
  set w := min η δ'
  have hw : 0 < w := lt_min hη hδ'
  have hbox : closedBall (0 : ℂ) 1 ×ˢ Icc (-w) w ⊆ κ.source := fun p hp => hηs <|
    mem_cthickening_of_dist_le p (p.1, 0) η _ ⟨hp.1, rfl⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero, abs_le]
      exact ⟨by linarith [hp.2.1, min_le_left η δ'], by linarith [hp.2.2, min_le_left η δ']⟩)
  set B := closedBall (0 : ℂ) 1 ×ˢ Icc (-w) w
  have hBt : ∀ p ∈ B, κ p ∈ (T.tube i).target := fun p hp => hκt (κ.map_source (hbox hp))
  have hprog : ContinuousOn (fun p => T.progress i (κ p)) B :=
    (T.continuousOn_progress i).comp (κ.continuousOn.mono hbox)
      fun p hp => Or.inl (T.target_subset_star i (hBt p hp)).1
  have hBk : IsCompact B := (isCompact_closedBall _ _).prod isCompact_Icc
  have hBne : B.Nonempty := ⟨(0, 0), mem_closedBall_self zero_le_one, by linarith, hw.le⟩
  obtain ⟨p₁, hp₁, hmin⟩ := hBk.exists_isMinOn hBne hprog
  obtain ⟨p₂, hp₂, hmax⟩ := hBk.exists_isMaxOn hBne hprog
  set m := min δ (min (T.progress i (κ p₁)) (1 - T.progress i (κ p₂))) / 2
  have h1 := (T.progress_mem_Ioo (hBt p₁ hp₁)).1
  have h2 := (T.progress_mem_Ioo (hBt p₂ hp₂)).2
  have hm : 0 < m := half_pos (lt_min hD.pos (lt_min h1 (by linarith)))
  have hmle : m ≤ δ / 2 ∧ m ≤ T.progress i (κ p₁) / 2 ∧ m ≤ (1 - T.progress i (κ p₂)) / 2 := by
    have := min_le_left δ (min (T.progress i (κ p₁)) (1 - T.progress i (κ p₂)))
    have := min_le_right δ (min (T.progress i (κ p₁)) (1 - T.progress i (κ p₂)))
    have := min_le_left (T.progress i (κ p₁)) (1 - T.progress i (κ p₂))
    have := min_le_right (T.progress i (κ p₁)) (1 - T.progress i (κ p₂))
    exact ⟨by simp only [m]; linarith, by simp only [m]; linarith, by simp only [m]; linarith⟩
  refine ⟨{
    chart := κ
    smooth := (hD.smooth.comp σ.contDiff.contMDiff.contMDiffOn fun p hp => hp.2).congr
      fun p _ => rfl
    smooth_symm := (σ.symm.contDiff.contMDiff.comp_contMDiffOn
      (hD.smooth_symm.mono fun y hy => hy.1)).congr fun p _ => rfl
    width := w
    width_pos := hw
    box_subset := hbox
    target_subset := hκt
    numCircles := n
    circle := φ
    disjoint_circle := hφd
    circle_subset := fun j => by
      have h : φ j '' sphere 0 1 ⊆ (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞) '' ball 0 1 := by
        simp only [Diffeomorph.coe_refl, image_id]
        exact (subset_iUnion (fun j => φ j '' sphere 0 1) j).trans (hφK.trans_subset hKball)
      simpa using Alexander.closedDisc_subset_disc h
    margin := m
    margin_pos := hm
    margin_lt := by linarith [hD.lt_half]
    progress_mem := fun p hp => ⟨by
        have : T.progress i (κ p₁) ≤ T.progress i (κ p) := hmin hp
        linarith, by
        have : T.progress i (κ p) ≤ T.progress i (κ p₂) := hmax hp
        linarith⟩ }, w, ⟨hw, le_rfl, fun x hx z hz => ?_⟩, ?_⟩
  · have hp : (x, z) ∈ B := ⟨hx, hz⟩
    have hzabs : |(z + a) - a| ≤ δ' := by
      rw [add_sub_cancel_right, abs_le]
      exact ⟨by linarith [hz.1, min_le_right η δ'], by linarith [hz.2, min_le_right η δ']⟩
    have hσs : σ (x, z) ∈ ι.source := (hκs _).1 (hbox hp)
    have h3 := hLS a (Finset.mem_singleton_self a) x (z + a) hzabs
    have h4 : κ (x, z) ∈ Z ↔ L.symm (x, z + a) ∈ S :=
      ⟨fun h => ⟨hσs, h⟩, fun h => h.2⟩
    rw [h4]
    constructor
    · intro h
      have hxK : x ∈ K := h3.1 ⟨_, h, L.apply_symm_apply _⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hφK.superset hxK)
      exact ⟨j, Finset.mem_univ _, hj⟩
    · rintro ⟨j, -, hj⟩
      have hxK : x ∈ K := hφK.subset (mem_iUnion.2 ⟨j, hj⟩)
      obtain ⟨p, hp, hpe⟩ := h3.2 hxK
      rw [← hpe, L.symm_apply_apply]
      exact hp
  · intro W hW hWs hWD x hx hxm y hy
    exact (hD.separates a ⟨by linarith [ha.1], by linarith [ha.2]⟩ W hW
      (fun q hq => ⟨(hWs hq).2, hZc q (hWs hq).1⟩) (hD0 ▸ hWD) x hx
      (by linarith [hxm, hmle.1, hD.pos]) y hy).trans_le (by linarith [hmle.1, hD.pos])

end GraphThickening

end Canon

end
