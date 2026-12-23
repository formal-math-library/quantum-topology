import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleCrossing
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SliceMaps
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Flip
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc

/-!
# The legs and the tube of a saddle as slices

In a chart at a saddle of index one, made to agree with the orientation on the negative leg, the
negative leg is a slice for the standard orientation of three-space, so is the tube on the
punctured unit ball, and the positive leg is one for the opposite orientation.

## Main results

* `Canon.IsSaddleBox.isFlowSlice_negLeg`, `Canon.IsSaddleBox.isFlowSlice_tube`,
  `Canon.IsSaddleBox.isFlowSlice_posLeg`;
* `Canon.exists_isSaddleBox`.
-/

noncomputable section

open Module Set Filter Function Metric Bundle TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon

open SaddleTube

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {oX : ManifoldOrientation (𝓡 4) X}
  {f : X → ℝ} {v : X → EuclideanSpace ℝ (Fin 4)} {p : X}
  {χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))} {r δ ε : ℝ}

omit [IsManifold (𝓡 4) ∞ X] in
/-- A map read in a linear chart is transverse to the field when it is transverse to the linear
field. -/
theorem IsLinearChart.linearIndependent_symm_comp {i : ℕ} (hc : IsLinearChart v p i χ)
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)} {y : EuclideanSpace ℝ (Fin 3)}
    (hG : DifferentiableAt ℝ G y) (hy : G y ∈ χ.target)
    (hne : (WithLp.toLp 2 fun l => morseSign i l * G y l : EuclideanSpace ℝ (Fin 4)) ≠ 0)
    (htr : ∀ (w : EuclideanSpace ℝ (Fin 3)) (a : ℝ), fderiv ℝ G y w =
      a • (WithLp.toLp 2 fun l => morseSign i l * G y l : EuclideanSpace ℝ (Fin 4)) → w = 0) :
    LinearIndependent ℝ (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin 4))
      (fun l => differential (𝓡 3) (𝓡 4) (χ.symm ∘ G) y (EuclideanSpace.single l 1))
      (-v ((χ.symm ∘ G) y)) : Fin 4 → EuclideanSpace ℝ (Fin 4)) := by
  set z := G y
  set u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun l => morseSign i l * z l
  have hx : χ.symm z ∈ χ.source := χ.map_target hy
  let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    differential (𝓡 4) (𝓡 4) χ.symm z
  have hv : v (χ.symm z) = D u := by
    have e : u = differential (𝓡 4) (𝓡 4) χ (χ.symm z) (v (χ.symm z)) := by
      refine PiLp.ext fun l => ?_
      show morseSign i l * z l = _
      rw [hc.differential_apply _ hx l, χ.right_inv hy]
    have h3 := DFunLike.congr_fun (hc.mdifferentiable.symm_comp_deriv hx) (v (χ.symm z))
    rw [χ.right_inv hy] at h3
    rw [e]
    exact h3.symm
  have hinj : Injective D := hc.mdifferentiable.symm.mfderiv_injective hy
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fderiv ℝ G y
  let base : Fin 4 → EuclideanSpace ℝ (Fin 4) := Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin 4))
    (fun l => A (EuclideanSpace.single l 1)) (-u)
  have hbase : LinearIndependent ℝ base := by
    refine Fintype.linearIndependent_iff.2 fun c hsum => ?_
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [base, Fin.snoc_castSucc, Fin.snoc_last] at hsum
    set w : EuclideanSpace ℝ (Fin 3) := ∑ l, c l.castSucc • EuclideanSpace.single l 1 with hw
    have hw0 : w = 0 := htr w (c (Fin.last 3)) (by
      show A w = _
      rw [hw, map_sum]
      simp only [map_smul]
      rw [smul_neg, ← sub_eq_add_neg, sub_eq_zero] at hsum
      exact hsum)
    have hc3 : ∀ l, c (Fin.castSucc l) = 0 := fun l => by
      simpa [hw, Finset.sum_apply, Pi.single_apply] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z l) hw0
    intro k
    refine Fin.lastCases ?_ (fun l => hc3 l) k
    simp only [hc3, zero_smul, Finset.sum_const_zero, zero_add, smul_neg, neg_eq_zero,
      smul_eq_zero] at hsum
    exact hsum.resolve_right hne
  have hD : ∀ k, (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin 4))
      (fun l => differential (𝓡 3) (𝓡 4) (χ.symm ∘ G) y (EuclideanSpace.single l 1))
      (-v ((χ.symm ∘ G) y)) : Fin 4 → EuclideanSpace ℝ (Fin 4)) k = D (base k) := fun k => by
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simp only [base, Fin.snoc_last, comp_apply, map_neg]
      exact congrArg Neg.neg hv
    · simp only [base, Fin.snoc_castSucc]
      show mfderiv (𝓡 3) (𝓡 4) (χ.symm ∘ G) y _ = _
      rw [mfderiv_comp y (hc.mdifferentiable.mdifferentiableAt_symm hy)
        hG.mdifferentiableAt, mfderiv_eq_fderiv]
      rfl
  rw [funext hD]
  exact hbase.map' D.toLinearMap (LinearMap.ker_eq_bot.2 hinj)

namespace IsSaddleBox

variable (hb : IsSaddleBox f v p χ r δ ε)
include hb

omit hb [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] in
/-- The linear field at a point of the cube off the origin does not vanish. -/
theorem field_point_ne_zero {x : ℝ} {y : EuclideanSpace ℝ (Fin 3)} (h : x ≠ 0 ∨ y ≠ 0) :
    (WithLp.toLp 2 fun l => morseSign 1 l * point x y l : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  rw [morseSign_mul_point]
  intro e
  have : point (-x) y = point 0 0 := e.trans
    (PiLp.ext fun l => Fin.cases rfl (fun _ => rfl) l)
  obtain ⟨h1, h2⟩ := point_inj.1 this
  exact h.elim (fun hx => hx (neg_eq_zero.1 h1)) fun hy => hy h2

omit [IsManifold (𝓡 4) ∞ X] in
/-- The legs are transverse to the field. -/
theorem linearIndependent_leg {s : ℝ} (hs : s = 1 ∨ s = -1) (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)) :
    LinearIndependent ℝ (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin 4))
      (fun l => differential (𝓡 3) (𝓡 4) (saddleLeg χ δ ε s ∘ L) w (EuclideanSpace.single l 1))
      (-v (saddleLeg χ δ ε s (L w))) : Fin 4 → EuclideanSpace ℝ (Fin 4)) := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : DifferentiableAt ℝ (squeezed ε ∘ L) w :=
    ((contDiff_squeezed hb.ε_pos).differentiable (by simp) _).comp w L.differentiableAt
  have hcap := (contDiff_cap hb.δ_pos s).differentiable (by simp) (squeezed ε (L w))
  refine hb.linear.linearIndependent_symm_comp (G := cap δ s ∘ (squeezed ε ∘ L))
    (hcap.comp w hsq) (hb.subset_target (hb.cap_mem_coordBox hs (norm_squeezed_lt hb.ε_pos _)))
    ?_ fun a c he => ?_
  · exact field_point_ne_zero (.inl (mul_ne_zero hs0
      (Real.sqrt_pos.2 (by have := hb.δ_pos; positivity)).ne'))
  · rw [fderiv_comp w hcap hsq, comp_apply, comp_apply, cap, morseSign_mul_point] at he
    have := eq_zero_of_fderiv_cap_eq hb.δ_pos hs0 he
    rw [fderiv_comp w ((contDiff_squeezed hb.ε_pos).differentiable (by simp) _) L.differentiableAt,
      L.fderiv] at this
    refine L.injective (fderiv_squeezed_injective hb.ε_pos (L w) ?_)
    simpa using this

omit [IsManifold (𝓡 4) ∞ X] in
/-- The tube is transverse to the field. -/
theorem linearIndependent_tube {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) :
    LinearIndependent ℝ (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin 4))
      (fun l => differential (𝓡 3) (𝓡 4) (saddleBoxTube χ δ ε) w (EuclideanSpace.single l 1))
      (-v (saddleBoxTube χ δ ε w)) : Fin 4 → EuclideanSpace ℝ (Fin 4)) := by
  refine hb.linear.linearIndependent_symm_comp (G := tube δ ε)
    ((contDiffAt_tube hb.δ_pos ε hw).differentiableAt (by simp))
    (hb.subset_target (hb.tube_mem_coordBox hw)) ?_ fun a c he => ?_
  · exact field_point_ne_zero (.inr (smul_ne_zero
      (div_pos (radius_pos hb.ε_pos _) (norm_pos_iff.2 hw)).ne' hw))
  · rw [tube, morseSign_mul_point] at he
    exact eq_zero_of_fderiv_tube_eq hb.δ_pos hb.ε_pos hw he

omit [IsManifold (𝓡 4) ∞ X] in
/-- The legs are smooth. -/
theorem contMDiff_leg {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ContMDiff (𝓡 3) (𝓡 4) ∞ (saddleLeg χ δ ε s) :=
  (contMDiffOn_symm_of_mem_maximalAtlas hb.linear.mem_atlas).comp_contMDiff
    ((contDiff_cap hb.δ_pos s).comp (contDiff_squeezed hb.ε_pos)).contMDiff
    fun _ => hb.subset_target (hb.cap_mem_coordBox hs (norm_squeezed_lt hb.ε_pos _))

omit [IsManifold (𝓡 4) ∞ X] in
/-- The tube is smooth off the origin. -/
theorem contMDiffAt_tube' {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 4) ∞ (saddleBoxTube χ δ ε) w :=
  ((contMDiffOn_symm_of_mem_maximalAtlas hb.linear.mem_atlas).contMDiffAt
    (χ.open_target.mem_nhds (hb.subset_target (hb.tube_mem_coordBox hw)))).comp w
    (contDiffAt_tube hb.δ_pos ε hw).contMDiffAt

variable (hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X))
  (hsign : IsPositiveTangentFrame oX (sliceTuple v (saddleLeg χ δ ε (-1))
    fun i => ⟨0, EuclideanSpace.single i 1⟩))

include hv in
omit hb in
/-- A transverse smooth map of three-space with one positive standard frame is a slice. -/
private theorem isFlowSlice_univ {γ : EuclideanSpace ℝ (Fin 3) → X}
    (hγ : ContMDiff (𝓡 3) (𝓡 4) ∞ γ)
    (hli : ∀ y, LinearIndependent ℝ (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin 4))
      (fun i => differential (𝓡 3) (𝓡 4) γ y (EuclideanSpace.single i 1)) (-v (γ y)) :
        Fin 4 → EuclideanSpace ℝ (Fin 4)))
    {y₀ : EuclideanSpace ℝ (Fin 3)} (h : IsPositiveTangentFrame oX
      (sliceTuple v γ fun i => ⟨y₀, EuclideanSpace.single i 1⟩)) :
    IsFlowSlice oX v (standardOrientation 3) γ := by
  let U : Opens (EuclideanSpace ℝ (Fin 3)) := ⊤
  have : PreconnectedSpace U := Subtype.preconnectedSpace isPreconnected_univ
  have hU := isFlowSlice_of_linearIndependent hv (U := U) hγ.contMDiffOn (fun y _ => hli y)
    (y₀ := ⟨y₀, trivial⟩) h
  exact IsFlowSlice.mk_of_exists hγ fun y => (hU.at_image
    (U.isLocalDiffeomorph_val ⟨y, trivial⟩)
    ((standardOrientation 3).isOrientationPreserving_restrict U ⟨y, trivial⟩)).2

include hv hsign in
/-- The negative leg is a slice. -/
theorem isFlowSlice_negLeg : IsFlowSlice oX v (standardOrientation 3) (saddleLeg χ δ ε (-1)) := by
  refine isFlowSlice_univ hv (hb.contMDiff_leg (.inr rfl)) (fun y => ?_) hsign
  exact hb.linearIndependent_leg (.inr rfl) (ContinuousLinearEquiv.refl ℝ _) y

include hv hsign in
/-- The tube is a slice on the punctured unit ball. -/
theorem isFlowSlice_tube :
    IsFlowSlice oX v ((standardOrientation 3).restrict
        ⟨puncturedUnitBall 3, isOpen_puncturedUnitBall 3⟩)
      (saddleBoxTube χ δ ε ∘ Subtype.val) := by
  set U : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨puncturedUnitBall 3, isOpen_puncturedUnitBall 3⟩
  have hne : ∀ w : EuclideanSpace ℝ (Fin 3), w ∈ puncturedUnitBall 3 → w ≠ 0 := fun w h e => h.2 e
  have : PreconnectedSpace U := by
    refine Subtype.preconnectedSpace ?_
    have e : (puncturedUnitBall 3 : Set (EuclideanSpace ℝ (Fin 3))) =
        (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.1 • q.2) '' (Ioo 0 1 ×ˢ sphere 0 1) := by
      ext w
      constructor
      · intro hw
        have h0 : 0 < ‖w‖ := norm_pos_iff.2 (hne w hw)
        refine ⟨(‖w‖, ‖w‖⁻¹ • w), ⟨⟨h0, mem_ball_zero_iff.1 hw.1⟩, ?_⟩, ?_⟩
        · simp [norm_smul, h0.ne']
        · simp [smul_smul, h0.ne']
      · rintro ⟨⟨t, u⟩, ⟨⟨ht0, ht1⟩, hu⟩, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hu
        refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
        · simpa [norm_smul, hu, abs_of_pos ht0] using ht1
        · have := congrArg norm (mem_singleton_iff.1 h)
          rw [norm_smul, hu, mul_one, norm_zero, norm_eq_zero] at this
          exact ht0.ne' this
    show IsPreconnected (puncturedUnitBall 3)
    rw [e]
    refine (isPreconnected_Ioo.prod ?_).image _ (continuous_fst.smul continuous_snd).continuousOn
    refine (isConnected_sphere ?_ 0 zero_le_one).isPreconnected
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  set w₀ : EuclideanSpace ℝ (Fin 3) := (7 / 8 : ℝ) • EuclideanSpace.single 0 1
  have hw₀n : ‖w₀‖ = 7 / 8 := by simp [w₀, norm_smul]
  have hw₀ : w₀ ∈ puncturedUnitBall 3 :=
    ⟨mem_ball_zero_iff.2 (by rw [hw₀n]; norm_num), fun e => by
      rw [mem_singleton_iff.1 e, norm_zero] at hw₀n; norm_num at hw₀n⟩
  refine isFlowSlice_of_linearIndependent hv
    (fun w hw => (hb.contMDiffAt_tube' (hne w hw)).contMDiffWithinAt)
    (fun w hw => hb.linearIndependent_tube (hne w hw)) (y₀ := ⟨w₀, hw₀⟩) ?_
  have hev : saddleBoxTube χ δ ε =ᶠ[𝓝 w₀] saddleLeg χ δ ε (-1) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (3 / 4 : ℝ) < ‖w₀‖ by rw [hw₀n]; norm_num)] with w hw
    exact saddleBoxTube_of_ge χ hb.ε_pos hw.le
  have e : sliceTuple v (saddleBoxTube χ δ ε) (fun i => ⟨w₀, EuclideanSpace.single i 1⟩) =
      sliceTuple v (saddleLeg χ δ ε (-1)) fun i => ⟨w₀, EuclideanSpace.single i 1⟩ := by
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · rw [sliceTuple_last, sliceTuple_last, hev.eq_of_nhds]
    · rw [sliceTuple_castSucc, sliceTuple_castSucc, tangentMap, tangentMap, hev.mfderiv_eq]
      exact TotalSpace.ext hev.eq_of_nhds HEq.rfl
  show IsPositiveTangentFrame oX (sliceTuple v (saddleBoxTube χ δ ε) _)
  rw [e]
  exact (hb.isFlowSlice_negLeg hv hsign).oriented _ ⟨w₀, finrank_euclideanSpace_fin, fun _ => rfl,
    PuncturedSum.isPositiveFrame_single 3 w₀⟩

include hv hsign in
/-- The positive leg is a slice for the opposite orientation. -/
theorem isFlowSlice_posLeg :
    IsFlowSlice oX v (-standardOrientation 3) (saddleLeg χ δ ε 1) := by
  set U : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨puncturedUnitBall 3, isOpen_puncturedUnitBall 3⟩
  set R := (PuncturedSum.reflect 2).toContinuousLinearEquiv
  have hR : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ R := R.toDiffeomorph.isLocalDiffeomorph
  have hRo : IsOrientationPreserving (standardOrientation 3) (-standardOrientation 3) R :=
    isOrientationPreserving_reflect 2
  set u : EuclideanSpace ℝ (Fin 3) := (7 / 8 : ℝ) • EuclideanSpace.single 0 1
  have hun : ‖u‖ = 7 / 8 := by simp [u, norm_smul]
  have hu : u ∈ puncturedUnitBall 3 :=
    ⟨mem_ball_zero_iff.2 (by rw [hun]; norm_num), fun e => by
      rw [mem_singleton_iff.1 e, norm_zero] at hun; norm_num at hun⟩
  -- near the point the leg is the tube over the radius reversed
  have hev : saddleLeg χ δ ε 1 =ᶠ[𝓝 u] saddleBoxTube χ δ ε ∘ radiusFlip := by
    filter_upwards [(isOpen_puncturedUnitBall 3).mem_nhds hu,
      (isOpen_lt continuous_const continuous_norm).mem_nhds
        (show (3 / 4 : ℝ) < ‖u‖ by rw [hun]; norm_num)] with w hw hw'
    have h' := radiusFlip_mem hw
    rw [comp_apply, saddleBoxTube_of_le χ hb.ε_pos (fun e => h'.2 e)
      (by rw [norm_radiusFlip hw]; linarith [show (3 : ℝ) / 4 < ‖w‖ from hw'])]
    rw [show ((1 - ‖radiusFlip w‖) / ‖radiusFlip w‖) • radiusFlip w = w from
      radiusFlip_radiusFlip hw]
  have hflip := isLocalDiffeomorphAt_radiusFlip hu
  have hflipo : PreservesOrientationAt (-standardOrientation 3) (standardOrientation 3)
      radiusFlip u := by
    simpa using preservesOrientationAt_neg_neg_iff.2
      (preservesOrientationAt_radiusFlip (m := 2) hu)
  have hstd : ∃ e : Fin 3 → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (∀ i, (e i).proj = u) ∧ IsPositiveTangentFrame (-standardOrientation 3) e ∧
      IsPositiveTangentFrame oX (sliceTuple v (saddleLeg χ δ ε 1) e) := by
    obtain ⟨e, he, hep⟩ := exists_isPositiveTangentFrame (-standardOrientation 3) u
    refine ⟨e, he, hep, ?_⟩
    obtain ⟨-, e', he', hep', htu⟩ := (hb.isFlowSlice_tube hv hsign).at_image
      (U.isLocalDiffeomorph_val ⟨_, radiusFlip_mem hu⟩)
      ((standardOrientation 3).isOrientationPreserving_restrict U ⟨_, radiusFlip_mem hu⟩)
    have hmap := hflipo.isPositiveTangentFrame_map he hep
    have htube := isPositiveTangentFrame_sliceTuple_of_one he'
      (fun i => congrArg radiusFlip (he i)) hep' hmap htu
    rw [IsFlowSlice.sliceTuple_comp
      ((hb.contMDiffAt_tube' (fun e => (radiusFlip_mem hu).2 e)).mdifferentiableAt (by simp))
      (hflip.mdifferentiableAt (by simp)) he] at htube
    convert htube using 1
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · rw [sliceTuple_last, sliceTuple_last, he 0, hev.eq_of_nhds]
    · rw [sliceTuple_castSucc, sliceTuple_castSucc, tangentMap, tangentMap, he l, hev.mfderiv_eq]
      exact TotalSpace.ext hev.eq_of_nhds HEq.rfl
  have hdeg : ∀ y, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ R y := hR
  have hRR : ∀ w, R (R w) = w := fun w => (PuncturedSum.reflect 2).apply_symm_apply w ▸ by
    simp [R, PuncturedSum.reflect]
  have hcomp : IsFlowSlice oX v (standardOrientation 3) (saddleLeg χ δ ε 1 ∘ R) := by
    obtain ⟨e, he, hep, ht⟩ := hstd
    obtain ⟨e₀, he₀, hep₀⟩ : ∃ e₀ : Fin 3 → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        (∀ i, (e₀ i).proj = R u) ∧ e₀ = fun i => ⟨R u, EuclideanSpace.single i 1⟩ :=
      ⟨_, fun _ => rfl, rfl⟩
    refine isFlowSlice_univ hv ((hb.contMDiff_leg (.inl rfl)).comp R.contDiff.contMDiff)
      (fun y => hb.linearIndependent_leg (.inl rfl) R y) (y₀ := R u) ?_
    have hp0 : IsPositiveTangentFrame (standardOrientation 3)
        fun i => (⟨R u, EuclideanSpace.single i 1⟩ : TangentBundle (𝓡 3) _) :=
      ⟨R u, finrank_euclideanSpace_fin, fun _ => rfl, PuncturedSum.isPositiveFrame_single 3 _⟩
    have hm := PreservesOrientationAt.isPositiveTangentFrame_map (hRo (R u)) (fun _ => rfl) hp0
    have := isPositiveTangentFrame_sliceTuple_of_one he (fun i => hRR u) hep hm ht
    exact (congrArg (IsPositiveTangentFrame oX) (IsFlowSlice.sliceTuple_comp (z := R u)
      ((hb.contMDiff_leg (.inl rfl)).mdifferentiable (by simp) _)
      ((hdeg _).mdifferentiableAt (by simp)) (fun _ => rfl))).mp this
  refine IsFlowSlice.mk_of_exists (hb.contMDiff_leg (.inl rfl)) fun y => ?_
  have := (hcomp.at_image (hdeg (R y)) (hRo (R y))).2
  rwa [hRR y] at this

end IsSaddleBox

/-- A saddle of index one alone in a band sits in a saddle box inside the band, its chart
agreeing with the orientation on the negative leg. -/
theorem exists_isSaddleBox [T2Space X] (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    {χ₀ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))}
    (hm : IsMorseChart f p 1 χ₀) (hl : IsLinearChart v p 1 χ₀) {a b : ℝ} (ha : a < f p)
    (hb : f p < b) (hK : IsCompact (f ⁻¹' Icc a b))
    (honly : ∀ q, IsCriticalPoint (𝓡 4) f q → f q ∈ Icc a b → q = p) :
    ∃ (χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))) (r δ ε : ℝ),
      IsSaddleBox f v p χ r δ ε ∧ a ≤ f p - δ ∧ f p + δ ≤ b ∧
      IsPositiveTangentFrame oX (sliceTuple v (saddleLeg χ δ ε (-1))
        fun i => ⟨0, EuclideanSpace.single i 1⟩) := by
  obtain ⟨r, hr0, hr⟩ := exists_coordBox_subset
    (χ₀.open_target.mem_nhds (hl.map_center ▸ χ₀.map_source hl.mem_source))
  set δ := min (min (f p - a) (b - f p)) (r ^ 2 / 4)
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hδr : δ ≤ r ^ 2 / 4 := min_le_right _ _
  have hδa : δ ≤ f p - a := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ b - f p := (min_le_left _ _).trans (min_le_right _ _)
  set ε := Real.sqrt δ
  have hε2 : ε ^ 2 = δ := Real.sq_sqrt hδ.le
  have mk : ∀ χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)), IsMorseChart f p 1 χ →
      IsLinearChart v p 1 χ → coordBox r ⊆ χ.target → IsSaddleBox f v p χ r δ ε := fun χ h1 h2 h3 =>
    { morse := h1
      linear := h2
      subset_target := h3
      r_pos := hr0
      δ_pos := hδ
      ε_pos := Real.sqrt_pos.2 hδ
      sq_le := hε2.le
      add_sq_lt := by rw [hε2]; linarith [pow_pos hr0 2]
      isCompact_band := hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
        (preimage_mono (Icc_subset_Icc (by linarith) (by linarith)))
      eq_of_mem_band := fun q hq hI => honly q hq (Icc_subset_Icc (by linarith) (by linarith) hI) }
  have hb₀ := mk χ₀ hm hl hr
  set T : Fin 4 → TangentBundle (𝓡 4) X := sliceTuple v (saddleLeg χ₀ δ ε (-1))
    fun i => ⟨0, EuclideanSpace.single i 1⟩
  have hT0 : (fun k => ((T k).2 : EuclideanSpace ℝ (Fin 4))) =
      Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin 4))
        (fun l => differential (𝓡 3) (𝓡 4) (saddleLeg χ₀ δ ε (-1)) 0 (EuclideanSpace.single l 1))
        (-v (saddleLeg χ₀ δ ε (-1) 0)) := funext fun k => by
    refine Fin.lastCases ?_ (fun l => ?_) k
    · rw [Fin.snoc_last]
      exact sliceTuple_snd_last _
    · rw [Fin.snoc_castSucc]
      exact sliceTuple_snd_castSucc _ _
  have hli : LinearIndependent ℝ fun k => ((T k).2 : EuclideanSpace ℝ (Fin 4)) := by
    rw [hT0]
    exact hb₀.linearIndependent_leg (.inr rfl) (ContinuousLinearEquiv.refl ℝ _) 0
  by_cases hpos : IsPositiveTangentFrame oX T
  · exact ⟨χ₀, r, δ, ε, hb₀, by linarith, by linarith, hpos⟩
  -- exchange two of the positive coordinates
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toContinuousLinearEquiv
  have hL : ∀ z l, L z l = z (σ l) := fun z l => by simp [L, σ]
  have hsgn : ∀ l : Fin 4, morseSign 1 (σ l) = morseSign 1 l := fun l => by
    fin_cases l <;> simp [σ, morseSign, Equiv.swap_apply_def]
  set χ := χ₀.transHomeomorph L.toHomeomorph
  have hat : χ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X :=
    χ.mem_maximalAtlas_of_contMDiffOn
      (L.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hl.mem_atlas))
      ((contMDiffOn_symm_of_mem_maximalAtlas hl.mem_atlas).comp
        L.symm.contDiff.contMDiff.contMDiffOn fun _ hy => hy)
  have hχ : ∀ x l, χ x l = χ₀ x (σ l) := fun x l => hL _ _
  have hm' : IsMorseChart f p 1 χ := ⟨hat, hm.2.1,
    PiLp.ext fun l => by rw [hχ, hm.2.2.1]; rfl, fun x hx => by
      rw [hm.2.2.2 x hx]
      refine congrArg _ ?_
      rw [← Equiv.sum_comp σ (fun l => morseSign 1 l * χ₀ x l ^ 2)]
      exact Finset.sum_congr rfl fun l _ => by rw [hχ, hsgn]⟩
  have hl' : IsLinearChart v p 1 χ :=
    { mem_atlas := hat
      mem_source := hl.mem_source
      map_center := hm'.2.2.1
      differential_apply := fun x hx l => by
        have hx' : MDifferentiableAt (𝓡 4) (𝓡 4) χ₀ x :=
          (contMDiffAt_of_mem_maximalAtlas hl.mem_atlas hx).mdifferentiableAt (by simp)
        change WithLp.ofLp (p := 2) (V := Fin 4 → ℝ) (mfderiv (𝓡 4) (𝓡 4) (L ∘ χ₀) x (v x)) l = _
        rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt hx', mfderiv_eq_fderiv, L.fderiv]
        refine (hL _ _).trans ?_
        rw [hχ, ← hsgn l]
        exact hl.differential_apply x hx (σ l) }
  have hr' : coordBox r ⊆ χ.target := fun z hz => by
    show L.symm z ∈ χ₀.target
    refine hr fun l => ?_
    obtain ⟨k, rfl⟩ := σ.surjective l
    rw [← hL (L.symm z) k, L.apply_symm_apply]
    exact hz k
  have hb' := mk χ hm' hl' hr'
  refine ⟨χ, r, δ, ε, hb', by linarith, by linarith, ?_⟩
  -- the frame is the old one with two vectors exchanged
  let P : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2)).toContinuousLinearEquiv
  have hP : ∀ y l, P y l = y (Equiv.swap (1 : Fin 3) 2 l) := fun y l => by simp [P]
  have hPn : ∀ y, ‖P y‖ = ‖y‖ := fun y => LinearIsometryEquiv.norm_map _ y
  have hleg : saddleLeg χ δ ε (-1) = saddleLeg χ₀ δ ε (-1) ∘ P := by
    funext w
    show χ₀.symm (L.symm _) = _
    refine congrArg χ₀.symm (L.injective ?_)
    rw [L.apply_symm_apply]
    refine PiLp.ext fun l => ?_
    rw [hL]
    have hsqz : squeezed ε (P w) = P (squeezed ε w) := by
      rw [squeezed, squeezed, hPn, map_smul]
    show _ = cap δ (-1) (squeezed ε (P w)) (σ l)
    rw [hsqz, cap, cap, hPn]
    refine Fin.cases ?_ (fun j => ?_) l
    · simp [σ, point, Equiv.swap_apply_def]
    · have hσ : σ j.succ = (Equiv.swap (1 : Fin 3) 2 j).succ :=
        (Fin.succ_injective 3).swap_apply (1 : Fin 3) 2 j
      simp [hσ, hP]
  have hT : sliceTuple v (saddleLeg χ δ ε (-1)) (fun i => ⟨0, EuclideanSpace.single i 1⟩) =
      T ∘ (Equiv.swap (Fin.castSucc (1 : Fin 3)) (Fin.castSucc 2)) := by
    rw [hleg]
    refine (IsFlowSlice.sliceTuple_comp (z := (0 : EuclideanSpace ℝ (Fin 3)))
      ((hb₀.contMDiff_leg (.inr rfl)).mdifferentiable (by simp) _)
      P.differentiableAt.mdifferentiableAt (fun _ => rfl)).symm.trans ?_
    have hframe : ∀ i : Fin 3, tangentMap (𝓡 3) (𝓡 3) P
        (⟨0, EuclideanSpace.single i 1⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) =
          ⟨0, EuclideanSpace.single (Equiv.swap (1 : Fin 3) 2 i) 1⟩ := fun i => by
      refine TotalSpace.ext (map_zero P) (heq_of_eq ?_)
      show mfderiv (𝓡 3) (𝓡 3) P 0 _ = _
      rw [mfderiv_eq_fderiv, P.fderiv]
      refine PiLp.ext fun l => (hP _ _).trans ?_
      fin_cases i <;> fin_cases l <;> simp [Equiv.swap_apply_def]
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [sliceTuple_last, comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      refine Eq.trans ?_ (sliceTuple_last _).symm
      exact congrArg (fun x => (⟨saddleLeg χ₀ δ ε (-1) x, -v (saddleLeg χ₀ δ ε (-1) x)⟩ :
        TangentBundle (𝓡 4) X)) (map_zero P)
    · rw [sliceTuple_castSucc, hframe, comp_apply,
        (Fin.castSucc_injective 3).swap_apply (1 : Fin 3) 2 j]
      simp only [T, sliceTuple_castSucc]
  obtain ⟨F, hF, hFo⟩ : ∃ F hF, rayOfNeZero ℝ F hF = oX.orient (saddleLeg χ₀ δ ε (-1) 0) := by
    induction oX.orient (saddleLeg χ₀ δ ε (-1) 0) using Module.Ray.ind with
    | h g hg => exact ⟨g, hg, rfl⟩
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hproj : ∀ k, (T k).proj = saddleLeg χ₀ δ ε (-1) 0 := fun k => by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · show (sliceTuple v _ _ (Fin.last 3)).proj = _
      rw [sliceTuple_last]
    · simp only [T, sliceTuple_castSucc]; rfl
  set t : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) → EuclideanSpace ℝ (Fin 4) :=
    fun i => (T (Fin.cast h4 i)).2
  have hne : F t ≠ 0 := by
    have hlt : LinearIndependent ℝ t := hli.comp _ (finCongr h4).injective
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) := ⟨Fin.cast h4.symm 0⟩
    have := F.map_basis_ne_zero_iff (basisOfLinearIndependentOfCardEqFinrank hlt
      (Fintype.card_fin _)) |>.2 hF
    simpa using this
  have hneg : F t < 0 := hne.lt_or_gt.resolve_right fun h =>
    hpos ⟨_, h4, hproj, F, hF, hFo, h⟩
  rw [hT]
  refine ⟨_, h4, fun k => hproj _, F, hF, hFo, ?_⟩
  have e : (fun i => (((T ∘ Equiv.swap (Fin.castSucc (1 : Fin 3)) (Fin.castSucc 2))
      (Fin.cast h4 i)).2 : EuclideanSpace ℝ (Fin 4))) =
      t ∘ Equiv.swap (Fin.cast h4.symm (Fin.castSucc 1)) (Fin.cast h4.symm (Fin.castSucc 2)) := by
    funext i
    simp only [comp_apply, t]
    congr 2
    obtain ⟨k, rfl⟩ : ∃ k, i = Fin.cast h4.symm k := ⟨Fin.cast h4 i, by simp⟩
    rw [(Fin.cast_injective h4.symm).swap_apply]
    simp
  show 0 < F _
  rw [e, F.map_swap t (by simp [Fin.ext_iff])]
  linarith

end Canon

end
