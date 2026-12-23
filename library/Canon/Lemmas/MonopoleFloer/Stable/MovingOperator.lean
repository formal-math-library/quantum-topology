/-
The free operators of moving frames on the orders of one frame.
-/
import Canon.Lemmas.MonopoleFloer.Stable.CoefficientFamilies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.TermFamilies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.SliceTerm
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame

/-!
# Free operators of moving frames

A frame stands for the metric of a closed three-manifold.  The linear part of the monopole equations
for one frame acts on the fields of another one, where it is a system of first order.  If the frame
moves, then so do these operators, smoothly on all orders.

## Main definition and results

* `MonopoleFloer.movedOperator e hn`: the operators.
* `MonopoleFloer.movedOperator_regular`: their shifts.
* `MonopoleFloer.isSmoothOperatorFamily_movedOperator`: the families.
-/

open scoped ContDiff
open Set Manifold Module Function
open FarTopology.InstantonClosed (FrameFields jetNorm_nonneg systemApply)
open FarTopology.InstantonClosed.Cylinder (exists_jetNorm_le_of_frames)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

/-- The norms of a shift that is injective. -/
theorem SpectralFlow.SolvableOperator.exists_norm_embed_succ_le {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] {T : End ℝ S} (hT : SolvableOperator T) {c : ℝ}
    (hc : ∀ z, T z = c • z → z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n w, ‖hT.embed (n + 1) w‖ ≤ C * ‖hT.embed n (T w - c • w)‖ := by
  obtain ⟨m, hm, h⟩ := hT.toRegularOperator.exists_pos_le_norm_sub
    ((Submodule.eq_bot_iff _).2 fun z hz => hc z (mem_eigenspace_toPMap_iff.1 hz))
  refine ⟨1 + |c - hT.shiftConst| / m, by positivity, fun n w => ?_⟩
  set v := (hT.shiftEquiv ^ n) w
  have h1 : (hT.shiftEquiv ^ n) (T w - c • w) = T v - c • v := by
    rw [map_sub, map_smul, hT.apply_shiftEquiv_pow]
  have h2 : (hT.shiftEquiv ^ (n + 1)) w = (T v - c • v) + (c - hT.shiftConst) • v := by
    rw [pow_succ', LinearEquiv.mul_apply, hT.shiftEquiv_apply, sub_smul]
    abel
  rw [hT.norm_embed, hT.norm_embed, h1, h2, add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hm).2 (h v)) (abs_nonneg _)

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

section Frame

variable {f : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction hf u))

variable (e) in
/-- The free operator of the frame `f` on the fields of the frame `e`. -/
def movedOperator : End ℝ (FrameFields e.isFrame SpinorPair) where
  toFun v := .mk e.isFrame (freeOperator hn (.mk hf ⇑v v.contMDiff)) (FrameFields.contMDiff _)
  map_add' v w := FrameFields.ext' (congrArg DFunLike.coe ((freeOperator hn).map_add
    (.mk hf ⇑v v.contMDiff) (.mk hf ⇑w w.contMDiff)))
  map_smul' c v := FrameFields.ext' (congrArg DFunLike.coe ((freeOperator hn).map_smul c
    (.mk hf ⇑v v.contMDiff)))

/-- For the frame itself this is the free operator. -/
theorem movedOperator_eq_freeOperator (he : e.toFun = f)
    (hn' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) :
    movedOperator e hn = freeOperator hn' := by
  subst he
  rfl

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {T : End ℝ (FrameFields e.isFrame SpinorPair)} {hT : SolvableOperator T} (hj : IsJetScale hT)

include hu hu0 hj

/-- **The shifts** of the operators are invertible, if they are injective. -/
theorem movedOperator_regular {c : ℝ} (hc : ∀ w, movedOperator e hn w = c • w → w = 0) :
    (Surjective fun w : FrameFields e.isFrame SpinorPair => movedOperator e hn w - c • w) ∧
      ∀ n, ∃ C : ℝ, ∀ w,
        ‖hT.embed (n + 1) w‖ ≤ C * ‖hT.embed n (movedOperator e hn w - c • w)‖ := by
  obtain ⟨o', f, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame hf
  have hS : SolvableOperator (freeOperator (he := f.isFrame) hn) :=
    solvableOperator_freeOperator hu hu0 hn
  have hjS := isJetScale_freeOperator hu hu0 hn hS
  have h0 (z : FrameFields f.isFrame SpinorPair) (hz : freeOperator hn z = c • z) : z = 0 := by
    have h1 := hc (.mk e.isFrame ⇑z z.contMDiff) (FrameFields.ext' (congrArg DFunLike.coe hz))
    exact FrameFields.ext' (congrArg DFunLike.coe h1)
  refine ⟨fun v => ?_, fun n => ?_⟩
  · obtain ⟨w, hw, -⟩ := hS.exists_apply_sub_eq c (f := .mk f.isFrame ⇑v v.contMDiff)
      fun z hz => by rw [h0 z hz, inner_zero_right]
    exact ⟨.mk e.isFrame ⇑w w.contMDiff, FrameFields.ext' (congrArg DFunLike.coe hw)⟩
  obtain ⟨C, hC0, hC⟩ := hS.exists_norm_embed_succ_le h0
  obtain ⟨C₁, h1⟩ := hj.exists_norm_embed_le (n + 1)
  obtain ⟨C₂, hC₂, h2⟩ := exists_jetNorm_le_of_frames (V := SpinorPair) f.isFrame e.isFrame (n + 1)
  obtain ⟨C₃, h3⟩ := hjS.exists_jetNorm_le (n + 1)
  obtain ⟨C₄, h4⟩ := hjS.exists_norm_embed_le n
  obtain ⟨C₅, hC₅, h5⟩ := exists_jetNorm_le_of_frames (V := SpinorPair) e.isFrame f.isFrame n
  obtain ⟨C₆, h6⟩ := hj.exists_jetNorm_le n
  refine ⟨|C₁| * (C₂ * (|C₃| * (C * (|C₄| * (C₅ * |C₆|))))), fun w => ?_⟩
  set w' : FrameFields f.isFrame SpinorPair := .mk f.isFrame ⇑w w.contMDiff
  have h (a : ℝ) {x y z : ℝ} (hx : x ≤ a * y) (hy : y ≤ z) (hy0 : 0 ≤ y) : x ≤ |a| * z :=
    hx.trans (mul_le_mul (le_abs_self a) hy hy0 (abs_nonneg a))
  rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  refine h _ (h1 w) ((h2 _ w.contMDiff).trans (mul_le_mul_of_nonneg_left ?_ hC₂))
    (jetNorm_nonneg _ _)
  refine h _ (h3 w') ((hC n w').trans (mul_le_mul_of_nonneg_left ?_ hC0)) (norm_nonneg _)
  refine h _ (h4 _) ((h5 _ (FrameFields.contMDiff _)).trans (mul_le_mul_of_nonneg_left ?_ hC₅))
    (jetNorm_nonneg _ _)
  exact h _ (h6 (movedOperator e hn w - c • w)) le_rfl (norm_nonneg _)

end Frame

variable {f : ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {hf : ∀ t, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f t) univ}
  (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
    fun p : ℝ × Y => frameMatrix e.isFrame (f p.1) p.2 i j)
  {u : ℝ → (y : Y) → TangentSpace (𝓡 3) y}
  (hn : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
    fun p : ℝ × Y => direction (hf p.1) (u p.1) p.2)
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {T : End ℝ (FrameFields e.isFrame SpinorPair)} {hT : SolvableOperator T} (hj : IsJetScale hT)

include hA hn hj in
/-- **The free operators of a smooth path of frames** are smooth on all orders of one frame. -/
theorem isSmoothOperatorFamily_movedOperator (hn' : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction (hf t) (u t))) : IsSmoothOperatorFamily hT fun t => movedOperator e (hn' t) := by
  refine hj.isSmoothOperatorFamily
    (Z := fun j t y => -∑ k, frameMatrix e.isFrame (f t) y k j • sliceSymbol k)
    (W := fun t y => -sliceTerm (u t) 0 (hf t) y) (fun j => contMDiff_clm_of_apply fun v => ?_)
    (contMDiff_sliceTerm_family e.isFrame hf hA hn).neg fun t v => funext fun y => ?_
  · exact (ContMDiff.sum (t := .univ) fun k _ =>
      (hA k j).smul (contMDiff_const (c := sliceSymbol k v))).neg.congr fun p => by simp
  · refine (congrArg Neg.neg (congrFun (coe_sliceOperator_zero (x := 0) (hn' t)
      ⟨contMDiff_const, contMDiff_const⟩ (.mk (hf t) ⇑v v.contMDiff)) y)).trans ?_
    simp only [systemApply, frameDeriv_eq_sum_frameMatrix_smul e.isFrame (f t), neg_add, neg_apply,
      sum_apply, smul_apply, map_sum, map_smul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    rfl

end MonopoleFloer
