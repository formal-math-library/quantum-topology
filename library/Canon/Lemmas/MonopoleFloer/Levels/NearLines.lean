/-
Cylinders whose metrics move slowly along a short path are near a constant one.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Line
import Canon.Lemmas.MonopoleFloer.Levels.NearMetrics

/-!
# Short slow paths of metrics

The metric of a moving cylinder and its Levi-Civita connection depend only on the values and the
first derivatives of the path of frames.  So if the path stays near one time and is slow, then the
pairs on the moving cylinder are near those on the cylinder of the datum at this time.

## Main definition

* `FurtherProofs.MonopoleKnot.retime`: a metric on a cylinder at other times.

## Main results

* `FurtherProofs.MonopoleKnot.exists_forall_retime_mem`: metrics and connections.
* `FurtherProofs.MonopoleKnot.DataPath.exists_isNear`: **pairs for short slow paths.**
-/

open scoped ContDiff Manifold Matrix Topology NNReal
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {G G' : T.Stretch} {k : T.Index}
  {x x' : M}

/-- The difference of the Levi-Civita connections if the frame is its own gauge. -/
private theorem stretchForm_apply (ht : T.turn k x = 1) (hk : x ∈ T.source k) (i j m : Fin 4) :
    stretchForm G i x j m = (T.stretch G).leviCivita k i j m x -
      ∑ l, G.toFun x i l * T.leviCivita k l j m x := by
  have h1 (T : MetricFrame I M 4) (k : T.Index) (hT : T.turn k x = 1) (i : Fin 4) :
      T.connection k i x j m = T.leviCivita k i j m x := by
    rw [MetricFrame.connection, hT]
    simp [Matrix.one_apply]
  have h2 := turn_mul_stretchForm (G := G) hk i
  rw [ht, Matrix.transpose_one, one_mul, mul_one] at h2
  rw [h2, gaugeStretchForm, Matrix.sub_apply, Matrix.sum_apply, h1 (T.stretch G) k ht]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun l _ => congrArg _ (h1 T k ht l))

/-- **The difference of the Levi-Civita connections** depends only on the first derivatives of the
matrices. -/
private theorem stretchForm_congr (ht : ∀ y, T.turn k y = 1) (hk : x ∈ T.source k)
    (hk' : x' ∈ T.source k) (hT : ∀ i j m, T.bracket k i j m x = T.bracket k i j m x')
    (h : G.toFun x = G'.toFun x') (hd : ∀ i j m, frameDeriv T.frame i (fun y => G.toFun y j m) x =
      frameDeriv T.frame i (fun y => G'.toFun y j m) x') (i : Fin 4) :
    stretchForm G i x = stretchForm G' i x' := by
  have h1 (i j m : Fin 4) : T.leviCivita k i j m x = T.leviCivita k i j m x' := by
    simp only [MetricFrame.leviCivita, hT]
  have h2 (i j m : Fin 4) :
      (T.stretch G).bracket k i j m x = (T.stretch G').bracket k i j m x' := by
    have h3 (G : T.Stretch) (y : M) : G.turned k y = G.toFun y := by
      rw [MetricFrame.Stretch.turned, ht, Matrix.transpose_one, one_mul, mul_one]
    have h4 : T.gauge k = T.frame := by
      funext i y
      rw [MetricFrame.gauge, ht]
      simp [Matrix.one_apply]
    have h5 (m : Fin 4) := G.sum_bracket_mul_turned hk i j m
    have h6 (m : Fin 4) := G'.sum_bracket_mul_turned hk' i j m
    simp only [MetricFrame.Stretch.frameDeriv_gauge, h3, h4, h, hT, hd] at h5 h6
    have h7 : Matrix.vecMul (fun p => (T.stretch G).bracket k i j p x) (G'.toFun x') =
        Matrix.vecMul (fun p => (T.stretch G').bracket k i j p x') (G'.toFun x') :=
      funext fun m => (h5 m).trans (h6 m).symm
    exact congrFun (Matrix.vecMul_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2 (G'.det_pos x').ne'.isUnit) h7) m
  have h3 (i j m : Fin 4) :
      (T.stretch G).leviCivita k i j m x = (T.stretch G').leviCivita k i j m x' := by
    simp only [MetricFrame.leviCivita, h2]
  ext j m
  rw [stretchForm_apply (ht x) hk, stretchForm_apply (ht x') hk', h3, h]
  simp only [h1]

end General

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] {T : MetricFrame I N 3}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
/-- A metric on the cylinder at other times. -/
def retime (G : T.cylinder.Stretch) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) : T.cylinder.Stretch where
  toFun p := G.toFun (σ p.1, p.2)
  det_pos _ := G.det_pos _
  contMDiffOn k i j := (G.contMDiffOn k i j).comp
    ((hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ hp => hp

variable (ht : ∀ k y, T.turn k y = 1) (G : T.cylinder.Stretch)

/-- The metric on the cylinder at the times `l.1 + l.2 * τ`. -/
private def linearFamily (l : ℝ × ℝ) : T.cylinder.Stretch :=
  retime G (σ := fun τ => l.1 + l.2 * τ) (by fun_prop)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
private theorem isSmoothFamily_linearFamily : MetricFrame.IsSmoothFamily (linearFamily G) :=
  fun k i j => (G.contMDiffOn k i j).comp (t := T.cylinder.source k)
    (f := fun z : (ℝ × ℝ) × ℝ × N => (z.1.1 + z.1.2 * z.2.1, z.2.2))
    ((ContDiff.comp_contMDiff (g := fun q : (ℝ × ℝ) × ℝ => q.1.1 + q.1.2 * q.2) (by fun_prop)
      (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp contMDiff_snd)).contMDiffOn fun _ hz => hz.2

/-- The metric and its connection at the time zero. -/
private def firstJet (l : ℝ × ℝ) (y : N) :
    Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) :=
  ((linearFamily G l).toFun (0, y), fun i => stretchForm (linearFamily G l) i (0, y))

include ht

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
private theorem turn_cylinder (k : T.Index) (p : ℝ × N) : T.cylinder.turn k p = 1 := by
  refine (congrArg cylinderTurn (ht k p.2)).trans ?_
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  exacts [rfl, rfl, rfl, by simp [Matrix.one_apply]]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
private theorem contMDiff_apply (i j : Fin 4) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p => G.toFun p i j := fun p => by
  refine ((G.contMDiffOn (T.cylinder.index p) i j).contMDiffAt
    ((T.cylinder.isOpen_source _).mem_nhds (T.cylinder.mem_source_index p))).congr_of_eventuallyEq
      (.of_forall fun q => ?_)
  beta_reduce
  rw [turn_cylinder ht (T.cylinder.index p) q, Matrix.transpose_one, one_mul, mul_one]

private theorem firstJet_eq {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (τ : ℝ) (y : N) :
    firstJet G (σ τ, deriv σ τ) y =
      ((retime G hσ).toFun (τ, y), fun i => stretchForm (retime G hσ) i (τ, y)) := by
  have h1 : (linearFamily G (σ τ, deriv σ τ)).toFun (0, y) = (retime G hσ).toFun (τ, y) :=
    congrArg (fun s => G.toFun (s, y)) (by simp)
  have hk : y ∈ T.source (T.index y) := T.mem_source_index y
  refine Prod.ext h1 (funext fun i => stretchForm_congr (k := T.index y)
    (turn_cylinder ht _) hk hk (fun i j m => ?_) h1 (fun i j m => ?_) i)
  · have h2 (i m : Fin 4) (s : ℝ) : T.cylinder.bracket (T.index y) i 0 m (s, y) = 0 :=
      (T.cylinder.bracket_swap _ i 0 m (s, y)).trans
        (neg_eq_zero.2 (T.cylinder_bracket_zero (p := (s, y)) hk i m))
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (T.cylinder_bracket_zero (p := (0, y)) hk j m).trans
        (T.cylinder_bracket_zero (p := (τ, y)) hk j m).symm
    refine Fin.cases ((h2 _ m 0).trans (h2 _ m τ).symm) (fun j => ?_) j
    refine Fin.cases ?_ (fun m => ?_) m
    · exact (T.cylinder_bracket_right_zero (p := (0, y)) hk _ _).trans
        (T.cylinder_bracket_right_zero (p := (τ, y)) hk _ _).symm
    · exact (T.cylinder_bracket_succ (p := (0, y)) hk i j m).trans
        (T.cylinder_bracket_succ (p := (τ, y)) hk i j m).symm
  · have h2 (G : T.cylinder.Stretch) (p : ℝ × N) := (contMDiff_apply ht G j m).mdifferentiableAt
      (x := p) (by simp)
    refine Fin.cases ?_ (fun i => ?_) i
    · refine (frameDeriv_cylinderFrame_zero (h2 (linearFamily G _) (0, y))).trans (Eq.trans ?_
        (frameDeriv_cylinderFrame_zero (h2 (retime G hσ) (τ, y))).symm)
      have h3 : ContDiff ℝ ∞ fun s => G.toFun (s, y) j m :=
        ((contMDiff_apply ht G j m).comp (contMDiff_id.prodMk contMDiff_const)).contDiff
      have h4 (s : ℝ) := (h3.differentiable (by simp) s).hasDerivAt
      have h5 : HasDerivAt (fun s => σ τ + deriv σ τ * s) (deriv σ τ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (deriv σ τ)).const_add (σ τ)
      refine ((h4 _).comp 0 h5).deriv.trans (Eq.trans ?_
        ((h4 _).comp τ (hσ.differentiable (by simp) τ).hasDerivAt).deriv.symm)
      rw [mul_zero, add_zero]
    · refine (frameDeriv_cylinderFrame_succ (h2 (linearFamily G _) (0, y)) i).trans (Eq.trans ?_
        (frameDeriv_cylinderFrame_succ (h2 (retime G hσ) (τ, y)) i).symm)
      exact congrArg (fun s => frameDeriv T.frame i (fun y => G.toFun (s, y) j m) y)
        (by rw [mul_zero, add_zero] : σ τ + deriv σ τ * 0 = σ τ)

omit [BoundarylessManifold I N] in
private theorem continuous_firstJet : Continuous fun z : (ℝ × ℝ) × N => firstJet G z.1 z.2 := by
  have h1 : Continuous fun z : (ℝ × ℝ) × N => (linearFamily G z.1).toFun (0, z.2) :=
    continuous_matrix fun i j => (contMDiff_apply ht G i j).continuous.comp
      (f := fun z : (ℝ × ℝ) × N => (z.1.1 + z.1.2 * 0, z.2)) (by fun_prop)
  refine h1.prodMk (continuous_pi fun i => continuous_matrix fun j m =>
    continuous_iff_continuousAt.2 fun z => ?_)
  set k := T.index z.2
  have hk : T.cylinder.source k ∈ 𝓝 (0, z.2) :=
    (T.cylinder.isOpen_source k).mem_nhds (T.mem_source_index z.2)
  have h2 : ContinuousAt (fun z : (ℝ × ℝ) × N => ((0, z.2) : ℝ × N)) z := by fun_prop
  have h3 : ContinuousAt (fun z : (ℝ × ℝ) × N =>
      (T.cylinder.stretch (linearFamily G z.1)).leviCivita k i j m (0, z.2)) z :=
    ContinuousAt.comp (f := fun z : (ℝ × ℝ) × N => (z.1, ((0, z.2) : ℝ × N)))
      (((isSmoothFamily_linearFamily G).contMDiffOn_leviCivita k i j m).contMDiffAt
        (prod_mem_nhds univ_mem hk)).continuousAt (continuousAt_fst.prodMk h2)
  have h4 (l : Fin 4) : ContinuousAt (fun z : (ℝ × ℝ) × N =>
      (linearFamily G z.1).toFun (0, z.2) i l * T.cylinder.leviCivita k l j m (0, z.2)) z :=
    (h1.matrix_elem i l).continuousAt.mul ((T.cylinder.contMDiffAt_leviCivita (k := k)
      (T.mem_source_index z.2) l j m).continuousAt.comp h2)
  refine (h3.sub (tendsto_finsetSum Finset.univ fun l _ => h4 l)).congr ?_
  filter_upwards [h2.preimage_mem_nhds hk] with w hw
  exact (stretchForm_apply (turn_cylinder ht k _) hw i j m).symm

/-- **Slow short paths of metrics** have small connections. -/
theorem exists_forall_retime_mem [CompactSpace N] {t : ℝ} (hG : ∀ y, G.toFun (t, y) = 1)
    {U : Set (Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → Matrix (Fin 4) (Fin 4) ℝ))} (hU : U ∈ 𝓝 (1, 0)) :
    ∃ ρ > 0, ∀ {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ), (∀ τ, |σ τ - t| ≤ ρ) → (∀ τ, |deriv σ τ| ≤ ρ) →
      ∀ p, ((retime G hσ).toFun p, fun i => stretchForm (retime G hσ) i p) ∈ U := by
  have h1 (p : ℝ × N) : (linearFamily G (t, 0)).toFun p = 1 :=
    (congrArg (fun s => G.toFun (s, p.2)) (by simp : t + 0 * p.1 = t)).trans (hG p.2)
  have h2 (y : N) : firstJet G (t, 0) y = (1, 0) :=
    Prod.ext (h1 _) (funext fun i => stretchForm_eq_zero (.of_forall h1) i)
  have h3 : ∀ᶠ l in 𝓝 (t, 0), ∀ y ∈ univ, firstJet G l y ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
      (continuous_firstJet ht G).continuousAt.eventually_mem ((h2 y).symm ▸ hU)
  obtain ⟨ρ, hρ, h4⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h3
  refine ⟨ρ, hρ, fun {σ} hσ h5 h6 p => ?_⟩
  rw [← firstJet_eq ht G hσ p.1 p.2]
  refine h4 (Metric.mem_closedBall.2 (max_le ?_ ?_)) p.2 (mem_univ _)
  · exact h5 p.1
  · exact (dist_zero_right (deriv σ p.1)).trans_le (h6 p.1)

end Cylinder

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

/-- **Short slow paths of metrics** are near the constant line over one datum. -/
theorem exists_isNear (t : ℝ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ ρ > 0, ∀ {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ), (∀ τ, |σ τ - t| ≤ ρ) → (∀ τ, |deriv σ τ| ≤ ρ) →
      (P.datum t).spinc.pairs.IsNear (P.comp hσ).lineSpinors.pairs δ := by
  obtain ⟨U, hU, h1⟩ := (P.datum t).spinc.exists_isNear_stretch hδ
  have h2 (y : Y) : (P.stretchAt t).toFun (t, y) = 1 := by
    refine (congrArg cylinderTurn (SeibergWitten.frameMatrix_self (P.isLocalFrameOn t) y)).trans ?_
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    exacts [rfl, rfl, rfl, by simp [Matrix.one_apply]]
  obtain ⟨ρ, hρ, h3⟩ := exists_forall_retime_mem (T := (P.datum t).metric)
    (fun k y => sliceCover_turn _ _ _ k y) (P.stretchAt t) h2 hU
  refine ⟨ρ, hρ, fun {σ} hσ h4 h5 => ?_⟩
  have h6 := h1 (h3 hσ h4 h5)
  have h7 (i : Fin 4) (p : ℝ × Y) : ((P.datum t).metric.cylinder.stretch
      (retime (P.stretchAt t) hσ)).frame i p = cylinderFrame (P.frame (σ p.1)) i p := by
    refine (sum_smul_cylinderFrame (e := P.frame t) _ p).trans ?_
    refine Fin.cases (Prod.ext rfl ?_) (fun i => Prod.ext rfl ?_) i
    · show ∑ j, (0 : ℝ) • (P.frame t j p.2 : EuclideanSpace ℝ (Fin 3)) = 0
      simp only [zero_smul, Finset.sum_const_zero]
    · exact sum_frameMatrix_smul (P.isLocalFrameOn t) (P.frame (σ p.1)) i p.2
  have h8 : (P.comp hσ).lineSpinors.plus.IsIdentification
      ((P.datum t).spinc.stretch (retime (P.stretchAt t) hσ)).plus (.refl (ℝ × Y)) := by
    rw [← OpenPartialHomeomorph.ofSet_univ_eq_refl]
    refine (isIdentification_stretch_stretch _ _ _ _ _ _ ?_ isOpen_univ fun p _ i => ?_).1
    · exact funext fun y => (direction_datum (P := P.comp hσ) 0 y).trans
        (direction_datum (P := P) t y).symm
    · exact ((P.comp hσ).frame_stretchAt 0 i p).trans (h7 i p).symm
  have h9 : δ + 0 + δ * 0 = δ := by simp
  exact h9 ▸ h6.trans (.of_isIdentification (SpincBundle.isIdentification_pairs h8))

end DataPath

end FurtherProofs.MonopoleKnot
