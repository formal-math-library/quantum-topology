/-
The extended Hessians of a path of data at near times.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FirstOrderFamily
import Canon.Lemmas.MonopoleFloer.Levels.NearTimes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Solvable
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Extended Hessians at near times

The frames of a path of data change with the time, and so do the extended Hessians of the
functional.  On the same triples of functions they are first order operators whose coefficients
depend smoothly on the time and the point.  So at near times they differ by small multiples of the
norm in the next order.  The components of a pair at near times differ by small multiples of its
norm.

## Main results

* `SeibergWitten.contMDiff_linearizationSymbol_family`: the coefficients for a family of frames.
* `FurtherProofs.MonopoleKnot.DataPath.eventually_jetNorm_systemApply_sub_le`: the operators.
* `FurtherProofs.MonopoleKnot.DataPath.eventually_fieldNorm_transfer_sub_le_mul`: the components.
-/

open scoped ContDiff Manifold Matrix Quaternion Topology
open Filter Set Manifold MonopoleFloer

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e' : W → Fin 3 → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ) (he' : ∀ t, IsLocalFrameOn I E ∞ (e' t) univ)

/-- The linearised operators at the trivial configuration for a smooth family of frames form a
smooth family. -/
theorem contMDiff_linearizationSymbol_family
    (hA : ∀ i j, ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ) ∞
      fun p : W × M => frameMatrix he (e' p.1) p.2 i j) {u : W → (x : M) → TangentSpace I x}
    (hn : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : W × M => direction (he' p.1) (u p.1) p.2)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞
      fun p : W × M => linearizationSymbol (he' p.1) (u p.1) p.2 0 0 J := by
  have hq : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : W × M => imQ (direction (he' p.1) (u p.1) p.2) := imQCLM.contMDiff.comp hn
  have hdn (i : Fin 3) : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M =>
      frameDeriv (e' p.1) i (fun y => imQ (direction (he' p.1) (u p.1) y)) p.2 :=
    contMDiff_frameDeriv_family' he hA i (F := fun t y => imQ (direction (he' t) (u t) y)) hq
  have hc := contMDiff_structureFunction_family he he' hA
  have hmul {p q : W × M → ℍ[ℝ]} (hp : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ p)
      (hq' : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
      ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => p x * q x :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hp hq'
  have h0 (v : Fin 3 → ℝ) : clifford v 0 = 0 := mul_zero _
  refine ContMDiff.prodMk_space ?_ (ContMDiff.prodMk_space (contMDiff_pi_space.2 fun k => ?_) ?_)
  · simp only [linearizationSpinor, dirac, spinorDeriv, clifford, spinorSMul, zero_mul, mul_zero,
      smul_zero, sub_zero, add_zero]
    refine ContMDiff.sum fun i _ => hmul contMDiff_const ?_
    refine ((ContMDiff.add (contMDiff_const (c := (J.2 i).1))
      (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
        (hmul (contMDiff_spinCoeff_family he he' hA i) (contMDiff_const (c := J.1.1))))).sub
      (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
        (hmul (hmul (contMDiff_const (c := J.1.1)) (hdn i)) hq))).congr fun x => ?_
    simp
  · have hzero (p : W × M) : (quadraticPolar (direction (he' p.1) (u p.1) p.2) (0 : ℍ[ℝ]) J.1.1
        (Pi.single k 1)).im = 0 := by simp [quadraticPolar_im, h0, spinorInner, spinorSMul]
    simp only [linearizationForm, hzero]
    exact ((contMDiff_const.sub (contMDiff_const.sub (ContMDiff.sum fun m _ =>
      (hc _ _ m).mul contMDiff_const))).add contMDiff_const)
  · have hzero (p : W × M) :
        (spinorInner (direction (he' p.1) (u p.1) p.2) J.1.1 (0 : ℍ[ℝ])).im = 0 := by
      simp [spinorInner, spinorSMul]
    simp only [linearizationFunction, hzero, sub_zero]
    exact contMDiff_const.mul (ContMDiff.sum fun i _ => contMDiff_const.add
      ((ContMDiff.sum fun j _ => hc j i j).mul contMDiff_const))

end SeibergWitten

namespace FarTopology.InstantonClosed.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

include he

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The differences of a smooth family and their derivatives along a frame. -/
private theorem contMDiff_foldr_sub {X : W → M → F}
    (hX : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, F) ∞ fun p : W × M => X p.1 p.2) (s : W) :
    (∀ t, ContMDiff I 𝓘(ℝ, F) ∞ fun x => X t x - X s x) ∧ ∀ w : List (Fin 3),
      ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, F) ∞
        fun p : W × M => (w.foldr (frameDeriv e) fun x => X p.1 x - X s x) p.2 := by
  have hs (t : W) : ContMDiff I 𝓘(ℝ, F) ∞ (X t) := hX.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun t => (hs t).sub (hs s), fun w => ?_⟩
  induction w with
  | nil => exact hX.sub ((hs s).comp contMDiff_snd)
  | cons a w ih =>
    exact SeibergWitten.contMDiff_frameDeriv_family he a
      (F := fun t => w.foldr (frameDeriv e) fun x => X t x - X s x) ih

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- The fields of linear maps of a smooth family differ little for near parameters. -/
theorem eventually_jetNorm_clm_sub_le {X : W → M → F →L[ℝ] G}
    (hX : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, F →L[ℝ] G) ∞ fun p : W × M => X p.1 p.2) (n : ℕ) (s : W)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝 s, ∀ u : M → F, ContMDiff I 𝓘(ℝ, F) ∞ u →
      jetNorm e n (fun x => (X t x - X s x) (u x)) ≤ ε * jetNorm e n u :=
  eventually_jetNorm_clm_le he (Z := fun t x => X t x - X s x) (contMDiff_foldr_sub he hX s).1
    (fun w _ => ((contMDiff_foldr_sub he hX s).2 w).continuous) (fun _ => sub_self _) hε

/-- **The first order operators of a smooth family** differ little for near parameters, from each
order to the one below. -/
theorem eventually_jetNorm_firstOrder_sub_le {Z : Fin 3 → W → M → F →L[ℝ] G}
    (hZ : ∀ i, ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, F →L[ℝ] G) ∞ fun p : W × M => Z i p.1 p.2)
    {X : W → M → F →L[ℝ] G}
    (hX : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, F →L[ℝ] G) ∞ fun p : W × M => X p.1 p.2) (n : ℕ) (s : W)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝 s, ∀ u : M → F, ContMDiff I 𝓘(ℝ, F) ∞ u →
      jetNorm e n (fun x => (∑ i, Z i t x (frameDeriv e i u x)) + X t x (u x) -
        ((∑ i, Z i s x (frameDeriv e i u x)) + X s x (u x))) ≤ ε * jetNorm e (n + 1) u := by
  filter_upwards [eventually_jetNorm_firstOrder_le he (n := n) (t₀ := s)
    (Z := fun i t x => Z i t x - Z i s x) (fun i => (contMDiff_foldr_sub he (hZ i) s).1)
    (fun i w _ => ((contMDiff_foldr_sub he (hZ i) s).2 w).continuous) (fun _ _ => sub_self _)
    (W := fun t x => X t x - X s x) (contMDiff_foldr_sub he hX s).1
    (fun w _ => ((contMDiff_foldr_sub he hX s).2 w).continuous) (fun _ => sub_self _) hε]
    with t ht u hu
  refine (le_of_eq (congrArg _ (funext fun x => ?_))).trans (ht u hu)
  simp only [_root_.sub_apply, Finset.sum_sub_distrib]
  abel

/-- The functions of a smooth family differ little for near parameters. -/
theorem eventually_jetNorm_sub_le {X : W → M → F}
    (hX : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, F) ∞ fun p : W × M => X p.1 p.2) (n : ℕ) (s : W)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝 s, jetNorm e n (X t - X s) ≤ ε := by
  have hB : 0 ≤ jetNorm e n fun _ : M => (1 : ℝ) := jetNorm_nonneg _ _
  have h1 := eventually_jetNorm_clm_sub_le he (X := fun t x =>
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X t x))
    ((ContinuousLinearMap.smulRightL ℝ ℝ F (1 : ℝ →L[ℝ] ℝ)).contMDiff.comp hX) n s
    (div_pos hε (add_pos_of_nonneg_of_pos hB one_pos))
  filter_upwards [h1] with t h1
  have h2 := h1 (fun _ => 1) contMDiff_const
  simp only [_root_.sub_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, one_smul] at h2
  refine h2.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) hε.le

end FarTopology.InstantonClosed.Cylinder

namespace FurtherProofs.MonopoleKnot.DataPath

open FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

/-- The term of order zero of the extended Hessian at the trivial pair at the time `t`. -/
def trivialTerm (t : ℝ) : Y → SpinorPair →L[ℝ] SpinorPair :=
  sliceTerm (Y := Y) (P.datum t).field 0 (P.isLocalFrameOn t)

/-- The directions of the fields form a smooth family. -/
theorem contMDiff_direction_datum : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
    fun p : ℝ × Y => SeibergWitten.direction (P.isLocalFrameOn p.1)
      ((P.datum p.1).field : (y : Y) → TangentSpace (𝓡 3) y) p.2 :=
  ((SeibergWitten.contMDiff_direction (M := Y) (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero).comp contMDiff_snd).congr fun p =>
      (direction_datum p.1 p.2).trans (direction_datum 0 p.2).symm

/-- The terms of order zero depend smoothly on the time. -/
theorem contMDiff_trivialTerm : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
    fun p : ℝ × Y => P.trivialTerm p.1 p.2 := by
  let u (t : ℝ) : (y : Y) → TangentSpace (𝓡 3) y := (P.datum t).field
  refine contMDiff_clm_of_apply fun v => (tripleValue.contMDiff.comp
    (SeibergWitten.contMDiff_linearizationSymbol_family (P.isLocalFrameOn 0) P.isLocalFrameOn
      (P.contMDiff_frameMatrix 0) (u := u) P.contMDiff_direction_datum
        (valueTriple v, 0))).congr fun p => ?_
  have h : P.trivialTerm p.1 p.2 v = tripleValue (SeibergWitten.linearizationSymbol
    (P.isLocalFrameOn p.1) (u p.1) p.2 ((2 : ℝ) • (0 : ℍ[ℝ])) 0 (valueTriple v, 0)) := rfl
  rw [h, smul_zero]
  rfl

/-- The gradient at the trivial pair is a one-form which depends smoothly on the time. -/
theorem exists_gradient_zero_eq : ∃ c : ℝ → Y → Fin 3 → ℝ,
    (ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => c p.1 p.2) ∧
      ∀ t, gradient (P.isLocalFrameOn t) (P.datum t).field (P.datum t).perturbation 0 =
        (c t, 0) := by
  let u (t : ℝ) : (y : Y) → TangentSpace (𝓡 3) y := (P.datum t).field
  have hn := P.contMDiff_direction_datum
  have hd (i : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y =>
      frameDeriv (P.frame p.1) i (SeibergWitten.direction (P.isLocalFrameOn p.1) (u p.1)) p.2 :=
    SeibergWitten.contMDiff_frameDeriv_family' (P.isLocalFrameOn 0) (P.contMDiff_frameMatrix 0) i
      (F := fun t => SeibergWitten.direction (P.isLocalFrameOn t) (u t)) hn
  have hcd : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      q.1 ⬝ᵥ crossProduct q.2.1 q.2.2 := by
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    fun_prop
  refine ⟨fun t y k => starCurvature (P.isLocalFrameOn t) (u t) 0 y k + P.form t y k,
    contMDiff_pi_space.2 fun k => ContMDiff.add ?_ (contMDiff_pi_space.1 P.contMDiff_form k),
    fun t => ?_⟩
  · refine ((hcd.comp_contMDiff (hn.prodMk_space ((hd (k + 1)).prodMk_space
      (hd (k + 2))))).neg).congr fun p => ?_
    simp [starCurvature, SeibergWitten.curvature, frameDeriv_fun_const]
    rfl
  · refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
    · simp [MonopoleFloer.gradient, SeibergWitten.quadratic, SeibergWitten.spinorInner,
        SeibergWitten.clifford]
      rfl
    · have h (i : Fin 3) : frameDeriv (P.frame t) i (0 : Y → ℍ[ℝ]) y = 0 :=
        frameDeriv_fun_const (P.frame t) i (0 : ℍ[ℝ]) y
      simp [MonopoleFloer.gradient, diracOperator, h, SeibergWitten.dirac,
        SeibergWitten.spinorDeriv, SeibergWitten.clifford]
      rfl

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **The extended Hessians at near times** differ by small multiples of the norm in the next
order. -/
theorem eventually_jetNorm_systemApply_sub_le (t : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ v : Y → SpinorPair, ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ v →
      jetNorm (P.frame t) k (systemApply sliceSymbol (P.trivialTerm s) (P.frame s) v -
        systemApply sliceSymbol (P.trivialTerm t) (P.frame t) v) ≤
          ε * jetNorm (P.frame t) (k + 1) v := by
  have he := P.isLocalFrameOn t
  have h1 (s : ℝ) (v : Y → SpinorPair) (y : Y) :
      systemApply sliceSymbol (P.trivialTerm s) (P.frame s) v y =
        ∑ j, (∑ i, frameMatrix he (P.frame s) y i j • sliceSymbol i)
          (frameDeriv (P.frame t) j v y) + P.trivialTerm s y (v y) := by
    simp only [systemApply, frameDeriv_eq_sum_frameMatrix_smul he (P.frame s), map_sum, map_smul,
      _root_.sum_apply, _root_.smul_apply]
    rw [Finset.sum_comm]
  filter_upwards [eventually_jetNorm_firstOrder_sub_le he (Z := fun j s y =>
    ∑ i, frameMatrix he (P.frame s) y i j • sliceSymbol i)
    (fun j => ContMDiff.sum fun i _ => (P.contMDiff_frameMatrix t i j).smul contMDiff_const)
    P.contMDiff_trivialTerm k t hε] with s hs v hv
  exact (le_of_eq (congrArg _ (funext fun y => by rw [Pi.sub_apply, h1, h1]))).trans (hs v hv)

omit [ConnectedSpace Y] in
/-- **The components of a pair at near times** differ by small multiples of its norm. -/
theorem eventually_fieldNorm_transfer_sub_le_mul (t : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ x : MonopoleFloer.Field Y, IsSmoothField x →
      fieldNorm (P.frame t) k (P.transfer t s x - x) ≤ ε * fieldNorm (P.frame t) k x := by
  have he := P.isLocalFrameOn t
  set δ := ε / ((k + 1) * (9 * 2 ^ k))
  have hδ : 0 < δ := by positivity
  have h0 (i j : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞ fun p : ℝ × Y =>
      ContinuousLinearMap.mul ℝ ℝ (frameMatrix he (P.frame p.1) p.2 i j) :=
    (ContinuousLinearMap.mul ℝ ℝ).contMDiff.comp (P.contMDiff_frameMatrix t i j)
  have h1 (i j : Fin 3) := eventually_jetNorm_clm_sub_le he (X := fun s y =>
    ContinuousLinearMap.mul ℝ ℝ (frameMatrix he (P.frame s) y i j)) (h0 i j) k t hδ
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (h1 i)] with s hs x hx
  have h2 := isSmoothField_transfer (P := P) (s := t) (t := s) hx
  have h3 : IsSmoothField (P.transfer t s x - x) := ⟨h2.1.sub hx.1, h2.2.sub hx.2⟩
  have h4 := (jetNorm_component_le he hx k).2
  have h5 (i : Fin 3) : (fun y => (P.transfer t s x - x).1 y i) = ∑ j, fun y =>
      (ContinuousLinearMap.mul ℝ ℝ (frameMatrix he (P.frame s) y i j) -
        ContinuousLinearMap.mul ℝ ℝ (frameMatrix he (P.frame t) y i j)) (x.1 y j) := by
    funext y
    simp [transfer, Matrix.mulVec, dotProduct, SeibergWitten.frameMatrix_self, Matrix.one_apply,
      Finset.sum_sub_distrib]
  have h6 (i : Fin 3) : jetNorm (P.frame t) k (fun y => (P.transfer t s x - x).1 y i) ≤
      3 * (δ * (2 ^ k * fieldNorm (P.frame t) k x)) := by
    have h7 (j : Fin 3) := contMDiff_pi_space.1 hx.1 j
    rw [h5]
    have h8 (r : ℝ) (j : Fin 3) := (h0 i j).comp (contMDiff_const (c := r).prodMk contMDiff_id)
    refine (jetNorm_sum_le he k _ fun j => ((h8 s j).sub (h8 t j)).clm_apply (h7 j)).trans
      ((Finset.sum_le_sum fun j _ => (hs i j _ (h7 j)).trans
        (mul_le_mul_of_nonneg_left (h4 j) hδ.le)).trans_eq ?_)
    simp
  have h7 : (P.transfer t s x - x).2 = 0 := sub_self _
  have h8 : jetNorm (P.frame t) k (0 : Y → ℍ[ℝ]) ≤ 0 := by
    simpa using jetNorm_sum_le he k (∅ : Finset (Fin 3)) (f := fun _ _ => (0 : ℍ[ℝ])) fun _ =>
      contMDiff_const
  refine (fieldNorm_le_jetNorm he h3 k).trans ?_
  rw [h7]
  refine (mul_le_mul_of_nonneg_left (add_le_add h8 (Finset.sum_le_sum fun i _ => h6 i))
    (by positivity)).trans_eq ?_
  simp only [δ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end FurtherProofs.MonopoleKnot.DataPath
