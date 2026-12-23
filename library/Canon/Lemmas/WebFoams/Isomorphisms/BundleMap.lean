/-
Isomorphisms of bifold bundles as maps of bundles of quaternion algebras.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Transport
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapForms
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Critical

/-!
# Isomorphisms of bifold bundles

An isomorphism of bifold bundles gives isomorphisms of the fibres of their bundles of quaternion
algebras.  They are a map of these bundles over the identity, under which the same connections
correspond.

## Main definitions

* `WebFoams.fibreTurn τ`: the isomorphisms of the fibres.

## Main results

* `WebFoams.isBundleMap_fibreTurn`: isomorphisms of bifold bundles are maps of bundles.
* `WebFoams.carries_iff`: connections which correspond.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame (vecPart)
open GaugeAnalysis.Marking (carriedForm carries_carriedForm isConnection_carriedForm)
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)
open FurtherProofs.InstantonKnot.Official (coordinates exists_contDiff_quaternionTurn
  quaternionTurn quaternionTurn_mul quaternionTurn_mul_apply quaternionTurn_spinValue_of_mul
  re_add_imQuaternion_vecPart)
open FurtherProofs FurtherProofs.Orbifold FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.Orbifold.Official

noncomputable section

namespace WebFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {τ : FrameZeroForm A}

/-- The changes of frames of isomorphic bundles, also at singular points. -/
theorem mul_frameChange (hτ : P.IsBundleIso Q τ) {i j : A.Index} {U : Set (Coord n)}
    {ψ : Coord n → Coord n} {h k : Coord n → End3} {r : Coord n} (hh : IsFrameChange P i j U ψ h)
    (hk : IsFrameChange Q i j U ψ k) (hr : r ∈ U) : k r * τ i r = τ j (ψ r) * h r := by
  refine eqOn_of_isFree (T := A.axes i) hh.isLift.1
    (hk.contDiffOn.continuousOn.mul ((hτ.1 i).continuousOn.mono hh.isLift.2.1))
    (((hτ.1 j).continuousOn.comp hh.isLift.2.2.2.1.continuousOn hh.isLift.2.2.1).mul
      hh.contDiffOn.continuousOn) (fun x hx hf => ?_) hr
  show k x * τ i x = τ j (ψ x) * h x
  rw [hh.apply_eq hx hf, hk.apply_eq hx hf]
  exact hτ.2.2 i j x (ψ x) ⟨hh.isLift.2.1 hx, hf⟩ ⟨hh.isLift.2.2.1 hx,
    (isFree_iff_of_isLift hh.isLift hx).2 hf⟩ (hh.isLift.2.2.2.2 x hx).symm

variable [LindelofSpace M] [T2Space M]

/-- The changes of frames of isomorphic bundles along a move. -/
theorem mul_rotation (hτ : P.IsBundleIso Q τ) {m : Move 𝓘(ℝ, Coord n) (Bifold A)} {y z : Over A}
    (hy : y ∈ (move m).source) (hz : move m y = z) :
    rotation Q m y * τ y.index y.coord = τ z.index z.coord * rotation P m y := by
  obtain ⟨U, ψ, h, hh, hU, hψ, hr, hm⟩ := exists_isFrameChange_move P hy hz
  obtain ⟨V, φ, k, hk, hV, -, hr', hm'⟩ := exists_isFrameChange_move Q hy hz
  have h1 (x : Coord n) (hx : x ∈ U ∩ V) : φ x = ψ x := by
    have h2 := congrArg Over.coord ((hm' x hx.2).symm.trans (hm x hx.1))
    rwa [Over.coord_mk (hh.isLift.2.2.1 hx.1), Over.coord_mk (hk.isLift.2.2.1 hx.2)] at h2
  have h2 := hh.mono (hh.isLift.1.inter hk.isLift.1) inter_subset_left
  have h3 := mul_frameChange hτ h2 ⟨h2.isLift, hk.contDiffOn.mono inter_subset_right,
    fun hx hf => (hk.apply_eq hx.2 hf).trans (by rw [h1 _ hx])⟩ ⟨hU, hV⟩
  rwa [hr, hr', hψ] at h3

/-- The isomorphisms of the fibres of the bundles of quaternion algebras under the rotations `τ` of
the frames. -/
def fibreTurn (τ : FrameZeroForm A) (p : Bifold A) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  quaternionTurn (τ (Over.index (lift p : Over A)) (Over.coord (lift p : Over A)))

theorem fibreTurn_mul (τ : FrameZeroForm A) (p : Bifold A) (v w : ℍ[ℝ]) :
    fibreTurn τ p (v * w) = fibreTurn τ p v * fibreTurn τ p w := quaternionTurn_mul _ v w

/-- **Sections** which are carried by an isomorphism. -/
theorem toSection_conjSection (hτ : P.IsBundleIso Q τ) {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ)
    (p : Bifold A) : toSection (conjSection τ γ) p = fibreTurn τ p (toSection γ p) := by
  have h1 := hτ.2.1 _ _ (Over.coord_mem (lift p : Over A))
  refine (quaternionTurn_spinValue_of_mul h1 (hγ.2.2.1 _ _) ?_).symm
  rw [conjSection, mul_assoc, h1.1, mul_one]

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {B B₁ C : FrameOneForm A}

/-- **One-forms** which are carried by an isomorphism. -/
theorem toForm_conjForm (hτ : P.IsBundleIso Q τ) {b : FrameOneForm A} (hb : P.IsOneForm b)
    (p : Bifold A) (l : Fin n) :
    toForm g hA (conjForm τ b) p l = fibreTurn τ p (toForm g hA b p l) := by
  let y : Over A := lift p
  let c : Fin n → ℝ := coordinates (overAtlas A) y.index y ((overFrame g hA).frame l y)
  have h1 := hτ.2.1 _ _ y.coord_mem
  have h2 (b : FrameOneForm A) : toForm g hA b p l = spinValue (∑ ν, c ν • b y.index y.coord ν) :=
    (toForm_over g hA (overForm b) y l).trans (congrArg spinValue (formValue_over (overForm b) y _))
  rw [h2, h2]
  refine (quaternionTurn_spinValue_of_mul h1 ?_ ?_).symm
  · rw [star_sum_end3, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ => by rw [star_smul_end3, hb.2.2.1, smul_neg]
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_mul_end3, mul_smul_end3, conjForm, mul_assoc, h1.1, mul_one]

variable (hB : P.IsConnection B) (hC : Q.IsConnection C)

/-- The covariant derivatives of a section, with another connection. -/
private theorem deriv_toSection (hB₁ : P.IsConnection B₁) {γ : FrameZeroForm A}
    (hγ : P.IsZeroForm γ) (i : Fin n) (p : Bifold A) :
    (quaternionBundle g ho hA hB).deriv i (toSection γ) p =
      toForm g hA (covDeriv B₁ γ) p i - ⁅toForm g hA (B₁ - B) p i, toSection γ p⁆ := by
  rw [← covForm_toSection g ho hA hB hB₁ hγ, QuaternionBundle.covForm_apply, add_sub_cancel_right]

/-- **Isomorphic bifold bundles** have isomorphic bundles of quaternion algebras. -/
theorem isCoveredLift_fibreTurn (hτ : P.IsBundleIso Q τ) (p : Bifold A) :
    (quaternionBundle g ho hA hB).toMetricBundle.IsCoveredLift
      (quaternionBundle g ho hA hC).toMetricBundle (.refl (Bifold A)) (fibreTurn τ) p
        (.refl (Over A)) fun y => fibreTurn τ (proj y) := by
  have h1 {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B) :
      (quaternionBundle g ho hA hB).cover.IsCovered (overQuaternions g hA hB).toMetricBundle
        (.refl _) fun y => quaternionTurn (rotation P (base y) (lift (proj y))) :=
    InstantonKnot.MetricBundle.isCovered_of_forall fun _ _ _ hφ =>
      (isInvariant_overQuaternions g ho hA hB).isSmoothAt_cover.2 hφ
  have h2 : (overQuaternions g hA hB).IsCovered (overQuaternions g hA hC).toMetricBundle
      (.refl _) fun y => quaternionTurn (τ y.index y.coord) := by
    intro a b y _ _ _
    obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
    refine ((hΛ.contDiffAt.comp _ ((hτ.1 y.index).contDiffAt ((A.isOpen_domain _).mem_nhds
      y.coord_mem))).contMDiffAt.comp y Over.contMDiff_coord.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(Over.isOpen_index_eq y.index).mem_nhds rfl] with z hz
    refine ContinuousLinearMap.ext fun v => ?_
    have h3 : z.index = y.index := hz
    show (overQuaternions g hA hC).turn a z (quaternionTurn (τ z.index z.coord)
      (((overQuaternions g hA hB).turn b z).symm v)) = Λ (τ y.index z.coord) v
    rw [turn_overQuaternions, turn_overQuaternions, ← h3, hΛ' _ (hτ.2.1 _ _ z.coord_mem)]
    rfl
  have h3 := (h1 hB).trans (h2.trans ((h1 hC).symm contMDiffOn_id) contMDiffOn_id) contMDiffOn_id
  have h4 {P : BifoldBundle A} (y : Over A) :
      IsRotation (rotation P (base y) (lift (proj y))) := by
    obtain ⟨U, ψ, h, hh, hU, -, hr, -⟩ :=
      exists_isFrameChange_move P (lift_mem_source y) (move_base y)
    exact hr ▸ hh.isRotation hU
  refine ⟨isLift_refl p, fun a b y _ ha hb => (h3 a b y (by simp) ha hb).congr_of_eventuallyEq
    (.of_forall fun z => ?_), fun _ _ => rfl⟩
  have h5 (v : ℍ[ℝ]) : fibreTurn τ (proj z) v =
      (quaternionTurn (rotation Q (base z) (lift (proj z)))).symm (quaternionTurn
        (τ (Over.index z) (Over.coord z))
          (quaternionTurn (rotation P (base z) (lift (proj z))) v)) := by
    rw [LinearIsometryEquiv.eq_symm_apply, fibreTurn,
      ← quaternionTurn_mul_apply (h4 z) (hτ.2.1 _ _ (Over.coord_mem _)),
      ← quaternionTurn_mul_apply (hτ.2.1 _ _ (Over.coord_mem z)) (h4 z),
      mul_rotation hτ (lift_mem_source z) (move_base z)]
  exact ContinuousLinearMap.ext fun v => congrArg _ (h5 _)

/-- **Isomorphisms of bifold bundles are maps of bundles.**  The connections `B` and `C` of the
bundles differ by a one-form, which is known if `C` corresponds to the connection `B₁`. -/
theorem isBundleMap_fibreTurn (hτ : P.IsBundleIso Q τ) (hB₁ : P.IsConnection B₁)
    (h : Carries τ B₁ C) :
    (quaternionBundle g ho hA hB).IsBundleMap (quaternionBundle g ho hA hC) (.refl (Bifold A))
      (fibreTurn τ) (fun _ => 1) (toForm g hA (B₁ - B)) := by
  set F := quaternionBundle g ho hA hB
  set F' := quaternionBundle g ho hA hC
  have h0 : (metricFrame g ho hA).IsPositive (metricFrame g ho hA) (.refl (Bifold A)) :=
    F.toMetricBundle.isIdentification_refl.toIsIdentification.isPositive
  have h1 (p : Bifold A) : (metricFrame g ho hA).cover.derivMatrix (metricFrame g ho hA).cover
      (OpenPartialHomeomorph.refl (Over A)) (lift p) = 1 := by
    refine (metricFrame g ho hA).cover.eq_of_sum_smul_frame_eq (x := lift p) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ _ _ i).symm.trans ?_
    show mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) id (lift p : Over A) _ = _
    rw [mfderiv_id]
    simp [Matrix.one_apply]
  obtain ⟨b, hb⟩ := QuaternionBundle.exists_isBundleMap_of_derivMatrix (F := F') (F' := F) h0
    (fibreTurn_mul τ) fun p _ => ⟨_, _, isCoveredLift_fibreTurn g ho hA hB hC hτ p, h1 p⟩
  have h2 (p : Bifold A) (hp : (lift p : Over A) ∈ regular) : b p = toForm g hA (B₁ - B) p := by
    refine PiLp.ext fun i => sub_eq_zero.1
      (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun v => ?_)
    · rw [Quaternion.re_sub, hb.re_eq_zero, zero_sub, neg_eq_zero]
      exact FlatModel.spin_re _
    obtain ⟨γ, hγ, hv⟩ := exists_isZeroForm_apply_eq g ho hA hB (Over.coord_mem (lift p : Over A))
      (mem_regular_iff.1 hp) v
    have h3 := isZeroForm_conjSection hτ hγ
    have h4 (l : Fin n) : F'.deriv l (toSection (conjSection τ γ)) p =
        fibreTurn τ p (toForm g hA (covDeriv B₁ γ) p l) := by
      have h5 : (fun i => (A.domain i).indicator (covDeriv C (conjSection τ γ) i)) =
          conjForm τ fun i => (A.domain i).indicator (covDeriv B₁ γ i) := by
        funext i x μ
        by_cases hx : x ∈ A.domain i
        · rw [conjForm, indicator_of_mem hx, indicator_of_mem hx, covDeriv_conj hτ h hγ hx]
        · rw [conjForm, indicator_of_notMem hx, indicator_of_notMem hx]
          simp
      rw [deriv_toSection g ho hA hC hC h3, toForm_sub, sub_self, ← toForm_indicator, h5,
        toForm_conjForm g hA hτ (isOneForm_covDeriv hB₁ hγ), toForm_indicator]
      simp [Ring.lie_def]
    have h5 : (fun y => (fibreTurn τ y).symm (toSection (conjSection τ γ) y)) = toSection γ :=
      funext fun y => by
        rw [toSection_conjSection hτ hγ, LinearIsometryEquiv.symm_apply_apply]
    have h6 := hb.deriv_comp i (mem_univ p) ((isSmooth_toSection g ho hA hC h3).isDiffAt p)
    have h7 : toSection γ p = imQuaternion (vecPart v) :=
      (congrArg spinValue hv).trans (spinValue_skewOf v)
    have h8 : ⁅toForm g hA (B₁ - B) p i, imQuaternion (vecPart v)⁆ =
        ⁅b p i, imQuaternion (vecPart v)⁆ := by
      rw [← h7]
      refine sub_right_injective (b := toForm g hA (covDeriv B₁ γ) p i) ?_
      refine (deriv_toSection g ho hA hB hB₁ hγ i p).symm.trans ((congrArg (F.deriv i · p)
        h5.symm).trans (h6.trans (congrArg₂ (· - ·) ?_ (congrArg _ (congrFun h5 p)))))
      simp only [OpenPartialHomeomorph.refl_apply, id, h4, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        LinearIsometryEquiv.symm_apply_apply]
    rw [Ring.lie_def, Ring.lie_def, ← sub_eq_zero] at h8
    rw [Ring.lie_def, ← re_add_imQuaternion_vecPart v, mul_add, add_mul, Quaternion.coe_commutes,
      add_sub_add_left_eq_sub, ← neg_eq_zero, ← h8, sub_mul, mul_sub]
    abel
  have h3 : b = toForm g hA (B₁ - B) := funext fun p => by
    have h4 := eq_of_eventually_regular (u := (lift p : Over A))
      (ContMDiffAt.continuousAt (hb.isSmoothAt_shift (mem_univ p)))
      (ContMDiffAt.continuousAt ((isSmooth_toForm g ho hA hB (isOneForm_sub hB₁ hB)).isSmoothAt p))
      (.of_forall fun y hy => ?_)
    · have h5 := (F.forms.cover.turn _ _).injective h4
      rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h5
    · exact congrArg (F.forms.cover.turn _ y) (h2 (proj y) (lift_mem_regular_iff.2 hy))
  exact h3 ▸ hb

include hC in
/-- **Connections correspond** under an isomorphism of bifold bundles if and only if they do under
the map of bundles. -/
theorem carries_iff (hτ : P.IsBundleIso Q τ) (hB₁ : P.IsConnection B₁) (h : Carries τ B₁ C)
    {B₂ C₂ : FrameOneForm A} (hB₂ : P.IsConnection B₂) (hC₂ : Q.IsConnection C₂) :
    Carries τ B₂ C₂ ↔ toForm g hA (B₂ - B) = fun p =>
      formMap 1 (fibreTurn τ p).symm (toForm g hA (C₂ - C) p) + toForm g hA (B₁ - B) p := by
  have h1 {C₂ : FrameOneForm A} (hC₂ : Q.IsConnection C₂) (h' : Carries τ B₂ C₂) :
      toForm g hA (B₂ - B) = fun p =>
        formMap 1 (fibreTurn τ p).symm (toForm g hA (C₂ - C) p) + toForm g hA (B₁ - B) p := by
    have h2 : C₂ - C = conjForm τ (B₂ - B₁) := by
      funext i x μ
      by_cases hx : x ∈ A.domain i
      · have h3 : (C₂ i x μ - C i x μ) * τ i x = τ i x * (B₂ i x μ - B₁ i x μ) := by
          rw [sub_mul, h' i x hx μ, h i x hx μ, mul_sub]
          abel
        show C₂ i x μ - C i x μ = τ i x * (B₂ i x μ - B₁ i x μ) * star (τ i x)
        rw [← h3, mul_assoc, mul_star_of_isRotation (hτ.2.1 i x hx), mul_one]
      · have h3 : (C₂ - C) i x = 0 := by
          show C₂ i x - C i x = 0
          rw [hC₂.2.1 i x hx, hC.2.1 i x hx, sub_zero]
        rw [h3, conjForm, show (B₂ - B₁) i x = 0 by
          show B₂ i x - B₁ i x = 0
          rw [hB₂.2.1 i x hx, hB₁.2.1 i x hx, sub_zero]]
        simp
    funext p
    ext1 l
    rw [PiLp.add_apply, formMap_one_apply, h2, toForm_conjForm g hA hτ (isOneForm_sub hB₂ hB₁),
      LinearIsometryEquiv.symm_apply_apply]
    simp only [toForm_sub, Pi.sub_apply, PiLp.sub_apply]
    abel
  refine ⟨h1 hC₂, fun h2 => ?_⟩
  have h3 := isConnection_carriedForm hτ hB₂
  have h4 := h2.symm.trans (h1 h3 (carries_carriedForm hτ))
  have h5 : toForm g hA (C₂ - C) = toForm g hA (carriedForm τ B₂ - C) := funext fun p => by
    have h6 := add_right_cancel (congrFun h4 p)
    ext1 l
    have h7 := congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => fibreTurn τ p (a l)) h6
    simpa only [formMap_one_apply, LinearIsometryEquiv.apply_symm_apply] using h7
  have h6 := congrArg (ofForm g hA Q) h5
  rw [ofForm_toForm g hA (isOneForm_sub hC₂ hC), ofForm_toForm g hA (isOneForm_sub h3 hC),
    sub_left_inj] at h6
  exact h6 ▸ carries_carriedForm hτ

end WebFoams
