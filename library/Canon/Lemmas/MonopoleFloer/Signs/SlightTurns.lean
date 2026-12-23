/-
Isomorphisms of four-manifolds with ends which turn the frames slightly.
-/
import Canon.Lemmas.MonopoleFloer.Signs.PairStructure
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TransportedSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.NearStructures
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Slight turns of the frames

An isomorphism of spin-c structures over four-manifolds with cylindrical ends may turn the frames.
If it turns them slightly, it is nearly complex linear on pairs.  So it keeps the complex signs of
the linearised monopole equations at complex linear limits.

## Main definition

* `FurtherProofs.MonopoleKnot.SpinTurn.IsSlight`: slight turns.

## Main results

* `FurtherProofs.MonopoleKnot.SpinTurn.exists_isSlight`: rotations near the identity.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.isMultiple_complexSigns`: the signs.
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter Function Manifold MeasureTheory Set WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ} {T : MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The inverse of a field of linear isomorphisms which carries smooth sections to smooth ones does
so, too. -/
theorem isSmooth_inverse {F : MetricBundle T V} {Y : M → V →L[ℝ] V}
    (hY : ∀ u, F.IsSmooth u → F.IsSmooth fun x => Y x (u x)) (h : ∀ x, (Y x).IsInvertible)
    {u : M → V} (hu : F.IsSmooth u) : F.IsSmooth fun x => (Y x).inverse (u x) := by
  refine isSmooth_iff.2 fun x => ?_
  choose e he using h
  let t (y : M) : V ≃L[ℝ] V := (F.turn (T.index x) y).toContinuousLinearEquiv
  let A (y : M) : V ≃L[ℝ] V := (t y).symm.trans ((e y).trans (t y))
  have h1 : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ (fun y => (A y : V →L[ℝ] V)) x :=
    contMDiffAt_clm_of_apply fun p => by
      obtain ⟨s, hs, hp⟩ := F.exists_read_eventuallyEq (T.mem_source_index x) p
      refine ContMDiffAt.congr_of_eventuallyEq ((hY s hs).isSmoothAt x) (hp.mono fun y hy => ?_)
      show t y (e y ((t y).symm p)) = t y (Y y (s y))
      rw [← he, ← hy]
      exact congrArg (fun v => t y (e y v)) ((t y).symm_apply_apply (s y))
  have h2 := ((contDiffAt_map_inverse (A x)).comp_contMDiffAt (f := fun y => (A y : V →L[ℝ] V))
    h1).clm_apply (hu.isSmoothAt x)
  refine h2.congr_of_eventuallyEq (.of_forall fun y => ?_)
  have h3 : (A y : V →L[ℝ] V).inverse = (A y).symm := ContinuousLinearMap.inverse_equiv _
  show t y ((Y y).inverse (u y)) = (A y : V →L[ℝ] V).inverse (t y (u y))
  rw [h3, ← he, ContinuousLinearMap.inverse_equiv]
  exact (congrArg (fun v => t y ((e y).symm v)) ((t y).symm_apply_apply (u y))).symm

end FurtherProofs.InstantonKnot.MetricBundle

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

private theorem norm_pairI (p : PairSpace) : ‖pairI p‖ = ‖p‖ := by
  rw [← slicePair.norm_map (pairI p), slicePair_pairI, slicePairI_apply, ← slicePair.norm_map p]
  have h1 : ‖phase Complex.I (slicePair p).snd‖ = ‖(slicePair p).snd‖ := by
    rw [norm_phase, Complex.norm_I, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((prod_norm_sq_eq_of_L2 _).trans
    ((congrArg₂ (fun a b : ℝ => a ^ 2 + b ^ 2) ((formI ℝ).norm_map (slicePair p).fst) h1).trans
      (prod_norm_sq_eq_of_L2 (slicePair p)).symm))

/-- Gauge transformations are complex linear. -/
private theorem turnIsometry_pairI (z : Circle) (p : PairSpace) :
    turnIsometry z (pairI p) = pairI (turnIsometry z p) := by
  refine slicePair.injective ?_
  rw [slicePair_pairI]
  refine ofLp_injective 2 (Prod.ext rfl ?_)
  show phase (z : ℂ) (phase Complex.I p.snd) = phase Complex.I (phase (z : ℂ) p.snd)
  rw [← phase_mul, ← phase_mul, mul_comm]

/-- The rotations of the frames nearly keep the complex structure of pairs. -/
structure SpinTurn.IsSlight {M : Type*} [TopologicalSpace M] (A : SpinTurn M) : Prop where
  norm_pair_sub_le (x : M) (p : PairSpace) : ‖pairI (A.pair x p) - A.pair x (pairI p)‖ ≤ ‖p‖
  norm_target_sub_le (x : M) (p : PairSpace) : ‖pairI (A.target x p) - A.target x (pairI p)‖ ≤ ‖p‖

private theorem continuous_valueTurn : Continuous PropertyP.valueTurn := by
  refine continuous_matrix fun i j => Fin.cases continuous_const (fun i => ?_) i
  refine Fin.cases continuous_const (fun j => ?_) j
  show Continuous fun R : Matrix (Fin 4) (Fin 4) ℝ => R 0 0 * R i.succ j.succ -
    R 0 j.succ * R i.succ 0 + (R 0 (j + 1).succ * R i.succ (j + 2).succ -
      R 0 (j + 2).succ * R i.succ (j + 1).succ)
  fun_prop

/-- **Rotations near the identity** turn the frames slightly. -/
theorem SpinTurn.exists_isSlight : ∃ O ∈ 𝓝 (1 : Matrix (Fin 4) (Fin 4) ℝ), ∀ {M : Type*}
    [TopologicalSpace M] {A : SpinTurn M}, (∀ x, A.matrix x ∈ O) → A.IsSlight := by
  let f (R : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ‖pairI ∘L matrixMap R - matrixMap R ∘L pairI‖
  have hf : Continuous f := ((continuous_const.clm_comp continuous_matrixMap).sub
    (continuous_matrixMap.clm_comp continuous_const)).norm
  have hf1 : f 1 < 1 := by
    show ‖pairI ∘L matrixMap 1 - matrixMap 1 ∘L pairI‖ < 1
    rw [matrixMap_one, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, sub_self]
    exact (norm_zero (E := PairSpace →L[ℝ] PairSpace)).trans_lt one_pos
  have h1 : ∀ᶠ R in 𝓝 1, f R ≤ 1 := hf.continuousAt.eventually_le_const hf1
  have h2 : ∀ᶠ R in 𝓝 1, f (PropertyP.valueTurn R) ≤ 1 :=
    (hf.comp continuous_valueTurn).continuousAt.eventually_le_const (by
      rwa [comp_apply, valueTurn_one])
  have h3 {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : f R ≤ 1) (p : PairSpace) :
      ‖pairI (matrixMap R p) - matrixMap R (pairI p)‖ ≤ ‖p‖ :=
    ((pairI ∘L matrixMap R - matrixMap R ∘L pairI).le_of_opNorm_le hR p).trans_eq (one_mul _)
  refine ⟨_, h1.and h2, fun {M _ A} hA => ⟨fun x p => ?_, fun x p => ?_⟩⟩
  · refine (congrArg norm (ofLp_injective 2 (Prod.ext ?_ ?_))).trans_le (h3 (hA x).1 p)
    · rfl
    · show phase Complex.I ((A.left x : ℍ[ℝ]) * p.snd) - A.left x * phase Complex.I p.snd =
        phase Complex.I p.snd - phase Complex.I p.snd
      rw [phase_apply, phase_apply, mul_assoc, sub_self, sub_self]
  · refine (congrArg norm (ofLp_injective 2 (Prod.ext ?_ ?_))).trans_le (h3 (hA x).2 p)
    · rfl
    · show phase Complex.I ((A.right x : ℍ[ℝ]) * p.snd) - A.right x * phase Complex.I p.snd =
        phase Complex.I p.snd - phase Complex.I p.snd
      rw [phase_apply, phase_apply, mul_assoc, sub_self, sub_self]

section Isometries

variable {e : PairSpace ≃ₗᵢ[ℝ] PairSpace} (he : ∀ v, ‖pairI (e v) - e (pairI v)‖ ≤ ‖v‖)
include he

private theorem norm_pairI_turn_sub_le (z : Circle) (v : PairSpace) :
    ‖pairI (e.trans (turnIsometry z) v) - e.trans (turnIsometry z) (pairI v)‖ ≤ ‖v‖ := by
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, ← turnIsometry_pairI,
    ← map_sub, LinearIsometryEquiv.norm_map]
  exact he v

/-- An isometry which is nearly complex linear. -/
private theorem norm_add_le_norm (v : PairSpace) : ‖v + pairI (e.symm (pairI (e v)))‖ ≤ ‖v‖ := by
  have h1 : v + pairI (e.symm (pairI (e v))) = pairI (e.symm (pairI (e v) - e (pairI v))) := by
    simp only [map_sub, e.symm_apply_apply, pairI_pairI, sub_neg_eq_add, add_comm]
  rw [h1, norm_pairI, e.symm.norm_map]
  exact he v

private theorem norm_le_norm_sub {s : ℝ} (hs : 0 ≤ s) (v : PairSpace) :
    ‖v‖ ≤ ‖v - s • e (pairI (e.symm (pairI v)))‖ := by
  have h1 := he (e.symm v)
  rw [e.apply_symm_apply, e.symm.norm_map] at h1
  have h2 : v - s • e (pairI (e.symm (pairI v))) =
      (1 + s) • v - s • e (pairI (e.symm (pairI v - e (pairI (e.symm v))))) := by
    simp only [map_sub, e.symm_apply_apply, pairI_pairI, map_neg, e.apply_symm_apply]
    module
  rw [h2]
  have h3 : ‖s • e (pairI (e.symm (pairI v - e (pairI (e.symm v)))))‖ ≤ s * ‖v‖ := by
    rw [norm_smul, e.norm_map, norm_pairI, e.symm.norm_map, Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left h1 hs
  have h4 := norm_sub_norm_le ((1 + s) • v)
    (s • e (pairI (e.symm (pairI v - e (pairI (e.symm v))))))
  rw [norm_smul, Real.norm_of_nonneg (add_nonneg zero_le_one hs)] at h4
  linarith

end Isometries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4}
  {S' : SpincBundle T'}

namespace SpincBundle.Transport

variable (F : S'.Transport S)

/-- The complex structure which corresponds to that of the pairs at a point. -/
private def turnedI (y : M) : PairSpace →L[ℝ] PairSpace :=
  (F.linear (F.equiv.symm y)).symm.toContinuousLinearMap ∘L pairI ∘L
    (F.linear (F.equiv.symm y)).toContinuousLinearMap

private theorem linear_turnedI (x : M') (p : PairSpace) :
    F.linear x (F.turnedI (F.map x) p) = pairI (F.linear x p) := by
  have h1 : F.equiv.symm (F.map x) = x := F.equiv.symm_apply_apply x
  rw [turnedI, h1]
  exact (F.linear x).apply_symm_apply _

/-- The isometry of the pairs in orthonormal frames. -/
private def frameIsometry (x : M') : PairSpace ≃ₗᵢ[ℝ] PairSpace :=
  (F.rotation.pair (F.map x)).trans (turnIsometry (F.phase x))

private theorem linear_framePairI (x : M') (p : PairSpace) :
    F.linear x (framePairI (F.metric.toFun (F.map x)) p) =
      F.frameIsometry x (pairI ((F.frameIsometry x).symm (F.linear x p))) := by
  have h1 (p : PairSpace) : F.linear x p =
      F.frameIsometry x (matrixMap (F.metric.toFun (F.map x)) p) :=
    congrArg (F.frameIsometry x) ((stretchEquiv_apply F.metric (fun _ => p) (F.map x)).trans
      (matrixMap_apply F.metric (fun _ => p) (F.map x)).symm)
  rw [h1, h1, LinearIsometryEquiv.symm_apply_apply,
    matrixMap_framePairI (F.metric.det_pos _).ne'.isUnit]

/-- The isomorphisms on the straight line from one complex structure to the other. -/
private def lineField (s : ℝ) (y : M) : PairSpace →L[ℝ] PairSpace :=
  .id ℝ PairSpace - s • framePairI (F.metric.toFun y) ∘L F.turnedI y

variable {F} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)

private theorem isSmooth_lineField
    (hI : ∀ u, S.pairs.IsSmooth u → S.pairs.IsSmooth fun x => pairI (u x))
    (hI' : ∀ u, S'.pairs.IsSmooth u → S'.pairs.IsSmooth fun x => pairI (u x)) {u : M → PairSpace}
    (hu : S.pairs.IsSmooth u) : S.pairs.IsSmooth fun y => F.lineField s y (u y) := by
  have h1 : S.pairs.IsSmooth fun y => F.turnedI y (u y) := by
    refine F.isSmooth_linear_iff.1 ?_
    simp only [linear_turnedI]
    exact hI' _ (F.isSmooth_linear_iff.2 hu)
  have h2 : S.pairs.IsSmooth fun y => framePairI (F.metric.toFun y) (F.turnedI y (u y)) := by
    rw [← isSmooth_matrixMap_iff F.metric]
    simp only [matrixMap_framePairI (F.metric.det_pos _).ne'.isUnit]
    exact hI _ ((isSmooth_matrixMap_iff F.metric).2 h1)
  exact hu.sub (h2.const_smul s)

include hs

private theorem inverse_lineField_of_eq_one {y : M} (h1 : F.metric.toFun y = 1)
    (h2 : F.rotation.matrix y = 1 ∧ F.rotation.left y = 1 ∧ F.rotation.right y = 1) :
    (F.lineField s y).inverse = (1 + s)⁻¹ • .id ℝ PairSpace := by
  obtain ⟨x, hx⟩ := F.equiv.surjective y
  obtain rfl : F.map x = y := hx
  have h3 (p : PairSpace) : F.linear x p = turnIsometry (F.phase x) p := by
    have h4 : stretchPair F.metric (fun _ => p) (F.map x) = p := by
      rw [← matrixMap_apply, h1, matrixMap_one]
      rfl
    refine (F.linear_apply (fun _ => p) _).trans ?_
    rw [h4, F.rotation.pair_eq_self h2.1 h2.2.1]
    rfl
  have h4 (p : PairSpace) : F.turnedI (F.map x) p = pairI p := (F.linear x).injective (by
    rw [linear_turnedI, h3, h3, turnIsometry_pairI])
  have h5 : F.lineField s (F.map x) = (1 + s) • .id ℝ PairSpace := by
    ext1 p
    show p - s • framePairI (F.metric.toFun (F.map x)) (F.turnedI (F.map x) p) = (1 + s) • p
    rw [h4, h1, framePairI_one, pairI_pairI]
    module
  have h6 : 1 + s ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one hs.1).ne'
  rw [h5]
  refine ContinuousLinearMap.inverse_eq ?_ ?_ <;> ext1 p <;>
    simp [smul_smul, h6]

end SpincBundle.Transport

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

namespace SpincBundle.Transport

variable {F : S'.Transport S} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hF : F.rotation.IsSlight)
include hs hF

private theorem exists_norm_le_lineField : ∃ C : ℝ, ∀ y p, ‖p‖ ≤ C * ‖F.lineField s y p‖ := by
  obtain ⟨C, hC0, hC⟩ := F.exists_norm_linear_le
  refine ⟨C * C, fun y p => ?_⟩
  obtain ⟨x, hx⟩ := F.equiv.surjective y
  obtain rfl : F.map x = y := hx
  have h1 : F.linear x (F.lineField s (F.map x) p) = F.linear x p - s • F.frameIsometry x
      (pairI ((F.frameIsometry x).symm (pairI (F.linear x p)))) := by
    refine (map_sub _ _ _).trans (congrArg (F.linear x p - ·) ((map_smul _ _ _).trans
      (congrArg (s • ·) ?_)))
    exact (F.linear_framePairI x _).trans (congrArg (fun q => F.frameIsometry x
      (pairI ((F.frameIsometry x).symm q))) (F.linear_turnedI x p))
  have h2 : ‖F.linear x p‖ ≤ ‖F.linear x (F.lineField s (F.map x) p)‖ := by
    rw [h1]
    exact norm_le_norm_sub (norm_pairI_turn_sub_le (hF.norm_pair_sub_le _) _) hs.1 _
  have h3 := (hC x (F.lineField s (F.map x) p)).1
  rw [mul_assoc]
  exact (hC x p).2.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hC0)

private theorem isInvertible_lineField (y : M) : (F.lineField s y).IsInvertible := by
  obtain ⟨C, hC⟩ := exists_norm_le_lineField hs hF
  have h1 : Injective (F.lineField s y) := (injective_iff_map_eq_zero _).2 fun p hp => by
    have h2 := hC y p
    rw [hp, norm_zero, mul_zero] at h2
    exact norm_le_zero_iff.1 h2
  exact ⟨(LinearEquiv.ofInjectiveEndo (F.lineField s y : PairSpace →ₗ[ℝ] PairSpace)
    h1).toContinuousLinearEquiv, rfl⟩

private theorem exists_norm_inverse_lineField_le : ∃ C : ℝ, ∀ y,
    ‖(F.lineField s y).inverse‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_le_lineField hs hF
  refine ⟨|C|, fun y => ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg C) fun p => ?_⟩
  have h1 := hC y ((F.lineField s y).inverse p)
  rw [(isInvertible_lineField hs hF y).self_apply_inverse] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg p))

end SpincBundle.Transport

variable {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ}

namespace SpincBundle.Ends

private theorem exists_jetValue_eq (W : S.Ends N ε) {Y : M → PairSpace →L[ℝ] PairSpace}
    {L : PairSpace →L[ℝ] PairSpace}
    (hY : ∀ u, S.pairs.IsSmooth u → S.pairs.IsSmooth fun y => Y y (u y)) {C : ℝ}
    (hC : ∀ y, ‖Y y‖ ≤ C) (hL : ∀ k u, (N k).spinc.pairs.IsSmooth u →
      (N k).spinc.pairs.IsSmooth fun p => L (u p)) {K : Set M} (hK : IsCompact K)
    (hc : ∀ y ∉ K, Y y = L) : ∃ D : S.pairs.jets →L[ℝ] S.pairs.jets,
      ∀ u, S.pairs.jetValue (D u) =ᵐ[T.volume] fun y => Y y (S.pairs.jetValue u y) :=
  W.isEndSystem.exists_jetValue_eq (F := S.pairs)
    (F' := fun k => (N k).spinc.pairs) (L := L) (fun k c => isIdentification_pairs
      ((sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
        (N k).field_ne_zero).toMetricBundle.isIdentification_translate c))
    (fun k => isIdentification_pairs (W.isIdentification_plus k)) hY hC hL hK hc

/-- **Fields of isomorphisms** which are constant far out act on the pairs of class `L²_1` as
isomorphisms. -/
private theorem isInvertible_of_field (W : S.Ends N ε) {Q : S.pairs.jets →L[ℝ] S.pairs.jets}
    {Y : M → PairSpace →L[ℝ] PairSpace}
    (hQ : ∀ u, S.pairs.jetValue (Q u) =ᵐ[T.volume] fun y => Y y (S.pairs.jetValue u y))
    (hY : ∀ u, S.pairs.IsSmooth u → S.pairs.IsSmooth fun y => Y y (u y))
    (hi : ∀ y, (Y y).IsInvertible) {C : ℝ} (hC : ∀ y, ‖(Y y).inverse‖ ≤ C) {c : ℝ} {K : Set M}
    (hK : IsCompact K) (hc : ∀ y ∉ K, (Y y).inverse = c • .id ℝ PairSpace) : Q.IsInvertible := by
  have hL (k : κ) (u : ℝ × (N k).Slice → PairSpace) (hu : (N k).spinc.pairs.IsSmooth u) :
      (N k).spinc.pairs.IsSmooth fun p =>
        (c • .id ℝ PairSpace : PairSpace →L[ℝ] PairSpace) (u p) := by
    simpa only [smul_apply, ContinuousLinearMap.id_apply] using hu.const_smul c
  obtain ⟨D, hD⟩ := W.exists_jetValue_eq (Y := fun y => (Y y).inverse)
    (fun u hu => MetricBundle.isSmooth_inverse hY hi hu) hC hL hK hc
  refine ⟨.equivOfInverse Q D (fun u => S.pairs.injective_jetValue (Lp.ext ?_)) fun u =>
    S.pairs.injective_jetValue (Lp.ext ?_), rfl⟩
  · filter_upwards [hD (Q u), hQ u] with y h1 h2
    rw [h1, h2, (hi y).inverse_apply_self]
  · filter_upwards [hD u, hQ (D u)] with y h1 h2
    rw [h2, h1, (hi y).self_apply_inverse]

end SpincBundle.Ends

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace M'] [BorelSpace M']
  [BoundarylessManifold I' M'] [SigmaCompactSpace M']

namespace SpincBundle.Transport

variable {F : S'.Transport S} {a : S.pairs.jets ≃L[ℝ] S'.pairs.jets}
  {b : Lp PairSpace 2 T.volume ≃L[ℝ] Lp PairSpace 2 T'.volume}
  (hb : ∀ f, ∀ᵐ x ∂T'.volume, b f x = F.value x (f (F.map x)))
  (hF : F.rotation.IsSlight) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)

section Values

include hb

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I' M']
  [SigmaCompactSpace M'] in
/-- The complex structure which corresponds to that of square integrable values. -/
private theorem coeFn_symm_apply (f : Lp PairSpace 2 T.volume) :
    ∀ᵐ x ∂T'.volume, b.symm (pairI.compLpL 2 T'.volume (b f)) (F.map x) =
      (F.value x).symm (pairI (F.value x (f (F.map x)))) := by
  filter_upwards [hb f, hb (b.symm (pairI.compLpL 2 T'.volume (b f))),
    pairI.coeFn_compLpL (b f)] with x h1 h2 h3
  rw [b.apply_symm_apply, h3, h1] at h2
  exact ((F.value x).symm_apply_eq.2 h2).symm

include hF hs in
/-- Square integrable values. -/
private theorem isInvertible_values :
    (.id ℝ (Lp PairSpace 2 T.volume) - s • pairI.compLpL 2 T.volume ∘L
      (b.symm : Lp PairSpace 2 T'.volume →L[ℝ] _) ∘L pairI.compLpL 2 T'.volume ∘L
        (b : Lp PairSpace 2 T.volume →L[ℝ] _) : _ →L[ℝ] _).IsInvertible := by
  set R : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume := pairI.compLpL 2 T.volume ∘L
    (b.symm : Lp PairSpace 2 T'.volume →L[ℝ] _) ∘L pairI.compLpL 2 T'.volume ∘L
      (b : Lp PairSpace 2 T.volume →L[ℝ] _)
  have h1 (f : Lp PairSpace 2 T.volume) : ‖f + R f‖ ≤ ‖f‖ := by
    refine Lp.norm_le_norm_of_ae_le ((F.ae_iff fun y => ‖(f + R f) y‖ ≤ ‖f y‖).1 ?_)
    filter_upwards [coeFn_symm_apply hb f, (F.ae_iff _).2 (Lp.coeFn_add f (R f)),
      (F.ae_iff _).2 (pairI.coeFn_compLpL (b.symm (pairI.compLpL 2 T'.volume (b f))))]
      with x h1 h2 h3
    have h4 : R f (F.map x) = pairI ((F.value x).symm (pairI (F.value x (f (F.map x))))) :=
      h3.trans (congrArg pairI h1)
    rw [h2, Pi.add_apply, h4]
    exact norm_add_le_norm (norm_pairI_turn_sub_le (hF.norm_target_sub_le _) (F.phase x)) _
  have h2 : ((1 + s) • .id ℝ _ : Lp PairSpace 2 T.volume →L[ℝ] _).IsInvertible :=
    ⟨.smulLeft (Units.mk0 (1 + s) ((add_pos_of_pos_of_nonneg zero_lt_one hs.1).ne')), rfl⟩
  refine PropertyP.isInvertible_of_norm_sub_lt h2 (c := 1 + s) (fun f => ?_) ?_
  · show (1 + s) * ‖f‖ ≤ ‖(1 + s) • f‖
    rw [norm_smul, Real.norm_of_nonneg (add_nonneg zero_le_one hs.1)]
  · refine (ContinuousLinearMap.opNorm_le_bound _ hs.1 fun f => ?_).trans_lt
      (show s < 1 + s from lt_add_of_pos_left _ zero_lt_one)
    have h3 : (.id ℝ _ - s • R - (1 + s) • .id ℝ _ : Lp PairSpace 2 T.volume →L[ℝ] _) f =
        -(s • (f + R f)) := by
      show f - s • R f - (1 + s) • f = _
      module
    rw [h3, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_left (h1 f) hs.1

end Values

variable (ha : ∀ J w, S'.pairs.IsJet (a J).1 (fun x => F.linear x (w (F.map x))) ↔
    S.pairs.IsJet J.1 w) {G : T.Metric} (hG : G.toStretch = F.metric)
  {A : S.pairs.jets →L[ℝ] S.pairs.jets} (hA : S.IsPairI G A)
  {A' : S'.pairs.jets →L[ℝ] S'.pairs.jets} (hA' : S'.IsPairI 1 A')
include ha hb hG hA hA'

/-- The pairs of class `L²_1`. -/
private theorem coeFn_jetValue_sub (s : ℝ) (u : S.pairs.jets) :
    S.pairs.jetValue (u - s • A (a.symm (A' (a u)))) =ᵐ[T.volume]
      fun y => F.lineField s y (S.pairs.jetValue u y) := by
  obtain ⟨v, hv⟩ : ∃ v, v = a.symm (A' (a u)) := ⟨_, rfl⟩
  have h5 : S.pairs.jetValue v =ᵐ[T.volume] fun y => F.turnedI y (S.pairs.jetValue u y) := by
    have h := isCarriedAlong ha hb
    refine (F.ae_iff fun y => S.pairs.jetValue v y = F.turnedI y (S.pairs.jetValue u y)).1 ?_
    have h1 := h.jetValue_eq v
    rw [hv, a.apply_symm_apply] at h1
    filter_upwards [h.jetValue_eq u, h1, hA' (a u)] with x h2 h3 h4
    have h5 (p : PairSpace) : matrixMap ((1 : T'.Metric).toFun x) p = p :=
      congrArg (· p) matrixMap_one
    rw [h5, h5, h2] at h4
    rw [hv]
    exact (F.linear x).injective (h3.symm.trans (h4.trans (F.linear_turnedI x _).symm))
  rw [← hv, map_sub, map_smul]
  filter_upwards [Lp.coeFn_sub (S.pairs.jetValue u) (s • S.pairs.jetValue (A v)),
    Lp.coeFn_smul s (S.pairs.jetValue (A v)), hA.coeFn_jetValue v, h5] with y h2 h3 h4 h5
  have h6 : G.toFun y = F.metric.toFun y := congrArg (fun m : T.Stretch => m.toFun y) hG
  rw [h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6]
  rfl

variable {W' : S'.Ends N ε} {W : S.Ends N ε} {η : ∀ k, (N k).Slice → Circle} (h : F.IsFlat W' W η)
  (hI : ∀ u, S.pairs.IsSmooth u → S.pairs.IsSmooth fun x => pairI (u x))
  (hI' : ∀ u, S'.pairs.IsSmooth u → S'.pairs.IsSmooth fun x => pairI (u x))
include hF h hI hI'

include hs in
private theorem isInvertible_jets :
    (.id ℝ S.pairs.jets - s • A ∘L (a.symm : S'.pairs.jets →L[ℝ] S.pairs.jets) ∘L A' ∘L
      (a : S.pairs.jets →L[ℝ] S'.pairs.jets) : S.pairs.jets →L[ℝ] S.pairs.jets).IsInvertible := by
  obtain ⟨C, hC⟩ := exists_norm_inverse_lineField_le hs hF
  exact W.isInvertible_of_field (Y := F.lineField s) (coeFn_jetValue_sub hb ha hG hA hA' s)
    (fun u hu => isSmooth_lineField hI hI' hu) (isInvertible_lineField hs hF) hC
    (W.isEndSystem.isCompact_le 0) fun y hy => inverse_lineField_of_eq_one hs
      (h.eq_one y (not_le.1 hy)).1 (h.eq_one y (not_le.1 hy)).2

/-- **Isomorphisms which turn the frames slightly** keep complex signs. -/
theorem IsFlat.isMultiple_complexSigns [T2Space M'] {x : ∀ k, (N k).ComplexTerm}
    (h𝒟 : IsOperatorClass (W.operators (fun k => .inr (x k)) G)) :
    IsMultiple 1 (W.operators (fun k => .inr (x k)) G)
      (complexSigns A (pairI.compLpL 2 T.volume))
      ((complexSigns A' (pairI.compLpL 2 T'.volume)).carried a.symm b.symm) := by
  have h0 : (fun k => h.turn k • (.inr (x k) : (N k).Label)) = fun k => .inr (h.turn k • x k) := rfl
  have h1 : pairI ∘L pairI = -.id ℝ PairSpace := ContinuousLinearMap.ext pairI_pairI
  have h2 (K) (hK : K ∈ W.operators (fun k => .inr (x k)) G) := by
    have h1 := h.comp_comp_mem_operators ha hb hG hK
    rw [h0] at h1
    exact W'.isAlmostComplex_of_mem_operators hI' hA' h1
  have h3 (K) (hK : K ∈ W.operators (fun k => .inr (x k)) G) :=
    W.isAlmostComplex_of_mem_operators hI hA hK
  exact h𝒟.isMultiple_carried_complexSigns hA.comp_self (compLpL_comp_self h1) hA'.comp_self
    (compLpL_comp_self h1) h3 h2 (fun _ hs => isInvertible_jets hb hF hs ha hG hA hA' h hI hI')
    fun _ hs => isInvertible_values hb hF hs

end SpincBundle.Transport

end FurtherProofs.MonopoleKnot
