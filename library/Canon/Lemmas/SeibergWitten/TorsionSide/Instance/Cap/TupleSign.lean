/-
The sign of the configuration glued from monopoles of the pieces of a cut.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration
import Canon.Lemmas.SeibergWitten.Cylinder.GluedSign.TurnedFactor
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.ClosedShift
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.TurnedGlueing
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.TurnedPieceFrame
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ParityScaled

/-!
# The sign of a glued tuple

Let monopoles of the pieces of a closed cut manifold with necks be glued on stretched necks, and
let a field be glued from the turned fields of outward fields of the pieces.  For long necks the
sign of the glued configuration is the parity of that field times the product of the signs of the
monopoles.  The segments from turned starts are shifted so that these have no kernel.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.eventually_monopoleSign_glued_tuple`: the rule.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion ENNReal
open Set Filter Function Module Manifold Quaternion MeasureTheory TopologicalSpace AffineMap

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)
private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- A bound of the fourfold scaling on square integrable triples, for all measures. -/
private def scaleBound : ℝ := ‖tripleScale 0‖ + 4 * (1 + ‖tripleScale 0‖)

/-- A map affine between a map and the identity is bounded by the map. -/
private theorem norm_affine_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : X →L[ℝ] X) {c : ℝ} (hc : 0 ≤ c) :
    ‖P + c • (ContinuousLinearMap.id ℝ X - P)‖ ≤ ‖P‖ + c * (1 + ‖P‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  gcongr
  exact (norm_sub_le _ _).trans (by gcongr; exact ContinuousLinearMap.norm_id_le)

/-- It bounds the scaling. -/
private theorem norm_lpScale_four_le {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    ‖lpScale μ 4‖ ≤ scaleBound :=
  (norm_affine_le _ (by norm_num)).trans (add_le_add (ContinuousLinearMap.norm_compLpL_le _)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (ContinuousLinearMap.norm_compLpL_le _))
      (by norm_num)))

/-- A shift of the start of a segment of maps costs at most the norm of the shift. -/
private theorem norm_lineMap_sub_le {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (T T' j : X →L[ℝ] H) {P : H →L[ℝ] H} {B : ℝ}
    (hP : ‖P‖ ≤ B) (ε : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (a : X) :
    ‖lineMap T T' s a‖ - |ε| * B * ‖j a‖ ≤ ‖lineMap (T + (ε • P) ∘L j) T' s a‖ := by
  have h : lineMap (T + (ε • P) ∘L j) T' s a = lineMap T T' s a + (1 - s) • ε • P (j a) := by
    simp only [lineMap_apply_module, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, smul_add]
    abel
  have h1 : ‖(1 - s) • ε • P (j a)‖ ≤ |ε| * B * ‖j a‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc,
      abs_of_nonneg (sub_nonneg.2 hs.2)]
    exact (mul_le_of_le_one_left (by positivity) (by linarith [hs.1])).trans
      (mul_le_mul_of_nonneg_left ((P.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hP (norm_nonneg _))) (abs_nonneg _))
  have h2 := norm_sub_norm_le (lineMap T T' s a) (-((1 - s) • ε • P (j a)))
  rw [norm_neg, sub_neg_eq_add, ← h] at h2
  linarith

/-- A continuous field of linear maps on a compact space is bounded. -/
private theorem memLp_continuous {X V W : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [SecondCountableTopologyEither X (V →L[ℝ] W)] {F : X → V →L[ℝ] W} (hF : Continuous F) :
    MemLp F ∞ μ :=
  hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The bound on a neck with a small shift of the start. -/
private theorem mul_norm_le_shifted {Y : TorusManifold} [CompactSpace Y.carrier]
    {e : Fin 3 → Y.Field} {he : IsLocalFrameOn (𝓡 3) E₃ ∞ e univ} {u : Y.Field}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧ ∀ x, u x ≠ 0)
    {U K : Set Y.carrier} (hU : IsParallelRegion he u U) (hK : IsCompact K) (hKU : K ⊆ U)
    {s₀ η ε : ℝ} {A : Y.carrier → TripleSpace →L[ℝ] TripleSpace} {ρ f : Y.carrier → C₇}
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hA : MemLp A ∞ (frameVolume e))
    (hAε : MemLp (fun x => A x + ε • tripleScale 4) ∞ (frameVolume e))
    (hclose : ∀ x ∈ K,
      ‖ρ x - ((s₀ : ℍ[ℝ]), 0)‖ ≤ η ∧ ‖f x - ((s₀ : ℍ[ℝ]), 0)‖ ≤ η ∧ A x = 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {J : ↥(frameSobolevJets V₈ he)}
    (hJ : J ∈ supportedJets he K) :
    (|s₀| / 2 - cutConstant * η - |ε| * scaleBound) * ‖tripleIncl he J‖ ≤
      ‖perturbedSegment hρ hf hAε s J‖ := by
  have hfin := isFiniteMeasure_frameVolume he
  have hr : MemLp (linearizationField he u fun _ => ((s₀ : ℍ[ℝ]), 0)) ∞ (frameVolume e) :=
    memLp_continuous (continuous_linearizationField hu continuous_const)
  have h1 := mul_norm_tripleIncl_le_perturbedSegment hu hU hK hKU hr hρ hf hA
    (ae_of_all _ hclose) hs hJ
  rw [perturbedSegment_shift hρ hf hA ε hAε]
  unfold perturbedSegment at h1
  have h4 := norm_lineMap_sub_le
    (boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) A hA ∘L tripleIncl he)
    (boundedLinearization he u f hf) (tripleIncl he) (norm_lpScale_four_le (frameVolume e)) ε hs J
  linarith [sub_mul (|s₀| / 2 - cutConstant * η) (|ε| * scaleBound) ‖tripleIncl he J‖]

/-- Bounds which hold eventually for every positive number hold for some sequence to zero. -/
private theorem exists_tendsto_bound {α : Type*} {l : Filter α} {P : α → ℝ → Prop}
    (hmono : ∀ k {ε ε' : ℝ}, ε ≤ ε' → P k ε → P k ε')
    (hclosed : ∀ k ε, (∀ ε' > ε, P k ε') → P k ε) (h : ∀ ε > 0, ∀ᶠ k in l, P k ε) :
    ∃ η : α → ℝ, (∀ k, 0 ≤ η k) ∧ Tendsto η l (𝓝 0) ∧ ∀ᶠ k in l, P k (η k) := by
  have hbdd : ∀ k, BddBelow {ε : ℝ | 0 ≤ ε ∧ P k ε} := fun k => ⟨0, fun ε hε => hε.1⟩
  have h0 : ∀ k, 0 ≤ sInf {ε : ℝ | 0 ≤ ε ∧ P k ε} := fun k => Real.sInf_nonneg fun ε hε => hε.1
  refine ⟨fun k => sInf {ε : ℝ | 0 ≤ ε ∧ P k ε}, h0,
    Metric.tendsto_nhds.2 fun ε hε => ?_, ?_⟩
  · filter_upwards [h (ε / 2) (half_pos hε)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 k)]
    exact (csInf_le (hbdd k) ⟨(half_pos hε).le, hk⟩).trans_lt (half_lt_self hε)
  · filter_upwards [h 1 one_pos] with k hk
    refine hclosed k _ fun ε' hε' => ?_
    obtain ⟨x, hx, hlt⟩ := exists_lt_of_csInf_lt
      (s := {ε : ℝ | 0 ≤ ε ∧ P k ε}) ⟨1, zero_le_one, hk⟩ hε'
    exact hmono k hlt.le hx.2

/-- The defects of a field and of the field carried along an identification agree. -/
private theorem defectTerm_of_identification {Y Z : TorusManifold} {e : Fin 3 → Y.Field}
    {e' : Fin 3 → Z.Field} {he : IsLocalFrameOn (𝓡 3) E₃ ∞ e univ}
    {he' : IsLocalFrameOn (𝓡 3) E₃ ∞ e' univ} {j : OpenPartialHomeomorph Z.carrier Y.carrier}
    (hj : IsFrameIdentification e' e j) {q : Y.carrier → Fin 3 → ℝ}
    {q' : Z.carrier → Fin 3 → ℝ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    (hqq : ∀ z ∈ j.source, q' z = q (j z)) {z : Z.carrier} (hz : z ∈ j.source) :
    defectTerm he' q' z = defectTerm he q (j z) := by
  rw [defectTerm, defectTerm, turnDefect_of_identification hj hz (hq.mdifferentiableAt (by simp))
    (eventually_of_mem (j.open_source.mem_nhds hz) hqq)]

/-- Where a unit field is the direction of a parallel region its defect vanishes. -/
private theorem defectTerm_eq_zero_of_parallel {Y : TorusManifold} {e : Fin 3 → Y.Field}
    {he : IsLocalFrameOn (𝓡 3) E₃ ∞ e univ} {u : Y.Field} {U : Set Y.carrier}
    (hU : IsParallelRegion he u U) {q : Y.carrier → Fin 3 → ℝ} {x : Y.carrier} (hx : x ∈ U)
    (hq : q =ᶠ[𝓝 x] direction he u) : defectTerm he q x = 0 := by
  have hder : ∀ i, frameDeriv e i q x = frameDeriv e i (direction he u) x := fun i => by
    unfold frameDeriv
    rw [hq.mfderiv_eq]
    rfl
  have h : turnDefect he q x = 0 := by
    rw [← (hU.isParallelAt x hx).turnDefect_eq_zero]
    exact ContinuousLinearMap.ext fun v => by simp only [turnDefect_apply, hq.eq_of_nhds, hder]
  simp [defectTerm, h]

/-- The field glued by a cut-off from a field and a field on an open part. -/
private def gluedField' {X : Type*} {p : X → Prop} (R : X → C₇) (F : Subtype p → C₇)
    (φ : X → ℝ) : X → C₇ :=
  fun y => R y + φ y • (Function.extend Subtype.val F 0 y - R y)

/-- On the open part it is the glued field. -/
private theorem gluedField'_apply {X : Type*} {p : X → Prop} (R : X → C₇) (F : Subtype p → C₇)
    (φ : X → ℝ) (x : Subtype p) : gluedField' R F φ x = R x + φ x • (F x - R x) := by
  rw [gluedField', Subtype.val_injective.extend_apply]

/-- Small positive numbers avoid countable sets. -/
private theorem exists_small_notMem {ι : Type*} [Finite ι] {e : ι → ℝ} (he : ∀ i, 0 < e i)
    {S : ι → Set ℝ} (hS : ∀ i, (S i).Countable) {L : ℝ} (hL : 0 < L) :
    ∃ ε > 0, ε ≤ L ∧ ∀ i, ε ≤ e i ∧ ε ∉ S i := by
  obtain ⟨b, ⟨hbi, hbL⟩, hb⟩ :=
    (((eventually_all.2 fun i => eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (he i))).and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds hL))).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨ε, hεS, hεI⟩ := ((countable_iUnion hS).dense_compl ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 (hb : (0 : ℝ) < b))
  exact ⟨ε, hεI.1, hεI.2.le.trans hbL, fun i =>
    ⟨hεI.2.le.trans (hbi i), fun h => hεS (mem_iUnion.2 ⟨i, h⟩)⟩⟩

variable {M : TorusManifold} {ι : Type} [Fintype ι] {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  [CompactSpace M.carrier] [∀ a, Nonempty (P a).carrier]
  (N : C.Neck d) (h : C.IsMatched d r) (hr : 0 < r) {u : M.Field}
  (hU : IsCollar N.isFrame u (C.seamRegion d 1) (C.seamHeight d))
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, u x ≠ 0)
  (huU : ∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x)
  {w : ∀ a, (P a).Field} (hw : ∀ a, IsEndField (d a).isFrame (d a).endField (w a))
  (hwu : ∀ a z, direction N.isFrame u (C.pushed d a z) = direction (N.isFrame_piece a) (w a) z)
  (hwd : ∀ a z, 1 < (d a).exhaustion z →
    direction (d a).isFrame (w a) z = direction (d a).isFrame (d a).endField z)
  {f : ∀ a, (P a).carrier → C₇}
  (hmon : ∀ a, IsEndMonopole (d a).isFrame (w a) ((d a).form (w a)) (d a).reference (f a))
  (hflim : ∀ a, Tendsto (f a) (comap (d a).exhaustion atTop)
    (𝓝 (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)))
  (Q : ∀ a, (P a).OutwardField) {X : M.Field}
  (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier))
  (hX0 : ∀ x, X x ≠ 0)
  (hXp : ∀ a z, direction N.isFrame X (C.pushed d a z) =
    direction (N.isFrame_piece a) ((d a).turnedField (Q a)) z)
  (hXm : ∀ x ∈ C.seamMiddle d, direction N.isFrame X x = direction N.isFrame N.field x)
  {R : M.carrier → C₇} (hR : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ R)
  (hRU : ∀ x ∈ C.seamRegion d 1, R x = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0))
  {F : endPiece hU → C₇} (hF : Continuous F)
  (hFp : ∀ a z (hz : C.pushed d a z ∈ endPiece hU), F ⟨C.pushed d a z, hz⟩ =
    rotatedConfiguration (d a).isFrame (N.pieceFrame a) (w a) (fun y => (f a y).1)
      (fun y => (f a y).2) z)
  {D : Configuration hU.isLocalFrameOn_endFrame}
  (hD : ∀ᵐ x : endPiece hU ∂frameVolume (endFrame hU), (D.1 x).1 = F x - R (x : M.carrier))
  {N₀ : ℝ} {j : ℝ → OpenPartialHomeomorph (endPiece hU) M.carrier} {δ : ℝ → ℝ}
  {χ : ℝ → endPiece hU → ℝ} {χ' ψ : ℝ → M.carrier → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
  (hdata : ∀ a, N₀ ≤ a → ⇑(j a) = Subtype.val ∧
    IsFrameIdentification (endFrame hU)
      (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame) (j a) ∧
    IsSharedCutoff (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)
      (j a) (δ a) (χ a) (χ' a) ∧
    IsSharedCutoff (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)
      (OpenPartialHomeomorph.ofSet (C.seamRegion d 1) hU.isOpen) (δ a) (ψ a) (ψ a) ∧
    (∀ y, χ' a y ^ 2 + ψ a y ^ 2 = 1) ∧
    ∀ y, (y ∈ C.seamRegion d 1 → 1 / 4 ≤ |C.seamHeight d y|) → χ' a y = 1)
  (hone : ∀ K, IsCompact K → ∀ᶠ a in atTop, ∀ x ∈ K, χ a =ᶠ[𝓝 x] fun _ => 1)
  {c : ∀ a, Configuration (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))}
  (hc : ∀ a, N₀ ≤ a → IsGlued (j a) (χ' a) (Manifold.FrameHodge.smoothJet
    (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) hR) D (c a))

omit [Fintype ι] [CompactSpace M.carrier] [∀ a, Nonempty (P a).carrier] in
include hdata hone in
/-- Near the points of a compact set the cut-offs are eventually one. -/
private theorem eventually_one_near {K : Set (endPiece hU)} (hK : IsCompact K) :
    ∀ᶠ a in atTop, N₀ ≤ a → ∀ x ∈ K, χ' a =ᶠ[𝓝 (x : M.carrier)] fun _ => 1 := by
  filter_upwards [hone K hK] with a ha hN x hx
  obtain ⟨hj0, -, hχ, -⟩ := hdata a hN
  have hxs : x ∈ (j a).source := hχ.tsupport_subset
    (subset_tsupport _ (by simp [(ha x hx).self_of_nhds]))
  have h1 : ∀ᶠ y in map (j a) (𝓝 x), χ' a y = 1 := by
    rw [eventually_map]
    filter_upwards [ha x hx, (j a).open_source.mem_nhds hxs] with y hy hys
    rw [hχ.apply_eq y hys, hy]
  rw [(j a).map_nhds_eq hxs, hj0] at h1
  exact h1

omit [Fintype ι] [CompactSpace M.carrier] [∀ a, Nonempty (P a).carrier] in
include hdata in
/-- Outside the ends the cut-offs of the ends vanish. -/
private theorem cutoff_eq_zero {a : ℝ} (ha : N₀ ≤ a) {y : M.carrier} (hy : y ∉ endPiece hU) :
    χ' a y = 0 ∧ y ∉ tsupport (χ' a) := by
  obtain ⟨hj0, -, hχ, -⟩ := hdata a ha
  have hyt : y ∉ (j a).target := fun hyt => hy <| by
    rw [show y = ((j a).symm y : M.carrier) by rw [← congrFun hj0, (j a).right_inv hyt]]
    exact ((j a).symm y).2
  exact ⟨hχ.eq_zero' hyt, fun hm => hyt (hχ.tsupport_subset' hm)⟩

omit [Fintype ι] [CompactSpace M.carrier] [∀ a, Nonempty (P a).carrier] in
include hR hF hdata in
/-- The glued fields are continuous. -/
private theorem continuous_glued {a : ℝ} (ha : N₀ ≤ a) : Continuous (gluedField' R F (χ' a)) := by
  refine continuous_iff_continuousAt.2 fun y => hR.continuous.continuousAt.add ?_
  by_cases hy : y ∈ endPiece hU
  · have hFc : ContinuousAt (Function.extend Subtype.val F 0) y :=
      (continuousOn_iff_continuous_domRestrict.2
        (hF.congr fun x => (Subtype.val_injective.extend_apply F 0 x).symm.trans rfl)).continuousAt
        ((endPiece hU).isOpen.mem_nhds hy)
    exact (hdata a ha).2.2.1.contMDiff'.continuous.continuousAt.smul
      (hFc.sub hR.continuous.continuousAt)
  · refine (continuousAt_const (y := (0 : C₇))).congr
      ((notMem_tsupport_iff_eventuallyEq.1 (cutoff_eq_zero N hU hdata ha hy).2).mono fun z hz => ?_)
    simp [hz]

omit [Fintype ι] [∀ a, Nonempty (P a).carrier] in
include hR hD hdata hc in
/-- The glued configurations are represented by the glued fields. -/
private theorem jet_glued {a : ℝ} (ha : N₀ ≤ a) :
    jetValueFour finrank_euclideanSpace_fin
      (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) C₇ (c a) =ᵐ[frameVolume
        (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)]
      gluedField' R F (χ' a) := by
  obtain ⟨hj0, hid, hχ, -⟩ := hdata a ha
  filter_upwards [coeFn_jetValueFour finrank_euclideanSpace_fin _ (c a), hc a ha,
    Manifold.FrameHodge.coeFn_smoothJet
      (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) hR,
    hid.symm.ae_eq_comp (F := fun x => (D.1 x).1) hD] with y h1 h2 h3 h4
  rw [h1, h2, Prod.fst_add, h3]
  refine congrArg (R y + ·) ?_
  show χ' a y • (D.1 ((j a).symm y)).1 = _
  by_cases hy : y ∈ (j a).target
  · rw [h4 hy]
    have hv : ((j a).symm y : M.carrier) = y := by rw [← congrFun hj0, (j a).right_inv hy]
    conv_rhs => rw [← hv, Subtype.val_injective.extend_apply]
    rw [hv]
  · rw [hχ.eq_zero' hy, zero_smul, zero_smul]

omit [Fintype ι] [∀ a, Nonempty (P a).carrier] in
include hX hX0 in
/-- The defect of the field is bounded on long necks. -/
private theorem memLp_defect (a : ℝ) :
    MemLp (defectTerm (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
      (direction N.isFrame X)) ∞ (frameVolume
        (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)) := by
  have := isFiniteMeasure_frameVolume
    (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
  exact memLp_continuous (V := TripleSpace) (W := TripleSpace) (continuous_const.clm_comp
    (continuous_const.clm_comp ((continuous_turnDefect _
      (SeibergWitten.contMDiff_direction N.isFrame X hX hX0)).clm_comp continuous_const)))

omit [Fintype ι] [∀ a, Nonempty (P a).carrier] in
include hu hX hX0 in
/-- On a long neck the sign is the parity of the field times the flow from the turned start. -/
private theorem monopoleSign_closed {a : ℝ} {ρ g : M.carrier → C₇} (hρ : Continuous ρ)
    (hρt : ∀ x, (ρ x).1 = (((ρ x).1.re : ℝ) : ℍ[ℝ]) ∧
      ((ρ x).1 = 0 ∨ direction N.isFrame X x = direction N.isFrame u x))
    {c' : Configuration (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))}
    (hc' : jetValueFour finrank_euclideanSpace_fin
      (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) C₇ c' =ᵐ[frameVolume
        (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)] g) (ε : ℝ)
    (hρm : MemLp (linearizationField
      (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u ρ) ∞ (frameVolume
        (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)))
    (hfm : MemLp (linearizationField
      (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u g) ∞ (frameVolume
        (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)))
    (hA : MemLp (fun x => defectTerm (hU.isLocalFrameOn_stretchFrame
      (isNeckProfile_cappedProfile a)) (direction N.isFrame X) x + ε • tripleScale 4) ∞ (frameVolume
        (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame))) :
    monopoleSign (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u c' =
      ((M.closedParity X * (SpectralFlow.segmentFlow
        (tripleIncl (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)))
          (perturbedSegment hρm hfm hA) 0 1).negOnePow : ℤˣ) : ℤ) ∧
      ∃ g' > 0, ∀ s ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent
        (tripleIncl (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)))
          (perturbedSegment hρm hfm hA s) g' := by
  have hρn := isNeckProfile_cappedProfile a
  rw [M.closedParity_eq_turnParity_of_scaled N.isFrame N.orientation_eq
    (hU.isLocalFrameOn_stretchFrame hρn)
    (s := fun i => stretchFactor (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) i)
    (fun i => hU.contMDiff_stretchFactor hρn i) (fun i x => ?_) (fun _ _ => rfl) hu hX hX0]
  · exact monopoleSign_eq_turnParity_mul_shift finrank_euclideanSpace_fin _ hu
      (SeibergWitten.contMDiff_direction N.isFrame X hX hX0)
      (fun x => dotProduct_direction_self N.isFrame X (hX0 x)) hρ
      (fun x => by rw [hU.direction_stretchFrame hρn]; exact hρt x) hc' ε hρm hfm hA
  · unfold stretchFactor
    split_ifs
    · exact inv_pos.2 (zero_lt_one.trans_le (one_le_neckScale hρn x))
    · exact one_pos

omit [CompactSpace M.carrier] [∀ a, Nonempty (P a).carrier] in
include h hdata in
/-- The squares of the cut-offs of the pieces and of the middle add up to one. -/
private theorem sum_cutoff {a : ℝ} (ha : N₀ ≤ a) (y : M.carrier) :
    (∑ i, (range (C.pushed d i)).indicator (χ' a) y ^ 2) + ψ a y ^ 2 = 1 := by
  obtain ⟨-, -, -, -, hsum, -⟩ := hdata a ha
  by_cases hy : y ∈ endPiece hU
  · obtain ⟨i, z, hz⟩ := N.exists_pushed_eq h hU ⟨y, hy⟩
    obtain rfl : C.pushed d i z = y := hz
    rw [Finset.sum_eq_single i, indicator_of_mem (mem_range_self z), hsum]
    · intro i' _ hne
      rw [indicator_of_notMem fun hm =>
        disjoint_left.1 (C.disjoint_range_pushed d hne) hm (mem_range_self z)]
      simp
    · simp
  · have h0 := (cutoff_eq_zero N hU hdata ha hy).1
    rw [← hsum y, h0]
    congr 1
    rw [zero_pow two_ne_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [h0]

omit [Fintype ι] [CompactSpace M.carrier] [∀ a, Nonempty (P a).carrier] in
/-- The cut-offs of different pieces have no common support. -/
private theorem cutoff_mul_eq_zero (φ : M.carrier → ℝ) {i i' : ι} (hne : i ≠ i') (y : M.carrier) :
    (range (C.pushed d i)).indicator φ y * (range (C.pushed d i')).indicator φ y = 0 := by
  by_cases hy : y ∈ range (C.pushed d i)
  · rw [indicator_of_notMem (s := range (C.pushed d i'))
      (fun hm => disjoint_left.1 (C.disjoint_range_pushed d hne) hy hm), mul_zero]
  · rw [indicator_of_notMem hy, zero_mul]

omit [Fintype ι] in
include h hu hwu hw hwd in
/-- A field on the ends with limits gives bounded fields on the pieces. -/
private theorem memLp_pieceField [Finite ι] (i : ι) {G : endPiece hU → C₇} (hG : Continuous G)
    {g : ∀ a, (P a).carrier → C₇}
    (hGp : ∀ a z (hz : C.pushed d a z ∈ endPiece hU), G ⟨C.pushed d a z, hz⟩ =
      rotatedConfiguration (d a).isFrame (N.pieceFrame a) (w a) (fun y => (g a y).1)
        (fun y => (g a y).2) z)
    (hglim : ∀ a, Tendsto (g a) (comap (d a).exhaustion atTop)
      (𝓝 (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0))) :
    MemLp (linearizationField (N.isFrame_piece i) (w i) (rotatedConfiguration (d i).isFrame
      (N.pieceFrame i) (w i) (fun y => (g i y).1) (fun y => (g i y).2))) ∞
      (frameVolume (N.pieceFrame i)) := by
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact E₃ M.carrier
  have : LocallyCompactSpace (endPiece hU) := (endPiece hU).isOpen.locallyCompactSpace
  exact N.memLp_linearizationField_pieceFrame h hU hu i (hwu i)
    (memLp_top_linearizationField hU.isCylindricalEnd_endExhaustion (hU.contMDiff_endField hu) hG
      (N.tendsto_pieceConfiguration h hU hw hwu (T := fun _ => 1) hwd hGp hglim))
    fun z => (hGp i z _).symm

omit [Fintype ι] [CompactSpace M.carrier] [∀ a, Nonempty (P a).carrier] in
include h hRU hFp hX hX0 hXp hdata in
/-- Where the cut-offs of a piece live, the data are those of the piece up to a small error. -/
private theorem close_piece {a : ℝ} (ha : N₀ ≤ a) {i : ι}
    {J : OpenPartialHomeomorph (P i).carrier (endPiece hU)}
    (hJp : ∀ z, (J z : M.carrier) = C.pushed d i z)
    (hJ : IsFrameIdentification (N.pieceFrame i) (endFrame hU) J) {ρ : M.carrier → C₇}
    {g : (P i).carrier → C₇} (hρp : ∀ z, ρ (C.pushed d i z) = g z) {e : ℝ} (he0 : 0 ≤ e)
    (hηF : ∀ x : endPiece hU, χ' a (x : M.carrier) ≠ 1 →
      ‖F x - (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)‖ ≤ e) (ε : ℝ) {y : M.carrier}
    (hy : y ∈ (J ≫ₕ j a).target) :
    ‖g ((J ≫ₕ j a).symm y) - ρ y‖ ≤ 2 * e ∧
      ‖rotatedConfiguration (d i).isFrame (N.pieceFrame i) (w i) (fun x => (f i x).1)
          (fun x => (f i x).2) ((J ≫ₕ j a).symm y) - gluedField' R F (χ' a) y‖ ≤ 2 * e ∧
      defectTerm (N.isFrame_piece i) (direction (N.isFrame_piece i) ((d i).turnedField (Q i)))
          ((J ≫ₕ j a).symm y) + ε • tripleScale 4 =
        defectTerm (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
          (direction N.isFrame X) y + ε • tripleScale 4 := by
  obtain ⟨hj0, hid, hχ, -, -, hfar⟩ := hdata a ha
  set z := (J ≫ₕ j a).symm y
  have hzs : z ∈ (J ≫ₕ j a).source := (J ≫ₕ j a).map_target hy
  have hJz : ∀ z', (J ≫ₕ j a) z' = C.pushed d i z' := fun z' => by
    rw [OpenPartialHomeomorph.coe_trans, comp_apply, hj0, hJp]
  have hy' : y = C.pushed d i z := (((J ≫ₕ j a).right_inv hy).symm).trans (hJz z)
  rw [hy', hρp, sub_self, norm_zero]
  have hmem : C.pushed d i z ∈ endPiece hU := N.pushed_mem_endPiece h hU i z
  refine ⟨mul_nonneg two_pos.le he0, ?_, ?_⟩
  · rw [← hFp i z hmem, show gluedField' R F (χ' a) (C.pushed d i z) = _ from
      gluedField'_apply R F (χ' a) ⟨_, hmem⟩]
    by_cases h1 : χ' a (C.pushed d i z) = 1
    · rw [h1, one_smul, add_sub_cancel, sub_self, norm_zero]
      exact mul_nonneg two_pos.le he0
    rw [hRU _ (by_contra fun hn => h1 (hfar _ fun hyU => absurd hyU hn))]
    set c₀ : C₇ := (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)
    rw [show F ⟨_, hmem⟩ - (c₀ + χ' a (C.pushed d i z) • (F ⟨_, hmem⟩ - c₀)) =
      (1 - χ' a (C.pushed d i z)) • (F ⟨_, hmem⟩ - c₀) by module, norm_smul]
    refine mul_le_mul ?_ (hηF ⟨_, hmem⟩ h1) (norm_nonneg _) two_pos.le
    have hab := abs_le.1 (hχ.abs_le (C.pushed d i z))
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hab.1, hab.2]
  · rw [defectTerm_of_identification (isFrameIdentification_trans hJ hid)
      (SeibergWitten.contMDiff_direction N.isFrame X hX hX0)
      (fun z' _ => by rw [hJz]; exact (hXp i z').symm) hzs, hJz]

omit [Fintype ι] [∀ a, Nonempty (P a).carrier] in
include h hu hX hX0 hRU hdata in
/-- The lower bound on the middle of the necks. -/
private theorem mul_norm_le_middle {a : ℝ} (ha : N₀ ≤ a) {O : Set M.carrier} (hO : IsOpen O)
    (hmid : C.seamMiddle d ⊆ O) {ρ : M.carrier → C₇}
    (hρO : ∀ x ∈ O, ρ x = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0) ∧
      direction N.isFrame X x = direction N.isFrame u x)
    {K : Set (endPiece hU)} {e : ℝ} (he0 : 0 ≤ e)
    (hKe : ∀ x : endPiece hU, x ∉ K → ‖F x - (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)‖ ≤ e)
    (hone' : ∀ x : endPiece hU, (x : M.carrier) ∉ O ∨ x ∈ K →
      χ' a =ᶠ[𝓝 (x : M.carrier)] fun _ => 1) {ε : ℝ}
    (hρm : MemLp (linearizationField
      (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u ρ) ∞ (frameVolume
        (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)))
    (hfm : MemLp (linearizationField (hU.isLocalFrameOn_stretchFrame
      (isNeckProfile_cappedProfile a)) u (gluedField' R F (χ' a))) ∞ (frameVolume
        (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)))
    (hA : MemLp (fun x => defectTerm (hU.isLocalFrameOn_stretchFrame
      (isNeckProfile_cappedProfile a)) (direction N.isFrame X) x + ε • tripleScale 4) ∞ (frameVolume
        (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {I : ↥(frameSobolevJets V₈ (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)))}
    (hI : I ∈ supportedJets (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
      (tsupport (ψ a))) :
    (|2 * Real.sqrt r| / 2 - cutConstant * e - |ε| * scaleBound) *
        ‖tripleIncl (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) I‖ ≤
      ‖perturbedSegment hρm hfm hA s I‖ := by
  obtain ⟨-, -, hχ, hψ, hsum, -⟩ := hdata a ha
  have hρn := isNeckProfile_cappedProfile a
  have hpar := (hU.isRotatedFlatRegion_stretchFrame hρn).isParallelRegion
  have hKU : tsupport (ψ a) ⊆ C.seamRegion d 1 := hψ.tsupport_subset'
  have havoid : ∀ x : endPiece hU, (x : M.carrier) ∉ O ∨ x ∈ K →
      (x : M.carrier) ∉ tsupport (ψ a) := fun x hx => by
    refine notMem_tsupport_iff_eventuallyEq.2 ((hone' x hx).mono fun y hy => ?_)
    have := hsum y
    rw [hy] at this
    simpa using this
  refine mul_norm_le_shifted hu hpar (isClosed_tsupport _).isCompact hKU hρm hfm
    (memLp_defect N hU hX hX0 a) hA (fun y hy => ?_) hs hI
  have hyO : y ∈ O := by
    by_contra hn
    exact havoid ⟨y, hU.mem_endPiece.2 fun hyU h0 =>
      hn (hmid (h.mem_seamMiddle_iff.2 ⟨hyU, h0⟩))⟩ (Or.inl hn) hy
  refine ⟨by rw [(hρO y hyO).1, sub_self, norm_zero]; exact he0, ?_, ?_⟩
  · rw [gluedField', hRU y (hKU hy), add_sub_cancel_left]
    by_cases hye : y ∈ endPiece hU
    · rw [norm_smul, show Function.extend Subtype.val F 0 y = F ⟨y, hye⟩ from
        Subtype.val_injective.extend_apply F 0 ⟨y, hye⟩]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.abs_le y)).trans
        (hKe ⟨y, hye⟩ fun hm => havoid _ (Or.inr hm) hy)
    · rw [(cutoff_eq_zero N hU hdata ha hye).1, zero_smul, norm_zero]
      exact he0
  · exact defectTerm_eq_zero_of_parallel hpar (hKU hy)
      (eventually_of_mem (hO.mem_nhds hyO) fun z hz => by
        rw [hU.direction_stretchFrame hρn]
        exact (hρO z hz).2)

include h hr hu huU hw hwu hwd hmon hflim hX hX0 hXp hXm hR hRU hF hFp hD hδ hdata hone hc in
/-- **The sign of a glued tuple** on long necks is the parity of a field glued from the turned
fields times the product of the signs of the monopoles of the pieces. -/
theorem eventually_monopoleSign_glued_tuple :
    ∀ᶠ a in atTop, monopoleSign (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
        u (c a) =
      ((M.closedParity X * ∏ i, (d i).pieceSign (Q i) (w i) (f i) : ℤˣ) : ℤ) := by
  have hs₀ : 0 < 2 * Real.sqrt r := mul_pos two_pos (Real.sqrt_pos.2 hr)
  have hC := cutConstant_nonneg
  have hB : 0 ≤ scaleBound := by unfold scaleBound; positivity
  -- the turned start and the shift
  obtain ⟨ρ, O, hρc, hO, hmid, -, hρO, hρp, hρt⟩ :=
    N.exists_turnedReference h hU huU hw hwu hwd Q hXp hXm
  choose ε₀ S g hε₀ hS hg hshift using fun i =>
    N.exists_turnedShift_pieceFrame h hU i (Q i) (hw i) (hwd i) (hmon i) (hflim i)
  obtain ⟨ε, hε, hεL, hεi⟩ := exists_small_notMem hε₀ hS
    (show 0 < 2 * Real.sqrt r / (8 * (scaleBound + 1)) by positivity)
  obtain ⟨g₀, hg₀, hg₀L, hg₀i⟩ := exists_small_notMem hg (S := fun _ => ∅)
    (fun _ => countable_empty) (show 0 < 2 * Real.sqrt r / 4 by positivity)
  have hρ' := fun i => memLp_pieceField N h hU hu hw hwu hwd i
    (hρc.comp continuous_subtype_val) (fun a z _ => hρp a z)
    (fun a => by simpa only [h.strength_eq a] using (d a).tendsto_turnedConfiguration (Q a))
  have hf' := fun i => memLp_pieceField N h hU hu hw hwu hwd i hF hFp hflim
  have hA' := fun i => N.memLp_shiftedDefect_pieceFrame i (Q i) ε
  choose hgap hinj0 hinj1 hpar using fun i =>
    hshift i ε (by rw [abs_of_pos hε]; exact (hεi i).1) (hεi i).2 (hρ' i) (hf' i) (hA' i)
  obtain ⟨J, hJ⟩ := N.exists_pieceIdentifications h hU
  -- the data on the stretched manifolds
  let G := {a : ℝ // N₀ ≤ a}
  have hl : Tendsto (Subtype.val : G → ℝ) (comap Subtype.val atTop) atTop := tendsto_comap
  let he := fun k : G => hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile k.1)
  have hfin : ∀ k : G, IsFiniteMeasure (frameVolume
      (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile k.1) N.frame)) :=
    fun k => isFiniteMeasure_frameVolume (he k)
  have hρm : ∀ k : G, MemLp (linearizationField (he k) u ρ) ∞ (frameVolume
      (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile k.1) N.frame)) :=
    fun k => memLp_continuous (continuous_linearizationField hu hρc)
  have hfm : ∀ k : G, MemLp (linearizationField (he k) u (gluedField' R F (χ' k.1))) ∞ (frameVolume
      (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile k.1) N.frame)) :=
    fun k => memLp_continuous
      (continuous_linearizationField hu (continuous_glued N hU hR hF hdata k.2))
  have hAm := fun k : G => memLp_add_smul_tripleScale (memLp_defect N hU hX hX0 k.1) ε
  have hclosed := fun k : G => monopoleSign_closed N hU hu hX hX0 hρc hρt
    (jet_glued N hU hR hD hdata hc k.2) ε (hρm k) (hfm k) (hAm k)
  -- the approximation on the middle of the necks
  obtain ⟨η, hη0, hη, hηF⟩ := exists_tendsto_bound (l := (atTop : Filter ℝ))
    (P := fun a e => N₀ ≤ a → ∀ x : endPiece hU, χ' a (x : M.carrier) ≠ 1 →
      ‖F x - (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)‖ ≤ e)
    (fun a _ _ hee hP ha x hx => (hP ha x hx).trans hee)
    (fun a e hP ha x hx => le_of_forall_gt_imp_ge_of_dense fun e' he' => hP e' he' ha x hx)
    fun e he' => by
      obtain ⟨K, hK, hKe⟩ := N.exists_compact_norm_sub_le h hU hw hwu (T := fun _ => 1) hwd hFp
        hflim he'
      filter_upwards [eventually_one_near N hU hdata hone hK] with a ha hN x hx
      exact (hKe x fun hxK => hx (ha hN x hxK).self_of_nhds).2.2
  let e₁ : ℝ := 2 * Real.sqrt r / (8 * (cutConstant + 1))
  have he₁ : 0 < e₁ := by positivity
  obtain ⟨K₁, hK₁, hK₁η⟩ := N.exists_compact_norm_sub_le h hU hw hwu (T := fun _ => 1) hwd hFp
    hflim he₁
  have hK₀ : IsCompact (Subtype.val ⁻¹' Oᶜ : Set (endPiece hU)) := by
    refine Subtype.isCompact_iff.2 ?_
    rw [image_preimage_eq_of_subset fun x hx => ?_]
    · exact hO.isClosed_compl.isCompact
    · exact ⟨⟨x, hU.mem_endPiece.2 fun hxU h0 => hx (hmid (h.mem_seamMiddle_iff.2 ⟨hxU, h0⟩))⟩,
        rfl⟩
  -- the flows
  have hmain := eventually_negOnePow_segmentFlow_glued_segment (α := G)
    (l := comap Subtype.val atTop) (he := he) (u := fun _ : G => u)
    (he' := N.isFrame_piece) (u' := w)
    (j := fun k i => J i ≫ₕ j k.1) (d := fun k => δ k.1) (η := fun k => 2 * η k.1)
    (χ := fun k i z => χ k.1 (J i z)) (φ := fun k i z => χ k.1 (J i z))
    (χ' := fun k i => (range (C.pushed d i)).indicator (χ' k.1))
    (φ' := fun k i => (range (C.pushed d i)).indicator (χ' k.1))
    (U := fun _ => C.seamRegion d 1) (ψ := fun k => ψ k.1)
    (fun _ => hu) (fun i => ⟨(hw i).contMDiff, (hw i).ne_zero⟩)
    (fun k i => isFrameIdentification_trans (hJ i).2.2 (hdata _ k.2).2.1)
    (fun k i z hz => by
      rw [hU.direction_stretchFrame (isNeckProfile_cappedProfile k.1),
        OpenPartialHomeomorph.coe_trans, comp_apply, (hdata _ k.2).1, (hJ i).1, hwu])
    (fun _ => hU.isOpen) (fun k => (hdata _ k.2).2.2.2.1)
    (fun k i => N.isSharedCutoff_piece h hU (hdata _ k.2).1 (hdata _ k.2).2.2.1 (hJ i).1 (hJ i).2.1
      (hJ i).2.2.contMDiffOn)
    (fun k => sum_cutoff N h hU hdata k.2)
    (fun k i => N.isSharedCutoff_piece h hU (hdata _ k.2).1 (hdata _ k.2).2.2.1 (hJ i).1 (hJ i).2.1
      (hJ i).2.2.contMDiffOn)
    (fun k i i' hne => cutoff_mul_eq_zero (χ' k.1) hne)
    (fun i => ae_of_all _ fun z => tendsto_const_nhds.congr'
      ((hl.eventually (hone {J i z} isCompact_singleton)).mono fun k hk =>
        (hk _ (mem_singleton _)).self_of_nhds.symm))
    (fun k => (hdata _ k.2).2.2.2.1.nonneg) (fun k => mul_nonneg two_pos.le (hη0 _))
    (hδ.comp hl) (by simpa using (hη.comp hl).const_mul 2)
    hρm hfm hAm hρ' hf' hA'
    ((hl.eventually hηF).mono fun k hk i => ae_of_all _ fun y hy _ =>
      close_piece N h hU Q hX hX0 hXp hRU hFp hdata k.2 (hJ i).1 (hJ i).2.2 (hρp i) (hη0 _)
        (hk k.2) ε hy)
    hg₀
    ((hl.eventually (eventually_one_near N hU hdata hone (hK₀.union hK₁))).mono
      fun k hk s hs I hI => le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        (mul_norm_le_middle N h hU hu hX hX0 hRU hdata k.2 hO hmid hρO he₁.le
          (fun x hx => (hK₁η x hx).2.2) (hk k.2) (hρm k) (hfm k) (hAm k) hs hI))
    (fun k => (hclosed k).2)
    (fun s hs i => (hgap i s hs).mono (hg₀i i).1) hinj0 hinj1
  · refine (eventually_comap.1 hmain).mp ((eventually_ge_atTop N₀).mono fun a ha hh => ?_)
    rw [(hclosed ⟨a, ha⟩).1, hh ⟨a, ha⟩ rfl, Finset.prod_congr rfl fun i _ => hpar i]
  · rw [abs_of_pos hs₀, abs_of_pos hε]
    have h1 : cutConstant * e₁ ≤ 2 * Real.sqrt r / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : ε * scaleBound ≤ 2 * Real.sqrt r / 8 := by
      rw [le_div_iff₀ (by positivity)] at hεL
      linarith
    linarith

end SeibergWitten.TorsionSide.TorusCut.Neck

end
