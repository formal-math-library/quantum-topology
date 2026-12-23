/-
The sets of pairs near the generators of a plug are labels.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSet
import Canon.Lemmas.SeibergWitten.VortexSurface.GaugeZeros

/-!
# Labels with degrees

The pairs near the generators of a plug are labelled by the generators and by the degrees of the
pairs.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.HasLabel.of_eq_spinorSMul`: gauge transforms of a pair are
  near the same generator.
* `SeibergWitten.HeegaardPlug.PlugField.IsThin.gaugeField_mem_gradedSet`: their degrees.
* `SeibergWitten.HeegaardPlug.PlugField.IsThin.isLabelling`: **labels with degrees**.
-/

open ContinuousLog EmbeddedContact Filter HeegaardFloer Manifold Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε : ℝ}
  {F : PlugField o ι a b c thin T L} {d : M → Fin 3 → ℝ} (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
include hd1

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
private theorem sum_sq (z : M) : d z 0 ^ 2 + d z 1 ^ 2 + d z 2 ^ 2 = 1 := by
  simpa [dotProduct, Fin.sum_univ_three, sq] using hd1 z

section Frame

variable {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

private theorem direction_eq : direction he (fun x => ∑ k, d x k • e k x) = d :=
  funext fun z => direction_sum_smul _ <| by simpa only [dotProduct, ← sq] using hd1 z

private theorem gaugeField_snd (γ : M → ℂ) (x : MonopoleFloer.Field M) (z : M) :
    (gaugeField he (fun x => ∑ k, d x k • e k x) γ x).2 z = spinorSMul (d z) (γ z) (x.2 z) :=
  congrArg (fun n : M → Fin 3 → ℝ => spinorSMul (n z) (γ z) (x.2 z)) (direction_eq hd1 he)

end Frame

/-- The phase of a gauge transform relative to the pair. -/
private theorem pagePhase_of_eq_spinorSMul {z w : MonopoleFloer.Field M} {γ : M → ℂ}
    (h : ∀ x, z.2 x = spinorSMul (d x) (γ x) (w.2 x)) (p : S) :
    F.pagePhase d z w p = γ (F.page (p, 3 / 2)) * F.pagePhase d w w p := by
  have h1 := VortexLine.alphaPath_gaugeField (he := F.isFrame)
    (u := fun x => ∑ k, d x k • F.frame k x) (v := F.field) w γ (F.page (p, 3 / 2))
  simp only [LargeField.alphaPath, gaugeField, direction_eq hd1, ← h] at h1
  rw [pagePhase, LargeField.phase, h1, SpinorFlow.spinorInner_eq_spinorQuotient,
    LargeField.spinorQuotient_spinorSMul (hd1 _), ← SpinorFlow.spinorInner_eq_spinorQuotient]
  rfl

variable (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
include hd

/-- **Gauge transforms** of a pair are near the same generator. -/
theorem HasLabel.of_eq_spinorSMul {y : SymmetricProductSpace S g} {k : ℕ}
    {x x' : MonopoleFloer.Field M} (h : F.HasLabel d ε y k x) {γ : M → ℂ} (hγ : γ ∈ gaugeGroup M)
    (hx : ∀ z, x'.2 z = spinorSMul (d z) (γ z) (x.2 z)) : F.HasLabel d ε y k x' := by
  intro P m s hPF hPd hPs hPx
  have hdir : direction F.isFrame (fun z => F.vector (d z) z) = d := direction_eq hd1 _
  have hdir1 (z : M) : direction F.isFrame (fun z => F.vector (d z) z) z ⬝ᵥ
      direction F.isFrame (fun z => F.vector (d z) z) z = 1 := by rw [hdir, hd1]
  have hu0 (z : M) : F.vector (d z) z ≠ 0 := fun h0 => by
    have h1 := F.coord_vector z (d z)
    rw [h0, map_zero] at h1
    simpa [← h1] using hd1 z
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun z => (⟨z, F.vector (d z) z⟩ : TangentBundle (𝓡 3) M) :=
    .sum_section fun k _ => (contMDiff_pi_space.1 hd k).smul_section
      (contMDiff_totalSpace_of_isLocalFrameOn F.isFrame k)
  have hγ' := inv_mem_gaugeGroup hγ
  let z (t : ℝ) : MonopoleFloer.Field M :=
    gaugeField F.isFrame (fun z => F.vector (d z) z) (fun z => (γ z)⁻¹) (P.path m t)
  have hz : IsSmoothFamily z := isSmoothFamily_gaugeField F.isFrame hu hu0 hPs
    (G := fun _ z => (γ z)⁻¹) (hγ'.1.comp contMDiff_snd) fun _ => hγ'.2
  have h1 := P.isWindingForm m
  have h2 : LargeField.smallSet (P.field m).isFrame
      (fun z => (P.field m).vector (P.direction z) z) (P.field m).field (P.path m) =
        LargeField.smallSet F.isFrame (fun z => F.vector (d z) z) F.field z := by
    rw [hPF, hPd, VortexSurface.smallSet_gaugeField hdir1 hγ']
  rw [hPF, hPd] at h1
  let Q : PathSequence o := ⟨fun _ => F.toExactField, d, fun i => i, fun _ => z, fun _ => P.form m,
    hd, hd1, tendsto_natCast_atTop_atTop, fun _ => VortexSurface.isWindingForm_gaugeField
      hdir1 hγ' (by rwa [hdir]) F.contMDiff hPs h1⟩
  have h3 := h Q 0 s rfl rfl hz fun t ht y => ?_
  · exact ⟨fun t ht y hy h0 hp hm => h3.notMem t ht y hy h0 hp (h2.subset hm), h3.integral_page,
      h3.integral_short⟩
  · have h4 : (z t).2 y - x.2 y = spinorSMul (d y) (γ y)⁻¹ ((P.path m t).2 y - x'.2 y) := by
      rw [← spinorSMul_inv_cancel (sum_sq hd1 y) (hγ.2 y) (x.2 y), ← hx, sub_eq_iff_eq_add,
        ← spinorSMul_add, sub_add_cancel]
      exact gaugeField_snd hd1 F.isFrame _ _ y
    exact (congrArg norm h4).trans_le ((norm_spinorSMul (sum_sq hd1 y) (hγ'.2 y) _).trans_le
      (hPx t ht y))

variable [T2Space M] [CompactSpace M] {A : Set S} (hA1 : Disjoint A (c.symm '' closedBall 0 1))
  (hA2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint A (chartDisc p ε))
  {E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ} {k : (M → ℂ) → ℤ}
  (hE : ∀ q z w, F.IsClear d A z → F.IsClear d A w → ∀ γ ∈ gaugeGroup M,
    F.phaseClass d A z w = logClass A (fun p => γ (F.page (p, 3 / 2))) → E q z = E q w + k γ)
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {J : Type*}
  {y : J → SymmetricProductSpace S g}
  (hyT : ∀ j, y j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
include hA1 hA2 hE hyT

/-- **Gauge transforms** of a pair with a label have the same label, but another degree. -/
theorem IsThin.gaugeField_mem_gradedSet (hF : F.IsThin) (hε : F.IsFine ε) {r c₀ : ℝ} {γ : M → ℂ}
    (hγ : γ ∈ gaugeGroup M) {l : GradedLabel fun q : J × ℕ => F.action (y q.1) + q.2}
    {x : MonopoleFloer.Field M} (hx : IsSmoothField x) (hl : x ∈ F.gradedSet d ε r c₀ E y l) :
    gaugeField he (fun x => ∑ k, d x k • e k x) γ x ∈
      F.gradedSet d ε r c₀ E y ⟨l.label, l.degree - k γ⟩ := by
  obtain ⟨hc, ⟨x', hx', hL, hxx'⟩, hEx⟩ := hl
  have hA0 : c.symm 0 ∉ A := fun h => disjoint_left.1 hA1 h ⟨0, by simp, rfl⟩
  have hs {x : MonopoleFloer.Field M} (hx : IsSmoothField x) :
      IsSmoothField (x.1, (√r)⁻¹ • x.2) :=
    ⟨hx.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2⟩
  have h1 (z : M) : (√r)⁻¹ • (gaugeField he (fun x => ∑ k, d x k • e k x) γ x).2 z =
      spinorSMul (d z) (γ z) ((√r)⁻¹ • x.2 z) := by rw [gaugeField_snd hd1, spinorSMul_smul]
  have h2 (z : M) : ‖(√r)⁻¹ • (gaugeField he (fun x => ∑ k, d x k • e k x) γ x).2 z -
      (gaugeField he (fun x => ∑ k, d x k • e k x) γ x').2 z‖ < 1 / 32 := by
    have h3 : spinorSMul (d z) (γ z) ((√r)⁻¹ • x.2 z) - spinorSMul (d z) (γ z) (x'.2 z) =
        spinorSMul (d z) (γ z) ((√r)⁻¹ • x.2 z - x'.2 z) := by
      rw [sub_eq_iff_eq_add, ← spinorSMul_add, sub_add_cancel]
    rw [h1, gaugeField_snd hd1, h3, norm_spinorSMul (sum_sq hd1 z) (hγ.2 z)]
    exact hxx' z
  have hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he fun x => ∑ k, d x k • e k x) := by
    rwa [direction_eq hd1]
  have hL' := hL.of_eq_spinorSMul hd1 hd hγ (gaugeField_snd hd1 he γ x')
  have h3 := hL.isClear hd hd1 hε hA1 hA2 (hyT _) (hs hx) fun z => (hxx' z).le.trans (by norm_num)
  refine ⟨hc, ⟨_, isSmoothField_gaugeField hdir hγ hx', hL', h2⟩, ?_⟩
  rw [hE _ _ _ (hL'.isClear hd hd1 hε hA1 hA2 (hyT _) (hs (isSmoothField_gaugeField hdir hγ hx))
    fun z => (h2 z).le.trans (by norm_num)) h3 γ hγ ?_, hEx, neg_sub, sub_eq_neg_add]
  rw [phaseClass, logClass_congr fun p _ => pagePhase_of_eq_spinorSMul hd1 h1 p,
    logClass_mul (fun p _ h => ?_) fun p hp => h3.pagePhase_ne_zero hF hA0 hd1 h3 hp,
    logClass_eq_one (h3.hasLogOn_self hF hA0 hd1 hd.continuous), mul_one]
  simpa [h] using hγ.2 (F.page (p, 3 / 2))

variable [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] [CompactSpace S]

/-- **Labels with degrees**: the sets are open and disjoint, and gauge transformations permute
them. -/
theorem IsThin.isLabelling (hF : F.IsThin) (hD : IsPlugDiagram a b c T) (hε : F.IsFine ε)
    (hA : IsClosed A) {r : ℝ} (hr : 0 < r) (c₀ : ℝ) (hy : Function.Injective y) :
    IsLabelling he (fun x => ∑ k, d x k • e k x) (F.gradedSet d ε r c₀ E y) := by
  have hA0 : c.symm 0 ∉ A := fun h => disjoint_left.1 hA1 h ⟨0, by simp, rfl⟩
  have hs {x : MonopoleFloer.Field M} (hx : IsSmoothField x) :
      IsSmoothField (x.1, (√r)⁻¹ • x.2) :=
    ⟨hx.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2⟩
  have hle {φ ψ : M → ℍ[ℝ]} (h : ∀ z, ‖φ z - ψ z‖ < 1 / 32) (z : M) : ‖φ z - ψ z‖ ≤ 1 / 16 :=
    (h z).le.trans (by norm_num)
  refine ⟨fun {l x} ⟨hc, ⟨x', hx', hL, hxx'⟩, hEx⟩ hx => ?_,
    fun {l m x} ⟨_, ⟨x', hx', hL, hxx'⟩, hEx⟩ ⟨_, ⟨x'', hx'', hL', hxx''⟩, hEx'⟩ => ?_,
    fun {γ} hγ => ⟨fun l => ⟨l.label, l.degree - k γ⟩, ?_, fun l x hl hx =>
      hF.gaugeField_mem_gradedSet hd1 hd hA1 hA2 hE he hyT hε hγ hx hl⟩⟩
  · -- the sets are open
    obtain ⟨δ, hδ, hδx⟩ : ∃ δ > 0, ∀ z, ‖(√r)⁻¹ • x.2 z - x'.2 z‖ ≤ 1 / 32 - δ := by
      obtain ⟨z₀, -, h1⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
        ((hs hx).2.sub hx'.2).continuous.norm.continuousOn
      exact ⟨_, sub_pos.2 (hxx' z₀), fun z => (h1 (mem_univ z)).trans_eq (sub_sub_cancel _ _).symm⟩
    obtain ⟨C, hC, hCx⟩ := exists_norm_le_fieldNorm he
    refine ⟨2, √r * δ / (C + 1), by positivity, fun w hw hwx => ?_⟩
    have h1 (z : M) : ‖(√r)⁻¹ • w.2 z - x'.2 z‖ < 1 / 32 := by
      have h1 : ‖w.2 z - x.2 z‖ ≤ _ := (hCx (w - x) ⟨hw.1.sub hx.1, hw.2.sub hx.2⟩ z).2
      have h2 : 0 ≤ fieldNorm e 2 (w - x) := Real.sqrt_nonneg _
      have h3 : ‖(√r)⁻¹ • w.2 z - (√r)⁻¹ • x.2 z‖ < δ := by
        rw [lt_div_iff₀ (by positivity)] at hwx
        rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg r),
          inv_mul_lt_iff₀ (Real.sqrt_pos.2 hr)]
        linarith
      linarith [hδx z,
        norm_sub_le_norm_sub_add_norm_sub ((√r)⁻¹ • w.2 z) ((√r)⁻¹ • x.2 z) (x'.2 z)]
    have h2 := hL.isClear hd hd1 hε hA1 hA2 (hyT _) (hs hx) (hle hxx')
    have h3 : logClass A (fun _ => 1) = 1 := logClass_eq_one ⟨0, continuousOn_const, by simp⟩
    have h4 := hE (y l.label.1, l.label.2) _ _
      (hL.isClear hd hd1 hε hA1 hA2 (hyT _) (hs hw) (hle h1)) h2 _ (const_mem_gaugeGroup norm_one)
        ((hL.phaseClass_eq_one hd hd1 hε hA1 hA2 (hyT _) hF hA.isCompact (hs hw) (hle h1) (hs hx)
          (hle hxx')).trans h3.symm)
    have h5 := hE (y l.label.1, l.label.2) _ _ h2 h2 _ (const_mem_gaugeGroup norm_one)
      ((phaseClass_self hF hA0 hd1 hd.continuous h2).trans h3.symm)
    exact ⟨hc, ⟨x', hx', hL, h1⟩, by linarith⟩
  · -- they are disjoint
    have h1 := hL.eq hD hε (fun p hp => ?_) hd hd1 (isSmoothFamily_const hx') (hyT _) (hyT _) hL'
      fun z => ?_
    · have h2 : l.label = m.label := Prod.ext (hy h1.1) h1.2
      rw [h2] at hEx
      exact GradedLabel.ext h2 (neg_injective (hEx.symm.trans hEx'))
    · filter_upwards [F.isClosed_handles.isOpen_compl.mem_nhds (hF p hp _ (by norm_num))] with z hz
      exact F.dotProduct_self z hz
    · have h1 := hxx' z
      rw [norm_sub_rev] at h1
      linarith [hxx'' z,
        norm_sub_le_norm_sub_add_norm_sub (x'.2 z) ((√r)⁻¹ • x.2 z) (x''.2 z)]
  · rintro l m (rfl | h)
    · exact le_rfl
    · exact .inr ⟨h.1, sub_lt_sub_right h.2 _⟩

end SeibergWitten.HeegaardPlug.PlugField
