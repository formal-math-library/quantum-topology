/-
The flow of the operators on triples is that of the bordered operators on the slice.
-/
import Canon.Lemmas.SeibergWitten.Invariance.Sign.Reference
import Canon.Lemmas.SeibergWitten.Invariance.Sign.TripleOperators

/-!
# The flow on triples and the flow on the slice

Let the operators `T c = T 0 + K c` on triples have the blocks of the linearised operators at time
`t`.  At a non-degenerate monopole in the slice their flow from zero is that of the derivative of
the family bordered by the phase direction: the gauge fixing homotopy reduces it to the bordered
compression, and the border may be changed to the phase since both pair positively with it.

## Main results

* `SeibergWitten.PathData.spaceDeriv_phase`: the phase spans the kernel on the slice.
* `SeibergWitten.PathData.segmentFlow_eq_borderFlow`: the reduction to the slice.
* `SeibergWitten.PathData.segmentFlow_eq_pairFlow`: the flows.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
  SymmetricFamilyCount SpectralFlow.CompactResolvent
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

/-- A kernel without vectors orthogonal to the image of `w₀` is spanned by `w₀`. -/
theorem exists_eq_smul_of_ker {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A j : D →L[ℝ] V} {w₀ : D} {y : V}
    (hy : j w₀ = y) (hne : y ≠ 0) (hw₀ : A w₀ = 0)
    (hker : ∀ w, A w = 0 → ⟪y, j w⟫ = 0 → w = 0) {w : D} (hw : A w = 0) :
    ∃ r : ℝ, w = r • w₀ := by
  refine ⟨⟪y, j w⟫ / ⟪y, y⟫, sub_eq_zero.1 (hker _ ?_ ?_)⟩
  · rw [map_sub, map_smul, hw, hw₀, smul_zero, sub_zero]
  · rw [map_sub, map_smul, hy, inner_sub_right, real_inner_smul_right,
      div_mul_cancel₀ _ (inner_self_ne_zero.2 hne), sub_self]

/-- The pairing with a negative multiple. -/
theorem inner_neg_eq_inv_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {κ : ℝ} (hκ : κ ≠ 0) (x y : V) : ⟪x, -y⟫ = κ⁻¹ * ⟪x, (-κ) • y⟫ := by
  rw [inner_neg_right, real_inner_smul_right]
  field_simp

section Abstract

variable {X X₁ 𝓗 𝓗₁ W Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  [NormedAddCommGroup 𝓗₁] [InnerProductSpace ℝ 𝓗₁] [CompleteSpace 𝓗₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {j : X →L[ℝ] 𝓗} {j₁ : X₁ →L[ℝ] 𝓗₁} {ι : 𝓗₁ →ₗᵢ[ℝ] 𝓗} {ιX : X₁ →L[ℝ] X}
  {π : X →L[ℝ] X₁} {F : W →L[ℝ] X} {q : X →L[ℝ] W} {T₀ : X →L[ℝ] 𝓗} {Γ₀ : W →L[ℝ] 𝓗}

/-- The reduction for a family given by its operators and their compressions. -/
theorem segmentFlow_eq_compressed (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀)
    {T : Y → X →L[ℝ] 𝓗} {K : Y →L[ℝ] X →L[ℝ] 𝓗} (hT : ∀ c, T c = T₀ + K c)
    (hcr : ∀ c, SpectralFlow.CompactResolvent j (T c)) (hKc : ∀ c, IsCompactOperator (K c))
    {B : Y → X₁ →L[ℝ] 𝓗₁}
    (hB : ∀ c, ContinuousLinearMap.adjoint ι.toContinuousLinearMap ∘L T c ∘L ιX = B c)
    {y : Y} (hinj : Function.Injective (B y))
    {S : W →L[ℝ] 𝓗} (hS : ∀ w, ι (ContinuousLinearMap.adjoint ι.toContinuousLinearMap (S w)) = S w)
    (hspinor : ∀ v w, ⟪T₀ (F v), S w⟫ = 0)
    (hgauge : ∀ a w, ⟪T y a, S w + Γ₀ w⟫ = ⟪T y (F (q a)), S w + Γ₀ w⟫)
    (hpos : ∀ w, w ≠ 0 → 0 < ⟪T y (F w), S w + Γ₀ w⟫)
    (hker : ∀ a, q a = 0 → (∀ b, q b = 0 → ⟪T y a, j b⟫ = 0) → ∃ v, j a = S v + Γ₀ v) :
    SpectralFlow.segmentFlow j T 0 y = SpectralFlow.segmentFlow j₁ B 0 y := by
  obtain rfl : T = fun c => T₀ + K c := funext hT
  obtain rfl : B = fun c => ContinuousLinearMap.adjoint ι.toContinuousLinearMap ∘L
      (T₀ + K c) ∘L ιX := funext fun c => (hB c).symm
  refine h.segmentFlow_eq_compression convex_univ K.continuous.continuousOn (fun c _ => hKc c)
    (fun c _ a b => ?_) trivial trivial (map_zero K) hinj hS hspinor hgauge hpos hker
  have h1 := (hcr c).symm a b
  rw [_root_.add_apply, _root_.add_apply, inner_add_left, inner_add_right,
    h.compactResolvent.symm] at h1
  exact add_left_cancel h1

end Abstract

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} (P : PathData he u) (t : ℝ)
  {J : sliceTarget he →L[ℝ] sliceTarget he}
  (hJ : ∀ y, ⇑(J y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
    fun x => phaseAt (direction he u x) ((y : Lp TripleSpace 2 (frameVolume e)) x))
  {JD : coclosedSlice he →L[ℝ] coclosedSlice he}
  (hlift : ∀ f, sliceIncl he (JD f) = J (sliceIncl he f))
  {p : coclosedSlice he}
  {G : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
  (hG : ∀ f, ⇑(G f) =ᵐ[frameVolume e] fun x =>
    ((f.1 x).1 • ((p.1.1 x).1.1 * imQ (direction he u x)), (2 : ℝ) • (f.1 x).2))
  (hz : P.family (t, p) = 0)

namespace PathData

include hJ hlift hG hz in
/-- **The phase direction is in the kernel.** -/
theorem spaceDeriv_phase (hE : finrank ℝ E = 3) : spaceDeriv P.family (t, p) (JD p) = 0 := by
  have := completeSpace_coclosedSlice he
  refine (P.compactResolvent_spaceDeriv hE (t, p)).eq_zero_of_forall_inner_incl fun b => ?_
  rw [P.inner_spaceDeriv_symm hE, hlift, real_inner_comm, P.spaceDeriv_family, inner_sliceProj,
    phase_eq_neg_gauge (z := (t, p)) hJ hG, inner_neg_right, neg_eq_zero]
  exact P.inner_deriv_gaugeJetDirection (z := (t, p)) hG ((P.family_eq_zero_iff hE).1 hz) b.1 _

variable {c' : Configuration (P.isFrame t)}
  (hc' : ∀ᵐ x ∂frameVolume (P.frame t), c'.1 x = transportJet he (P.frame t) x (p.1.1 x))
  (hnd : IsNondegenerate (P.isFrame t) (P.field t) (P.pert t) c')

include hJ hlift hG hz hc' hnd in
/-- **The phase direction spans the kernel.** -/
theorem spaceDeriv_kernel [ConnectedSpace M] (hE : finrank ℝ E = 3) {w : coclosedSlice he}
    (hw : spaceDeriv P.family (t, p) w = 0) : ∃ r : ℝ, w = r • JD p := by
  refine exists_eq_smul_of_ker (hlift p)
    (P.phase_ne_zero_of_isNondegenerate (z := (t, p)) hJ hc' hnd hE)
    (P.spaceDeriv_phase t hJ hlift hG hz hE) (fun v hv hperp => ?_) hw
  exact (P.eq_zero_of_spaceDeriv_add_phase (z := (t, p)) hJ hc' hnd hE hz (r := 0)
    (by rw [hv, zero_smul]; exact add_zero _) hperp).1

omit [T2Space M] [CompactSpace M] in
include hG in
/-- The orbit direction without its differential has no form. -/
theorem ae_form_orbit_eq_zero (w : ↥(frameSobolevJets ℝ he)) :
    ∀ᵐ x ∂frameVolume e, ((G - (2 : ℝ) • exactPair he) w x).2 = 0 := by
  filter_upwards [Lp.coeFn_sub (G w) ((2 : ℝ) • exactPair he w), hG w,
    Lp.coeFn_smul (2 : ℝ) (exactPair he w), coeFn_exactPair he w] with x h1 h2 h3 h4
  rw [_root_.sub_apply, _root_.smul_apply, h1, Pi.sub_apply, h2, h3, Pi.smul_apply, h4]
  simp

omit [T2Space M] [CompactSpace M] in
/-- The orbit direction is its part without differential plus the doubled differential. -/
theorem orbit_eq_add (w : ↥(frameSobolevJets ℝ he)) :
    (pairEmbedding (frameVolume e) ∘L (G - (2 : ℝ) • exactPair he)) w +
      (pairEmbedding (frameVolume e) ∘L ((2 : ℝ) • exactPair he)) w =
        pairEmbedding (frameVolume e) (G w) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add,
    _root_.sub_apply, sub_add_cancel]

variable {T : Configuration he →
    ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
  {N : Configuration he →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
  {F : ↥(frameSobolevJets ℝ he) →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
  (hT : P.IsTripleFamily t T N F)

include hT hG hc' hnd in
/-- The column pairs positively with the orbit direction. -/
theorem inner_column_pos (hE : finrank ℝ E = 3) {w : ↥(frameSobolevJets ℝ he)} (hw : w ≠ 0) :
    0 < ⟪T p.1 (F w), pairEmbedding (frameVolume e) (G w)⟫ :=
  (hT.column p.1 G hG w).1.lt_of_ne fun h => hw
    (eq_zero_of_gaugeJetDirection_eq_zero he (P.isFrame t) (P.det_pos t) (P.field_regular t)
      (P.direction_eq t) hc' hnd hG hE ((hT.column p.1 G hG w).2 h.symm))

include hT hJ hlift hG hc' hnd in
/-- The projected column of the constant pairs positively with the phase direction. -/
theorem inner_border_pos [ConnectedSpace M] (hE : finrank ℝ E = 3) {κ : ℝ} (hκ : 0 < κ)
    {w₁ : ↥(frameSobolevJets ℝ he)} (hw₁ : w₁ = (-κ) • FrameHodge.smoothJet he
      (F := fun _ : M => (1 : ℝ)) contMDiff_const) :
    0 < ⟪(sliceTarget he).orthogonalProjectionOnto (T p.1 (F w₁)), sliceIncl he (JD p)⟫ := by
  have hne := P.phase_ne_zero_of_isNondegenerate (z := (t, p)) hJ hc' hnd hE
  have hph := phase_eq_neg_gauge (z := (t, p)) hJ hG
  have hw₁0 : w₁ ≠ 0 := fun h => hne <| by
    rw [hw₁, smul_eq_zero] at h
    rw [h.resolve_left (neg_ne_zero.2 hκ.ne'), map_zero, map_zero, neg_zero] at hph
    exact Subtype.ext hph
  refine lt_of_lt_of_eq (mul_pos (inv_pos.2 hκ) (P.inner_column_pos t hG hc' hnd hT hE hw₁0))
    (Eq.symm ?_)
  rw [hlift]
  refine ((sliceTarget he).inner_orthogonalProjectionOnto_eq_of_mem_right
    (J (sliceIncl he p)) (T p.1 (F w₁))).trans ?_
  rw [hph, inner_neg_eq_inv_mul hκ.ne', ← map_smul, ← map_smul, ← hw₁]

variable (hN : ∀ J, ∀ᵐ x ∂frameVolume e,
    (N J).1 x = (pairToTriple (J.1 x).1, fun i => pairToTriple ((J.1 x).2 i)))
  (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
    (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
  {q : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] ↥(frameSobolevJets ℝ he)}
  (hq : ∀ a, ∀ᵐ x ∂frameVolume e,
    (q a).1 x = (functionPart (a.1 x).1, fun i => functionPart ((a.1 x).2 i)))
  {Q : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] Configuration he}
  (hQ : ∀ a, ∀ᵐ x ∂frameVolume e,
    (Q a).1 x = (tripleToPair (a.1 x).1, fun i => tripleToPair ((a.1 x).2 i)))

include hT hG hz hN hF hq hQ in
/-- The orbit direction sees only the function. -/
theorem inner_apply_orbit (hE : finrank ℝ E = 3)
    (a : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) (w : ↥(frameSobolevJets ℝ he)) :
    ⟪T p.1 a, pairEmbedding (frameVolume e) (G w)⟫ =
      ⟪T p.1 (F (q a)), pairEmbedding (frameVolume e) (G w)⟫ :=
  inner_eq_inner_column he hN hF (fun b => (hq b).mono fun _ hx => congrArg Prod.fst hx) hQ
    (hT.pairs p.1)
    (fun k => P.inner_deriv_gaugeJetDirection (z := (t, p)) hG ((P.family_eq_zero_iff hE).1 hz) k w)
    a

include hT hG hz hc' hnd hN hF hq hQ in
/-- A pair which the operator takes orthogonally to all pairs is an orbit direction. -/
theorem exists_orbit_of_orthogonal (hE : finrank ℝ E = 3)
    {a : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)} (ha : q a = 0)
    (h : ∀ b, q b = 0 → ⟪T p.1 a, tripleIncl he b⟫ = 0) :
    ∃ v, tripleIncl he a =
      (pairEmbedding (frameVolume e) ∘L (G - (2 : ℝ) • exactPair he)) v +
        (pairEmbedding (frameVolume e) ∘L ((2 : ℝ) • exactPair he)) v := by
  obtain ⟨hD, hval⟩ := eq_zero_of_forall_inner_pairs he hN hF
    (fun b => (hq b).mono fun _ hx => congrArg Prod.fst hx) hQ (hT.pairs p.1) ha h
  obtain ⟨v, hv⟩ := P.exists_gauge_eq_of_valueDeriv_eq_zero (z := (t, p)) hG hc' hnd hE
    ((P.family_eq_zero_iff hE).1 hz) hD
  exact ⟨v, by rw [orbit_eq_add, hval, hv]⟩

variable {ι : WithLp 2 (sliceTarget he × ℝ) →ₗᵢ[ℝ] Lp TripleSpace 2 (frameVolume e)}
  {ιX : coclosedSlice he × ℝ →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
  {π : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] coclosedSlice he × ℝ}
  (hι : ∀ w, ⇑(ι w) =ᵐ[frameVolume e] fun x => (w.fst : Lp TripleSpace 2 (frameVolume e)) x +
    tripleEquiv (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * w.snd)))
  (hincl : ∀ σ, tripleIncl he (ιX σ) = ι (WithLp.toLp 2 (sliceIncl he σ.1, σ.2)))
  (hιX : ∀ σ, ∀ᵐ x ∂frameVolume e, (ιX σ).1 x = pairJetToTriple (σ.1.1.1 x) +
    (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * σ.2), 0))
  (hπ : ∀ a, ContinuousLinearMap.adjoint ι.toContinuousLinearMap (tripleIncl he a) =
    WithLp.toLp 2 (sliceIncl he (π a).1, (π a).2))
  {w₁ : ↥(frameSobolevJets ℝ he)} (hw₁e : exactPair he w₁ = 0) (hw₁ : F w₁ = ιX (0, 1))
  {K : Configuration he →L[ℝ]
    ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
  (hK : ∀ c, T c = T 0 + K c)

include hT hJ hlift hG hz hc' hnd hN hF hq hQ hι hincl hιX hπ hw₁e hw₁ hK in
/-- **The flow on triples is that of the compressions to the slice and the constants.** -/
theorem segmentFlow_eq_borderFlow [ConnectedSpace M] (hE : finrank ℝ E = 3)
    (hKc : ∀ c, IsCompactOperator (K c))
    (hpos : 0 < ⟪(sliceTarget he).orthogonalProjectionOnto (T p.1 (F w₁)),
      sliceIncl he (JD p)⟫) :
    SpectralFlow.segmentFlow (tripleIncl he) T 0 p.1 =
      SpectralFlow.segmentFlow (pairIncl (sliceIncl he))
        (fun c : coclosedSlice he => pairBordered (sliceIncl he) (spaceDeriv P.family (t, c))
          ((sliceTarget he).orthogonalProjectionOnto (T c.1 (F w₁)))) 0 p := by
  have := completeSpace_coclosedSlice he
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he
  have hcomp := P.compression_eq t hT hN hincl hιX hw₁ hE
  refine Eq.trans ?_ (segmentFlow_eq_compressed
    (P.gaugeBlocks t hT hN hF hq hQ hι hincl hιX hπ hw₁e hw₁ hE)
    (T := fun c : coclosedSlice he => T c.1) (K := K ∘L (coclosedSlice he).subtypeL)
    (fun c => hK c.1) (fun c => hT.compactResolvent c.1) (fun c => hKc c.1) hcomp
    (injective_pairBordered (P.compactResolvent_spaceDeriv hE (t, p)).symm
      (P.spaceDeriv_phase t hJ hlift hG hz hE)
      (fun w hw => P.spaceDeriv_kernel t hJ hlift hG hz hc' hnd hE hw) hpos.ne')
    (S := pairEmbedding (frameVolume e) ∘L (G - (2 : ℝ) • exactPair he))
    (fun w => splitting_adjoint_of_form_eq_zero hι (ae_form_orbit_eq_zero hG w))
    (fun a w => hT.spinor a _ (ae_form_orbit_eq_zero hG w))
    (fun a w => by rw [orbit_eq_add]; exact P.inner_apply_orbit t hG hz hT hN hF hq hQ hE a w)
    (fun w hw => by rw [orbit_eq_add]; exact P.inner_column_pos t hG hc' hnd hT hE hw)
    (fun a => P.exists_orbit_of_orthogonal t hG hz hc' hnd hT hN hF hq hQ hE))
  exact (SpectralFlow.segmentFlow_comp_affineMap (tripleIncl he) T
    ((coclosedSlice he).subtypeL : coclosedSlice he →ₗ[ℝ] Configuration he).toAffineMap 0 p).symm

include hT hJ hlift hG hz hc' hnd hN hF hq hQ hι hincl hιX hπ hw₁e hw₁ hK in
/-- **The flow on triples is that of the derivative bordered by the phase.** -/
theorem segmentFlow_eq_pairFlow [ConnectedSpace M] (hE : finrank ℝ E = 3)
    (hKc : ∀ c, IsCompactOperator (K c)) {κ : ℝ} (hκ : 0 < κ)
    (hone : w₁ = (-κ) • FrameHodge.smoothJet he (F := fun _ : M => (1 : ℝ)) contMDiff_const) :
    SpectralFlow.segmentFlow (tripleIncl he) T 0 p.1 =
      SpectralFlow.segmentFlow (pairIncl (sliceIncl he))
        (fun c => pairBordered (sliceIncl he) (spaceDeriv P.family (t, c)) (J (sliceIncl he c)))
        0 p := by
  have := completeSpace_coclosedSlice he
  have hpos := P.inner_border_pos t hJ hlift hG hc' hnd hT hE hκ hone
  have hne := P.phase_ne_zero_of_isNondegenerate (z := (t, p)) hJ hc' hnd hE
  refine (P.segmentFlow_eq_borderFlow t hJ hlift hG hz hc' hnd hT hN hF hq hQ hι hincl hιX hπ
    hw₁e hw₁ hK hE hKc hpos).trans ?_
  refine segmentFlow_pairBordered_eq_of_pos convex_univ
    (P.continuous_spaceDeriv_family.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun c _ => P.compactResolvent_spaceDeriv hE (t, c)) ?_
    (J.continuous.comp (sliceIncl he).continuous).continuousOn trivial trivial ?_ ?_
    (P.spaceDeriv_phase t hJ hlift hG hz hE)
    (fun w hw => P.spaceDeriv_kernel t hJ hlift hG hz hc' hnd hE hw) hpos ?_
  · refine ((sliceTarget he).orthogonalProjectionOnto.continuous.comp ?_).continuousOn
    have h : (fun c : coclosedSlice he => T c.1 (F w₁)) =
        fun c : coclosedSlice he => T 0 (F w₁) + K c.1 (F w₁) := funext fun c => by
      rw [hK]
      rfl
    rw [h]
    fun_prop
  · rw [ZeroMemClass.coe_zero, hT.const w₁ hw₁e, map_zero]
  · simp
  · rw [hlift]
    exact real_inner_self_pos.2 hne

end PathData

end SeibergWitten
