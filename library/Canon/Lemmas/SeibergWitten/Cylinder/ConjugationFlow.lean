/-
Conjugation of the field keeps the flows of the linearised operators on a manifold with ends.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.Cylinder.EndOperator
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.SmoothTriples
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation
import Canon.Lemmas.SpectralFlow.SpectralGap.PathFlow

/-!
# The flow is invariant under conjugation

A smooth map `g` to the unit quaternions with bounded derivatives acts on triples of class `L²`
and `L²_1` by right multiplication of the spinor.  It carries the operators at configurations of
a field, with terms of order zero, to those at the conjugate configurations of the conjugate
field.  So the flow along a path of such operators, and with it the sign of a piece, does not
change under conjugation.

## Main results

* `SeibergWitten.Cylinder.exists_spinorMul_equivs`: the two linear equivalences.
* `SeibergWitten.Cylinder.segmentFlow_conjugation`: the invariance.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory Matrix

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- Right multiplication of the spinor of a triple. -/
def spinorRight (q : ℍ[ℝ]) : V₈ →L[ℝ] V₈ :=
  ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip q ∘L ContinuousLinearMap.fst ℝ ℍ[ℝ] _).prod
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] _)

/-- Its value. -/
theorem spinorRight_apply (q : ℍ[ℝ]) (v : V₈) : spinorRight q v = (v.1 * q, v.2) := rfl

/-- Its continuity in the quaternion. -/
private theorem continuous_spinorRight : Continuous spinorRight :=
  continuous_clm_apply.2 fun v => by
    simp only [spinorRight_apply]
    fun_prop

/-- The same on Euclidean triples. -/
def tripleRight (q : ℍ[ℝ]) : TripleSpace →L[ℝ] TripleSpace :=
  (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L spinorRight q ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)

/-- Its value. -/
theorem tripleRight_tripleEquiv (q : ℍ[ℝ]) (v : V₈) :
    tripleRight q (tripleEquiv v) = tripleEquiv (v.1 * q, v.2) := by
  simp [tripleRight, spinorRight_apply]

/-- The jet of the product, as a linear map. -/
private def jetRight (q : ℍ[ℝ]) (dq : Fin 3 → ℍ[ℝ]) :
    V₈ × (Fin 3 → V₈) →L[ℝ] V₈ × (Fin 3 → V₈) :=
  (spinorRight q ∘L ContinuousLinearMap.fst ℝ V₈ _).prod (ContinuousLinearMap.pi fun j =>
    spinorRight q ∘L ContinuousLinearMap.proj j ∘L ContinuousLinearMap.snd ℝ V₈ _ +
      ContinuousLinearMap.inl ℝ ℍ[ℝ] _ ∘L (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (dq j) ∘L
        ContinuousLinearMap.fst ℝ ℍ[ℝ] _ ∘L ContinuousLinearMap.fst ℝ V₈ _)

/-- Its value. -/
private theorem jetRight_apply (q : ℍ[ℝ]) (dq : Fin 3 → ℍ[ℝ]) (J : V₈ × (Fin 3 → V₈)) :
    jetRight q dq J = tripleMulJet q dq J := by
  refine Prod.ext rfl (funext fun j => ?_)
  simp [jetRight, tripleMulJet, spinorRight_apply]

/-- Multiplying by a unit quaternion keeps norms, so the jet map is bounded. -/
private theorem norm_jetRight_le {q : ℍ[ℝ]} (hq : normSq q = 1) {dq : Fin 3 → ℍ[ℝ]} {B : ℝ}
    (hB : ∀ j, ‖dq j‖ ≤ B) : ‖jetRight q dq‖ ≤ 1 + B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hq1 := norm_eq_one_of_normSq hq
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun J => ?_
  rw [jetRight_apply]
  have hle : ‖J‖ ≤ (1 + B) * ‖J‖ := le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · show ‖J.1.1 * q‖ ≤ _
    rw [norm_mul, hq1, mul_one]
    exact ((norm_fst_le _).trans (norm_fst_le _)).trans hle
  · show ‖J.1.2‖ ≤ _
    exact ((norm_snd_le _).trans (norm_fst_le _)).trans hle
  · show ‖(J.2 j).1 * q + J.1.1 * dq j‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hq1, mul_one, add_mul, one_mul]
    refine add_le_add ((norm_fst_le _).trans ((norm_le_pi_norm _ j).trans (norm_snd_le _))) ?_
    rw [mul_comm B]
    exact mul_le_mul ((norm_fst_le _).trans (norm_fst_le _)) (hB j) (norm_nonneg _) (norm_nonneg _)
  · show ‖(J.2 j).2‖ ≤ _
    exact ((norm_snd_le _).trans ((norm_le_pi_norm _ j).trans (norm_snd_le _))).trans hle

/-- Mutually inverse maps of the targets make intertwined maps of the domains inverse. -/
private theorem exists_equivs_of_inverse {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {j : X →L[ℝ] W} (hj : Function.Injective j)
    {U U' : W →L[ℝ] W} {V V' : X →L[ℝ] X} (h1 : ∀ F, U' (U F) = F) (h2 : ∀ F, U (U' F) = F)
    (hV : ∀ a, j (V a) = U (j a)) (hV' : ∀ a, j (V' a) = U' (j a)) :
    ∃ (U₁ : W ≃ₗ[ℝ] W) (V₁ : X ≃ₗ[ℝ] X), (∀ F, U₁ F = U F) ∧ ∀ a, V₁ a = V a :=
  ⟨LinearEquiv.ofLinearMap (U : W →ₗ[ℝ] W) (U' : W →ₗ[ℝ] W) (LinearMap.ext h2) (LinearMap.ext h1),
    LinearEquiv.ofLinearMap (V : X →ₗ[ℝ] X) (V' : X →ₗ[ℝ] X)
      (LinearMap.ext fun a => hj ((hV _).trans ((congrArg U (hV' a)).trans (h2 _))))
      (LinearMap.ext fun a => hj ((hV' _).trans ((congrArg U' (hV a)).trans (h1 _)))),
    fun _ => rfl, fun _ => rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u u' : (x : M) → TangentSpace I x} {g : M → ℍ[ℝ]}

omit [SigmaCompactSpace M] in
/-- Multiplication of functions and of jets by a bounded smooth unit map. -/
private theorem exists_spinorMul_maps (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hg1 : ∀ x, normSq (g x) = 1) {B : ℝ} (hB : ∀ j x, ‖frameDeriv e j g x‖ ≤ B) :
    ∃ (U : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e))
      (V : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)),
      (∀ F, U F =ᵐ[frameVolume e] fun x => tripleRight (g x) (F x)) ∧
      (∀ J, (V J).1 =ᵐ[frameVolume e]
        fun x => tripleMulJet (g x) (fun j => frameDeriv e j g x) (J.1 x)) ∧
      ∀ J, tripleIncl he (V J) = U (tripleIncl he J) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hE : ∀ j, ContMDiff I I.tangent ∞ fun x => (⟨x, e j x⟩ : TangentBundle I M) :=
    fun j => contMDiff_totalSpace_of_isLocalFrameOn he j
  have hd : ∀ j, Continuous (frameDeriv e j g) := fun j =>
    (contMDiff_frameDeriv (hE j) hg).continuous
  have hR : Continuous fun x => tripleRight (g x) :=
    ((continuous_const (y := (tripleEquiv : V₈ →L[ℝ] TripleSpace))).clm_comp
      ((continuous_spinorRight.comp hg.continuous).clm_comp
        (continuous_const (y := (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)))))
  have hRm : MemLp (fun x => tripleRight (g x)) ∞ (frameVolume e) := by
    have hm : AEStronglyMeasurable (fun x => tripleRight (g x)) (frameVolume e) :=
      hR.aestronglyMeasurable
    refine memLp_top_of_bound (f := fun x => tripleRight (g x)) hm
      (‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖)
      (ae_of_all _ fun x => ?_)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left
        (ContinuousLinearMap.opNorm_nonneg _) ?_)) (ContinuousLinearMap.opNorm_nonneg _))
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [spinorRight_apply, one_mul]
    refine norm_prod_le_iff.2 ⟨?_, norm_snd_le v⟩
    show ‖v.1 * g x‖ ≤ ‖v‖
    rw [norm_mul, norm_eq_one_of_normSq (hg1 x), mul_one]
    exact norm_fst_le v
  have hJc : Continuous fun x => jetRight (g x) fun j => frameDeriv e j g x :=
    continuous_clm_apply.2 fun J => by
      simp only [jetRight_apply, tripleMulJet]
      have := hg.continuous
      fun_prop
  have hJm : MemLp (fun x => jetRight (g x) fun j => frameDeriv e j g x) ∞ (frameVolume e) := by
    have hm : AEStronglyMeasurable (fun x => jetRight (g x) fun j => frameDeriv e j g x)
      (frameVolume e) := hJc.aestronglyMeasurable
    exact memLp_top_of_bound (f := fun x => jetRight (g x) fun j => frameDeriv e j g x) hm (1 + B)
      (ae_of_all _ fun x => norm_jetRight_le (hg1 x) fun j => hB j x)
  have hmem : ∀ J : ↥(frameSobolevJets V₈ he), fieldMulL (frameVolume e)
      (fun x => jetRight (g x) fun j => frameDeriv e j g x) hJm J.1 ∈ frameSobolevJets V₈ he := by
    intro J i
    have hf : LocallyIntegrable (fun x => (J.1 x).1.1) (frameVolume e) :=
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] _ ∘L ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp'
        (Lp.memLp J.1)).locallyIntegrable one_le_two
    have h1 := ((J.2 i).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))).bilin_left
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip hg hf
    have h2 := (J.2 i).clm_comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))
    refine (h1.prodMk h2).congr ?_ ?_ <;>
    · filter_upwards [coeFn_fieldMulL hJm J.1] with x hx
      rw [hx, jetRight_apply]
      simp [tripleMulJet]
  refine ⟨fieldMulL (frameVolume e) _ hRm,
    (fieldMulL (frameVolume e) _ hJm ∘L (frameSobolevJets V₈ he).subtypeL).codRestrict
      (frameSobolevJets V₈ he) hmem, coeFn_fieldMulL hRm, fun J => ?_, fun J => ?_⟩
  · filter_upwards [coeFn_fieldMulL hJm J.1] with x hx
    rw [← jetRight_apply]
    exact hx
  · refine Lp.ext ?_
    filter_upwards [coeFn_tripleIncl he ((fieldMulL (frameVolume e) _ hJm ∘L
        (frameSobolevJets V₈ he).subtypeL).codRestrict (frameSobolevJets V₈ he) hmem J),
      coeFn_fieldMulL hJm J.1, coeFn_fieldMulL hRm (tripleIncl he J),
      coeFn_tripleIncl he J] with x h1 h2 h3 h4
    rw [h1, h3, h4, tripleRight_tripleEquiv]
    exact congrArg (fun p : V₈ × (Fin 3 → V₈) => tripleEquiv p.1)
      (h2.trans (jetRight_apply _ _ _))

/-- **The equivalences of functions and of jets.** -/
theorem exists_spinorMul_equivs (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    {B : ℝ} (hB : ∀ j x, ‖frameDeriv e j g x‖ ≤ B) :
    ∃ (U : Lp TripleSpace 2 (frameVolume e) ≃ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
      (V : ↥(frameSobolevJets V₈ he) ≃ₗ[ℝ] ↥(frameSobolevJets V₈ he)),
      (∀ F, U F =ᵐ[frameVolume e] fun x => tripleRight (g x) (F x)) ∧
      (∀ J, (V J).1 =ᵐ[frameVolume e]
        fun x => tripleMulJet (g x) (fun j => frameDeriv e j g x) (J.1 x)) ∧
      ∀ J, tripleIncl he (V J) = U (tripleIncl he J) := by
  obtain ⟨L, hL⟩ := exists_starCLM
  have hg' : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => star (g x) := contMDiff_star_quaternion hg
  have hB' : ∀ j x, ‖frameDeriv e j (fun y => star (g y)) x‖ ≤ B := fun j x => by
    have h1 : frameDeriv e j (fun y => L (g y)) x = L (frameDeriv e j g x) :=
      frameDeriv_clm_apply e j L (hg.mdifferentiableAt (by simp))
    simp only [hL] at h1
    rw [h1, norm_star]
    exact hB j x
  have hg1' : ∀ x, normSq (star (g x)) = 1 := fun x => by rw [Quaternion.normSq_star, hg1]
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_spinorMul_maps (he := he) hg hg1 hB
  obtain ⟨U', V', hU', hV', hUV'⟩ := exists_spinorMul_maps (he := he) hg' hg1' hB'
  have hcancel : ∀ (q : ℍ[ℝ]), normSq q = 1 → ∀ w, tripleRight (star q) (tripleRight q w) = w :=
    fun q hq w => by
      obtain ⟨v, rfl⟩ := tripleEquiv.surjective w
      rw [tripleRight_tripleEquiv, tripleRight_tripleEquiv, mul_assoc, Quaternion.self_mul_star,
        hq, Quaternion.coe_one, mul_one]
  have h1 : ∀ F, U' (U F) = F := fun F => Lp.ext <| by
    filter_upwards [hU' (U F), hU F] with x h h'
    rw [h, h', hcancel _ (hg1 x)]
  have h2 : ∀ F, U (U' F) = F := fun F => Lp.ext <| by
    filter_upwards [hU (U' F), hU' F] with x h h'
    have h3 := hcancel (star (g x)) (hg1' x) (F x)
    rw [star_star] at h3
    rw [h, h', h3]
  obtain ⟨U₁, V₁, hU₁, hV₁⟩ :=
    exists_equivs_of_inverse (injective_tripleIncl he) h1 h2 hUV hUV'
  exact ⟨U₁, V₁, fun F => by rw [hU₁]; exact hU F, fun J => by rw [hV₁]; exact hV J,
    fun J => by rw [hV₁, hU₁]; exact hUV J⟩

/-- **The flow along a path is invariant under conjugation.** -/
theorem segmentFlow_conjugation (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (hconj : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x)
    {B : ℝ} (hB : ∀ j x, ‖frameDeriv e j g x‖ ≤ B) {c c' : ℝ → M → C₇}
    (hc : ∀ s, MemLp (linearizationField he u (c s)) ∞ (frameVolume e))
    (hc' : ∀ s, MemLp (linearizationField he u' (c' s)) ∞ (frameVolume e))
    (hcc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      c' s x = ((c s x).1 * g x, (c s x).2 + conjugationForm he u g x))
    {A A' : ℝ → M → TripleSpace →L[ℝ] TripleSpace}
    (hA : ∀ s, MemLp (A s) ∞ (frameVolume e)) (hA' : ∀ s, MemLp (A' s) ∞ (frameVolume e))
    (hAA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x w,
      A' s x (tripleRight (g x) w) = tripleRight (g x) (A s x w))
    {d : ℝ} (hd : 0 < d)
    (hF : ContinuousOn (fun s => boundedLinearization he u (c s) (hc s) +
      fieldMulL (frameVolume e) (A s) (hA s) ∘L tripleIncl he) (Icc 0 1))
    (hgap : ∀ s ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl he)
      (boundedLinearization he u (c s) (hc s) +
        fieldMulL (frameVolume e) (A s) (hA s) ∘L tripleIncl he) d) :
    SpectralFlow.segmentFlow (tripleIncl he) (fun s => boundedLinearization he u' (c' s) (hc' s) +
        fieldMulL (frameVolume e) (A' s) (hA' s) ∘L tripleIncl he) 0 1 =
      SpectralFlow.segmentFlow (tripleIncl he) (fun s => boundedLinearization he u (c s) (hc s) +
        fieldMulL (frameVolume e) (A s) (hA s) ∘L tripleIncl he) 0 1 := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_spinorMul_equivs (he := he) hg hg1 hB
  refine SpectralFlow.GapResolvent.segmentFlow_path_map hd hF hgap (injective_tripleIncl he) U V
    hUV fun s hs J => ?_
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, map_add]
  congr 1
  · refine Lp.ext ?_
    filter_upwards [coeFn_boundedLinearization (hc' s) (V J), hV J,
      hU (boundedLinearization he u (c s) (hc s) J), coeFn_boundedLinearization (hc s) J]
      with x h1 h2 h3 h4
    rw [h1, h3, h4, h2, hcc s hs x, tripleRight_tripleEquiv,
      linearizationSymbol_conjugation hdir hn hg hg1 hconj]
  · refine Lp.ext ?_
    filter_upwards [coeFn_fieldMulL (hA' s) (tripleIncl he (V J)),
      hU (fieldMulL (frameVolume e) (A s) (hA s) (tripleIncl he J)),
      coeFn_fieldMulL (hA s) (tripleIncl he J), hU (tripleIncl he J)] with x h1 h2 h3 h4
    rw [h1, h2, h3, hUV J, h4, hAA s hs]

end SeibergWitten.Cylinder
