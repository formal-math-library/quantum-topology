/-
The zeros of the solid torus with flat end are the monopoles of the degrees.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.Conjugate
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Limit
import Canon.Lemmas.SeibergWitten.SolidTorus.End.TorusReading
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Trivialise

/-!
# The monopoles of the solid torus with flat end

A field which agrees with the core field on the end is the conjugate of the core field by a
periodic map to the unit quaternions, which carries its monopoles to solutions for the core field
with the constant limit.  These are conjugates of vortices, and so of the monopoles of the
degrees, so the zeros of the solid torus are numbered by the degrees.

## Main results

* `SeibergWitten.SolidTorus.IsSolidTorusCover.exists_isConjugate_pieceField`: the reduction.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.exists_endZero_equiv`: the numbering.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Function Quaternion Manifold Real SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.SolidTorus

/-- Right multiplication by a unit quaternion which commutes with a unit vector keeps the part
across the vector. -/
theorem normalBetaSq_mul_of_commute {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {g : ℍ[ℝ]}
    (hg : normSq g = 1) (hc : imQ n * g = g * imQ n) (p : ℍ[ℝ]) :
    normalBetaSq n (p * g) = normalBetaSq n p := by
  have hn' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  have hI := congrArg (fun q : ℍ[ℝ] => q.imI) hc
  have hJ := congrArg (fun q : ℍ[ℝ] => q.imJ) hc
  have hK := congrArg (fun q : ℍ[ℝ] => q.imK) hc
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at hI hJ hK
  set b := n 0 * g.imI + n 1 * g.imJ + n 2 * g.imK with hb
  have e0 : g.imI = b * n 0 := by
    linear_combination -g.imI * hn' - (1 / 2) * n 1 * hK + (1 / 2) * n 2 * hJ - n 0 * hb
  have e1 : g.imJ = b * n 1 := by
    linear_combination -g.imJ * hn' + (1 / 2) * n 0 * hK - (1 / 2) * n 2 * hI - n 1 * hb
  have e2 : g.imK = b * n 2 := by
    linear_combination -g.imK * hn' - (1 / 2) * n 0 * hJ + (1 / 2) * n 1 * hI - n 2 * hb
  have h1 : (p * g).re =
      g.re * p.re - b * (n 0 * p.imI + n 1 * p.imJ + n 2 * p.imK) := by
    rw [Quaternion.re_mul, e0, e1, e2]
    ring
  have h2 : n 0 * (p * g).imI + n 1 * (p * g).imJ + n 2 * (p * g).imK =
      b * p.re + g.re * (n 0 * p.imI + n 1 * p.imJ + n 2 * p.imK) := by
    rw [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, e0, e1, e2]
    linear_combination (b * p.re) * hn'
  have h3 : normSq (p * g) = normSq p := by rw [map_mul, hg, mul_one]
  have h4 : g.re ^ 2 + b ^ 2 = 1 := by
    rw [Quaternion.normSq_def', e0, e1, e2] at hg
    linear_combination hg - b ^ 2 * hn'
  simp only [normalBetaSq]
  rw [h2]
  rw [Quaternion.normSq_def', Quaternion.normSq_def', h1] at h3
  linear_combination h3 - (p.re ^ 2 + (n 0 * p.imI + n 1 * p.imJ + n 2 * p.imK) ^ 2) * h4

variable {q : ℝ → ℝ} {s ℓ r : ℝ}

/-- **Far from the core the direction of the core field is radial.** -/
theorem direction_endFrame_discScale (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) {t : ℝ}
    (ht : 0 < t) {y : Fin 3 → ℝ} (hy : 2 ≤ coreDistSq y) (hty : 2 ≤ t ^ 2 * coreDistSq y) :
    direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) (discScale t y) =
      direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y := by
  obtain ⟨u, rfl, hu⟩ := exists_endMap_eq (s := s) (show 0 < coreDistSq y by linarith)
  have hd : discScale t (endMap s u) = endMap s ![u 0, u 1, u 2 + log t] := by
    funext i
    fin_cases i <;> simp [discScale, endMap, endAngle, exp_add, exp_log ht] <;> ring
  have h2 : 2 ≤ exp (2 * (![u 0, u 1, u 2 + log t] : Fin 3 → ℝ) 2) := by
    rw [← coreDistSq_endMap s, ← hd, coreDistSq_discScale]
    exact hty
  rw [hd, direction_endFrame_endMap hqs hq h2, direction_endFrame_endMap hqs hq (hu.symm ▸ hy)]
  simp [endAngle]

namespace IsSolidTorusCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Φ : (Fin 3 → ℝ) → M}

/-- The direction of a vector field is a unit vector where the field does not vanish. -/
private theorem sum_direction_sq {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    {x : M} (hu : u x ≠ 0) : ∑ i, direction he u x i ^ 2 = 1 := by
  set S : ℝ := ∑ j, he.coeff j x (u x) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSne : S ≠ 0 := by
    intro h0
    apply hu
    have hc : ∀ j, he.coeff j x (u x) = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (he.coeff j x (u x))).1 h0 j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    rw [he.coeff_sum_eq u (mem_univ x)]
    simp [hc]
  have h1 : ∀ i, direction he u x i = (Real.sqrt S)⁻¹ * he.coeff i x (u x) := fun i => rfl
  simp only [h1, mul_pow]
  rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt hS0]
  exact inv_mul_cancel₀ hSne

/-- The one-form of a descended conjugation. -/
theorem conjugationForm_coverMap (hΦ : IsSolidTorusCover I ℓ Φ) (hqs : ContDiff ℝ ∞ q)
    (hq : ∀ σ, 0 ≤ σ → 0 < q σ) {he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ}
    {g : (Fin 3 → ℝ) → ℍ[ℝ]} (hg : ContDiff ℝ ∞ g) (hgp : Periodic g (Pi.single 0 ℓ))
    (y : Fin 3 → ℝ) :
    conjugationForm he (pieceField I Φ q s) (coverMap Φ g) (Φ y) =
      conjugationForm (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) g y := by
  funext i
  simp only [conjugationForm, mulFrameVec, hΦ.direction_pieceField hqs hq, hΦ.coverMap_apply hgp]
  rw [show frameDeriv (pieceFrame I Φ q s) i (coverMap Φ g) (Φ y) =
    frameDeriv (endFrame q s) i g y from hΦ.frameDeriv_coverMap periodic_endFrame hgp hg i y]

/-- A conjugate of a vortex is conjugate to the monopole of its degree. -/
theorem isConjugate_endDegree (hΦ : IsSolidTorusCover I ℓ Φ) (hqs : ContDiff ℝ ∞ q)
    (hq : ∀ σ, 0 ≤ σ → 0 < q σ) {k : ℕ} {v u : ℝ → ℝ}
    (hm : IsTorusMonopole hqs hq s ℓ r (endPerturbation hqs hq s r) (vortexSpinor r k v)
      (vortexGauge q s k u))
    {he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ} {w : (x : M) → TangentSpace I x}
    (hw : ∀ y, direction he w (Φ y) = endDegreeDirection hqs hq s k y)
    {f₀ : M → ℍ[ℝ] × (Fin 3 → ℝ)} {h : (Fin 3 → ℝ) → ℍ[ℝ]} (hh : ContDiff ℝ ∞ h)
    (hhp : Periodic h (Pi.single 0 ℓ))
    (hf : ∀ y, normSq (h y) = 1 ∧
      imQ (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y) =
        star (h y) *
          imQ (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y) * h y ∧
      f₀ (Φ y) = ((endMonopole hqs hq s r k v u y).1 * h y,
        (endMonopole hqs hq s r k v u y).2 + conjugationForm
          (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) h y)) :
    IsConjugate he (pieceField I Φ q s, f₀)
      (w, coverMap Φ (endDegreeMonopole hqs hq s r k v u)) := by
  have hcp : Periodic (endConjugator k) (Pi.single 0 ℓ) := fun y => endConjugator_add k y ℓ
  have hmp : Periodic (endMonopole hqs hq s r k v u) (Pi.single 0 ℓ) := endMonopole_add hqs hq hm
  have h₁ : IsConjugate he (pieceField I Φ q s, coverMap Φ (endMonopole hqs hq s r k v u))
      (pieceField I Φ q s, f₀) := by
    refine ⟨coverMap Φ h, hΦ.contMDiff_coverMap hhp hh, fun x => (hf _).1, fun x => ?_,
      fun x => ?_⟩ <;> obtain ⟨y, rfl⟩ := hΦ.surjective x
    · rw [hΦ.direction_pieceField hqs hq, hΦ.coverMap_apply hhp]
      exact (hf y).2.1
    · show f₀ (Φ y) = _
      dsimp only
      rw [(hf y).2.2, hΦ.coverMap_apply hhp, hΦ.conjugationForm_coverMap hqs hq hh hhp,
        hΦ.coverMap_apply hmp]
  refine h₁.symm.trans ⟨coverMap Φ (endConjugator k),
    hΦ.contMDiff_coverMap hcp (contDiff_endConjugator k), fun x => normSq_endConjugator k _,
    fun x => ?_, fun x => ?_⟩ <;> obtain ⟨y, rfl⟩ := hΦ.surjective x
  · rw [hw, endDegreeDirection, imQ_conjVec, hΦ.direction_pieceField hqs hq,
      hΦ.coverMap_apply hcp]
  · show coverMap Φ (endDegreeMonopole hqs hq s r k v u) (Φ y) = _
    dsimp only
    rw [hΦ.coverMap_apply (periodic_endDegreeMonopole hqs hq hmp), hΦ.coverMap_apply hcp,
      hΦ.conjugationForm_coverMap hqs hq (contDiff_endConjugator k) hcp, hΦ.coverMap_apply hmp,
      endDegreeMonopole]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [BoundarylessManifold I M]

/-- **Every monopole of the solid torus is the conjugate of a solution for the core field** with
the constant limit. -/
theorem exists_isConjugate_pieceField (hΦ : IsSolidTorusCover I ℓ Φ) (hqs : ContDiff ℝ ∞ q)
    (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹)
    (hs : Irrational (s * ℓ / (2 * π))) (hr : 0 < r)
    {he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ}
    (z : EndSolution he (pieceField I Φ q s) (fun _ => pieceForm hqs hq s r he)
      (pieceReference Φ hqs hq s r)) :
    ∃ f₀ : M → ℍ[ℝ] × (Fin 3 → ℝ), ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ f₀ ∧
      IsConjugate he z.1 (pieceField I Φ q s, f₀) ∧
      (∀ x, seibergWittenAt he (pieceField I Φ q s) (pieceForm hqs hq s r he) x
        (f₀ x, fun i => frameDeriv (pieceFrame I Φ q s) i f₀ x) = 0) ∧
      ∀ ε > 0, ∃ T, ∀ y, T ≤ coreDistSq y →
        |‖(f₀ (Φ y)).1‖ ^ 2 - normalBetaSq (direction (isLocalFrameOn_endFrame (s := s) hqs hq)
            (torusFrame q s 0) y) (f₀ (Φ y)).1 - 4 * r| ≤ ε ∧
          normalBetaSq (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y)
            (f₀ (Φ y)).1 ≤ ε := by
  obtain ⟨⟨w, f⟩, hw, hf⟩ := z
  obtain ⟨K, hK, hKw⟩ := hw.exists_compact
  have hdw := contMDiff_direction he w hw.contMDiff hw.ne_zero
  have hn1 : ∀ x, direction he w x ⬝ᵥ direction he w x = 1 := fun x =>
    (Fintype.sum_congr _ _ fun i => (sq _).symm).trans (sum_direction_sq he w (hw.ne_zero x))
  -- far from the core the field has the direction of the core field
  obtain ⟨T₁, hT₁⟩ := (hK.image hΦ.contMDiff_pieceExhaustion.continuous).bddAbove
  set c := max T₁ 0 + log 2 + 1
  set T := exp (2 * c)
  have hT2 : 2 ≤ T := by
    calc (2 : ℝ) ≤ exp (log 2) * exp (log 2) := by norm_num [exp_log]
      _ ≤ T := by
        rw [← exp_add]
        exact exp_le_exp.2 (by linarith [le_max_right T₁ 0])
  have hend : ∀ y, T ≤ coreDistSq y → direction he w (Φ y) =
      direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y := fun y hy => by
    obtain ⟨u, rfl, hu⟩ := exists_endMap_eq (s := s) (show 0 < coreDistSq y by linarith)
    rw [← hu, exp_le_exp] at hy
    rw [hKw (Φ (endMap s u)) fun hx => ?_, hΦ.direction_pieceField hqs hq]
    have h := hT₁ ⟨_, hx, rfl⟩
    rw [hΦ.pieceExhaustion_endMap (by linarith [le_max_right T₁ 0])] at h
    linarith [le_max_left T₁ 0]
  obtain ⟨g, hg, hgp, hg1⟩ := hΦ.exists_conjugator
    (contMDiff_iff_contDiff.1 (contMDiff_direction_endFrame (s := s) hqs hq))
    (contMDiff_iff_contDiff.1 (hdw.comp hΦ.contMDiff))
    (direction_endFrame_dotProduct_self hqs hq) (fun y => hn1 (Φ y))
    (periodic_direction_endFrame hqs hq)
    (fun y => by
      show direction he w (Φ _) = direction he w (Φ y)
      rw [show (y + Pi.single 0 ℓ : Fin 3 → ℝ) = y + Pi.single 0 (((1 : ℤ) : ℝ) * ℓ) by simp,
        hΦ.add_single])
    (exp_pos _) hend (fun t y ht hy hty => direction_endFrame_discScale hqs hq ht
      (hT2.trans hy) (hT2.trans hty))
  set G := coverMap Φ g with hGdef
  have hG : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => star (G x) :=
    contMDiff_star_quaternion (hΦ.contMDiff_coverMap hgp hg)
  have hG1 : ∀ x, normSq (star (G x)) = 1 := fun x => by
    rw [Quaternion.normSq_star]
    exact (hg1 _).1
  have hGc : ∀ x, imQ (direction he (pieceField I Φ q s) x) =
      star (star (G x)) * imQ (direction he w x) * star (G x) := fun x => by
    obtain ⟨y, rfl⟩ := hΦ.surjective x
    have h1 : g y * star (g y) = 1 := by
      rw [Quaternion.self_mul_star, (hg1 y).1, Quaternion.coe_one]
    rw [hΦ.direction_pieceField hqs hq, star_star, hGdef, hΦ.coverMap_apply hgp,
      show direction he w (Φ y) = (direction he w ∘ Φ) y from rfl, (hg1 y).2, ← mul_assoc,
      ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]
  refine ⟨fun x => ((f x).1 * star (G x), (f x).2 + conjugationForm he w (fun x => star (G x)) x),
    contMDiff_conjugated hdw hG hf.contMDiff, ⟨_, hG, hG1, hGc, fun x => rfl⟩,
    fun x => seibergWittenAt_conjugated hdw hn1 hG hG1 hGc hf.contMDiff (hf.equation x),
    fun ε hε => ?_⟩
  obtain ⟨T', hT'⟩ := hΦ.exists_forall_close hqs hq hA hs hr hw hf hε
  refine ⟨max T T', fun y hy => ?_⟩
  have hc : imQ (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y) *
      star (g y) = star (g y) *
        imQ (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y) := by
    have h1 : g y * star (g y) = 1 := by
      rw [Quaternion.self_mul_star, (hg1 y).1, Quaternion.coe_one]
    conv_lhs => rw [← hend y ((le_max_left _ _).trans hy)]
    rw [show direction he w (Φ y) = (direction he w ∘ Φ) y from rfl, (hg1 y).2, mul_assoc, h1,
      mul_one]
  simp only [hGdef, hΦ.coverMap_apply hgp]
  rw [normalBetaSq_mul_of_commute (direction_endFrame_dotProduct_self hqs hq y)
    (by rw [Quaternion.normSq_star]; exact (hg1 y).1) hc,
    show ‖(f (Φ y)).1 * star (g y)‖ ^ 2 = ‖(f (Φ y)).1‖ ^ 2 by
      rw [sq, sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
        map_mul, Quaternion.normSq_star, (hg1 y).1, mul_one]]
  exact hT' y ((le_max_right _ _).trans hy)

/-- **The zeros of the solid torus are numbered by the degrees**: each is the class of the
monopole of one degree. -/
theorem exists_endZero_equiv (hΦ : IsSolidTorusCover I ℓ Φ) (hqs : ContDiff ℝ ∞ q)
    (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (hs : Irrational (s * ℓ / (2 * π))) (hr : 0 < r)
    (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹) (hK : ∀ σ, 0 ≤ σ → 0 < r / 2 + gaussCurvature q σ) {L : ℝ}
    (hL : ∀ σ, 0 ≤ σ → q σ ≤ L)
    (hdiv : Tendsto (fun T => ∫ τ in (0 : ℝ)..T, q τ) atTop atTop)
    {he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ} :
    ∃ (v u : ℕ → ℝ → ℝ) (p : ℕ → EndSolution he (pieceField I Φ q s)
        (fun _ => pieceForm hqs hq s r he) (pieceReference Φ hqs hq s r)),
      (∀ k, IsTorusMonopole hqs hq s ℓ r (endPerturbation hqs hq s r)
          (vortexSpinor r k (v k)) (vortexGauge q s k (u k)) ∧
        ContDiff ℝ ∞ (vortexGauge q s k (u k)) ∧
        (p k).1.2 = coverMap Φ (endDegreeMonopole hqs hq s r k (v k) (u k)) ∧
        ∀ y, direction he (p k).1.1 (Φ y) = endDegreeDirection hqs hq s k y) ∧
      Bijective fun k => (Quot.mk _ (p k) : EndZero he (pieceField I Φ q s)
        (fun _ => pieceForm hqs hq s r he) (pieceReference Φ hqs hq s r)) := by
  obtain ⟨v, u, p, hp, huniq, hinj⟩ :=
    hΦ.exists_endSolution_family hqs hq hs hr hA hK hL hdiv (he := he)
  refine ⟨v, u, p, hp, hinj, fun x => ?_⟩
  induction x using Quot.ind with
  | mk z =>
    obtain ⟨f₀, hf₀, hzf, heq, hlim⟩ := hΦ.exists_isConjugate_pieceField hqs hq hA hs hr z
    have hFp : Periodic (f₀ ∘ Φ) (Pi.single 0 ℓ) := fun y => by
      show f₀ (Φ _) = f₀ (Φ y)
      rw [show (y + Pi.single 0 ℓ : Fin 3 → ℝ) = y + Pi.single 0 (((1 : ℤ) : ℝ) * ℓ) by simp,
        hΦ.add_single]
    obtain ⟨k, h, hh, hhp, hf⟩ := exists_eq_conjugated_endMonopole hqs hq (fun k => (hp k).2.1)
      huniq hΦ.period_pos (contMDiff_iff_contDiff.1 (hf₀.comp hΦ.contMDiff)) hFp
      (fun y => (hΦ.seibergWittenAt_piece hqs hq (he := he) hf₀ y).symm.trans (heq (Φ y))) hlim
    refine ⟨k, (endZero_mk_eq_iff (p k) z).2 (IsConjugate.symm (hzf.trans ?_))⟩
    have h := hΦ.isConjugate_endDegree hqs hq (hp k).1 (hp k).2.2.2 hh hhp hf
    rwa [← (hp k).2.2.1] at h

end IsSolidTorusCover

end SeibergWitten.SolidTorus

end
