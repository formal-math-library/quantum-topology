/-
The linearised operator at configurations with vanishing spinor commutes with the phases.
-/
import Canon.SeibergWitten.Linearization
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.GaugeRotationField
import Canon.Lemmas.SeibergWitten.SpinorConjugation
import Canon.Lemmas.SpectralFlow.CompactResolvent.Flow
import Canon.Lemmas.SpectralFlow.Parity

/-!
# Linearised operators with vanishing spinor

At a configuration with vanishing spinor the linearised operator is the Dirac operator, which is
complex linear, next to an operator on forms and functions which does not see the connection.  So
the multiplication of the spinor by `i` commutes with the operators of all reducible
configurations, and the spectral flow of a family of them is even.

## Main results

* `SeibergWitten.linearizationSymbol_zero_quarterTurn`: commutation at a point.
* `SeibergWitten.even_of_isSpectralFlow_reducible`: the flow of reducible operators is even.
-/

open Set Filter Topology MeasureTheory Quaternion Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- The covariant derivative commutes with the complex structure, whose derivative anticommutes
with it. -/
theorem spinorDeriv_mul_imQ (he : IsLocalFrameOn I E ∞ e univ) (x : M) (a : Fin 3 → ℝ)
    (φ : ℍ[ℝ]) (dφ : Fin 3 → ℍ[ℝ]) (i : Fin 3)
    (hN : imQ (direction he u x) * imQ (direction he u x) = -1)
    (hD : frameDeriv e i (fun y => imQ (direction he u y)) x * imQ (direction he u x) =
      -(imQ (direction he u x) * frameDeriv e i (fun y => imQ (direction he u y)) x)) :
    spinorDeriv he u x a (φ * imQ (direction he u x))
        (fun j => dφ j * imQ (direction he u x) +
          φ * frameDeriv e j (fun y => imQ (direction he u y)) x) i =
      spinorDeriv he u x a φ dφ i * imQ (direction he u x) := by
  unfold spinorDeriv
  set N := imQ (direction he u x)
  set D := frameDeriv e i (fun y => imQ (direction he u y)) x
  have h1 : φ * N * D * N = φ * D := by
    rw [mul_assoc, mul_assoc, hD, mul_neg, ← mul_assoc N, hN, neg_one_mul, neg_neg]
  have h2 : φ * D * N * N = -(φ * D) := by
    rw [mul_assoc, hN, mul_neg, mul_one]
  simp only [add_mul, sub_mul, smul_mul_assoc, h1, h2, mul_assoc (spinCoeff he i x)]
  module

/-- The complex number `i` acts by minus right multiplication by the direction. -/
private theorem spinorSMul_quarter (n : Fin 3 → ℝ) (φ : ℍ[ℝ]) : spinorSMul n Complex.I φ = -(φ * imQ n) := by
  simp [spinorSMul]

/-- The operator at a configuration with vanishing spinor commutes with a quarter turn of the
phase. -/
theorem linearizationSymbol_zero_quarterTurn (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ∀ y, u y ≠ 0) (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (x : M)
    (a : Fin 3 → ℝ) (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol he u x 0 a (gaugeRotation (direction he u x) Complex.I J.1,
        fun i => gaugeRotation (direction he u x) Complex.I (J.2 i) +
          (J.1.1 * frameDeriv e i
            (fun y => ((Complex.I.re : ℝ) : ℍ[ℝ]) - Complex.I.im • imQ (direction he u y)) x,
            0, 0)) =
      gaugeRotation (direction he u x) Complex.I (linearizationSymbol he u x 0 a J) := by
  have hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y)) x :=
    (imQCLM.contMDiff.comp hdir).mdifferentiableAt (by simp)
  have hunit : ∀ y, direction he u y ⬝ᵥ direction he u y = 1 := fun y => by
    rw [← direction_sq_add_sq_add_sq he u (hu y)]
    simp [dotProduct, Fin.sum_univ_three, sq]
  have hneg : ∀ i, frameDeriv e i
      (fun y => ((Complex.I.re : ℝ) : ℍ[ℝ]) - Complex.I.im • imQ (direction he u y)) x =
      -frameDeriv e i (fun y => imQ (direction he u y)) x := fun i => by
    rw [show (fun y => ((Complex.I.re : ℝ) : ℍ[ℝ]) - Complex.I.im • imQ (direction he u y)) =
      fun y => (-ContinuousLinearMap.id ℝ ℍ[ℝ]) (imQ (direction he u y)) by
        funext y; simp, frameDeriv_clm_apply e i _ hd]
    simp
  have hN : imQ (direction he u x) * imQ (direction he u x) = -1 := by
    rw [imQ_mul_imQ_eq, hunit, cross_self]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have hD : ∀ i, frameDeriv e i (fun y => imQ (direction he u y)) x * imQ (direction he u x) =
      -(imQ (direction he u x) * frameDeriv e i (fun y => imQ (direction he u y)) x) := fun i => by
    have hd' : frameDeriv e i (fun y => imQ (direction he u y)) x =
        imQ (frameDeriv e i (direction he u) x) :=
      frameDeriv_clm_apply e i imQCLM (hdir.mdifferentiableAt (by simp))
    rw [hd', imQ_mul_imQ_eq, imQ_mul_imQ_eq,
      dotProduct_comm, direction_dotProduct_frameDeriv_of_unit hdir hunit i x]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, cross_apply] <;> ring
  obtain ⟨⟨φ, b, f⟩, dJ⟩ := J
  simp only [gaugeRotation_apply, spinorSMul_quarter, hneg, linearizationSymbol, Prod.fst_add,
    Prod.snd_add, add_zero]
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp only [linearizationSpinor, clifford, mul_zero, spinorSMul, zero_mul, smul_zero, add_zero,
      sub_zero, dirac]
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have key := spinorDeriv_mul_imQ he x a (-φ) (fun j => -(dJ j).1) i hN (hD i)
    simp only [neg_mul, mul_neg] at key ⊢
    rw [key]
    simp only [spinorDeriv, neg_mul, mul_neg, smul_neg, neg_neg, sub_eq_add_neg, add_mul,
      smul_mul_assoc, mul_add, neg_add, mul_smul_comm, mul_assoc]
  · simp [linearizationForm, quadraticPolar_eq, spinorInner, spinorSMul, clifford]
  · simp [linearizationFunction, spinorInner, spinorSMul]

/-- The spinor of a jet being zero, the operators with vanishing spinor do not see the
connection. -/
theorem linearizationSymbol_zero_congr (he : IsLocalFrameOn I E ∞ e univ)
    (x : M) (a a' : Fin 3 → ℝ)
    {J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)} (hJ : J.1.1 = 0) :
    linearizationSymbol he u x 0 a J = linearizationSymbol he u x 0 a' J := by
  refine Prod.ext ?_ rfl
  simp [linearizationSymbol, linearizationSpinor, hJ, dirac, spinorDeriv, clifford, spinorSMul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

omit [CompactSpace M] in
/-- A class determines the element of `L²_1`. -/
theorem sobolevInclusion_triple_injective [SigmaCompactSpace M] (he : IsLocalFrameOn I E ∞ e univ) :
    Function.Injective (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro J hJ
  refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero he J ?_
  filter_upwards [Germ.coe_eq.mp (hJ.trans Germ.coe_zero.symm)] with x hx
  exact hx

/-- **The flow of reducible operators is even.** -/
theorem even_of_isSpectralFlow_reducible (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (a : ℝ → M → Fin 3 → ℝ) {α β : ℝ} {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow
      (fun t => linearizationOperator he u (fun _ => 0) (a t)) α β n) : Even n := by
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1 :=
    fun x => direction_sq_add_sq_add_sq he u (hu.2 x)
  set R := germRotationField (frameVolume e) (direction he u) fun _ => Complex.I
  have hsq : ∀ f : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ, R (R f) =
      ((fun x => gaugeRotation (direction he u x) (-1) (f x) :
        M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
    intro f
    rw [germRotationField_coe, germRotationField_coe]
    congr 1
    funext x
    rw [gaugeRotation_gaugeRotation_of_unit (hn x), Complex.I_mul_I]
  refine h.even_of_map_le R (fun g => ?_) (fun t μ => ?_) (fun t t' μ => ?_)
  · refine Germ.inductionOn g fun f => ?_
    rw [hsq, hsq]
    congr 1
    funext x
    rw [gaugeRotation_gaugeRotation_of_unit (hn x), neg_one_mul, neg_neg, gaugeRotation_one]
  · rw [linearizationOperator, SpectralFlow.eigenspace_range_prod _ _ (sobolevInclusion_triple_injective he)]
    rintro _ ⟨_, ⟨J, hJ, rfl⟩, rfl⟩
    obtain ⟨J', hJ'⟩ := exists_frameSobolevJets_gaugeRotation_of_contMDiff he hdir
      (contMDiff_const (c := Complex.I)) J
    have h1 : sobolevInclusion he _ J' = R (sobolevInclusion he _ J) :=
      Germ.coe_eq.2 (hJ'.mono fun x hx => congrArg Prod.fst hx)
    refine ⟨J', ?_, h1⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      sub_eq_zero] at hJ ⊢
    rw [h1, ← map_smul R, ← hJ]
    refine Germ.coe_eq.2 (hJ'.mono fun x hx => ?_)
    show linearizationSymbol he u x 0 (a t x) (J'.1 x) =
      gaugeRotation (direction he u x) Complex.I (linearizationSymbol he u x 0 (a t x) (J.1 x))
    rw [hx]
    exact linearizationSymbol_zero_quarterTurn he hu.2 hdir x (a t x) (J.1 x)
  · rw [linearizationOperator, linearizationOperator,
      SpectralFlow.eigenspace_range_prod _ _ (sobolevInclusion_triple_injective he),
      SpectralFlow.eigenspace_range_prod _ _ (sobolevInclusion_triple_injective he)]
    rintro g ⟨⟨J, hJ, rfl⟩, hg⟩
    refine ⟨J, ?_, rfl⟩
    have hs : sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J =
        ((fun x => (J.1 x).1 : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
          (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := rfl
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply, sub_eq_zero, hs, hsq] at hg
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hJ ⊢
    rw [← hJ]
    refine Germ.coe_eq.2 ((Germ.coe_eq.1 hg).mono fun x hx => ?_)
    have h1 : spinorSMul (direction he u x) (-1) (J.1 x).1.1 = (J.1 x).1.1 := congrArg Prod.fst hx
    have h2 : spinorSMul (direction he u x) (-1) (J.1 x).1.1 = -(J.1 x).1.1 := by simp [spinorSMul]
    have h3 : (2 : ℝ) • (J.1 x).1.1 = 0 := by
      rw [two_smul, add_eq_zero_iff_eq_neg]
      exact (h1.symm.trans h2)
    exact linearizationSymbol_zero_congr he x _ _ ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

end SeibergWitten
