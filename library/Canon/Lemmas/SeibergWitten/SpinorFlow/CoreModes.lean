/-
The zero modes of a vortex along a closed orbit, coupled by the core.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.CoreCoupling
import Canon.Lemmas.SeibergWitten.SpinorFlow.ModeSystem
import Canon.Lemmas.SeibergWitten.VortexLine.OrbitVortex
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The system of zero modes of a vortex along an orbit

The zero modes of a vortex along a closed orbit form a system that is coupled by the core in pairs.

## Main results

* `SeibergWitten.SpinorFlow.exists_isModeSystem_rotation`: vortices along elliptic orbits.
* `SeibergWitten.SpinorFlow.exists_isModeSystem_one`: vortices of degree one.
-/

open Complex MeasureTheory SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open StableMappingClass.Moduli (wirtinger wirtingerBar)
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {κ : ℝ} {g : ℂ → ℝ} {d : ℕ}

section Coupling

variable (κ g) in
/-- The coupling of two fields by the core. -/
private def coupling (x y : ℂ → EuclideanSpace ℂ (Fin 2)) : ℂ :=
  ∫ z, inner ℂ (x z) (bracketFirst κ (y z) !₂[0, (Real.exp (g z) : ℂ)])

private theorem inner_bracketFirst (x y : EuclideanSpace ℂ (Fin 2)) (b : ℂ) :
    inner ℂ x (bracketFirst κ y !₂[0, b]) =
      √(2 * κ) * I * b * (conj (x 0) * conj (y 1) + conj (x 1) * conj (y 0)) := by
  rw [bracketFirst_pair, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

private theorem coupling_comm (x y : ℂ → EuclideanSpace ℂ (Fin 2)) :
    coupling κ g x y = coupling κ g y x := by
  simp only [coupling, inner_bracketFirst]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  ring

private theorem coupling_smul (a b : ℂ) (x y : ℂ → EuclideanSpace ℂ (Fin 2)) :
    coupling κ g (a • x) (b • y) = conj a * conj b * coupling κ g x y := by
  simp only [coupling, inner_bracketFirst]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp
  ring

end Coupling

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}
  {η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- **The constants of a system of zero modes.** Multiples of zero modes that are coupled in pairs
have norm one and positive constants. -/
theorem exists_isModeSystem (T : LinearTube e) (η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (hκ : 0 < κ)
    (hg : ContDiff ℝ ∞ g) (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z))
    (b : Module.Basis (Fin d) ℂ (zeroModes κ (realConnection g) fun z => z ^ d * Real.exp (g z)))
    (ho : ∀ i j, i ≠ j → ∀ ρ : ℝ,
      ∫ z : ℂ, T.cutoff (z / ρ) ^ 2 • inner ℂ ((b i).1 z) ((b j).1 z) = 0)
    (hb : ∀ i j, j ≠ i.rev → ∫ z, inner ℂ ((b i).1 z)
      (bracketFirst κ ((b j).1 z) !₂[0, (Real.exp (g z) : ℂ)]) = 0) :
    ∃ (c : Fin d → ℂ) (k : Fin d → ℝ), (∀ j, c j ≠ 0) ∧ (∀ j, 0 < k j ∧ k j.rev = k j) ∧
      ∀ a : Fin d → ℝ → ℂ →L[ℝ] ℂ, (∀ j, ∃ N, IsLineMode T κ (realConnection g)
        (fun z => z ^ d * Real.exp (g z)) η (c j • (b j).1) (a j) N) →
        IsModeSystem T κ (realConnection g) (fun z => z ^ d * Real.exp (g z)) η
          (fun z => !₂[0, (Real.exp (g z) : ℂ)]) (fun j => c j • (b j).1) a k := by
  let r (i : Fin d) : ℂ := coupling κ g (b i).1 (b i.rev).1
  let n (i : Fin d) : ℝ := √(∫ z, ‖(b i).1 z‖ ^ 2)
  have hr (i) : r i.rev = r i := by
    simp only [r, Fin.rev_rev]
    exact coupling_comm _ _
  have hb0 (i) : (b i).1 ≠ 0 := fun h0 => b.ne_zero i (Subtype.ext h0)
  have hr0 (i) : r i ≠ 0 := fun h0 => hb0 i.rev <| h.eq_zero_of_integral_bracket hκ hg (b i.rev).2 b
    fun j => by
      obtain rfl | hj := eq_or_ne j i
      · exact h0
      · exact hb j i.rev fun h1 => hj (Fin.rev_injective h1).symm
  have hn (i) : 0 < n i := Real.sqrt_pos.2 ((integral_nonneg fun z => by positivity).lt_of_ne'
    fun h0 => hb0 i (eq_zero_of_integral_norm_sq (b i).2 h0))
  have hn2 (i) : n i ^ 2 = ∫ z, ‖(b i).1 z‖ ^ 2 :=
    Real.sq_sqrt (integral_nonneg fun z => by positivity)
  let c (i : Fin d) : ℂ := (n i)⁻¹ * exp (arg (r i) / 2 * I)
  have hc (i) : ‖c i‖ = (n i)⁻¹ := by
    have h1 := norm_exp_ofReal_mul_I (arg (r i) / 2)
    rw [ofReal_div, ofReal_ofNat] at h1
    rw [norm_mul, h1, mul_one, norm_real, Real.norm_of_nonneg (inv_pos.2 (hn i)).le]
  refine ⟨c, fun i => ‖r i‖ / (n i * n i.rev), fun j => norm_pos_iff.1 ?_, fun j => ⟨?_, ?_⟩,
    fun a ha => ⟨ha, fun j => ?_, fun {i j} hij ρ => ?_, fun i j s => ?_⟩⟩
  · rw [hc]
    exact inv_pos.2 (hn j)
  · exact div_pos (norm_pos_iff.2 (hr0 j)) (mul_pos (hn j) (hn _))
  · change ‖r j.rev‖ / (n j.rev * n j.rev.rev) = ‖r j‖ / (n j * n j.rev)
    rw [hr, Fin.rev_rev, mul_comm]
  · simp only [Pi.smul_apply, norm_smul, mul_pow]
    rw [integral_const_mul, hc, ← hn2, ← mul_pow, inv_mul_cancel₀ (hn j).ne', one_pow]
  · have h1 (z : ℂ) : T.cutoff (z / ρ) ^ 2 • inner ℂ ((c i • (b i).1) z) ((c j • (b j).1) z) =
        conj (c i) * c j * (T.cutoff (z / ρ) ^ 2 • inner ℂ ((b i).1 z) ((b j).1 z)) := by
      rw [Pi.smul_apply, Pi.smul_apply, inner_smul_left, inner_smul_right, real_smul, real_smul]
      ring
    simp only [h1]
    rw [integral_const_mul, ho i j hij, mul_zero]
  · have h1 : ∫ z, inner ℂ ((c i • (b i).1) z)
        (bracketFirst κ (s • (c j • (b j).1) z) !₂[0, (Real.exp (g z) : ℂ)]) =
          conj (c i) * conj (s * c j) * coupling κ g (b i).1 (b j).1 := by
      rw [← coupling_smul]
      simp only [coupling, Pi.smul_apply, smul_smul]
    rw [h1]
    split_ifs with hj
    · subst hj
      have h2 : conj (exp (arg (r i) / 2 * I)) ^ 2 * r i = ‖r i‖ := by
        have h3 : (2 : ℕ) * conj (arg (r i) / 2 * I) + arg (r i) * I = 0 := by
          rw [map_mul, map_div₀, conj_ofReal, conj_ofNat, conj_I]
          push_cast
          ring
        nth_rw 2 [← norm_mul_exp_arg_mul_I (r i)]
        rw [← exp_conj, ← exp_nat_mul, mul_left_comm, ← exp_add, h3, exp_zero, mul_one]
      simp only [c, hr, map_mul, conj_ofReal]
      push_cast
      rw [← h2]
      ring
    · rw [show coupling κ g (b i).1 (b j).1 = 0 from hb i j hj, mul_zero]

section Weights

/-- Functions with a weight under rotations. -/
private theorem apply_exp_mul {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) {k : ℂ}
    (h : ∀ z, fderiv ℝ f z (I * z) = k * f z) (t : ℝ) (z : ℂ) :
    f (exp (t * I) * z) = exp (t * k) * f z := by
  have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => exp (t * -k) * f (exp (t * I) * z)) 0 t := by
    have h2 (k : ℂ) : HasDerivAt (fun t : ℝ => exp (t * k)) (exp (t * k) * k) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const k).cexp
    have h3 := (hf.differentiable (by simp) (exp (t * I) * z)).hasFDerivAt.comp_hasDerivAt t
      ((h2 I).mul_const z)
    refine ((h2 (-k)).mul h3).congr_deriv ?_
    rw [show exp (t * I) * I * z = I * (exp (t * I) * z) by ring, h]
    simp only [Function.comp_apply]
    ring
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv)
    t 0
  simp only [ofReal_zero, zero_mul, exp_zero, one_mul] at h2
  rw [← h2, ← mul_assoc, ← exp_add, mul_neg, add_neg_cancel, exp_zero, one_mul]

/-- The integrals of functions with a weight under rotations vanish. -/
private theorem integral_eq_zero {f : ℂ → ℂ} {n : ℤ} (hn : n ≠ 0)
    (h : ∀ (t : ℝ) z, f (exp (t * I) * z) = exp (t * (I * n)) * f z) : ∫ z, f z = 0 := by
  have h1 := (rotation (Circle.exp (Real.pi / n))).measurePreserving.integral_comp
    (rotation (Circle.exp (Real.pi / n))).toHomeomorph.measurableEmbedding f
  have h2 : exp ((Real.pi / n : ℝ) * (I * n)) = -1 := by
    rw [← exp_pi_mul_I]
    congr 1
    push_cast
    field_simp
  simp only [rotation_apply, Circle.coe_exp, h, h2] at h1
  rw [integral_const_mul, neg_one_mul] at h1
  exact self_eq_neg.1 h1.symm

variable {x y : ℂ → EuclideanSpace ℂ (Fin 2)} {i j : ℕ}

/-- The scalar products and the coupling of zero modes with weights. -/
private theorem integral_of_weights (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hx' : ∀ z, fderiv ℝ (fun w => x w 0) z (I * z) = I * (i + 1 - d) * x z 0 ∧
      fderiv ℝ (fun w => x w 1) z (I * z) = I * i * x z 1)
    (hy' : ∀ z, fderiv ℝ (fun w => y w 0) z (I * z) = I * (j + 1 - d) * y z 0 ∧
      fderiv ℝ (fun w => y w 1) z (I * z) = I * j * y z 1) :
    (i ≠ j → ∀ ρ : ℝ, ∫ z : ℂ, T.cutoff (z / ρ) ^ 2 • inner ℂ (x z) (y z) = 0) ∧
      (i + j + 1 ≠ d → (∀ z w, ‖z‖ = ‖w‖ → g z = g w) → ∫ z, inner ℂ (x z)
        (bracketFirst κ (y z) !₂[0, (Real.exp (g z) : ℂ)]) = 0) := by
  have hx0 := apply_exp_mul (contDiff_apply hx 0) fun z => (hx' z).1
  have hx1 := apply_exp_mul (contDiff_apply hx 1) fun z => (hx' z).2
  have hy0 := apply_exp_mul (contDiff_apply hy 0) fun z => (hy' z).1
  have hy1 := apply_exp_mul (contDiff_apply hy 1) fun z => (hy' z).2
  have hc (t : ℝ) {w : ℂ} (hw : conj w = w) :
      conj (exp (t * (I * w))) = exp (-(t * (I * w))) := by
    rw [← exp_conj]
    simp [hw]
  have h0 (i : ℕ) : conj ((i : ℂ) + 1 - d) = i + 1 - d := by simp
  have h1 (i : ℕ) : conj (i : ℂ) = i := by simp
  constructor
  · intro hij ρ
    refine integral_eq_zero (n := j - i) (by omega) fun t z => ?_
    have h2 : T.cutoff (exp (t * I) * z / ρ) = T.cutoff (z / ρ) := by
      simp [LinearTube.cutoff, norm_exp_ofReal_mul_I]
    have h3 (a b : EuclideanSpace ℂ (Fin 2)) :
        inner ℂ a b = conj (a 0) * b 0 + conj (a 1) * b 1 := by
      simp [PiLp.inner_apply, mul_comm]
    have h4 : exp (t * (I * (j - i : ℤ))) =
        exp (-(t * (I * (i + 1 - d)))) * exp (t * (I * (j + 1 - d))) := by
      rw [← exp_add]
      push_cast
      ring_nf
    have h5 : exp (t * (I * (j - i : ℤ))) = exp (-(t * (I * i))) * exp (t * (I * j)) := by
      rw [← exp_add]
      push_cast
      ring_nf
    rw [h2, h3, h3, hx0, hx1, hy0, hy1, map_mul, map_mul, hc t (h0 i), hc t (h1 i), real_smul,
      real_smul]
    linear_combination -(T.cutoff (z / ρ) ^ 2 : ℝ) * (conj (x z 0) * y z 0) * h4 -
      (T.cutoff (z / ρ) ^ 2 : ℝ) * (conj (x z 1) * y z 1) * h5
  · intro hij hr
    refine integral_eq_zero (n := d - (i + j + 1)) (by omega) fun t z => ?_
    have h2 : g (exp (t * I) * z) = g z := hr _ _ (by simp [norm_exp_ofReal_mul_I])
    have h3 : exp (t * (I * (d - (i + j + 1) : ℤ))) =
        exp (-(t * (I * (i + 1 - d)))) * exp (-(t * (I * j))) := by
      rw [← exp_add]
      push_cast
      ring_nf
    have h4 : exp (t * (I * (d - (i + j + 1) : ℤ))) =
        exp (-(t * (I * i))) * exp (-(t * (I * (j + 1 - d)))) := by
      rw [← exp_add]
      push_cast
      ring_nf
    rw [inner_bracketFirst, inner_bracketFirst, h2, hx0, hx1, hy0, hy1]
    simp only [map_mul]
    rw [hc t (h0 i), hc t (h1 i), hc t (h0 j), hc t (h1 j)]
    linear_combination -(√(2 * κ) * I * (Real.exp (g z) : ℂ)) * (conj (x z 0) * conj (y z 1)) * h3 -
      (√(2 * κ) * I * (Real.exp (g z) : ℂ)) * (conj (x z 1) * conj (y z 0)) * h4

end Weights

section Line

/-- The correction of a vortex is unique. -/
private theorem correction_unique {η' : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hκ : 0 < κ)
    (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z))
    (hη : IsCorrection T κ (realConnection g) (fun z => z ^ d * Real.exp (g z)) η)
    (hη' : IsCorrection T κ (realConnection g) (fun z => z ^ d * Real.exp (g z)) η') : η = η' := by
  funext t
  have hs : ContDiff ℝ ∞ (η t) := hη.isDecaying.1.comp (contDiff_prodMk_right t)
  have hs' : ContDiff ℝ ∞ (η' t) := hη'.isDecaying.1.comp (contDiff_prodMk_right t)
  set y := η t + (-1 : ℂ) • η' t with hy
  have hys : ContDiff ℝ ∞ y := hs.add (hs'.const_smul (-1 : ℂ))
  have h1 (z : ℂ) : adjointLinearised κ (realConnection g) (fun z => z ^ d * Real.exp (g z)) y z =
      0 := by
    rw [hy, adjointLinearised_add_smul hs hs', eq_neg_of_add_eq_zero_left (hη.equation t z),
      eq_neg_of_add_eq_zero_left (hη'.equation t z)]
    module
  have h0 : ContDiff ℝ ∞ (0 : ℂ → EuclideanSpace ℂ (Fin 2)) := contDiff_const
  have h2 (c z : ℂ) : ((0 + c • y) z 0).re = 0 := by
    refine re_correction_eq_zero (y := 0 + c • y) (ν := 0) (μ := 0) h hκ.le
      (h0.add (hys.const_smul c)) ?_ (fun z => ?_) z
    · have h3 := ((hη.isDecaying.apply 0).tendsto_cocompact t).sub
        ((hη'.isDecaying.apply 0).tendsto_cocompact t)
      simpa [y, sub_eq_add_neg, mul_add] using h3.const_mul c
    · rw [adjointLinearised_add_smul h0 hys, h1]
      ext i
      fin_cases i <;> simp [adjointLinearised, flow, del, wirtinger, wirtingerBar]
  have h3 (z : ℂ) : y z 0 = 0 := Complex.ext (by simpa using h2 1 z) (by simpa using h2 I z)
  have h4 : (fun z => y z 1) = fun _ => 0 := by
    refine (contDiff_apply hys 1).continuous.ext_on (dense_compl_singleton (0 : ℂ))
      continuous_const fun z hz => ?_
    have h5 := congrArg (· 0) (h1 z)
    have h6 : √κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
    simp only [adjointLinearised, h3] at h5
    simpa [wirtingerBar, h6, show z ≠ 0 from hz] using h5
  refine sub_eq_zero.1 (funext fun z => ?_)
  have h5 := congrFun h4 z
  have h6 := h3 z
  ext i
  fin_cases i
  · simpa [y, sub_eq_add_neg] using h6
  · simpa [y, sub_eq_add_neg] using h5

/-- The linearised equation along one zero mode. -/
private theorem isLineMode {n m : ℕ} {q α : ℂ → ℂ} (hκ : 0 < κ) (hα : IsFramed κ m q α)
    {b : Module.Basis (Fin n) ℂ (zeroModes κ q α)} {A : ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    {N : ℝ × ℂ → (Fin n → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2)} (h : IsModeFlow T κ q α η b A N)
    {j : Fin n} {a : ℝ → ℂ →L[ℝ] ℂ} (ha : ∀ t s, A t (Pi.single j s) = Pi.single j (a t s)) :
    IsLineMode T κ q α η (b j).1 a fun p => N p ∘L .single ℝ (fun _ => ℂ) j where
  isDecaying := hα.isDecaying_of_mem_zeroModes hκ (b j).2
  linearised_eq_zero := (b j).2.2.2
  hasDecay := h.hasDecay.clm (.precomp _ (.single ℝ (fun _ => ℂ) j))
  equation t z s := by
    have h1 (s : ℂ) : ∑ i, (Pi.single j s : Fin n → ℂ) i • b i = s • b j := by
      simp [Pi.single_apply]
    have h2 := h.equation t z (Pi.single j s)
    rw [ha, h1, h1] at h2
    exact h2

/-- **The zero modes of a vortex along an elliptic orbit.** -/
theorem exists_isModeSystem_rotation {ν : ℝ} (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (hr : ∀ z w, ‖z‖ = ‖w‖ → g z = g w)
    (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z))
    (hη : IsCorrection T κ (realConnection g) (fun z => z ^ d * Real.exp (g z)) η)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
    (hT : ∀ k ∈ Finset.Icc 1 d, exp (I * ν * (k * T.period)) ≠ 1) :
    ∃ (m : Module.Basis (Fin d) ℂ (zeroModes κ (realConnection g) fun z => z ^ d * Real.exp (g z)))
      (k : Fin d → ℝ), (∀ j, 0 < k j ∧ k j.rev = k j) ∧
        IsModeSystem T κ (realConnection g) (fun z => z ^ d * Real.exp (g z)) η
          (fun z => !₂[0, (Real.exp (g z) : ℂ)]) (fun j => (m j).1)
          (fun j _ => (I * ν * (d - j)) • .id ℝ ℂ) k := by
  obtain ⟨b, hb⟩ := h.exists_basis_zeroModes_pow hκ hg
  have h1 (i j : Fin d) := integral_of_weights (T := T) (κ := κ) (g := g) (b i).2.1 (b j).2.1
    (hb i) (hb j)
  obtain ⟨c, k, hc, hk, hs⟩ := exists_isModeSystem T η hκ hg h b
    (fun i j hij => (h1 i j).1 fun h2 => hij (Fin.ext h2)) fun i j hij => (h1 i j).2
      (fun h2 => hij (Fin.ext (by rw [Fin.val_rev]; omega))) hr
  let m := b.isUnitSMul fun j => (hc j).isUnit
  have hm (j) : (m j).1 = c j • (b j).1 := congrArg Subtype.val (b.isUnitSMul_apply _ j)
  obtain ⟨x, y, hxy, hf⟩ := exists_isModeFlow_rotation hκ hg h hr hν hT
  have hf' := hf m fun j z => by
    have h2 (i) : fderiv ℝ (fun w => (m j).1 w i) z (I * z) =
        c j * fderiv ℝ (fun w => (b j).1 w i) z (I * z) := by
      have h3 : (fun w => (m j).1 w i) = fun w => c j * (b j).1 w i := by
        rw [hm]
        rfl
      rw [h3, fderiv_const_mul ((contDiff_apply (b j).2.1 i).differentiable (by simp) z)]
      rfl
    rw [h2, h2, (hb j z).1, (hb j z).2, hm]
    constructor
    · simp
      exact mul_left_comm _ _ _
    · simp
      exact mul_left_comm _ _ _
  rw [correction_unique hκ h (hxy.isCorrection h hκ.le) hη] at hf'
  refine ⟨m, k, hk, ?_⟩
  simp only [hm]
  refine hs _ fun j => ⟨_, hm j ▸ isLineMode hκ (isFramed_pow hκ hg h) hf' fun t s => ?_⟩
  funext i
  obtain rfl | hi := eq_or_ne i j
  · simp
  · simp [hi]

/-- **The zero mode of a vortex of degree one along an orbit.** -/
theorem exists_isModeSystem_one (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (hr : ∀ z w, ‖z‖ = ‖w‖ → g z = g w)
    (h : IsVortex κ (realConnection g) fun z => z ^ 1 * Real.exp (g z))
    (hη : IsCorrection T κ (realConnection g) (fun z => z ^ 1 * Real.exp (g z)) η) :
    ∃ (m : Module.Basis (Fin 1) ℂ (zeroModes κ (realConnection g) fun z => z ^ 1 * Real.exp (g z)))
      (k : Fin 1 → ℝ) (c : ℂ) (a : ℝ → ℂ →L[ℝ] ℂ), 0 < k 0 ∧ c ≠ 0 ∧
        (∀ t s, a t s = c⁻¹ * flow (T.rotation t) (T.shear t) (c * s)) ∧
          IsModeSystem T κ (realConnection g) (fun z => z ^ 1 * Real.exp (g z)) η
            (fun z => !₂[0, (Real.exp (g z) : ℂ)]) (fun j => (m j).1) (fun _ => a) k := by
  have h1 : IsProfile κ g := ⟨hg, hr, by rwa [profileSection_eq_pow]⟩
  have h2 := h1.integral_eq hκ
  rw [profileSection_eq_pow] at h2
  obtain ⟨b, hb⟩ := h.exists_basis_zeroModes hκ h2
  obtain ⟨c, k, hc, hk, hs⟩ := exists_isModeSystem T η hκ hg h b
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) fun i j hij =>
      (hij (Subsingleton.elim j i.rev)).elim
  obtain ⟨N, hN, -, hNe⟩ := hη.exists_translation hκ (isFramed_pow hκ hg h)
  let m := b.isUnitSMul fun j => (hc j).isUnit
  have hm (j) : (m j).1 = c j • (b j).1 := congrArg Subtype.val (b.isUnitSMul_apply _ j)
  let L : ℂ →L[ℝ] ℂ := c 0 • .id ℝ ℂ
  let a (t : ℝ) : ℂ →L[ℝ] ℂ := (c 0)⁻¹ • ((I * T.rotation t) • .id ℝ ℂ +
    T.shear t • (conjCLE : ℂ →L[ℝ] ℂ)) ∘L L
  refine ⟨m, k, c 0, a, (hk 0).1, hc 0, fun t s => rfl, ?_⟩
  simp only [hm]
  refine hs _ fun j => ⟨fun p => N p ∘L L, ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [← hm 0]
  refine ⟨(isFramed_pow hκ hg h).isDecaying_of_mem_zeroModes hκ (m 0).2, (m 0).2.2.2,
    hN.clm (.precomp _ L), fun t z s => ?_⟩
  have h3 (s : ℂ) : s • (m 0).1 = fun w => (c 0 * s) •
      translationMode κ (realConnection g) (fun z => z ^ 1 * Real.exp (g z)) w := by
    rw [hm, hb, smul_smul, mul_comm]
    rfl
  have h4 : a t s • (m 0).1 z = flow (T.rotation t) (T.shear t) (c 0 * s) •
      translationMode κ (realConnection g) (fun z => z ^ 1 * Real.exp (g z)) z := by
    refine (congrFun (h3 (a t s)) z).trans ?_
    change (c 0 * ((c 0)⁻¹ * flow (T.rotation t) (T.shear t) (c 0 * s))) • _ = _
    rw [mul_inv_cancel_left₀ (hc 0)]
  rw [h4, h3, show s • (m 0).1 z = _ from congrFun (h3 s) z]
  exact hNe t z (c 0 * s)

end Line

end SeibergWitten.SpinorFlow
