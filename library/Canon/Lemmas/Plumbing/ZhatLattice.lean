import Canon.GPPV.QFunction
import Canon.Lemmas.Plumbing.Expansion
import Canon.Lemmas.Plumbing.GaussianIntegral
import Canon.Lemmas.Plumbing.ZhatSeries

/-!
# The q-series of a plumbing as a lattice sum

For a negative definite plumbing graph the lattice sum of the products of vertex coefficients
times `exp (2πi e τ)`, `e` the exponent of the vector, converges absolutely in the upper half
plane, and the value of the series of a label is its part over the class of the label.

## Main statements

* `Plumbing.Graph.summable_norm_latticeTerm`: absolute convergence.
* `Plumbing.Graph.hasSum_zhatFunction`: the value of the series as a sum over a class.
* `Plumbing.Graph.sum_labels_mul_zhatFunction`: the sum over the classes as one lattice sum.
-/

open Matrix

namespace Plumbing

/-- The vertex coefficients are absolutely summable against a Gaussian. -/
theorem vertexCoeff_abs_summable {d : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    Summable fun n : ℤ => ‖(vertexCoeff d n : ℂ) * (Real.exp (-(κ * (n : ℝ) ^ 2)) : ℝ)‖ := by
  have hnat : Summable fun n : ℕ =>
      4 * (((n + 1 : ℕ) : ℝ) ^ d * Real.exp (-κ * ((n + 1 : ℕ) : ℝ))) * Real.exp κ :=
    ((((Real.summable_pow_mul_exp_neg_nat_mul d hκ).comp_injective
      (add_left_injective 1)).mul_left 4).mul_right _).congr fun n => rfl
  have key : ∀ n : ℤ, ‖(vertexCoeff d n : ℂ) * (Real.exp (-(κ * (n : ℝ) ^ 2)) : ℝ)‖ ≤
      4 * (((n.natAbs + 1 : ℕ) : ℝ) ^ d * Real.exp (-κ * ((n.natAbs + 1 : ℕ) : ℝ))) *
        Real.exp κ := by
    intro n
    have hv : |((vertexCoeff d n : ℚ) : ℝ)| ≤ 4 * ((n.natAbs + 1 : ℕ) : ℝ) ^ d := by
      have h := (Rat.cast_le (K := ℝ)).2 (abs_vertexCoeff_le d n)
      push_cast at h ⊢
      rwa [Nat.cast_natAbs, Int.cast_abs]
    have hcast : ‖(vertexCoeff d n : ℂ)‖ = |((vertexCoeff d n : ℚ) : ℝ)| := by
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, hcast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc,
      mul_assoc, ← Real.exp_add, ← mul_assoc]
    refine mul_le_mul hv (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    have hsq : ((n.natAbs : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (n.natAbs : ℤ) ≤ n ^ 2 := Int.natAbs_le_self_sq n
      have h2 : (((n.natAbs : ℤ)) : ℝ) ≤ ((n ^ 2 : ℤ) : ℝ) := Int.cast_le.2 this
      rwa [Int.cast_natCast, Int.cast_pow] at h2
    push_cast at hsq ⊢
    nlinarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) key
    (Summable.of_nat_of_neg ?_ ?_) <;> simpa using hnat

namespace Graph

variable {s : ℕ} {Γ : Graph s}

/-- The term of a vector: the product of the vertex coefficients times `exp (2πi e τ)`. -/
noncomputable def latticeTerm (Γ : Graph s) (τ : ℂ) (n : Fin s → ℤ) : ℂ :=
  (∏ v, (vertexCoeff (Γ.degree v) (n v) : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * (Γ.zhatExponent n : ℂ) * τ)

/-- The exponent as a real number, through the inverse of minus the linking matrix. -/
theorem zhatExponent_cast_real (h : Γ.IsNegativeDefinite) (n : Fin s → ℤ) :
    (Γ.zhatExponent n : ℝ) = (-3 * (s : ℝ) - ∑ v, (Γ.weight v : ℝ)) / 4 +
      (fun v => (n v : ℝ)) ⬝ᵥ (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)))⁻¹ *ᵥ
        (fun v => (n v : ℝ)) / 4 := by
  set Mq := Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)
  have hinv : Mq⁻¹.map (Rat.cast : ℚ → ℝ) =
      (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ))⁻¹ := by
    symm
    refine Matrix.inv_eq_right_inv ?_
    have h1 : (Mq * Mq⁻¹).map (Rat.castHom ℝ) =
        Mq.map (Rat.castHom ℝ) * Mq⁻¹.map (Rat.castHom ℝ) := Matrix.map_mul
    rw [Matrix.mul_nonsing_inv _ h.isUnit_det, Matrix.map_one _ (map_zero _) (map_one _)] at h1
    rw [show Γ.linkingMatrix.map (Int.cast : ℤ → ℝ) = Mq.map (Rat.castHom ℝ) by
      ext i j; simp [Mq]]
    exact h1.symm
  have hneg : (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)))⁻¹ =
      -(Mq⁻¹.map (Rat.cast : ℚ → ℝ)) := by
    rw [hinv]
    refine Matrix.inv_eq_right_inv ?_
    rw [neg_mul_neg, Matrix.mul_nonsing_inv]
    have := h.posDef_real.det_pos.ne'
    rw [Matrix.det_neg] at this
    exact (right_ne_zero_of_mul this).isUnit
  rw [zhatExponent_eq h, hneg, neg_mulVec, dotProduct_neg]
  simp only [dotProduct, mulVec, Matrix.map_apply]
  push_cast
  ring

/-- The lattice sum converges absolutely in the upper half plane. -/
theorem summable_norm_latticeTerm (h : Γ.IsNegativeDefinite) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n => ‖Γ.latticeTerm τ n‖ := by
  obtain ⟨a, ha, H⟩ := exists_pos_mul_sum_sq_le h.posDef_real.inv
  set c₀ : ℝ := (-3 * (s : ℝ) - ∑ v, (Γ.weight v : ℝ)) / 4
  set κ : ℝ := Real.pi * τ.im * a / 2 with hκdef
  have hκ : 0 < κ := by positivity
  have hp := (hasSum_pi_prod (fun (v : Fin s) (n : ℤ) =>
      (vertexCoeff (Γ.degree v) n : ℂ) * (Real.exp (-(κ * (n : ℝ) ^ 2)) : ℝ)) _
    (fun v => ((vertexCoeff_abs_summable hκ).of_norm).hasSum)
    (fun v => vertexCoeff_abs_summable hκ)).2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (hp.mul_left (Real.exp (-(2 * Real.pi * τ.im * c₀))))
  have he : ‖Complex.exp (2 * Real.pi * Complex.I * (Γ.zhatExponent n : ℂ) * τ)‖ =
      Real.exp (-(2 * Real.pi * τ.im * (Γ.zhatExponent n : ℝ))) := by
    rw [Complex.norm_exp, ← Complex.ofReal_ratCast]
    congr 1
    simp
    ring
  rw [latticeTerm, norm_mul, he, Finset.prod_mul_distrib, norm_mul, mul_comm,
    mul_left_comm (Real.exp _)]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod]
  simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, zhatExponent_cast_real h,
    Finset.sum_neg_distrib, ← Finset.mul_sum, hκdef]
  have h1 := mul_le_mul_of_nonneg_left (H fun v => (n v : ℝ))
    (by positivity : (0 : ℝ) ≤ Real.pi * τ.im / 2)
  simp only [c₀]
  linarith

/-- The value of the series of a label is the lattice sum over its class, and the series
converges absolutely. -/
theorem hasSum_zhatFunction (h : Γ.IsNegativeDefinite) (a : Fin s → ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun x => Γ.latticeTerm τ (a + 2 • Γ.linkingMatrix *ᵥ x)) (Γ.zhatFunction a τ) ∧
      Summable fun e : ℚ =>
        (Γ.zhatCoeff a e : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (e : ℂ) * τ) := by
  set g := fun x => Γ.latticeTerm τ (a + 2 • Γ.linkingMatrix *ᵥ x)
  set ex := fun x => Γ.zhatExponent (a + 2 • Γ.linkingMatrix *ᵥ x)
  have hs : Summable g :=
    ((summable_norm_latticeTerm h hτ).comp_injective (injective_add_mulVec h a)).of_norm
  have hfib : ∀ e : ℚ, HasSum (fun x : ex ⁻¹' {e} => g x)
      ((Γ.zhatCoeff a e : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (e : ℂ) * τ)) := by
    intro e
    have hfin : (ex ⁻¹' {e}).Finite :=
      (Set.Finite.preimage (injective_add_mulVec h a).injOn (finite_zhatExponent_le h e)).subset
        fun x hx => (show ex x = e from hx).le
    have := hfin.fintype
    convert hasSum_fintype fun x : ex ⁻¹' {e} => g x using 1
    have hsum : Γ.zhatCoeff a e = ∑ x : ex ⁻¹' {e},
        ∏ v, vertexCoeff (Γ.degree v) ((a + 2 • Γ.linkingMatrix *ᵥ (x : Fin s → ℤ)) v) := by
      rw [zhatCoeff_eq h, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun x hx =>
          hfin.mem_toFinset.2 (show ex x = e from (ite_ne_right_iff.1 hx).1),
        Finset.sum_subtype _ fun x => hfin.mem_toFinset]
      exact Finset.sum_congr rfl fun x _ => if_pos x.2
    rw [hsum, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [g, latticeTerm, Rat.cast_prod]
    rw [show Γ.zhatExponent (a + 2 • Γ.linkingMatrix *ᵥ (x : Fin s → ℤ)) = e from x.2]
  have hsig : HasSum (fun p : Σ e : ℚ, ex ⁻¹' {e} => g p.2) (∑' x, g x) :=
    (Equiv.sigmaFiberEquiv ex).hasSum_iff.2 hs.hasSum
  have hout := hsig.sigma fun e => hfib e
  refine ⟨?_, hout.summable⟩
  rw [zhatFunction, hout.tsum_eq]
  exact hs.hasSum

/-- A sum over representatives of the classes of labels, weighted by a periodic function, is one
lattice sum. -/
theorem sum_labels_mul_zhatFunction (h : Γ.IsNegativeDefinite) {B : Finset (Fin s → ℤ)}
    (hB : ∀ x, Γ.IsSpinCLabel x → ∃! b, b ∈ B ∧ Γ.SameSpinCLabel b x) {τ : ℂ} (hτ : 0 < τ.im)
    (φ : (Fin s → ℤ) → ℂ) (hφ : ∀ n x, φ (n + 2 • Γ.linkingMatrix *ᵥ x) = φ n)
    {C : ℝ} (hC : ∀ n, ‖φ n‖ ≤ C) (hBl : ∀ b ∈ B, Γ.IsSpinCLabel b)
    (hvanish : ∀ n, ¬Γ.IsSpinCLabel n → Γ.latticeTerm τ n = 0) :
    ∑ b ∈ B, φ (-b) * Γ.zhatFunction (-b) τ = ∑' n, φ n * Γ.latticeTerm τ n := by
  set j : {b // b ∈ B} × (Fin s → ℤ) → (Fin s → ℤ) :=
    fun p => -(p.1 : Fin s → ℤ) + 2 • Γ.linkingMatrix *ᵥ p.2 with hj
  have hlabel : ∀ {n : Fin s → ℤ}, Γ.IsSpinCLabel n → Γ.IsSpinCLabel (-n) := fun {n} hn v => by
    have h1 : -(n v) ≡ -(Γ.degree v : ℤ) [ZMOD 2] := Int.ModEq.neg (hn v)
    refine h1.trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨Γ.degree v, by ring⟩
  have hsame : ∀ p, Γ.SameSpinCLabel (p.1 : Fin s → ℤ) (-(j p)) := fun p =>
    ⟨-p.2, by simp [hj, mulVec_neg, smul_neg]⟩
  have hinj : Function.Injective j := by
    intro p p' hp
    have hl : Γ.IsSpinCLabel (-(j p)) := by
      obtain ⟨y, hy⟩ := hsame p
      intro v
      have h1 := hBl _ p.1.2 v
      have h2 := congrFun hy v
      simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] at h2
      refine Int.ModEq.trans ?_ h1
      rw [Int.modEq_iff_dvd]
      exact ⟨-(Γ.linkingMatrix *ᵥ y) v, by push_cast at h2; linarith⟩
    have hb : p.1 = p'.1 := Subtype.ext ((hB _ hl).unique ⟨p.1.2, hsame p⟩
      ⟨p'.1.2, hp ▸ hsame p'⟩)
    refine Prod.ext hb (injective_add_mulVec h (-(p.1 : Fin s → ℤ)) ?_)
    simpa [hj, hb] using hp
  have hrange : Function.support (fun n => φ n * Γ.latticeTerm τ n) ⊆ Set.range j := by
    intro n hn
    have hl : Γ.IsSpinCLabel n := by_contra fun hc => hn (by simp [hvanish n hc])
    obtain ⟨b, ⟨hbB, y, hy⟩, -⟩ := hB (-n) (hlabel hl)
    refine ⟨(⟨b, hbB⟩, -y), ?_⟩
    simp only [hj, mulVec_neg, smul_neg, ← hy]
    abel
  have hs : Summable fun n => φ n * Γ.latticeTerm τ n :=
    Summable.of_norm_bounded ((summable_norm_latticeTerm h hτ).mul_left C) fun n => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)
  have hj' : Summable fun p => φ (j p) * Γ.latticeTerm τ (j p) := hs.comp_injective hinj
  rw [← hinj.tsum_eq hrange, hj'.tsum_prod' fun b =>
    hj'.comp_injective (Prod.mk_right_injective b), tsum_fintype, ← Finset.sum_coe_sort B]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [hj, hφ, tsum_mul_left, ((hasSum_zhatFunction h _ hτ).1).tsum_eq]

end Graph

end Plumbing
