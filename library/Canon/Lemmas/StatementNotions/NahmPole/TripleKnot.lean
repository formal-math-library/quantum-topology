/-
The closed forms of the model knot solutions along any principal triple.
-/
import Canon.Gauge.NahmPole.Knot.Model
import Canon.Lemmas.StatementNotions.NahmPole.ChargeOneKnot
import Canon.Lemmas.StatementNotions.NahmPole.SU2Knot

/-!
# Knots in the direction of a principal triple

A triple `t` with the relations of `su(2)` is the image of `SU2Knot.diagonalTriple` under a linear
map that respects commutators.  It carries the closed forms of `SU(2)` to every group, so each
label `m t₀` has one of them as a model solution.

## Main results

* `KapustinWitten.TripleKnot.isKnotLabel_smul_iff`: `x t₀` is a label exactly when `x ≥ 0` and
  `exp(2π x t₀) = 1`.
* `KapustinWitten.TripleKnot.jetEquations_map`: the equations commute with such a map.
* `KapustinWitten.TripleKnot.isModelKnotSolution_map`: the closed forms are model solutions.
* `KapustinWitten.TripleKnot.isModelKnotSolution_congr`: only the values at `y > 0` matter.
-/

noncomputable section

namespace KapustinWitten.TripleKnot

open Set Filter SU2Rep SU2Knot
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ}

/-- The linear map that sends the diagonal triple of `su(2)` to the triple `t`. -/
def tripleMap (t : Fin 3 → Matrix n n ℂ) : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (2 * (M 0 0).im) • t 0 + (2 * (M 0 1).re) • t 1 + (2 * (M 0 1).im) • t 2
      map_add' := fun M N => by
        simp only [Matrix.add_apply, Complex.add_re, Complex.add_im, mul_add, add_smul]
        abel
      map_smul' := fun c M => by
        simp [Complex.real_smul, smul_add, smul_smul, mul_left_comm] }

omit [Fintype n] [DecidableEq n] in
theorem tripleMap_su2Mat (a b c : ℝ) :
    tripleMap t (su2Mat a b c) = (2 * a) • t 0 + (2 * b) • t 1 + (2 * c) • t 2 := by
  show (2 * (su2Mat a b c 0 0).im) • t 0 + (2 * (su2Mat a b c 0 1).re) • t 1 +
    (2 * (su2Mat a b c 0 1).im) • t 2 = _
  simp [su2Mat]

omit [Fintype n] [DecidableEq n] in
/-- The triple is the image of the diagonal one. -/
theorem tripleMap_diagonalTriple (a : Fin 3) : tripleMap t (diagonalTriple a) = t a := by
  fin_cases a <;> simp [diagonalTriple, tripleMap_su2Mat]

/-- For the diagonal triple the map fixes `su(2)`. -/
theorem tripleMap_diagonalTriple_of_mem {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) :
    tripleMap diagonalTriple X = X := by
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.1 hX
  rw [tripleMap_su2Mat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonalTriple, su2Mat, Complex.ext_iff] <;> ring_nf <;>
    simp

/-- The map respects the commutators of `su(2)`. -/
theorem tripleMap_commutator (h0 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h1 : t 1 * t 2 - t 2 * t 1 = t 0) (h2 : t 2 * t 0 - t 0 * t 2 = t 1)
    {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) (hY : Y ∈ su2) :
    tripleMap t (X * Y - Y * X) =
      tripleMap t X * tripleMap t Y - tripleMap t Y * tripleMap t X := by
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.1 hX
  obtain ⟨a', b', c', rfl⟩ := mem_su2_iff_exists.1 hY
  rw [Gauge.su2Mat_commutator]
  simp only [tripleMap_su2Mat, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  have e0 : t 0 * t 1 = t 2 + t 1 * t 0 := sub_eq_iff_eq_add.1 h0
  have e1 : t 1 * t 2 = t 0 + t 2 * t 1 := sub_eq_iff_eq_add.1 h1
  have e2 : t 2 * t 0 = t 1 + t 0 * t 2 := sub_eq_iff_eq_add.1 h2
  rw [e0, e1, e2]
  module

/-- The flat equations commute with a linear map that respects the commutators of the values. -/
theorem jetEquations_map {𝔸 𝔹 : Type*} [Ring 𝔸] [Module ℝ 𝔸] [Ring 𝔹] [Module ℝ 𝔹]
    (L : 𝔸 →ₗ[ℝ] 𝔹) {S : Set 𝔸}
    (hL : ∀ x ∈ S, ∀ y ∈ S, L (x * y - y * x) = L x * L y - L y * L x)
    (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) {A φ : OneJet 𝔸}
    (hA : ∀ μ, A.1 μ ∈ S) (hφ : ∀ μ, φ.1 μ ∈ S) :
    jetEquations g c (fun μ => L (A.1 μ), fun μ ν => L (A.2 μ ν))
        (fun μ => L (φ.1 μ), fun μ ν => L (φ.2 μ ν)) =
      (fun μ ν => L ((jetEquations g c A φ).1 μ ν), L (jetEquations g c A φ).2) := by
  have hAA : ∀ μ ν, L (A.1 μ) * L (A.1 ν) - L (A.1 ν) * L (A.1 μ) =
      L (A.1 μ * A.1 ν - A.1 ν * A.1 μ) := fun μ ν => (hL _ (hA μ) _ (hA ν)).symm
  have hφφ : ∀ μ ν, L (φ.1 μ) * L (φ.1 ν) - L (φ.1 ν) * L (φ.1 μ) =
      L (φ.1 μ * φ.1 ν - φ.1 ν * φ.1 μ) := fun μ ν => (hL _ (hφ μ) _ (hφ ν)).symm
  have hAφ : ∀ μ ν, L (A.1 μ) * L (φ.1 ν) - L (φ.1 ν) * L (A.1 μ) =
      L (A.1 μ * φ.1 ν - φ.1 ν * A.1 μ) := fun μ ν => (hL _ (hA μ) _ (hφ ν)).symm
  refine Prod.ext (funext₂ fun μ ν => ?_) ?_
  · simp only [jetEquations, starTwo, hAA, hφφ, hAφ, ← map_sub, ← map_add, ← map_smul, ← map_sum]
  · simp only [jetEquations, divergence, hAφ, ← map_add, ← map_smul, ← map_sum]

/-- The first jet commutes with a continuous linear map. -/
theorem jet_map {𝔸 𝔹 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedRing 𝔹]
    [NormedAlgebra ℝ 𝔹] (L : 𝔸 →L[ℝ] 𝔹) {f : Coord → Fin 4 → 𝔸} {z : Coord}
    (hf : ∀ ν, DifferentiableAt ℝ (fun v => f v ν) z) :
    jet (fun v ν => L (f v ν)) z =
      (fun μ => L ((jet f z).1 μ), fun μ ν => L ((jet f z).2 μ ν)) := by
  refine Prod.ext rfl (funext₂ fun μ ν => ?_)
  show fderiv ℝ (fun v => L (f v ν)) z (Pi.single μ 1) = _
  have h : HasFDerivAt (fun v => L (f v ν)) (L.comp (fderiv ℝ (fun v => f v ν) z)) z :=
    L.hasFDerivAt.comp z (hf ν).hasFDerivAt
  rw [h.fderiv]
  rfl

/-- A nonzero vector of degree one for `t₀` in the complexified Lie algebra. -/
theorem raising_mem_ne_zero (ht : Gauge.IsPrincipalTriple G t) (h0 : t 0 ≠ 0) :
    t 1 - Complex.I • t 2 ∈ Submodule.span ℂ (Gauge.lieAlgebra G) ∧
      t 1 - Complex.I • t 2 ≠ 0 := by
  obtain ⟨hmem, ⟨-, h12, -⟩, -⟩ := ht
  refine ⟨Submodule.sub_mem _ (Submodule.subset_span (hmem 1))
    (Submodule.smul_mem _ _ (Submodule.subset_span (hmem 2))), fun h => h0 ?_⟩
  rw [← h12, sub_eq_zero.1 h, smul_mul_assoc, mul_smul_comm, sub_self]

/-- The multiple `x t₀` is a label exactly when `x ≥ 0` and `exp(2π x t₀) = 1`. -/
theorem isKnotLabel_smul_iff (ht : Gauge.IsPrincipalTriple G t) (h0 : t 0 ≠ 0) {x : ℝ} :
    IsKnotLabel G t (x • t 0) ↔ 0 ≤ x ∧ NormedSpace.exp ((2 * Real.pi) • (x • t 0)) = 1 := by
  obtain ⟨hE, hE0⟩ := raising_mem_ne_zero ht h0
  have heig : ∀ X : Matrix n n ℂ, t 0 * X - X * t 0 = Complex.I • X →
      (x • t 0) * X - X * (x • t 0) = ((x : ℂ) * Complex.I) • X := fun X hX => by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hX, ← Complex.coe_smul, smul_smul]
  refine ⟨fun h => ⟨?_, h.2.2.1⟩, fun h => ?_⟩
  · exact h.2.2.2 _ hE hE0 (KnotModelOne.commutator_degree_one ht.2.1.1 ht.2.1.2.2) x
      (heig _ (KnotModelOne.commutator_degree_one ht.2.1.1 ht.2.1.2.2))
  · refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span (ht.1 0)),
      by rw [smul_mul_assoc, mul_smul_comm], h.2, fun X _ hX0 hX m hm => ?_⟩
    have := smul_left_injective ℂ hX0 ((heig X hX).symm.trans hm)
    rw [← Complex.ofReal_inj.1 (mul_right_cancel₀ Complex.I_ne_zero this)]
    exact h.1

/-- The factor conjugating `t₁ - i t₂`. -/
theorem triple_conjugation (h0 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h2 : t 2 * t 0 - t 0 * t 2 = t 1) (q : ℝ) (m : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    NormedSpace.exp (Complex.I • q • t 0) *
        NormedSpace.exp ((-Complex.I * Complex.log ζ) • ((m : ℝ) • t 0)) *
        (t 1 - Complex.I • t 2) *
        (NormedSpace.exp ((Complex.I * Complex.log ζ) • ((m : ℝ) • t 0)) *
          NormedSpace.exp (-(Complex.I • q • t 0))) =
      (ζ ^ m / (Real.exp q : ℂ)) • (t 1 - Complex.I • t 2) := by
  set E := t 1 - Complex.I • t 2 with hE
  have hH : ∀ s : ℂ, s • ((m : ℝ) • t 0) = (s * m) • t 0 := fun s => by
    rw [← Complex.coe_smul (m : ℝ), smul_smul, Complex.ofReal_natCast]
  have hQ : Complex.I • q • t 0 = (Complex.I * q) • t 0 := by
    rw [← Complex.coe_smul q, smul_smul]
  have e1 := KnotModelOne.exp_smul_conj h0 h2 (-Complex.I * Complex.log ζ * m)
  have e2 := KnotModelOne.exp_smul_conj h0 h2 (Complex.I * q)
  rw [show -((-Complex.I * Complex.log ζ * m) • t 0) = (Complex.I * Complex.log ζ * m) • t 0 by
      rw [← neg_smul]; ring_nf, show -Complex.I * Complex.log ζ * m * Complex.I =
      (m : ℂ) * Complex.log ζ by linear_combination (-Complex.log ζ * m) * Complex.I_mul_I,
    Complex.exp_nat_mul, Complex.exp_log hζ] at e1
  rw [show Complex.I * q * Complex.I = -(q : ℂ) by linear_combination (q : ℂ) * Complex.I_mul_I]
    at e2
  rw [← hE] at e1 e2
  rw [hH, hH, hQ]
  calc _ = NormedSpace.exp ((Complex.I * q) • t 0) *
        (NormedSpace.exp ((-Complex.I * Complex.log ζ * m) • t 0) * E *
          NormedSpace.exp ((Complex.I * Complex.log ζ * m) • t 0)) *
        NormedSpace.exp (-((Complex.I * q) • t 0)) := by simp only [mul_assoc]
    _ = _ := by
      rw [e1, mul_smul_comm, smul_mul_assoc, e2, smul_smul, Complex.exp_neg, Complex.ofReal_exp,
        div_eq_mul_inv]

/-- The values of the closed forms lie in `su(2)`. -/
theorem su2Knot_mem (a : ℝ) (m : ℕ) (z : Coord) (μ : Fin 4) :
    su2KnotA a m z μ ∈ su2 ∧ su2KnotPhi a m z μ ∈ su2 := by
  constructor <;> fin_cases μ <;> simp [su2KnotA, su2KnotPhi, su2KnotJet, su2Mat_mem]

/-- The closed forms of `SU(2)` are smooth above the boundary. -/
theorem contDiffOn_su2Knot (a : ℝ) (ha : 1 ≤ a) (m : ℕ) :
    ContDiffOn ℝ ∞ (su2KnotA a m) {z | 0 < z 3} ∧
      ContDiffOn ℝ ∞ (su2KnotPhi a m) {z | 0 < z 3} := by
  refine ⟨contDiffOn_pi.2 fun μ => ?_, contDiffOn_pi.2 fun μ => ?_⟩
  · fin_cases μ <;> simp [su2KnotA, su2KnotJet, su2Mat_half]
    exacts [contDiffOn_const, (contDiffOn_dq a ha m 2).smul contDiffOn_const,
      ((contDiffOn_dq a ha m 1).smul contDiffOn_const).neg, contDiffOn_const]
  · fin_cases μ <;> simp [su2KnotPhi, su2KnotJet, su2Mat_half, cross_apply]
    exacts [(contDiffOn_dq a ha m 3).smul contDiffOn_const,
      crossOne.contDiff.comp_contDiffOn (contDiffOn_knotW a ha m),
      crossTwo.contDiff.comp_contDiffOn (contDiffOn_knotW a ha m), contDiffOn_const]

/-- **The closed forms are model solutions along every principal triple**, of the label `m t₀`
whenever this is one. -/
theorem isModelKnotSolution_map (ht : Gauge.IsPrincipalTriple G t) (m : ℕ)
    (hH : IsKnotLabel G t ((m : ℝ) • t 0)) :
    IsModelKnotSolution G t ((m : ℝ) • t 0) (fun z μ => tripleMap t (su2KnotA 1 m z μ))
      (fun z μ => tripleMap t (su2KnotPhi 1 m z μ)) := by
  obtain ⟨r0, r1, r2⟩ := ht.2.1
  have h1 : (1 : ℝ) ≤ 1 := le_rfl
  have hmem : ∀ (a : Fin 3) (x : ℝ), x • t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G) :=
    fun a x => Submodule.smul_mem _ _ (Submodule.subset_span (ht.1 a))
  have hmemL : ∀ X ∈ su2, tripleMap t X ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun X hX => by
    obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.1 hX
    rw [tripleMap_su2Mat]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hmem 0 _) (hmem 1 _)) (hmem 2 _)
  obtain ⟨hA, hΦ⟩ := contDiffOn_su2Knot 1 h1 m
  have hop : IsOpen {z : Coord | 0 < z 3} := isOpen_lt continuous_const (continuous_apply 3)
  have hd : ∀ {f : Coord → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ},
      ContDiffOn ℝ ∞ f {z | 0 < z 3} → ∀ z : Coord, 0 < z 3 → ∀ ν,
        DifferentiableAt ℝ (fun v => f v ν) z := fun hf z hz ν =>
    ((contDiffOn_pi.1 hf ν).contDiffAt (hop.mem_nhds hz)).differentiableAt (by simp)
  set q : Coord → ℝ := fun z => Real.log (knotP 1 m z)
  have hq : ContDiffOn ℝ ∞ q {z : Coord | 0 < z 3} :=
    (contDiffOn_knotP 1 m).log fun z hz => (knotP_pos 1 h1 m hz).ne'
  have hLQ : ∀ v, tripleMap t (q v • diagonalTriple 0) = q v • t 0 := fun v => by
    rw [map_smul, tripleMap_diagonalTriple]
  refine ⟨⟨ht, hH⟩, contDiffOn_pi.2 fun μ => (tripleMap t).contDiff.comp_contDiffOn
      (contDiffOn_pi.1 hA μ),
    contDiffOn_pi.2 fun μ => (tripleMap t).contDiff.comp_contDiffOn (contDiffOn_pi.1 hΦ μ),
    fun z hz => ⟨fun μ => ⟨hmemL _ (su2Knot_mem 1 m z μ).1, hmemL _ (su2Knot_mem 1 m z μ).2⟩,
      ?_⟩,
    fun z => q z • t 0, hq.smul contDiffOn_const,
    fun z hz => ⟨hmem 0 _, by rw [smul_mul_assoc, mul_smul_comm], fun w e1 e2 => ?_,
      fun c hc => ?_⟩,
    fun z hz hr => ?_, fun z hz => ⟨?_, fun hr => ?_⟩⟩
  · have eA := jet_map (tripleMap t) (f := su2KnotA 1 m) (hd hA z hz)
    have eΦ := jet_map (tripleMap t) (f := su2KnotPhi 1 m) (hd hΦ z hz)
    refine (congrArg₂ (jetEquations 1 0) eA eΦ).trans ?_
    refine (jetEquations_map (tripleMap t).toLinearMap (S := su2)
      (fun X hX Y hY => tripleMap_commutator r0 r1 r2 hX hY) 1 0
      (A := jet (su2KnotA 1 m) z) (φ := jet (su2KnotPhi 1 m) z)
      (fun μ => (su2Knot_mem 1 m z μ).1) fun μ => (su2Knot_mem 1 m z μ).2).trans ?_
    rw [jetEquations_su2Knot 1 h1 m hz]
    exact Prod.ext (funext₂ fun μ ν => map_zero _) (map_zero _)
  · have : knotR w = knotR z := by simp only [knotR, e1, e2]
    simp only [q, knotP, this, e1]
  · show q (c • z) • t 0 = _
    simp only [q]
    rw [knotP_smul 1 m z hc, Real.log_mul (pow_ne_zero _ hc.ne') (knotP_pos 1 h1 m hz).ne',
      Real.log_pow, smul_add, smul_smul, ← add_smul, ← add_smul]
    congr 1
    push_cast
    ring
  · have h := ((tripleMap t).continuous.tendsto 0).comp (tendsto_knotP m hz hr)
    simp only [Function.comp_def, map_sub, map_smul, map_zero, tripleMap_diagonalTriple] at h
    exact h
  · obtain ⟨⟨a0, a3, p3, a1, a2, p0⟩, -⟩ := su2Knot_ansatz 1 h1 m hz
    have hQd : ∀ μ : Fin 4, tripleMap t (fderiv ℝ (fun v => q v • diagonalTriple 0) z
        (Pi.single μ 1)) = fderiv ℝ (fun v => q v • t 0) z (Pi.single μ 1) := fun μ => by
      have hQ : DifferentiableAt ℝ (fun v => q v • diagonalTriple 0) z :=
        ((hq.contDiffAt (hop.mem_nhds hz)).differentiableAt (by simp)).smul_const _
      have h : HasFDerivAt (fun v => q v • t 0)
          ((tripleMap t).comp (fderiv ℝ (fun v => q v • diagonalTriple 0) z)) z :=
        ((tripleMap t).hasFDerivAt.comp z hQ.hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun v => (hLQ v).symm)
      rw [h.fderiv]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [a0, map_zero]
    · rw [a3, map_zero]
    · rw [p3, map_zero]
    · rw [a1, hQd]
    · rw [a2, map_neg, hQd]
    · rw [p0, hQd]
  · have hζ : (⟨z 1, z 2⟩ : ℂ) ≠ 0 := fun h => hr (by
      have e1 : z 1 = 0 := congrArg Complex.re h
      have e2 : z 2 = 0 := congrArg Complex.im h
      simp [e1, e2])
    rw [triple_conjugation r0 r2 _ m hζ, Real.exp_log (knotP_pos 1 h1 m hz),
      show (⟨z 1, z 2⟩ : ℂ) = (z 1 : ℂ) + z 2 * Complex.I from Complex.mk_eq_add_mul_I _ _]
    show tripleMap t (su2Mat 0 ((knotW 1 m z).re / 2) ((knotW 1 m z).im / 2)) -
      Complex.I • tripleMap t (su2Mat 0 (-(knotW 1 m z).im / 2) ((knotW 1 m z).re / 2)) =
        knotW 1 m z • _
    conv_rhs => rw [← Complex.re_add_im (knotW 1 m z)]
    simp only [tripleMap_su2Mat, ← Complex.coe_smul]
    push_cast
    match_scalars <;>
      first
      | ring1
      | linear_combination ((knotW 1 m z).im : ℂ) * Complex.I_mul_I

/-- Only the values at `y > 0` matter. -/
theorem isModelKnotSolution_congr {H : Matrix n n ℂ} {A A' Φ Φ' : Coord → Fin 4 → Matrix n n ℂ}
    (hA : ∀ z : Coord, 0 < z 3 → A' z = A z) (hΦ : ∀ z : Coord, 0 < z 3 → Φ' z = Φ z)
    (h : IsModelKnotSolution G t H A Φ) : IsModelKnotSolution G t H A' Φ' := by
  obtain ⟨h0, h1, h2, h3, Q, hQ, h4, h5, h6⟩ := h
  have hj : ∀ {f f' : Coord → Fin 4 → Matrix n n ℂ}, (∀ z : Coord, 0 < z 3 → f' z = f z) →
      ∀ z : Coord, 0 < z 3 → jet f' z = jet f z := fun {f f'} hf z hz => by
    refine Prod.ext (hf z hz) (funext fun μ => funext fun ν => ?_)
    have he : (fun v => f' v ν) =ᶠ[𝓝 z] fun v => f v ν :=
      eventually_of_mem ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hz)
        fun v hv => congrFun (hf v hv) ν
    exact DFunLike.congr_fun he.fderiv_eq _
  refine ⟨h0, h1.congr hA, h2.congr hΦ, fun z hz => ?_, Q, hQ, h4, h5, fun z hz => ?_⟩
  · rw [hj hA z hz, hj hΦ z hz, hA z hz, hΦ z hz]; exact h3 z hz
  · rw [hA z hz, hΦ z hz]; exact h6 z hz

/-- The model of charge one is the closed form of the label `t₀`. -/
theorem isModelKnotSolution_connection (ht : Gauge.IsPrincipalTriple G t)
    (hH : IsKnotLabel G t (t 0)) :
    IsModelKnotSolution G t (t 0) (KnotModelOne.connection t) (KnotModelOne.higgs t) := by
  have hA : ∀ z : Coord, 0 < z 3 → ∀ μ, KnotModelOne.connection t z μ =
      tripleMap t (su2KnotA 1 1 z μ) ∧ KnotModelOne.higgs t z μ =
        tripleMap t (su2KnotPhi 1 1 z μ) := fun z hz μ => by
    rw [(KnotModelOne.su2Knot_one hz).1, (KnotModelOne.su2Knot_one hz).2]
    fin_cases μ <;>
      simp [KnotModelOne.connection, KnotModelOne.higgs, tripleMap_diagonalTriple]
  simpa using isModelKnotSolution_congr (fun z hz => funext fun μ => (hA z hz μ).1)
    (fun z hz => funext fun μ => (hA z hz μ).2) (isModelKnotSolution_map ht 1 (by simpa using hH))

end KapustinWitten.TripleKnot

end
