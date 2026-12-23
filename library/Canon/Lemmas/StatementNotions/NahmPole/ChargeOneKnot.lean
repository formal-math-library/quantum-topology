/-
The model knot solution of charge one and fields on the half space with a connection.
-/
import Canon.Lemmas.Gauge.NahmPole.HalfSpaceModel
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.StatementNotions.NahmPole.SU2Knot

/-!
# The knot of charge one

For a triple with `[t₀, t₁] = t₂` and cyclically the potential `Q = log (y R) t₀`, `R` the distance
to the axis, gives the fields `A₁ = x² R⁻² t₀`, `A₂ = -x¹ R⁻² t₀`, `Φ₀ = (y⁻¹ + y R⁻²) t₀` and
`Φ₁ - i Φ₂ = ζ (t₁ - i t₂) / (y R)`, `ζ = x¹ + i x²`.

## Main results

* `KapustinWitten.KnotModelOne.su2Knot_one`: for `SU(2)` these are the closed form of charge one.
-/

open Set Filter
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff Manifold Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.KnotModelOne

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ}

/-- The square of the distance to the axis. -/
def sqDist (z : Coord) : ℝ := z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2

/-- The product `y R` of the height and the distance to the axis. -/
def heightDist (z : Coord) : ℝ := z 3 * Real.sqrt (sqDist z)

theorem sqDist_pos {z : Coord} (hz : 0 < z 3) : 0 < sqDist z := by
  unfold sqDist; positivity

theorem heightDist_pos {z : Coord} (hz : 0 < z 3) : 0 < heightDist z :=
  mul_pos hz (Real.sqrt_pos.2 (sqDist_pos hz))

/-- The connection of the model. -/
def connection (t : Fin 3 → Matrix n n ℂ) (z : Coord) : Fin 4 → Matrix n n ℂ :=
  ![0, (z 2 / sqDist z) • t 0, (-(z 1) / sqDist z) • t 0, 0]

/-- The one-form of the model. -/
def higgs (t : Fin 3 → Matrix n n ℂ) (z : Coord) : Fin 4 → Matrix n n ℂ :=
  ![((z 3)⁻¹ + z 3 / sqDist z) • t 0,
    (z 1 / heightDist z) • t 1 + (z 2 / heightDist z) • t 2,
    (z 1 / heightDist z) • t 2 - (z 2 / heightDist z) • t 1, 0]

omit [DecidableEq n] in
/-- The model is smooth above the boundary. -/
theorem contDiffOn_model :
    ContDiffOn ℝ ∞ (connection t) {z | 0 < z 3} ∧ ContDiffOn ℝ ∞ (higgs t) {z | 0 < z 3} := by
  have hp : ∀ μ : Fin 4, ContDiffOn ℝ ∞ (fun z : Coord => z μ) {z | 0 < z 3} := fun μ =>
    (contDiff_apply ℝ ℝ μ).contDiffOn
  have hS : ContDiffOn ℝ ∞ sqDist {z : Coord | 0 < z 3} := by
    unfold sqDist; exact (((hp 1).pow 2).add ((hp 2).pow 2)).add ((hp 3).pow 2)
  have hD : ContDiffOn ℝ ∞ heightDist {z : Coord | 0 < z 3} :=
    (hp 3).mul (hS.sqrt fun z hz => (sqDist_pos hz).ne')
  refine ⟨contDiffOn_pi.2 fun μ => ?_, contDiffOn_pi.2 fun μ => ?_⟩
  · fin_cases μ <;> simp [connection]
    exacts [contDiffOn_const,
      (((hp 2).div hS fun z hz => (sqDist_pos hz).ne')).smul contDiffOn_const,
      ((((hp 1).neg).div hS fun z hz => (sqDist_pos hz).ne')).smul contDiffOn_const,
      contDiffOn_const]
  · fin_cases μ <;> simp [higgs]
    exacts [(((hp 3).inv fun z hz => ne_of_gt hz).add
        ((hp 3).div hS fun z hz => (sqDist_pos hz).ne')).smul contDiffOn_const,
      (((hp 1).div hD fun z hz => (heightDist_pos hz).ne').smul contDiffOn_const).add
        (((hp 2).div hD fun z hz => (heightDist_pos hz).ne').smul contDiffOn_const),
      (((hp 1).div hD fun z hz => (heightDist_pos hz).ne').smul contDiffOn_const).sub
        (((hp 2).div hD fun z hz => (heightDist_pos hz).ne').smul contDiffOn_const),
      contDiffOn_const]

/-- The values lie in the span of the Lie algebra with the triple. -/
theorem model_mem (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (z : Coord) (μ : Fin 4) :
    connection t z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      higgs t z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  have h : ∀ (a : Fin 3) (r : ℝ), r • t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun a r =>
    Submodule.smul_mem _ _ (ht a)
  fin_cases μ <;> simp [connection, higgs, h, Submodule.add_mem, Submodule.sub_mem]

/-- The two parts of `t₁ - i t₂` have degree one for `t₀`. -/
theorem commutator_degree_one (h0 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h2 : t 2 * t 0 - t 0 * t 2 = t 1) :
    t 0 * (t 1 - Complex.I • t 2) - (t 1 - Complex.I • t 2) * t 0 =
      Complex.I • (t 1 - Complex.I • t 2) := by
  have e : t 0 * (t 1 - Complex.I • t 2) - (t 1 - Complex.I • t 2) * t 0 =
      (t 0 * t 1 - t 1 * t 0) + Complex.I • (t 2 * t 0 - t 0 * t 2) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
  rw [e, h0, h2, smul_sub, smul_smul, Complex.I_mul_I]; simp [add_comm]

/-- Conjugation by the exponential of a multiple of `t₀` scales `t₁ - i t₂`. -/
theorem exp_smul_conj (h0 : t 0 * t 1 - t 1 * t 0 = t 2) (h2 : t 2 * t 0 - t 0 * t 2 = t 1)
    (c : ℂ) :
    NormedSpace.exp (c • t 0) * (t 1 - Complex.I • t 2) * NormedSpace.exp (-(c • t 0)) =
      Complex.exp (c * Complex.I) • (t 1 - Complex.I • t 2) :=
  exp_mul_mul_exp_neg (by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, commutator_degree_one h0 h2, smul_smul])

/-- For `SU(2)` the fields are the closed form of charge one. -/
theorem su2Knot_one {z : Coord} (hz : 0 < z 3) :
    SU2Knot.su2KnotA 1 1 z = connection SU2Knot.diagonalTriple z ∧
      SU2Knot.su2KnotPhi 1 1 z = higgs SU2Knot.diagonalTriple z := by
  set R := Real.sqrt (sqDist z) with hR
  have hRk : SU2Knot.knotR z = R := rfl
  have hR2 : R ^ 2 = sqDist z := Real.sq_sqrt (sqDist_pos hz).le
  have hR0 : R ≠ 0 := (Real.sqrt_pos.2 (sqDist_pos hz)).ne'
  have hP : SU2Knot.knotP 1 1 z = heightDist z := by
    simp only [SU2Knot.knotP, hRk, heightDist, ← hR]; push_cast; ring
  have hq : ∀ μ, SU2Knot.dq 1 1 z μ =
      (z 3 * SU2Knot.dR z μ + R * SU2Knot.ey μ) / heightDist z := fun μ => by
    simp only [SU2Knot.dq, SU2Knot.dP, hP, hRk]
    congr 1
    ring
  have hy := hz.ne'
  have d1 : ∀ μ : Fin 4, μ = 1 ∨ μ = 2 → SU2Knot.dq 1 1 z μ = z μ / sqDist z := fun μ hμ => by
    rw [hq, ← hR2]
    rcases hμ with rfl | rfl <;>
      simp [SU2Knot.dR, SU2Knot.ey, hRk, heightDist, ← hR] <;> field_simp
  have d3 : SU2Knot.dq 1 1 z 3 = (z 3)⁻¹ + z 3 / sqDist z := by
    rw [hq, ← hR2]
    simp [SU2Knot.dR, SU2Knot.ey, hRk, heightDist, ← hR]
    field_simp
    ring
  have hw : SU2Knot.knotW 1 1 z =
      ((z 1 / heightDist z : ℝ) : ℂ) + ((z 2 / heightDist z : ℝ) : ℂ) * Complex.I := by
    simp only [SU2Knot.knotW, hP, pow_one]
    push_cast
    ring
  constructor <;> funext μ <;> fin_cases μ <;>
    simp [SU2Knot.su2KnotA, SU2Knot.su2KnotPhi, SU2Knot.su2KnotJet, connection, higgs, d1, d3,
      hw, SU2Knot.diagonalTriple] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [SU2Rep.su2Mat, Complex.ext_iff] <;>
    ring_nf <;> simp

section Fields

open HalfSpace

variable (f h : Coord → Fin 4 → Matrix n n ℂ) (hf : ContDiffOn ℝ ∞ f {z | 0 < z 3})
  (hh : ContDiffOn ℝ ∞ h {z | 0 < z 3})

/-- The fields on the half space with connection `f` and one-form `h`, for a group whose Lie
algebra is its own span. -/
def halfFields (hL : (Submodule.span ℝ (Gauge.lieAlgebra G) : Set _) ⊆ Gauge.lieAlgebra G)
    (hmf : ∀ z μ, f z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hmh : ∀ z μ, h z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) : Fields (bundle G) where
  connection :=
    { form := fun _ => oneForm f
      smoothOn := fun _ x₀ => (contDiffOn_formInChartB_oneForm hf x₀).mono inter_subset_left
      mem_lieAlgebra := fun _ x _ v => hL <| by
        rw [oneForm_apply f x v]
        exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (hmf _ μ)
      form_eq_zero := fun _ _ h => (h trivial).elim
      compatible := fun _ _ x _ v => by
        simp only [interiorBundle, bundle, mfderiv_const, one_mul, mul_one]
        exact (add_zero _).symm }
  higgs := (fields (G := G) h hh hmh).higgs

variable {f h} {hf hh} {hL : (Submodule.span ℝ (Gauge.lieAlgebra G) : Set _) ⊆ Gauge.lieAlgebra G}
  {hmf : ∀ z μ, f z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)}
  {hmh : ∀ z μ, h z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)}

/-- Their components in the standard chart are `f` and `h`. -/
theorem components_halfFields {z : Coord} (hz : 0 < z 3) (i : (bundle G).ι) :
    (halfFields f h hf hh hL hmf hmh).connectionIn chart i z = f z ∧
      (halfFields f h hf hh hL hmf hmh).higgsIn chart i z = h z :=
  ⟨higgsIn_fields (hf := hf) (hmem := hmf) hz, higgsIn_fields (hf := hh) (hmem := hmh) hz⟩

/-- The Lie algebra of `SU(n)` is its own span. -/
theorem span_lieAlgebra_specialUnitaryGroup_subset :
    (Submodule.span ℝ (Gauge.lieAlgebra (Matrix.specialUnitaryGroup n ℂ)) : Set _) ⊆
      Gauge.lieAlgebra (Matrix.specialUnitaryGroup n ℂ) := by
  intro X hX
  refine (Gauge.mem_lieAlgebra_specialUnitaryGroup_iff X).2 ?_
  induction hX using Submodule.span_induction with
  | mem Y hY => exact (Gauge.mem_lieAlgebra_specialUnitaryGroup_iff Y).1 hY
  | zero => simp
  | add Y Z _ _ hY hZ => simp [Matrix.conjTranspose_add, hY, hZ, add_comm]
  | smul r Y _ hY => simp [Matrix.conjTranspose_smul, hY]

end Fields

end KapustinWitten.KnotModelOne

end
