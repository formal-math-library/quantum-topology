/-
Seifert manifolds over the sphere with three singular fibres, as three solid tori and pants
times the circle in smooth coordinates.
-/
import Canon.Lemmas.Manifold3.SolidTorusGluing
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Seifert blocks

An oriented 3-manifold has Seifert blocks with the data `α i`, `β i`, `a i`, `b i` for `i` in
`Fin 3`, where `α i * b i - β i * a i = 1`, if it is covered by the image of a positive,
`2π`-periodic map `pants` of `ℝ × U`, where `U` is the disc `|z| < 4` without the points `0` and
`3/4`, and by three positive solid tori `torus i`, glued to the pants by

`torus i (t, exp (u + θ I)) = pants (α i θ + a i t, ring i u (β i θ + b i t))`.

Here `ring i u` runs along a circle around the outer end, the point `0` or the point `3/4`, in the
direction that it has as a boundary circle of the pants.  So the meridian of the `i`-th solid
torus runs `β i` times along the boundary circle and `α i` times along the fibre.

## Main definitions

* `Manifold3.SeifertBlocks.ring`: the circles in the pants.
* `Manifold3.SeifertBlocks`: the blocks.
* `Manifold3.SeifertBlocks.reverse`, `Manifold3.SeifertBlocks.map`: the blocks of the manifold
  with the opposite orientation and of a diffeomorphic manifold.
-/

open Set Metric Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace SeifertBlocks

/-- The pants: the disc of radius `4` without the points `0` and `3/4`. -/
def domain : Set ℂ := ball 0 4 \ {0, ((3 / 4 : ℝ) : ℂ)}

/-- The radius of the circle with parameter `u` around the outer end: it decreases from `4` to
`4/√7`, with the value `2` at `0`. -/
def outerRadius (u : ℝ) : ℝ :=
  4 * √((1 + Real.exp u ^ 2) / (1 + 7 * Real.exp u ^ 2))

/-- The radius of the circle with parameter `u` around an inner end: it increases from `0` to
`1/(2√2)`, with the value `1/4` at `0`. -/
def innerRadius (u : ℝ) : ℝ :=
  Real.exp u / (2 * √(2 * (1 + Real.exp u ^ 2)))

/-- The circle with parameter `u` around the `i`-th end of the pants, in the direction of a
boundary circle of the pants. -/
def ring (i : Fin 3) (u χ : ℝ) : ℂ :=
  ![(outerRadius u : ℂ) * Complex.exp ((χ : ℂ) * Complex.I),
    (innerRadius u : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I),
    ((3 / 4 : ℝ) : ℂ) + (innerRadius u : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I)] i

/-- The outer radius at the parameter `0` is `2`. -/
theorem outerRadius_zero : outerRadius 0 = 2 := by
  rw [outerRadius, Real.exp_zero, show ((1 : ℝ) + 1 ^ 2) / (1 + 7 * 1 ^ 2) = (1 / 2) ^ 2 by
    norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The inner radius at the parameter `0` is `1/4`. -/
theorem innerRadius_zero : innerRadius 0 = 1 / 4 := by
  rw [innerRadius, Real.exp_zero, show (2 : ℝ) * (1 + 1 ^ 2) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- The outer radius lies between `3/2` and `4`. -/
theorem outerRadius_mem (u : ℝ) : outerRadius u ∈ Ioo (3 / 2 : ℝ) 4 := by
  have h : 0 < Real.exp u ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have : 3 / 8 < √((1 + Real.exp u ^ 2) / (1 + 7 * Real.exp u ^ 2)) := by
      rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (by positivity)]
      linarith
    rw [outerRadius]
    linarith
  · have : √((1 + Real.exp u ^ 2) / (1 + 7 * Real.exp u ^ 2)) < 1 := by
      rw [Real.sqrt_lt' one_pos, div_lt_iff₀ (by positivity)]
      linarith
    rw [outerRadius]
    linarith

/-- The inner radius lies between `0` and `3/8`. -/
theorem innerRadius_mem (u : ℝ) : innerRadius u ∈ Ioo (0 : ℝ) (3 / 8) := by
  have h : 0 < Real.exp u := Real.exp_pos u
  refine ⟨by rw [innerRadius]; positivity, ?_⟩
  have h2 : 4 / 3 * Real.exp u < √(2 * (1 + Real.exp u ^ 2)) := by
    rw [Real.lt_sqrt (by positivity)]
    nlinarith
  rw [innerRadius, div_lt_iff₀ (by positivity)]
  linarith

/-- The norm of a point of a positive radius times a point of the unit circle. -/
theorem norm_mul_exp {ρ : ℝ} (hρ : 0 ≤ ρ) (χ : ℝ) :
    ‖(ρ : ℂ) * Complex.exp ((χ : ℂ) * Complex.I)‖ = ρ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hρ]

/-- The circles around the ends lie in the pants. -/
theorem ring_mem_domain (i : Fin 3) (u χ : ℝ) : ring i u χ ∈ domain := by
  obtain ⟨hR, hR'⟩ := outerRadius_mem u
  obtain ⟨hρ, hρ'⟩ := innerRadius_mem u
  have hχ : ‖(innerRadius u : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I)‖ = innerRadius u := by
    have h := norm_mul_exp hρ.le (-χ)
    push_cast at h
    exact h
  have h34 : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have key : ∀ {z : ℂ}, ‖z‖ < 4 → 0 < ‖z‖ → z ≠ ((3 / 4 : ℝ) : ℂ) → z ∈ domain :=
    fun h1 h2 h3 => ⟨mem_ball_zero_iff.2 h1, fun h => h.elim (norm_pos_iff.1 h2) h3⟩
  have h0 := norm_mul_exp (show (0 : ℝ) ≤ outerRadius u by linarith) χ
  have h1 := norm_add_le ((3 / 4 : ℝ) : ℂ)
    ((innerRadius u : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I))
  have h2 := norm_sub_norm_le ((3 / 4 : ℝ) : ℂ)
    (-((innerRadius u : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I)))
  rw [hχ, h34] at h1
  rw [sub_neg_eq_add, norm_neg, hχ, h34] at h2
  revert i
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  refine ⟨key ?_ ?_ ?_, key ?_ ?_ ?_, key ?_ ?_ ?_⟩ <;> simp only [ring, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val]
  · linarith
  · linarith
  · intro h
    rw [h, h34] at h0
    linarith
  · linarith
  · linarith
  · intro h
    rw [h, h34] at hχ
    linarith
  · linarith
  · linarith
  · intro h
    rw [add_eq_left] at h
    rw [h, norm_zero] at hχ
    linarith

end SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

open SeifertBlocks in
/-- Seifert blocks of an oriented 3-manifold with the data `α`, `β`, `a`, `b`: pants times the
circle and three solid tori, in positive smooth coordinates, glued by the linear rule of the
data. -/
structure SeifertBlocks (o : Manifold.Orientation (𝓡 3) M) (α β a b : Fin 3 → ℤ) where
  /-- The pants times the circle, periodic in the real coordinate. -/
  pants : ℝ × ℂ → M
  /-- The three solid tori, periodic in the real coordinate. -/
  torus : Fin 3 → ℝ × ℂ → M
  det : ∀ i, α i * b i - β i * a i = 1
  contMDiffOn_pants : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ pants (univ ×ˢ domain)
  preservesAt_pants : ∀ x ∈ (univ : Set ℝ) ×ˢ domain,
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o pants x
  pants_eq_iff : ∀ φ φ' z z', z ∈ domain → z' ∈ domain →
    (pants (φ, z) = pants (φ', z') ↔ z = z' ∧ ∃ k : ℤ, φ - φ' = k * (2 * Real.pi))
  contMDiff_torus : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (torus i)
  preserves_torus : ∀ i,
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves o (torus i)
  torus_eq_iff : ∀ i j t t' w w', torus i (t, w) = torus j (t', w') ↔
    i = j ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi)
  torus_exp : ∀ (i : Fin 3) (t u θ : ℝ),
    torus i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      pants ((α i : ℝ) * θ + (a i : ℝ) * t, ring i u ((β i : ℝ) * θ + (b i : ℝ) * t))
  torus_zero_ne : ∀ i t φ, ∀ z ∈ domain, torus i (t, 0) ≠ pants (φ, z)
  cover : ∀ x, (∃ φ, ∃ z ∈ domain, pants (φ, z) = x) ∨ ∃ i t, torus i (t, 0) = x

namespace SeifertBlocks

/-- The pants are open. -/
theorem isOpen_domain : IsOpen domain :=
  isOpen_ball.sdiff ((finite_singleton _).insert _).isClosed

variable {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- The pants are periodic in the real coordinate. -/
theorem pants_add_int (B : SeifertBlocks o α β a b) (φ : ℝ) {z : ℂ} (hz : z ∈ domain) (k : ℤ) :
    B.pants (φ + k * (2 * Real.pi), z) = B.pants (φ, z) :=
  (B.pants_eq_iff _ _ _ _ hz hz).2 ⟨rfl, k, by ring⟩

/-- The pants are continuous at their points. -/
theorem continuousAt_pants (B : SeifertBlocks o α β a b) {x : ℝ × ℂ} (hx : x.2 ∈ domain) :
    ContinuousAt B.pants x :=
  (B.contMDiffOn_pants.continuousOn).continuousAt
    ((isOpen_univ.prod isOpen_domain).mem_nhds ⟨mem_univ _, hx⟩)

/-- The slope `α i / β i` of the `i`-th solid torus is in lowest terms. -/
theorem isCoprime (B : SeifertBlocks o α β a b) (i : Fin 3) : IsCoprime (α i) (β i) :=
  ⟨b i, -a i, by linarith [B.det i]⟩

/-- The blocks of a manifold give blocks of a diffeomorphic one. -/
def map {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) 1 M'] {o' : Manifold.Orientation (𝓡 3) M'} (B : SeifertBlocks o α β a b)
    (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') (hΦ : o.Preserves o' Φ) : SeifertBlocks o' α β a b where
  pants := Φ ∘ B.pants
  torus i := Φ ∘ B.torus i
  det := B.det
  contMDiffOn_pants := Φ.contMDiff.comp_contMDiffOn B.contMDiffOn_pants
  preservesAt_pants x hx := (hΦ _).comp (B.preservesAt_pants x hx)
    (Φ.contMDiff.mdifferentiableAt (by simp))
    ((B.contMDiffOn_pants.contMDiffAt
      ((isOpen_univ.prod isOpen_domain).mem_nhds hx)).mdifferentiableAt (by simp))
  pants_eq_iff φ φ' z z' hz hz' := by
    refine (Φ.injective.eq_iff).trans ?_
    exact B.pants_eq_iff φ φ' z z' hz hz'
  contMDiff_torus i := Φ.contMDiff.comp (B.contMDiff_torus i)
  preserves_torus i x := (hΦ _).comp (B.preserves_torus i x)
    (Φ.contMDiff.mdifferentiableAt (by simp))
    ((B.contMDiff_torus i).mdifferentiableAt (by simp))
  torus_eq_iff i j t t' w w' := by
    refine (Φ.injective.eq_iff).trans ?_
    exact B.torus_eq_iff i j t t' w w'
  torus_exp i t u θ := congrArg Φ (B.torus_exp i t u θ)
  torus_zero_ne i t φ z hz h := B.torus_zero_ne i t φ z hz (Φ.injective h)
  cover x := by
    rcases B.cover (Φ.symm x) with ⟨φ, z, hz, h⟩ | ⟨i, t, h⟩
    · exact Or.inl ⟨φ, z, hz, by simp [h]⟩
    · exact Or.inr ⟨i, t, by simp [h]⟩

/-- The real coordinate turned round. -/
theorem turn_apply (t : ℝ) (w : ℂ) : angleChange (-1) 0 0 1 (t, w) = (-t, w) := by
  rw [angleChange_apply]
  exact Prod.ext (by simp) (Complex.ext (by simp) (by simp))

/-- The real coordinate turned round reverses the standard orientation of `ℝ × ℂ`. -/
theorem preservesAt_turn (x : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (angleChange (-1) 0 0 1) x :=
  preservesAt_neg_angleChange (by norm_num) x

/-- Blocks of a manifold give blocks of the manifold with the opposite orientation, with the
slopes negated. -/
def reverse (B : SeifertBlocks o α β a b) : SeifertBlocks (-o) (-α) β a (-b) where
  pants := B.pants ∘ angleChange (-1) 0 0 1
  torus i := B.torus i ∘ angleChange (-1) 0 0 1
  det i := by
    simp only [Pi.neg_apply]
    linarith [B.det i]
  contMDiffOn_pants := by
    refine B.contMDiffOn_pants.comp (angleChange (-1) 0 0 1).contDiff.contMDiff.contMDiffOn ?_
    rintro ⟨φ, z⟩ ⟨-, hz⟩
    exact ⟨mem_univ _, by simpa [angleChange_apply] using hz⟩
  preservesAt_pants := by
    rintro ⟨φ, z⟩ ⟨-, hz⟩
    have hz' : angleChange (-1) 0 0 1 (φ, z) ∈ (univ : Set ℝ) ×ˢ domain :=
      ⟨mem_univ _, by simpa [angleChange_apply] using hz⟩
    exact (B.preservesAt_pants _ hz').neg_neg.comp (preservesAt_turn _)
      ((B.contMDiffOn_pants.contMDiffAt
        ((isOpen_univ.prod isOpen_domain).mem_nhds hz')).mdifferentiableAt (by simp))
      (angleChange (-1) 0 0 1).differentiableAt.mdifferentiableAt
  pants_eq_iff φ φ' z z' hz hz' := by
    simp only [comp_apply, turn_apply, B.pants_eq_iff _ _ _ _ hz hz']
    refine and_congr_right fun _ => ?_
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨-k, ?_⟩ <;> push_cast <;> linarith
  contMDiff_torus i :=
    (B.contMDiff_torus i).comp (angleChange (-1) 0 0 1).contDiff.contMDiff
  preserves_torus i x := (B.preserves_torus i _).neg_neg.comp (preservesAt_turn x)
    ((B.contMDiff_torus i).mdifferentiableAt (by simp))
    (angleChange (-1) 0 0 1).differentiableAt.mdifferentiableAt
  torus_eq_iff i j t t' w w' := by
    simp only [comp_apply, turn_apply, B.torus_eq_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨-k, ?_⟩ <;> push_cast <;> linarith
  torus_exp i t u θ := by
    simp only [comp_apply, turn_apply, B.torus_exp, Pi.neg_apply, Int.cast_neg]
    congr 2 <;> ring_nf
  torus_zero_ne i t φ z hz := by
    simp only [comp_apply, turn_apply]
    exact B.torus_zero_ne i _ _ z hz
  cover x := by
    rcases B.cover x with ⟨φ, z, hz, h⟩ | ⟨i, t, h⟩
    · exact Or.inl ⟨-φ, z, hz, by simp [turn_apply, h]⟩
    · exact Or.inr ⟨i, -t, by simp [turn_apply, h]⟩

end SeifertBlocks

end Manifold3
