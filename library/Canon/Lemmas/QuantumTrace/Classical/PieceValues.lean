import Canon.Lemmas.QuantumTrace.Classical.PieceLifts
import Canon.Lemmas.QuantumTrace.Classical.StateSum
import Canon.Lemmas.QuantumTrace.Classical.OneArc

/-!
# The value of the triangle trace on one piece of a cut curve

The classical limit of the quantum trace evaluates the face trace, at the parameter `1`, on the
vertical band over a closed curve which the triangulation cuts into pieces.  Face by face the
value is a triangle trace of a family of vertical bands over the arcs of the pieces in the
model triangle, and at the parameter `1` this is a product of the values of the single bands.
This file collects what that computation needs about one band and about the two maps involved:

* `Teichmuller.shearEval_one`, `Teichmuller.shearEval_mul`: at the parameter `1`, and for
  positive numbers on the edges, the evaluation of the Chekhov–Fock algebra is a homomorphism
  of rings;
* `Skein.triangleTrace_one`, `Skein.triangleTrace_mul`: the triangle trace is an
  antihomomorphism;
* `Skein.StatedTangle.isVerticalArc_ofParam_verticalBand`: one vertical band over a simple arc
  is a vertical arc between the points over its two ends;
* `Surface.IdealTriangulation.IsCutStructure.isSidePoint_cutArc_zero`, `isSidePoint_cutArc_one`:
  the arc of a piece of a cut curve starts and ends at the points of the two sides of the model
  triangle which the cut structure records.
-/

open scoped Manifold ContDiff
open Set Surface Skein

noncomputable section

universe u v w

namespace Teichmuller

variable {F : Type*} {E : Type*} [Fintype F] [Fintype E]

/-- The evaluation at numbers on the edges sends the unit of the Chekhov–Fock algebra to `1`. -/
theorem shearEval_one (w : ℂˣ) (side : F → Fin 3 → E) (x : E → ℝ) :
    shearEval w side x (1 : ChekhovFock ℂ w side) = 1 := by
  rw [← ChekhovFock.monomial_zero, shearEval_monomial]
  simp

/-- At the parameter `1`, where the Chekhov–Fock algebra is commutative, the evaluation at
positive numbers on the edges is multiplicative. -/
theorem shearEval_mul (side : F → Fin 3 → E) {x : E → ℝ} (hx : ∀ e, 0 < x e)
    (P Q : ChekhovFock ℂ (1 : ℂˣ) side) :
    shearEval 1 side x (P * Q) = shearEval 1 side x P * shearEval 1 side x Q := by
  have hz : ∀ e, ((Real.sqrt (x e) : ℝ) : ℂ) ≠ 0 := fun e => by
    exact_mod_cast (Real.sqrt_pos.2 (hx e)).ne'
  -- on two monomials
  have key : ∀ k l : E → ℤ, shearEval 1 side x
      (ChekhovFock.monomial 1 side k * ChekhovFock.monomial 1 side l) =
      shearEval 1 side x (ChekhovFock.monomial 1 side k) *
        shearEval 1 side x (ChekhovFock.monomial 1 side l) := by
    intro k l
    rw [ChekhovFock.monomial_mul_monomial, map_smul, shearEval_monomial, shearEval_monomial,
      shearEval_monomial, one_zpow, Units.val_one, one_smul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => zpow_add₀ (hz e) _ _
  -- both sides are linear in the second factor, then in the first
  have h1 : ∀ k : E → ℤ, shearEval 1 side x ∘ₗ
      LinearMap.mulLeft ℂ (ChekhovFock.monomial (R := ℂ) 1 side k) =
      shearEval 1 side x (ChekhovFock.monomial 1 side k) • shearEval 1 side x := fun k =>
    QuantumTorus.linearMap_ext fun l => by
      rw [← ChekhovFock.monomial_eq_e, LinearMap.comp_apply, LinearMap.mulLeft_apply, key,
        LinearMap.smul_apply, smul_eq_mul]
  have h2 : shearEval 1 side x ∘ₗ LinearMap.mulRight ℂ Q =
      shearEval 1 side x Q • shearEval 1 side x :=
    QuantumTorus.linearMap_ext fun k => by
      have := LinearMap.congr_fun (h1 k) Q
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
        smul_eq_mul] at this
      rw [← ChekhovFock.monomial_eq_e, LinearMap.comp_apply, LinearMap.mulRight_apply, this,
        LinearMap.smul_apply, smul_eq_mul, mul_comm]
  have := LinearMap.congr_fun h2 P
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, smul_eq_mul,
    mul_comm] at this
  exact this

end Teichmuller

namespace Skein

variable {R : Type*} [CommRing R]

/-- The triangle trace sends the empty tangle, the unit of the stated skein algebra of the
triangle, to the unit of the Chekhov–Fock algebra. -/
theorem triangleTrace_one (w : Rˣ)
    (ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R w⁻¹) :
    triangleTrace w ψ 1 = 1 := by
  simp [triangleTrace]

/-- The triangle trace reverses products. -/
theorem triangleTrace_mul (w : Rˣ)
    (ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R w⁻¹)
    (z z' : StatedSkein ModelTriangle.orientation.{u} R w⁻¹) :
    triangleTrace w ψ (z * z') = triangleTrace w ψ z' * triangleTrace w ψ z := by
  simp [triangleTrace]

/-- The index of the sign attached to an index is that index: `0` for the sign `+`, `1` for
the sign `-`. -/
theorem stateIndex_ite (i : Fin 2) : stateIndex (if i = 0 then 1 else -1) = i := by
  by_cases h : i = 0
  · rw [if_pos h, stateIndex_one, h]
  · rw [if_neg h, stateIndex_neg_one]
    exact (Fin.fin_two_eq_of_eq_zero_iff
      ⟨fun h' => absurd h' h, fun h' => absurd h' (by decide)⟩).symm

/-- **One vertical band over a simple arc is a vertical arc.**  The stated tangle of a single
vertical band of positive half-width over an arc which is simple on `[0, 1]` is a vertical arc
from the point over the start of the arc to the point over its end, with the two states. -/
theorem StatedTangle.isVerticalArc_ofParam_verticalBand {D : Type*} [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D] {α : ℝ → D} {h : ℝ → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hα : InjOn α (Icc 0 1)) {c : Fin 0 → ℝ × ℝ → D × ℝ}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary D) c (fun _ : Fin 1 => verticalBand α h ρ))
    (σ : Bool → ℤˣ) :
    (StatedTangle.ofParam hp (fun _ : Fin 1 => σ) : StatedSurfaceTangle (𝓡∂ 2) D).IsVerticalArc
      (α 0, h 0) (α 1, h 1) (σ false) (σ true) := by
  obtain rfl : c = fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
  refine ⟨verticalBand α h ρ, hp, ?_, fun t _ s _ => rfl, fun t _ s _ s' _ hss' => ?_,
    fun t ht t' ht' e => hα ht ht' e, ?_, ?_⟩
  · have : (fun (_ : Fin 1) (b : Bool) => bif b then σ true else σ false) = fun _ => σ := by
      funext _ b
      cases b <;> rfl
    rw [this]
    rfl
  · show h t + ρ * s < h t + ρ * s'
    nlinarith
  · simp [verticalBand]
  · simp [verticalBand]

end Skein

namespace Surface.IdealTriangulation.IsCutStructure

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type w}
  {lam : IdealTriangulation S F E}
  {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- The arc of the piece `j` starts at the point of the side `a j` of the model triangle with
the parameter of the lifted piece. -/
theorem isSidePoint_cutArc_zero (hc : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    ModelTriangle.triangulation.{u}.IsSidePoint () (a j) (y j (t j) (a j + 1))
      (cutArc.{u} t y j 0) := by
  obtain ⟨h, h1, -⟩ := hc.cutArc_eq.{u} (j := j) (τ := 0) ⟨le_rfl, zero_le_one⟩
  have h0 : t j + (0 : ℝ) * (t (j + 1) - t j) = t j := by ring
  refine ⟨⟨_, h⟩, ?_, ?_, h1.symm⟩
  · show y j (t j + 0 * (t (j + 1) - t j)) (a j + 2) = 0
    rw [h0]
    exact hc.start j
  · show y j (t j + 0 * (t (j + 1) - t j)) (a j + 1) = _
    rw [h0]

/-- The arc of the piece `j` ends at the point of the side `b j` of the model triangle with
the parameter of the lifted piece. -/
theorem isSidePoint_cutArc_one (hc : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    ModelTriangle.triangulation.{u}.IsSidePoint () (b j) (y j (t (j + 1)) (b j + 1))
      (cutArc.{u} t y j 1) := by
  obtain ⟨h, h1, -⟩ := hc.cutArc_eq.{u} (j := j) (τ := 1) ⟨zero_le_one, le_rfl⟩
  have h0 : t j + (1 : ℝ) * (t (j + 1) - t j) = t (j + 1) := by ring
  refine ⟨⟨_, h⟩, ?_, ?_, h1.symm⟩
  · show y j (t j + 1 * (t (j + 1) - t j)) (b j + 2) = 0
    rw [h0]
    exact hc.stop j
  · show y j (t j + 1 * (t (j + 1) - t j)) (b j + 1) = _
    rw [h0]

end Surface.IdealTriangulation.IsCutStructure
