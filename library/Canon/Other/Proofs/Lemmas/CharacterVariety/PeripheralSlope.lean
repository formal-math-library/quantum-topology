import Canon.Other.Proofs.CharacterVariety.BoundaryClass
import Canon.Other.Proofs.CharacterVariety.CurveLift
import Canon.Other.Proofs.Lemmas.CharacterVariety.SmoothModelPoint
import Canon.Other.Proofs.Lemmas.CharacterVariety.TraceValuation
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Surface
import Canon.Other.Proofs.Manifold.SolidTorus

/-!
# The slope of regular trace at an ideal point

The traces on a peripheral torus group form a trace function with values in the function field
of the curve of characters. So when one of them has a pole at an ideal point, the peripheral
elements of regular trace are the powers of one primitive class.
-/

open scoped MatrixGroups

namespace Canon.CharacterVariety

/-- The trace identity `I_a I_b = I_{ab} + I_{ab⁻¹}` of the character variety. -/
theorem regularTraceFunction_mul_self {G : Type*} [Group G] (a b : G) :
    regularTraceFunction G a * regularTraceFunction G b =
      regularTraceFunction G (a * b) + regularTraceFunction G (a * b⁻¹) := by
  refine Subtype.ext (funext fun χ => ?_)
  obtain ⟨_, ρ, rfl⟩ := χ
  show (ρ a).1.trace * (ρ b).1.trace = (ρ (a * b)).1.trace + (ρ (a * b⁻¹)).1.trace
  rw [map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The trace function of the neutral element is the constant two. -/
theorem regularTraceFunction_one (G : Type*) [Group G] :
    regularTraceFunction G (1 : G) = 2 := by
  refine Subtype.ext (funext fun χ => ?_)
  obtain ⟨_, ρ, rfl⟩ := χ
  show (ρ 1).1.trace = 2
  simp

/-- The fundamental group of a space homeomorphic to the torus is free abelian of rank two. -/
theorem nonempty_fundamentalGroup_torus {X : Type*} [TopologicalSpace X] (h : X ≃ₜ Torus)
    (x : X) : Nonempty (FundamentalGroup X x ≃* Multiplicative (ℤ × ℤ)) := by
  let φ : FlatTorus.Space 2 ≃ₜ X := circleProdHomeomorph.trans h.symm
  have hp := (FiniteGauge.TorusCover.isQuotientCoveringMap_proj (d := 2)).homeomorph_comp φ
  obtain ⟨e, he⟩ := hp.surjective x
  have : SimplyConnectedSpace (FiniteGauge.TorusCover.Total 2) :=
    inferInstanceAs (SimplyConnectedSpace (Fin 2 → ℝ))
  exact ⟨((hp.fundamentalGroupEquiv ⟨e, he⟩).trans (MulEquiv.opOp _).symm).trans
    (LinearEquiv.piFinTwo ℤ fun _ => ℤ).toAddEquiv.toMultiplicative⟩

variable {T : Type*} [TopologicalSpace T] {x₀ : T} {G : Type*} [Group G]
  {P : Ideal (coordinateRing G)} [P.IsPrime] {x : ValuationSubring P.ResidueField}

/-- For a marking of a group by the fundamental group of a torus, when some trace of the torus has
a pole at an ideal point, the elements of regular trace are the powers of a single primitive
class, unique up to inversion. -/
theorem exists_primitive_isRegularAt (hT : Nonempty (T ≃ₜ Torus))
    (ι : FundamentalGroup T x₀ →* G) (hx : IsIdealPoint P x)
    (hpole : ∃ a, ¬ IsRegularAt P x (regularTraceFunction G (ι a))) :
    ∃ a : FundamentalGroup T x₀,
      IsPrimitiveClass a ∧
      IsRegularAt P x (regularTraceFunction G (ι a)) ∧
      (∀ b, IsPrimitiveClass b →
        IsRegularAt P x (regularTraceFunction G (ι b)) → b = a ∨ b = a⁻¹) ∧
      ∀ b, IsRegularAt P x (regularTraceFunction G (ι b)) → ∃ n : ℤ, a ^ n = b := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_torus hT.some x₀
  let : CommGroup (FundamentalGroup T x₀) :=
    { (inferInstance : Group (FundamentalGroup T x₀)) with
      mul_comm := fun a b => e.injective (by rw [map_mul, map_mul, mul_comm]) }
  have := hx.toIsSmoothModelPoint.isDiscreteValuationRing
  let t : FundamentalGroup T x₀ → P.ResidueField := fun a =>
    algebraMap _ P.ResidueField (regularTraceFunction G (ι a))
  have h1 : t 1 = 2 := by simp only [t, map_one, regularTraceFunction_one, map_ofNat]
  have hmul : ∀ a b, t a * t b = t (a * b) + t (a * b⁻¹) := fun a b => by
    simp only [t, map_mul, map_inv, ← map_add, ← regularTraceFunction_mul_self]
  obtain ⟨g, hg, hgx, hgen⟩ := exists_primitive_trace_mem t h1 hmul x e hpole
    fun a b ha hb => exists_pow_valuation_eq x ha hb
  refine ⟨g, hg, hgx, fun b hb hbx => ?_, hgen⟩
  obtain ⟨n, rfl⟩ := hgen b hbx
  rcases hb.2 g n rfl with rfl | rfl
  · exact .inl (zpow_one g)
  · exact .inr (zpow_neg_one g)

end Canon.CharacterVariety
