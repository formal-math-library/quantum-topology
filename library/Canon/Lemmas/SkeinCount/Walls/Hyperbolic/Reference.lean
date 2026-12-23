/-
Lemmas only: the bands along the boundary of a hyperbolic crossing curve.
-/
import Canon.Lemmas.SkeinCount.BoundaryTurn
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Chart
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Crossing

/-!
# Reference bands at a hyperbolic crossing

The boundary loops of the crossing curve are chosen so that in two windows they follow the two
branches at constant speed.  Along their lifts the vector field gives an immersed band, and there
is a band, exact in the windows, whose field is homotopic to it through transverse fields
(`SkeinsOnBranes.HyperbolicData.Reference`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Skein SkeinStructure.CrossingWindow Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

namespace Hyperbolic

/-- The branch on the strand `x = θ`, then that on `x = -θ`. -/
def branchOf : Fin 2 → Bool :=
  ![false, true]

/-- On the real axis the branches are, in the coordinates `(X, θ, h)`, the two lines at their
heights. -/
theorem realIncl_modelEquiv_line (g : ℝ) (w : Fin 2) (θ : ℝ) :
    hyperbolicBranches g (branchOf w) ((2 * θ : ℝ) : ℂ) =
      realIncl (modelEquiv (point (strandSign w * θ) θ (![0, g] w))) := by
  funext k
  fin_cases w <;> fin_cases k <;>
    simp [branchOf, hyperbolicBranches, realIncl, modelEquiv_apply, point, strandSign] <;> ring

end Hyperbolic

open Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

/-- Loops along the boundary of the crossing curve adapted to the two windows, their lifts with
the vector field, and a band exact in the windows with a homotopic field. -/
structure HyperbolicData.Reference (d : HyperbolicData S γ t₀ c) where
  /-- The number of loops. -/
  count : ℕ
  /-- The loops. -/
  loop : Fin count → ℝ → (S.curve c).carrier
  /-- The windows. -/
  wins : Windows count
  /-- The lifts of the loops. -/
  core : Fin count → ℝ → ℝ × ℂ
  /-- The lift of the vector field along the loops. -/
  field : Fin count → ℝ → ℝ × ℂ
  /-- The exact band. -/
  strip : Fin count → ℝ × ℝ → Circle × ℂ
  /-- The width of the exact band. -/
  width : ℝ
  isBoundaryLoops : IsBoundaryLoops loop
  loop_window : ∀ w (m : ℤ) θ, |θ| ≤ wins.half →
    loop (wins.idx w) (wins.pos w + wins.speed w * θ + m) =
      d.branch (branchOf w) ((2 * θ : ℝ) : ℂ)
  contDiff_core : ∀ k, ContDiff ℝ ∞ (core k)
  contDiff_field : ∀ k, ContDiff ℝ ∞ (field k)
  map_core : ∀ k θ, B.map (S.time (γ t₀)) (SolidTorus.cover (core k θ)) =
    (S.curve c).toFun (loop k θ)
  mfderiv_field : ∀ k θ, (show EuclideanSpace ℝ (Fin 1) × ℂ from
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (core k θ) (field k θ)) =
    B.vectorField (S.time (γ t₀)) (SolidTorus.cover (core k θ))
  isExactBand : IsExactBand ((𝓡 1).prod 𝓘(ℝ, ℂ)) (d.chart t₀) wins width strip
  strip_core : ∀ k θ, strip k (θ, 0) = SolidTorus.cover (core k θ)
  injective_homotopy : ∀ k θ, ∀ l ∈ Icc (0 : ℝ) 1, Function.Injective fun v : ℝ × ℝ =>
    (1 - l) • (show EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
          (fun p => SolidTorus.cover (SolidTorus.fieldLift (core k) (field k) p)) (θ, 0) v) +
      l • (show EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (strip k) (θ, 0) v)

namespace HyperbolicData.Reference

variable {d : HyperbolicData S γ t₀ c} (R : d.Reference)

/-- In a window the core follows the strand of the picture. -/
theorem cover_core_window (w : Fin 2) (m : ℤ) {θ : ℝ} (hθ : |θ| ≤ R.wins.half) :
    SolidTorus.cover (R.core (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ + m)) =
      d.chart t₀ (point (strandSign w * θ) θ 0) := by
  rw [← R.strip_core, R.isExactBand.exact w m θ 0 hθ, mul_zero, add_zero]

/-- The cores meet only at the double point. -/
theorem cover_core_eq {i j : Fin R.count} {x y : ℝ}
    (h : SolidTorus.cover (R.core i x) = SolidTorus.cover (R.core j y)) :
    (i = j ∧ ∃ k : ℤ, y = x + k) ∨
      ((∃ w, R.wins.idx w = i ∧ R.wins.coord w x = 0) ∧
        ∃ w, R.wins.idx w = j ∧ R.wins.coord w y = 0) := by
  have hu := congrArg (B.map (S.time (γ t₀))) h
  rw [R.map_core, R.map_core] at hu
  have hsep : ∀ {i' j' : Fin R.count} {x' y' : ℝ}, R.loop i' x' = R.loop j' y' →
      i' = j' ∧ ∃ k : ℤ, y' = x' + k := fun {i' j' x' y'} he => by
    obtain ⟨hij, m, hm⟩ := R.isBoundaryLoops.eq_iff he
    exact ⟨hij, -m, by push_cast; linarith⟩
  rcases (d.eq_iff _ _).1 hu with he | he
  · exact Or.inl (hsep he)
  · have hpt : ∀ {k : Fin R.count} {z : ℝ} (w : Fin 2),
        R.loop k z = d.branch (branchOf w) 0 → R.wins.idx w = k ∧ R.wins.coord w z = 0 := by
      intro k z w hz
      have h0 : |(0 : ℝ)| ≤ R.wins.half := by simpa using R.wins.half_pos.le
      have hw := R.loop_window w 0 0 h0
      rw [mul_zero, mul_zero, Complex.ofReal_zero] at hw
      obtain ⟨hk, m, hm⟩ := hsep (hw.trans hz.symm)
      refine ⟨hk, ?_⟩
      have hc := R.wins.coord_apply w m h0
      rw [mul_zero, add_zero] at hc
      rw [hm]
      simpa using hc
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨⟨0, hpt 0 h1⟩, ⟨1, hpt 1 h2⟩⟩
    · exact Or.inr ⟨⟨1, hpt 1 h1⟩, ⟨0, hpt 0 h2⟩⟩

/-- The period of a lift is a deck translation. -/
theorem core_add_one (k : Fin R.count) (θ : ℝ) :
    R.core k (θ + 1) - R.core k θ ∈ SolidTorus.deck := by
  refine (SolidTorus.isLatticeCover_cover.2.2.2 _ _).1 (B.injective_map (S.time (γ t₀)) ?_)
  rw [R.map_core, R.map_core, ((R.isBoundaryLoops.1 k).2 θ).1]

/-- The field is transverse to the cores. -/
theorem linearIndependent_field (k : Fin R.count) (θ : ℝ) :
    LinearIndependent ℝ ![deriv (R.core k) θ, R.field k θ] := by
  have h := R.injective_homotopy k θ 0 ⟨le_rfl, zero_le_one⟩
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have hD : fderiv ℝ (SolidTorus.fieldLift (R.core k) (R.field k)) (θ, 0) (a, b) = 0 := by
    rw [SolidTorus.fderiv_fieldLift (R.contDiff_core k) (R.contDiff_field k)]
    exact hab
  let D : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ)
    ((𝓡 1).prod 𝓘(ℝ, ℂ))
    (fun p => SolidTorus.cover (SolidTorus.fieldLift (R.core k) (R.field k) p)) (θ, 0)
  have hv : D (a, b) = D 0 := by
    rw [map_zero]
    refine (SolidTorus.mfderiv_cover_comp
      ((SolidTorus.contDiff_fieldLift (R.contDiff_core k) (R.contDiff_field k)).differentiable
        (by simp) _) _).trans ?_
    rw [hD]
    exact map_zero (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover
        (SolidTorus.fieldLift (R.core k) (R.field k) (θ, 0)))
  have e : ∀ x y : EuclideanSpace ℝ (Fin 1) × ℂ, (1 - (0 : ℝ)) • x + (0 : ℝ) • y = x :=
    fun x y => by simp
  have := h (a₁ := (a, b)) (a₂ := 0) ((e _ _).trans (hv.trans (e _ _).symm))
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end HyperbolicData.Reference

end SkeinsOnBranes

end
