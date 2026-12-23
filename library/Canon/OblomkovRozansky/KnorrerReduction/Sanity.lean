import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ClosureBridge
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.KnorrerPair
import Canon.OblomkovRozansky.ClosureRestriction.Sanity

/-!
# Tests of the Knörrer reduction

* For `GL₂` the potential of `𝒳_2` is `x̃₁ y₁ - x̃₂ y₂`, and the reduction removes the first
  product: it carries `[x̃₁, y₁] ⊗ [-y₂, x̃₂]` to `[-y₂, x̃₂]`, with the same action of the group.
* In every rank the unit of convolution gives a cycle of known weight over the points with `g = 1`.
* Homotopic maps have homotopic reductions.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky
open OblomkovRozansky.PairFactorization (pairRep pairRep_apply pairMap_apply)
open scoped TensorProduct

namespace FurtherTheory.KnorrerReductionSanity

open KnorrerPair

/-- For `GL₂` the reduction of `[x̃₁, y₁] ⊗ [-y₂, x̃₂]` is `[-y₂, x̃₂]`, with an even generator that
the group fixes. -/
theorem reduction_tensorPair :
    Nonempty ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj
        ((knorrerReduction 2).obj tensorPair) ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj reducedPair) ∧
    (∀ (r : (reducedSpace 2).Point) (q : ℂ × ℂ), reducedPair.diff ∅ r q =
      (-r.Y 0 1 * q.2, ((r.g⁻¹).val * r.X * r.g.val) 1 0 * q.1)) ∧
    (∀ q : ℂ × ℂ, reducedPair.sign q = (q.1, -q.2)) ∧
    ∀ h, reducedPair.rep h ((1, 0) : ℂ × ℂ) = ((1, 0) : ℂ × ℂ) := by
  refine ⟨nonempty_iso, reducedPair_diff, fun q => rfl, fun h => ?_⟩
  show pairRep _ h (1, 0) = _
  rw [pairRep_apply]
  simp

/-- The differential of the reduction of `[x̃₁, y₁] ⊗ [-y₂, x̃₂]` over a point and a matrix `A` in
the fibre. -/
theorem reduction_diff (r : (reducedSpace 2).Point) (A : strictUpper 2)
    (u : fibreMaps 2 tensorPair.carrier) (p q : ℂ × ℂ) (h : u.1 A = p ⊗ₜ[ℂ] q) :
    (((knorrerReduction 2).obj tensorPair).diff ∅ r u : fibreMaps 2 tensorPair.carrier).1 A =
      ((0, A.1 0 1 * p.1) : ℂ × ℂ) ⊗ₜ[ℂ] q + ((p.1, -p.2) : ℂ × ℂ) ⊗ₜ[ℂ]
        ((-r.Y 0 1 * q.2, ((r.g⁻¹).val * r.X * r.g.val) 1 0 * q.1) : ℂ × ℂ) := by
  have hX : PairFactorization.lowerEntry 0 (slicePoint r A) = 0 := by
    have : r.X 1 0 = 0 := r.upper (by decide)
    simpa [PairFactorization.lowerEntry, slicePoint] using this
  have e := tensorPair_diff (slicePoint r A) p q
  rw [hX, pairMap_apply, zero_mul] at e
  exact (congrArg (tensorPair.diff ∅ (slicePoint r A)) h).trans e

/-- In every rank the product of all generators of the unit of convolution is, as a constant map
from the fibre, an even class fixed by the torus of the diagonal `B`, and a cycle where `g = 1`. -/
theorem unit_class {n : ℕ} {U : MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) :
    ∃ u : ((knorrerReduction n).obj U).carrier, u ≠ 0 ∧ ((knorrerReduction n).obj U).sign u = u ∧
      (∀ (t : Fin n → ℂˣ) (l m : ℂˣ),
        ((knorrerReduction n).obj U).rep (strongIncl Unit n 2 ((), fun _ => t, l, m)) u =
          ((l⁻¹ ^ (n * (n - 1)) : ℂˣ) : ℂ) • u) ∧
      ∀ r : (reducedSpace n).Point, r.g = 1 → ((knorrerReduction n).obj U).diff ∅ r u = 0 := by
  obtain ⟨w, hw, hs, hr, hd⟩ := ClosureRestrictionSanity.unit_top_generator hU
  have hn : 2 * lowerCount n = n * (n - 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  let u : fibreMaps n U.carrier := ⟨fun _ => w, const_mem_regularMaps w⟩
  refine ⟨u, fun h => hw (congrFun (congrArg Subtype.val h) (0 : strictUpper n)), ?_,
    fun t l m => ?_, fun r hg => ?_⟩ <;> refine Subtype.ext (funext fun A => ?_)
  · exact (sign_closedReduction U u A).trans hs
  · rw [← hn]
    exact (rep_closedReduction U (strongIncl Unit n 1 ((), fun _ => t, l, m)) u A).trans (hr _)
  · let p : FreeTriple n := ⟨r.X, r.Y, 0, r.upper, r.strictlyUpper⟩
    have hp : r = unitPoint p := ReducedPoint.ext rfl hg rfl
    have h := LinearMap.congr_fun (ClosureRestrictionSanity.differential_value U (p, A)) w
    rw [hp]
    show U.diff ∅ (slicePoint (unitPoint p) A) w = 0
    exact (congrArg (fun z => U.diff ∅ z w) (slicePoint_unitPoint p A)).trans
      (h.symm.trans (hd (p, A)))

/-- Homotopic maps have homotopic reductions. -/
theorem homotopic_map {n : ℕ}
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)} {f g : X ⟶ Y}
    (h : EquivariantFactorization.homotopic f g) :
    EquivariantFactorization.homotopic ((knorrerReduction n).map f) ((knorrerReduction n).map g) :=
  homotopic_knorrerReduction h

end FurtherTheory.KnorrerReductionSanity

end
