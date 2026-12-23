import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.CubeModules
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.VertexFunctors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.GroupsCube
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LociFunctions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.OpenFunctions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.WeilNumbers
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Weights below the degree

The groups of maps on the open part of the linear stack of a braid word have no weights below the
degree. So the part of such a weight is a cube of zero modules, and has no homology.

## Main results

* `WebsterWilliamson.subsingleton_groupsCube_open`: the parts of weights below the degree.
* `StatementNotions.WebsterWilliamson.Edge.subsingleton_cubeHomology`: a cube of zero modules.
-/

universe v u

open CategoryTheory DerivedCategory

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

/-- A cube of zero modules has no homology. -/
theorem subsingleton_cubeHomology {K : Type u} [CommRing K] {m : ℕ}
    {G : Finset (Fin m) ⥤ ModuleCat.{v} K} (h : ∀ T, Subsingleton (G.obj T)) (c : ℤ) :
    Subsingleton (CubeHomology (G := fun T ↦ G.obj T) (edgeMap G) c) :=
  inferInstance

end StatementNotions.WebsterWilliamson.Edge

namespace WebsterWilliamson

/-- Fields of characteristic zero are torsion-free over the `ℓ`-adic integers. -/
theorem isTorsionFree_padicInt (K : Type*) [Field K] [CharZero K] (ℓ : ℕ) [Fact ℓ.Prime]
    [Algebra ℤ_[ℓ] K] : Module.IsTorsionFree ℤ_[ℓ] K := by
  have : FaithfulSMul ℤ_[ℓ] K := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).2
      ((injective_iff_map_eq_zero _).2 fun x hx ↦ ?_)
    by_contra h
    rw [PadicInt.unitCoeff_spec h, map_mul, map_pow, map_natCast] at hx
    exact mul_ne_zero ((PadicInt.unitCoeff h).isUnit.map (algebraMap ℤ_[ℓ] K)).ne_zero
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)) hx
  infer_instance

open QuotientStack StatementNotions.WebsterWilliamson.Edge

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [Algebra ℤ_[ℓ] K]
  [CharZero K] {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {χ : Coordinate w → Fin (w.length + 1) × Fin n → ℤ}
  {L : Finset (Fin w.length) ⥤
    DerivedCategory (Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ]))}
  (ht : ∀ J I a (x : Maps ℤ_[ℓ] K
      ((regularFunctor F ℓ (linearStack.coordinate χ ∅ k)).obj J) (L.obj I) a),
    Maps.map ((regularFrobenius F ℓ (linearStack.coordinate χ ∅ k)).app J) (𝟙 _) a x =
      degreeScalar K (Nat.card k) a • x)

include ht in
/-- The groups on the open part of the linear stack have no weights below the degree. -/
theorem subsingleton_groupsCube_open {s v : ℤ} (hv : v < s) (T : Finset (Fin w.length)) :
    Subsingleton ((groupsCube (R := ℤ_[ℓ]) (openFrobenius χ) L (supportFunctor w)
      (restrictionFunctor w) (weilNumbers K k v) s).obj T) :=
  have := isTorsionFree_padicInt K ℓ
  Submodule.subsingleton_iff_eq_bot.2
    (spectralPart_open_eq_bot (fun J _ ↦ exactAt_lociComplex _ J) ht _ _ hv)

end WebsterWilliamson
