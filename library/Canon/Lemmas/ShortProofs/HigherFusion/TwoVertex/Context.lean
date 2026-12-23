import Canon.Lemmas.ShortProofs.HigherFusion.WittStrings
import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Dual
import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Fusion
import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Transparent
import Canon.Lemmas.TensorCat.CentralizerFunctor

/-!
# A Morita context between inequivalent braided fusion categories

Over a field in which `2` is not zero the two-vertex model is a Morita context on two objects.
All endomorphisms of the unit of the vertex `1` are transparent, some of the unit of the vertex
`0` are not: `sVect` and `sVect` times the toric code are Witt equivalent and not equivalent.

## Main definitions

* `ShortProofs.HigherFusion.TwoVertex.wittContext`: the Morita context.

## Main results

* `ShortProofs.HigherFusion.TwoVertex.exists_wittContext_inequivalent`: the two ends of a Morita
  context need not be braided equivalent.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace ShortProofs.HigherFusion.TwoVertex

variable {k : Type u} [Field k]

variable (k) in
/-- The Morita context of the two-vertex model. -/
noncomputable def wittContext (h2 : (2 : k) ≠ 0) : WittContext.{u, u} k 1 :=
  InvertibleContext.toWittContext (X := centralCat k)
    { isFiniteSemisimple := fun _ _ x y => isFiniteSemisimple h2 x y
      hasAdjoints := fun f => hasAdjoints_gray f
      hasDuals := hasDuals
      isFusion := isFusion_endUnit h2
      mugerCenter_eq := fun i => ⟨superFun_full i, superFun_faithful i, mugerCenter_eq h2 i⟩
      detectedByUnit := detectedByUnit
      exists_not_isZero := exists_not_isZero } fun x => not_isZero x

theorem transparent_one (z : (gray k).EndUnit 1) : mugerCenter ((gray k).EndUnit 1) z :=
  mugerCenter_of_isPlain fun _ hs _ hd =>
    ⟨flux_eq_zero (i := 1) Nat.one_ne_zero z hs hd, fun h => absurd h Nat.one_ne_zero⟩

theorem not_transparent_oneArrow (h2 : (2 : k) ≠ 0) :
    ¬ mugerCenter ((gray k).EndUnit 0) (oneArrow k 1 0) := fun h => by
  have := (isPlain_of_mugerCenter h2 h [] (mem_states.2 rfl) [(oneLine 1 0).code PUnit.unit]
    ((oneLine 1 0).code_mem_basis PUnit.unit)).1
  exact one_ne_zero (((oneLine 1 0).flux_atom PUnit.unit).symm.trans this)

/-- Over a field in which `2` is not zero some Morita context on two objects has ends that are
not braided equivalent: at one every endomorphism of the unit is transparent, at the other not. -/
theorem exists_wittContext_inequivalent (h2 : (2 : k) ≠ 0) :
    ∃ X : WittContext.{u, u} k 1,
      (∀ z : X.1.toGrayCat.EndUnit 1, mugerCenter _ z) ∧
      (∃ z : X.1.toGrayCat.EndUnit 0, ¬ mugerCenter _ z) ∧
      ∀ F : X.1.toGrayCat.EndUnit 1 ⥤ X.1.toGrayCat.EndUnit 0,
        F.Braided → ¬ F.EssSurj := by
  refine ⟨wittContext k h2, transparent_one, ⟨oneArrow k 1 0, not_transparent_oneArrow h2⟩,
    fun F _ hF => not_transparent_oneArrow h2 ?_⟩
  let z : (gray k).EndUnit 0 := oneArrow k 1 0
  have hz : mugerCenter ((gray k).EndUnit 0) (F.obj (F.objPreimage z)) :=
    mugerCenter_map_of_essSurj F (transparent_one _)
  exact fun z' h' => Centralize.of_iso_left (F.objObjPreimageIso z) (hz z' h')

end ShortProofs.HigherFusion.TwoVertex
