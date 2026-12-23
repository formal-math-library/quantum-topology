import Canon.Lemmas.Supergeometry.BumpFunctions
import Canon.Lemmas.Supergeometry.Line.CliffordDuality
import Canon.Lemmas.Supergeometry.Line.ConstantPowers
import Canon.Lemmas.Supergeometry.Line.DualityProduct
import Canon.Lemmas.Supergeometry.Line.EvaluationTheory
import Canon.Lemmas.Supergeometry.Line.FermionAlongIso

/-!
# Powers of the twist of free fermions

## Main definitions

* `Supermanifold.FermionicPowers.ofFlat`: the twists of the Fock spaces of copies of bordisms are
  the powers of the one of degree `-1`, if that is the fermionic twist.

## Main results

* `Supermanifold.FermionicPowers.isPower_flatCliffordTwist`: the twist of `n` copies is the `n`-th
  tensor power of that of one copy.
* `Supermanifold.FermionicPowers.exists_isProduct_isEquivalence`: the twists of degrees `1` and
  `-1` are dual to each other.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold

open LineBordism LineBordism.Over

theorem flatCliffordTwist_one_ne_zero (n : ℤ) {S : Supermanifold.{0}} (Y : LineObject S)
    (s : S.space) : (flatCliffordTwist n).one Y s ≠ 0 := fun h => by
  have := ((Y.refl.pieces s).copies n).pieces.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : Y.refl.Fock n s)
  exact hx ((one_fock n s x).symm.trans ((congrArg (Y.refl.isGluing_reflRight.fock n s · x) h).trans
    (LinearMap.map_zero₂ _ x)))

/-- The linear maps between two locally constant families are determined by their values on all
sections. -/
theorem LocalSystem.injective_evaluation {S : Supermanifold.{0}} (F G : LocalSystem S.space)
    (U : Opens S.space) : Function.Injective ((evaluation F G).onSections.app U) := fun x y h => by
  refine (existsUnique_evaluation F G (evaluation F G).onSections y).unique (fun W hW e => ?_)
    fun W hW e => rfl
  refine G.sheaf.ext_near fun t ht => ?_
  obtain ⟨z, V, hV, ht', hz⟩ := F.sheaf.exists_restrict_eq hW ht e
  refine ⟨V, hV, ht', ?_⟩
  have key (x : (hom F G).sheaf.sections U) : G.sheaf.restrict hV
      ((evaluation F G).onSections.app W ((hom F G).sheaf.restrict hW x) e) =
        G.sheaf.restrict (hV.trans hW) ((evaluation F G).onSections.app U x z) := by
    rw [← ModuleSheaf.Bilinear.natural, ← ModuleSheaf.Bilinear.natural, hz,
      ModuleSheaf.restrict_restrict]
  rw [key, key, h]

namespace FermionicPowers

theorem isPower_flatCliffordTwist (ε : ℤ) : ∀ (n : ℕ) {c : ℤ}, c = n * ε →
    IsPower ((flatCliffordTwist ε).toLineTwist _ _) n ((flatCliffordTwist c).toLineTwist _ _)
  | 0, c, h => by
    obtain rfl : c = 0 := by simpa using h
    exact isConstant_flatCliffordTwist
  | n + 1, c, h => by
    obtain rfl : c = n * ε + ε := by rw [h]; push_cast; ring
    refine ⟨_, isPower_flatCliffordTwist ε n rfl, isProduct_iff.2 ⟨cliffordProduct
      (Fock.isSplit_add ?_)⟩⟩
    rw [mul_assoc]
    exact mul_nonneg n.cast_nonneg (mul_self_nonneg ε)

/-- The twist of endomorphisms is equivalent to the constant one. -/
theorem isEquivalence_evaluation (T : FlatTwist.{0})
    (h : ∀ {S : Supermanifold.{0}} (Y : LineObject S) s, T.one Y s ≠ 0) :
    IsEquivalence ((T.evaluation h).theory
      (.const ⟨⟩ : C^∞⟮𝓘(ℝ, PUnit.{1}), PUnit.{1}; 𝓘(ℝ, PUnit.{1}), PUnit.{1}⟯)) :=
  fun {S A₀ A₁} B U => ⟨LocalSystem.injective_evaluation (T.obj A₀.1.refl) (T.obj A₁.1.refl) U,
    fun b v => by
      obtain ⟨L, hL, -⟩ := LocalSystem.existsUnique_operator (T.obj A₀.1.refl) (T.obj A₁.1.refl) b
      exact ⟨L.app U v, LinearMap.ext fun e => hL U v e⟩⟩

theorem exists_isProduct_isEquivalence : ∃ P, IsProduct ((flatCliffordTwist 1).toLineTwist _ _)
    ((flatCliffordTwist (-1)).toLineTwist _ _) P ∧
      ∃ Φ : LineFieldTheory P 𝓘(ℝ, PUnit.{1}) PUnit.{1}, IsEquivalence Φ :=
  ⟨_, isProduct_iff.2 ⟨(flatCliffordDuality 1).product (flatCliffordTwist_one_ne_zero (-1))⟩,
    _, isEquivalence_evaluation _ (flatCliffordTwist_one_ne_zero (-1))⟩

/-- The powers of the fermionic twist are the twists of the Fock spaces of copies of bordisms. -/
def ofFlat (F : Fermion ((flatCliffordTwist (-1)).toLineTwist _ _)) : FermionicPowers.{0} where
  twist n := (flatCliffordTwist n).toLineTwist _ _
  isFermionic := ⟨F⟩
  isPower_neg n := isPower_flatCliffordTwist (-1) n (by ring)
  isPower n := isPower_flatCliffordTwist 1 n (by ring)
  exists_isEquivalence := exists_isProduct_isEquivalence

end FermionicPowers

end Supermanifold

end
