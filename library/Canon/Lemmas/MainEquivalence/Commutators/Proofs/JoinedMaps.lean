import Canon.Lemmas.MainEquivalence.Commutators.Proofs.ColourCommutators

/-!
# Maps of colours that commute with a sheaf

A map of the images of two colours commutes with a sheaf if the two ways to join them give the same
map.  Then there is a map of pairs, with the given map at one position and the identity at the
other, that gives one map of the joins in both orders.

## Main results

* `SatakeTheory.MainEquivalence.IsCommutator.exists_joinedMaps`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  FactorisationOperad
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {r s n : ℕ} {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}} {Φ : 𝒴 ⥤ 𝒳}
  {hΦ : KeepsOperations P Q Φ} {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))} {φ : Fin (r + 1) → Fin (n + 1)}
  {ψ : Fin (s + 1) → Fin (n + 1)} [Preadditive (Q.Fiber (wholeObj.{u} n))]
  {h : AreJointlySurjective φ ψ}
  {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'}
  {d : (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A ⟶
    (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A'}

/-- **A map that commutes with a sheaf** gives one map of the joins in both orders. -/
theorem IsCommutator.exists_joinedMaps (hQ : HasTuples Q) (hκ : IsCommutator hΦ V h κ d)
    (hd : (colourImage R hΦ n).map d = 0) :
    ∃ (x x' : Q.Fiber (pairColours.{u + 1} r s)) (z z' : Q.Fiber (wholeObj.{u} n))
      (θ : Equiv.Perm (Fin 2) → (x.1 ⟶ z.1)) (θ' : Equiv.Perm (Fin 2) → (x'.1 ⟶ z'.1))
      (u : x ⟶ x') (v : z ⟶ z') (m₀ : x.1 ⟶ ((colourImage R hΦ r).obj A).1)
      (m₀' : x'.1 ⟶ ((colourImage R hΦ r).obj A').1) (m₁ : x.1 ⟶ ((colourImage R hΦ s).obj V).1)
      (m₁' : x'.1 ⟶ ((colourImage R hΦ s).obj V).1),
      (∀ o, Q.IsStronglyCocartesian (joinPair h o) (θ o)) ∧
      (∀ o, Q.IsStronglyCocartesian (joinPair h o) (θ' o)) ∧ (∀ o, u.1 ≫ θ' o = θ o ≫ v.1) ∧
      Q.IsStronglyCocartesian (positionMap (pairColours r s) (0 : Fin 2)) m₀ ∧
      Q.IsStronglyCocartesian (positionMap (pairColours r s) (0 : Fin 2)) m₀' ∧
      Q.IsStronglyCocartesian (positionMap (pairColours r s) (1 : Fin 2)) m₁ ∧
      Q.IsStronglyCocartesian (positionMap (pairColours r s) (1 : Fin 2)) m₁' ∧
      u.1 ≫ m₀' = m₀ ≫ κ.1 ∧ u.1 ≫ m₁' = m₁ := by
  obtain ⟨E, E', f, g, ⟨u, hu, hf⟩, ⟨u', hu', hg⟩, h₀⟩ := hκ
  let I := E.image hΦ h
  let I' := E'.image hΦ h
  obtain rfl : f = g := sub_eq_zero.1 (h₀.symm.trans hd)
  obtain rfl : u = u' := ((I 1).existsUnique_isTupleMap hQ (I' 1) κ).unique hu hu'
  have h₁ : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨⟨_, (I 1).obj_tuple⟩, ⟨_, (I' 1).obj_tuple⟩, _, _, fun o => (I o).arrow,
    fun o => (I' o).arrow, ⟨u, hu.1⟩, f, (I 1).member, (I' 1).member, Φ.map E.snd, Φ.map E'.snd,
    fun o => (I o).isStronglyCocartesian_arrow, fun o => (I' o).isStronglyCocartesian_arrow,
    fun o => ?_, (I 1).isStronglyCocartesian_member, (I' 1).isStronglyCocartesian_member,
    (I 1).isStronglyCocartesian_others (1 : Fin 2) h₁,
    (I' 1).isStronglyCocartesian_others (1 : Fin 2) h₁, hu.2.1, hu.2.2 (1 : Fin 2) h₁⟩
  obtain rfl | rfl : o = Equiv.swap 0 1 ∨ o = Equiv.refl _ := by
    revert o
    decide
  exacts [hf.symm, hg.symm]

end SatakeTheory.MainEquivalence
