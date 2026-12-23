import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairSigns
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootedPairs

/-!
# Crystals on pairs on which the sign of the first root is trivial

A crystal on pairs of points with a square root at the first one is the inverse image of a crystal
on the pairs without the root if the change of sign of the root is trivial on it.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_mapFirst_of_sign`: pairs of points.
* `SatakeTheory.MainEquivalence.exists_iso_mapFirst`: pairs of bundles that agree on a part.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands DerivedGeometry
open DerivedGeometry.ClassicalPrestack InfinityCat.Operators
open LanglandsTheory LanglandsSpectral LanglandsStatement MainEquivalence
open DerivedGeometry.Prestack (qcohHo sheafPullback sheafPullback_comp)

namespace SatakeTheory.MainEquivalence

section Pairs

variable {k : Type u} [Field k] [CharZero k] {Y B T₂ : ClassicalPrestack k} {L : StackLine Y}
  {τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  [SSet.Quasicategory
    (Prestack.QCoh (fiberProduct ((squareRootGerbeProj L).comp τ) τ₂).deRham : SSet.{u + 1})]

/-- **Crystals on pairs with a root** on which the change `σ` of its sign is trivial come from pairs
without the root. -/
theorem exists_iso_mapFirst_of_sign
    (h : ∀ a : (fiberProduct τ τ₂).obj, IsReduced ((fiberProduct τ τ₂).p.obj a) →
      ∃ x : (fiberProduct τ τ₂).obj, Algebra.FiniteType k ((fiberProduct τ τ₂).p.obj x) ∧
        Nonempty (x ⟶ a))
    {σ : (fiberProduct ((squareRootGerbeProj L).comp τ) τ₂).baseCenter}
    (hσ : ∀ P, (gerbeToPairs L τ τ₂).map ((gerbeCentre (pairLine L τ τ₂)).1.app P) =
      σ.1.app ((gerbeToPairs L τ τ₂).obj P))
    {M : qcohHo.obj (op (fiberProduct ((squareRootGerbeProj L).comp τ) τ₂).deRham)}
    (hM : ((fiberProduct ((squareRootGerbeProj L).comp τ) τ₂).hoCentre σ).app M = 𝟙 M) :
    ∃ N, Nonempty (M ≅
      (sheafPullback (deRhamMap (mapFirst (squareRootGerbeProj L) τ τ₂))).obj N) := by
  let F := deRhamMap (gerbeToPairs L τ τ₂)
  let F' := deRhamMap (pairsToGerbe L τ τ₂)
  have := Prestack.quasicategory_qcoh (squareRootGerbe (pairLine L τ τ₂)).deRham
  have h₁ : ((squareRootGerbe (pairLine L τ τ₂)).hoCentre (gerbeCentre _)).app
      ((sheafPullback F).obj M) = 𝟙 _ := by
    rw [← sheafPullback_map_hoCentre_app _ (gerbeCentre _) σ hσ M, hM]
    exact CategoryTheory.Functor.map_id _ _
  have h₂ (x : (fiberProduct τ τ₂).obj) (hx : IsReduced ((fiberProduct τ τ₂).p.obj x)) :
      ∃ v : (fiberProduct τ τ₂).obj, Nonempty (v ⟶ x) ∧
        Algebra.FiniteType k ((fiberProduct τ τ₂).p.obj v) ∧
          IsReduced ((fiberProduct τ τ₂).p.obj v) := by
    obtain ⟨a, ha, ⟨φ⟩⟩ := h x hx
    obtain ⟨b, ψ, -, hb, hi, -⟩ := ReducedPoints.exists_injective_factor _ φ
    exact ⟨b, ⟨ψ⟩, hb, isReduced_of_injective _ hi⟩
  obtain ⟨N, η, hη, -⟩ := (isUniversallyLeftAdjointable_deRhamMap_squareRootGerbeProj _
    h₂).exists_isKeptUniversal (isEquivalence_toAnimated k) ((sheafPullback F).obj M)
  have := isIso_of_isUniversalArrowTo_squareRootGerbeProj h₂ h₁ hη
  have e₀ : F' ≫ F = 𝟙 _ := deRhamMap_based_id _
  have e : sheafPullback F ⋙ sheafPullback F' = 𝟭 _ := by
    rw [← sheafPullback_comp, e₀, sheafPullback, op_id, qcohHo.map_id]
    rfl
  exact ⟨N, ⟨eqToIso (Functor.congr_obj e M).symm ≪≫ (sheafPullback F').mapIso (asIso η) ≪≫
    eqToIso (Functor.congr_obj (sheafPullback_comp F' _) N).symm⟩⟩

end Pairs

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H]
  [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} [CharZero k]

/-- **Crystals on pairs of bundles with roots** that agree on a part come from pairs without the
root of the first bundle if the change of its sign is trivial. -/
theorem exists_iso_mapFirst
    (h : ∀ a : (fiberProduct (restrictBundles p (hopfGroup k H) v) (restrictRoots L p v)).obj,
      IsReduced ((fiberProduct _ _).p.obj a) → ∃ x : (fiberProduct (restrictBundles p _ v)
        (restrictRoots L p v)).obj, Algebra.FiniteType k ((fiberProduct _ _).p.obj x) ∧
          Nonempty (x ⟶ a))
    {M : Prestack.qcohHo.obj (op (rootedPairsOff L p v).deRham)}
    (hM : have := Prestack.quasicategory_qcoh (rootedPairsOff L p v).deRham;
      ((rootedPairsOff L p v).hoCentre (pairSign L p v)).app M = 𝟙 M) :
    ∃ N, Nonempty ((toSheafColours _).obj M ≅ (colourPullback (deRhamMap
      (mapFirst (squareRootGerbeProj (lineOver L S)) (restrictBundles p _ v)
        (restrictRoots L p v)))).obj N) := by
  have := Prestack.quasicategory_qcoh (rootedPairsOff L p v).deRham
  obtain ⟨N, ⟨i⟩⟩ := exists_iso_mapFirst_of_sign h (σ := pairSign L p v) (fun _ => rfl) hM
  exact ⟨(toSheafColours _).obj N, ⟨(toSheafColours _).mapIso i ≪≫
    ((underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)).app N).symm⟩⟩

end SatakeTheory.MainEquivalence

end
