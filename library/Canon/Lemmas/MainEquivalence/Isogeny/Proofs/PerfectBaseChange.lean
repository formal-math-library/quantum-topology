import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.PerfectStacks
import Canon.Lemmas.MainEquivalence.Isogeny.EquivalentSquares
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartBaseChange

/-!
# Base change for maps of perfect stacks, on homotopy categories

Let `f : X ⟶ Y` be a map of perfect Artin stacks.  Direct images along `f` go to direct images
along the projections of the fibre products with prestacks over `Y`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main result

* `SatakeTheory.MainEquivalence.exists_keepsCounits_fibreProduct`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Base change** of sheaves for a map of perfect Artin stacks. -/
theorem exists_keepsCounits_fibreProduct {X Y Y' : Prestack k} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y) :
    ∃ θ : sheafPullback f ⋙ sheafPullback (fibreProduct.snd g f) ≅
      sheafPullback g ⋙ sheafPullback (fibreProduct.fst g f), ∀ V, KeepsCounits θ V := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : SSet.InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  let p := pathReplacement.proj f
  let i := pathReplacement.incl f
  let q : pathReplacement f ⟶ X := fibreProduct.snd (𝟙 Y) f
  let t : fibreProduct g f ⟶ pathReplacement f := fibreProduct.toPathReplacement g f
  have : (sheafPullback q).IsEquivalence :=
    InfinityCat.isEquivalence_hoFunctor_map (pathReplacement.isEquivalence_underlyingPullback_snd f)
  have hi : sheafPullback q ⋙ sheafPullback i = 𝟭 _ := (sheafPullback_comp i q).symm.trans
    ((congrArg sheafPullback (pathReplacement.incl_snd f)).trans (sheafPullback_id X))
  have hg : sheafPullback p ⋙ sheafPullback t =
      sheafPullback g ⋙ sheafPullback (fibreProduct.fst g f) :=
    sheafPullback_square (fibreProduct.toPathReplacement_proj g f)
  have hf : sheafPullback p ⋙ sheafPullback i = sheafPullback f :=
    (sheafPullback_comp i p).symm.trans (congrArg sheafPullback (pathReplacement.incl_proj f))
  have ht : sheafPullback q ⋙ sheafPullback t = sheafPullback (fibreProduct.snd g f) :=
    (sheafPullback_comp t q).symm.trans
      (congrArg sheafPullback (fibreProduct.toPathReplacement_comp_snd g f))
  rw [← hf, ← ht]
  refine exists_keepsCounits_comp (eqToIso hi) (θ := eqToIso hg) fun N => ?_
  obtain ⟨M, ε, h₁, h₂⟩ := exists_couniversal_of_leftFibration
    (pathReplacement.leftFibrations_points f)
    (hasPointwisePushforward_pathReplacement_proj hm f hX hY)
    (isPullback_dgPoints_toPathReplacement g f) (fibreProduct.toPathReplacement_proj g f) N
  refine keepsCouniversal_of_one (ε := ε) h₁ fun N' => ?_
  have e : (eqToIso hg).inv.app M = eqToHom (Functor.congr_obj hg M).symm := by
    rw [eqToIso.inv, eqToHom_app]
  rw [e]
  exact h₂ N'

end SatakeTheory.MainEquivalence
