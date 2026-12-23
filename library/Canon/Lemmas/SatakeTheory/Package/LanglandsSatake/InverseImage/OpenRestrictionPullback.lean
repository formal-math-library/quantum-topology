import Canon.Lemmas.ClassicalLanglands.DModule.OpenRestriction
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Maps of modules bijective on a basis

A map of sheaves of modules bijective on the sections over the members of a basis inside an open
is bijective on all the sections inside it.

## Main results

* `LanglandsSatake.bijective_app_of_basis`
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace SatakePackage.LanglandsSatake

/-- A map of modules bijective on the sections over the members of a basis inside `V` is bijective
on all sections inside `V`. -/
theorem bijective_app_of_basis {Y : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {A B : SheafOfModules.{u} R} (φ : A ⟶ B)
    (P : Opens Y → Prop) (hP : ∀ (W : Opens Y), ∀ x ∈ W, ∃ U, P U ∧ x ∈ U ∧ U ≤ W) {V : Opens Y}
    (hφ : ∀ U, P U → U ≤ V → Function.Bijective (φ.val.app (op U))) {W : Opens Y} (hW : W ≤ V) :
    Function.Bijective (φ.val.app (op W)) := by
  let FA := (SheafOfModules.toSheaf R).obj A
  let FB := (SheafOfModules.toSheaf R).obj B
  let J : Opens Y → Type u := fun W => {U : Opens Y // P U ∧ U ≤ W}
  have hcov : ∀ W : Opens Y, W ≤ ⨆ U : J W, U.1 := fun W x hx => by
    obtain ⟨U, hU, hxU, hUW⟩ := hP W x hx
    exact Opens.mem_iSup.2 ⟨⟨U, hU, hUW⟩, hxU⟩
  have nat : ∀ {U U' : Opens Y} (h : U' ≤ U) (m : A.val.obj (op U)),
      φ.val.app (op U') (A.val.map (homOfLE h).op m) =
        B.val.map (homOfLE h).op (φ.val.app (op U) m) :=
    fun h m => PresheafOfModules.naturality_apply φ.val (homOfLE h).op m
  have inj : ∀ {W : Opens Y}, W ≤ V → Function.Injective (φ.val.app (op W)) :=
    fun {W} hW a b hab => TopCat.Sheaf.eq_of_locally_eq' FA (fun U : J W => U.1) W
      (fun U => homOfLE U.2.2) (hcov W) a b fun U => (hφ U.1 U.2.1 (U.2.2.trans hW)).1
        ((nat U.2.2 a).trans ((congrArg (B.val.map (homOfLE U.2.2).op) hab).trans
          (nat U.2.2 b).symm))
  refine ⟨inj hW, fun n => ?_⟩
  have hs : ∀ U : J W, ∃ m, φ.val.app (op U.1) m = B.val.map (homOfLE U.2.2).op n := fun U =>
    (hφ U.1 U.2.1 (U.2.2.trans hW)).2 _
  choose s hs using hs
  obtain ⟨m, hm, -⟩ := TopCat.Sheaf.existsUnique_gluing' FA (fun U : J W => U.1) W
    (fun U => homOfLE U.2.2) (hcov W) s fun U U' => by
      refine inj (inf_le_left.trans (U.2.2.trans hW)) ?_
      refine (nat (inf_le_left : U.1 ⊓ U'.1 ≤ U.1) (s U)).trans ?_
      refine Eq.trans ?_ (nat (inf_le_right : U.1 ⊓ U'.1 ≤ U'.1) (s U')).symm
      rw [hs, hs]
      exact (SheafOfModules.res_res B _ _ _ _ n)
  exact ⟨m, TopCat.Sheaf.eq_of_locally_eq' FB (fun U : J W => U.1) W (fun U => homOfLE U.2.2)
      (hcov W) _ _
    fun U => (nat U.2.2 m).symm.trans ((congrArg (φ.val.app (op U.1)) (hm U)).trans (hs U))⟩

end SatakePackage.LanglandsSatake

end
