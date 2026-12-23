import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.HomCongr

/-!
# Functors that are jointly bijective on maps

Let maps between two values be families of maps, read by a family of functors.  This can be seen on
equivalent categories.  If the functors are the restrictions to the sheets of a Galois cover, and
base change makes maps into an object the same as maps over the cover, then maps into this object
are families, read by one map and its translates under the group.

## Main results

* `CategoryTheory.Functor.bijective_map_of_squares`
* `CategoryTheory.bijective_family_of_baseChange`
-/

namespace CategoryTheory

/-- Functors are jointly bijective on maps if they are so on equivalent categories. -/
theorem Functor.bijective_map_of_squares {C C' D D' Γ : Type*} [Category* C] [Category* C']
    [Category* D] [Category* D'] {U U' : C ⥤ D} {V : C' ⥤ D'} {I : Γ → D ⥤ C} {E : Γ → D' ⥤ C'}
    {F : C' ⥤ C} [F.IsEquivalence] {G : D' ⥤ D} [G.Full] [G.Faithful] (α : F ⋙ U ≅ V ⋙ G)
    (α' : F ⋙ U' ≅ V ⋙ G) (β : ∀ γ, G ⋙ I γ ≅ E γ ⋙ F)
    (h : ∀ M N, Function.Bijective fun (f : V.obj M ⟶ V.obj N) γ => (E γ).map f) (M N : C) :
    Function.Bijective fun (f : U.obj M ⟶ U'.obj N) γ => (I γ).map f := by
  let a : U.obj M ≅ G.obj (V.obj (F.objPreimage M)) :=
    U.mapIso (F.objObjPreimageIso M).symm ≪≫ α.app _
  let b : U'.obj N ≅ G.obj (V.obj (F.objPreimage N)) :=
    U'.mapIso (F.objObjPreimageIso N).symm ≪≫ α'.app _
  let s := (FullyFaithful.ofFullyFaithful G).homEquiv.trans (a.symm.homCongr b.symm)
  let t := Equiv.piCongrRight fun γ => (FullyFaithful.ofFullyFaithful F).homEquiv.trans
    ((((I γ).mapIso a ≪≫ (β γ).app _).symm.homCongr ((I γ).mapIso b ≪≫ (β γ).app _).symm))
  refine (Function.Bijective.of_comp_iff _ s.bijective).1 ?_
  refine Eq.mp (congrArg Function.Bijective (funext fun f => funext fun γ => ?_))
    (t.bijective.comp (h (F.objPreimage M) (F.objPreimage N)))
  have h := (β γ).hom.naturality f
  dsimp at h
  simp [s, t, FullyFaithful.homEquiv, ← reassoc_of% h]

variable {H A B W Γ : Type*} [Category* H] [Category* A] [Category* B] [Category* W] [Group Γ]

/-- **Maps into the restriction of a direct image along a Galois cover** are families of maps: let
`Q` and `S` be restrictions, let `ε : Q b ⟶ Z` give all maps into `S (Q b)` over the cover by base
change, and let maps over the cover be families on its sheets.  Then maps into `S (Q b)` are
families, read by `ε` and its translates under the action `t` on `b`. -/
theorem bijective_family_of_baseChange {Q : H ⥤ A} {S : A ⥤ B} {J J' : B ⥤ W} {I : Γ → W ⥤ B}
    {U : Γ → A ⥤ A} {R : H ⥤ B} {N : A ⥤ W} (hR : Q ⋙ S = R) (hN : S ⋙ J' = N)
    (h₁ : ∀ γ, J ⋙ I γ = 𝟭 B) (h₂ : ∀ γ, S ⋙ J' ⋙ I γ = U γ ⋙ S) (ν : ∀ γ, 𝟭 A ≅ U γ) {b : H}
    {t : Γ → (b ⟶ b)} (ht : ∀ γ, t γ ≫ t γ⁻¹ = 𝟙 b)
    (hν : ∀ γ, ∃ p, (ν γ).hom.app (Q.obj b) = Q.map (t γ) ≫ eqToHom p) {Z : A} {V : B}
    (hΦ : Function.Bijective fun (f : J.obj V ⟶ J'.obj (S.obj Z)) γ => (I γ).map f)
    (ε : Q.obj b ⟶ Z) {q : J.obj (R.obj b) = N.obj (Q.obj b)}
    (hbc : Function.Bijective fun φ : V ⟶ R.obj b => J.map φ ≫ eqToHom q ≫ N.map ε) :
    Function.Bijective fun (h : V ⟶ S.obj (Q.obj b)) γ => h ≫ S.map (Q.map (t γ) ≫ ε) := by
  subst hR hN
  choose p hν using hν
  have hU (γ : Γ) : eqToHom (p γ) ≫ (U γ).map ε = Q.map (t γ⁻¹) ≫ ε ≫ (ν γ).hom.app Z := by
    have hn : ε ≫ (ν γ).hom.app Z = (ν γ).hom.app (Q.obj b) ≫ (U γ).map ε := (ν γ).hom.naturality ε
    have ht' : t γ⁻¹ ≫ t γ = 𝟙 b := by simpa using ht γ⁻¹
    rw [hn, hν, Category.assoc, ← Q.map_comp_assoc, ht', Q.map_id, Category.id_comp]
  let e (γ : Γ) : ((I γ).obj (J.obj V) ⟶ (I γ).obj (J'.obj (S.obj Z))) ≃ (V ⟶ S.obj Z) :=
    (eqToIso (Functor.congr_obj (h₁ γ) V)).homCongr
      (eqToIso (Functor.congr_obj (h₂ γ) Z) ≪≫ S.mapIso ((ν γ).app Z).symm)
  have c₁ (γ : Γ) {x y : B} (f : x ⟶ y) : (I γ).map (J.map f) =
      eqToHom (Functor.congr_obj (h₁ γ) x) ≫ f ≫ eqToHom (Functor.congr_obj (h₁ γ) y).symm :=
    Functor.congr_hom (h₁ γ) f
  have c₂ (γ : Γ) {x y : A} (f : x ⟶ y) : (I γ).map (J'.map (S.map f)) =
      eqToHom (Functor.congr_obj (h₂ γ) x) ≫ S.map ((U γ).map f) ≫
        eqToHom (Functor.congr_obj (h₂ γ) y).symm :=
    Functor.congr_hom (h₂ γ) f
  refine Eq.mp (congrArg Function.Bijective (funext fun h => funext fun γ => ?_))
    (((Equiv.inv Γ).arrowCongr (Equiv.refl (V ⟶ S.obj Z))).bijective.comp
      ((Equiv.piCongrRight e).bijective.comp (hΦ.comp hbc)))
  have hS := congrArg S.map (hU γ⁻¹)
  rw [S.map_comp, eqToHom_map, S.map_comp, S.map_comp] at hS
  have hi := (S.mapIso ((ν γ⁻¹).app Z)).hom_inv_id
  dsimp at hi
  simp [e, c₁, c₂, eqToHom_map, reassoc_of% hS, hi]

end CategoryTheory
