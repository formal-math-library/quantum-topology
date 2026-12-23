/-
A Deligne–Kelly product gives a universal morphism of families of locally presentable linear
categories.
-/
import Canon.PrTensor.DeligneKelly
import Canon.Lemmas.PrOperad.Simplices

/-!
# Deligne–Kelly products and morphisms from a family of two categories

Let `T : A × B → P` exhibit `P` as a Deligne–Kelly product of the locally presentable linear
categories `A` and `B` over a field, and let `t` be the morphism of families from `(A, B)` to
`(P)` that `T` defines.

* `PrOp.exists_two_simplex_of_isDeligneKellyProduct`: every morphism `g` from `(A, B)` to a
  one-member family `(D)` that sends both indices to the index of the target factors through
  `t` up to isomorphism: there are a morphism `h` from `(P)` to `(D)` and a 2-simplex of
  `PrOp K` with edges `t`, `h` and `g`.
* `PrOp.nonempty_functor_iso_of_isDeligneKellyProduct`: two such factorisations `h` and `h'`
  with isomorphic composites `t ≫ h` and `t ≫ h'` are isomorphic.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace PrTensor

namespace PrOp.Fam

variable {k : Type w} [CommRing k]

/-- A family of two objects is recovered from its two members. -/
theorem prod'_eval_comp_pairFunctor (A B : Pr.{w, w, w+1} k) :
    Functor.prod'
        (Pi.eval (fun i => (pair A B).cat i) (0 : Fin 2) : (pair A B).total ⥤ A.carrier)
        (Pi.eval (fun i => (pair A B).cat i) (1 : Fin 2) : (pair A B).total ⥤ B.carrier) ⋙
      pairFunctor A B = 𝟭 (pair A B).total :=
  Functor.pi_ext _ _ fun i => by
    fin_cases i <;> rfl

/-- The functor of all the variables of a morphism from a family of two categories to a
one-member family is the functor on the product of the family defined by its functor of two
variables. -/
noncomputable def uncurry₂ToBifunctorIso {A B D : Pr.{w, w, w+1} k} (g : pair A B ⟶ single D) :
    uncurry₂ (Hom.toBifunctor g) ≅ Hom.multi g :=
  Functor.isoWhiskerLeft _ (Functor.currying.counitIso.app (pairFunctor A B ⋙ Hom.multi g)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso (prod'_eval_comp_pairFunctor A B)) (Hom.multi g) ≪≫
        Functor.leftUnitor _

/-- The functor on the product of a family of two categories defined by a functor of two
variables, on morphisms: first the first variable, then the second. -/
theorem uncurry₂_map {A B D : Pr.{w, w, w+1} k} (T : A.carrier ⥤ B.carrier ⥤ D.carrier)
    {X Y : (pair A B).total} (f : X ⟶ Y) :
    (uncurry₂ T).map f =
      ((T.map (f 0 : (X 0 : A.carrier) ⟶ Y 0)).app (X 1 : B.carrier) ≫
        (T.obj (Y 0 : A.carrier)).map (f 1 : (X 1 : B.carrier) ⟶ Y 1) :) :=
  rfl

/-- The functor on the product of a family of two categories defined by a functor of two
variables `T` followed by a functor `G` is the functor defined by `T`, followed by `G`. -/
def uncurry₂CompIso {A B P D : Pr.{w, w, w+1} k} (T : A.carrier ⥤ B.carrier ⥤ P.carrier)
    (G : P.carrier ⥤ D.carrier) :
    uncurry₂ (T ⋙ (Functor.whiskeringRight B.carrier P.carrier D.carrier).obj G) ≅
      uncurry₂ T ⋙ G :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f => by
    rw [Functor.comp_map, uncurry₂_map, uncurry₂_map]
    exact (Category.comp_id _).trans ((G.map_comp _ _).symm.trans (Category.id_comp _).symm)

/-- The functor of two variables that underlies the functor on the product of a family of two
categories defined by `T`, followed by `G`, is `T` followed by `G`. -/
def curryPairFunctorCompIso {A B P D : Pr.{w, w, w+1} k} (T : A.carrier ⥤ B.carrier ⥤ P.carrier)
    (G : P.carrier ⥤ D.carrier) :
    Functor.curry.obj (pairFunctor A B ⋙ uncurry₂ T ⋙ G) ≅
      T ⋙ (Functor.whiskeringRight B.carrier P.carrier D.carrier).obj G :=
  NatIso.ofComponents
    (fun a => NatIso.ofComponents (fun _ => Iso.refl _) fun {b b'} g => by
      change G.map ((uncurry₂ T).map ((pairFunctor A B).map (Prod.mkHom (𝟙 a) g))) ≫ 𝟙 _ =
        𝟙 _ ≫ G.map ((T.obj a).map g)
      rw [uncurry₂_map]
      change G.map ((T.map (𝟙 a)).app b ≫ (T.obj a).map g) ≫ 𝟙 _ = _
      simp)
    fun {a a'} f => by
      ext b
      change G.map ((uncurry₂ T).map ((pairFunctor A B).map (Prod.mkHom f (𝟙 b)))) ≫ 𝟙 _ =
        𝟙 _ ≫ G.map ((T.map f).app b)
      rw [uncurry₂_map]
      change G.map ((T.map f).app b ≫ (T.obj a').map (𝟙 b)) ≫ 𝟙 _ = _
      simp

/-- The functor of all the variables of a morphism of one-member families is the projection
of the product of the source to its member followed by the functor of the morphism. -/
theorem Hom.multi_eq_eval_comp_toFunctor {C D : Pr.{w, w, w+1} k} (h : single C ⟶ single D) :
    Hom.multi h = Pi.eval (fun i => (single C).cat i) (0 : Fin 1) ⋙ Hom.toFunctor h := by
  change _ = Pi.eval (fun i => (single C).cat i) (0 : Fin 1) ⋙
    (Functor.pi' fun _ : Fin 1 => 𝟭 C.carrier : C.carrier ⥤ (single C).total) ⋙ Hom.multi h
  rw [← Functor.assoc, eval_comp_pi']
  rfl

end PrOp.Fam

namespace PrOp

open PrOp.Fam

variable {K : Type w} [Field K]

/-- Let `T` exhibit `P` as a Deligne–Kelly product of `A` and `B`.  Every morphism `g` from
the family `(A, B)` to a one-member family `(D)` that sends both indices to the index of the
target factors, up to isomorphism, through the morphism defined by `T`: there are a morphism
`h` from `(P)` to `(D)` that sends the index to the index and a 2-simplex of `PrOp K` whose
edges are the morphism of `T`, `h` and `g`. -/
theorem exists_two_simplex_of_isDeligneKellyProduct {A B P D : Pr.{w, w, w+1} K}
    (T : A.carrier ⥤ B.carrier ⥤ P.carrier) (hT : IsDeligneKellyProduct K T)
    (g : Fam.pair A B ⟶ Fam.single D) (hg : ∀ i, Hom.index g i = some 0) :
    ∃ h : Fam.single P ⟶ Fam.single D, Hom.index h 0 = some 0 ∧
      ∃ σ : (PrOp.{w} K) _⦋2⦌,
        (PrOp.{w} K).δ 2 σ = edge (Hom.ofBifunctor T hT.isCocontinuousBilinear.2
          hT.isCocontinuousBilinear.1) ∧
        (PrOp.{w} K).δ 0 σ = edge h ∧ (PrOp.{w} K).δ 1 σ = edge g := by
  have hg' : IsCocontinuousBilinear K (Hom.toBifunctor g) :=
    Hom.additive_linear_preservesColimits_toBifunctor g hg
  have := hT.isEquivalence D.carrier
  let E := postcompBilinear K D.carrier T hT.isCocontinuousBilinear
  let Y : (cocontinuousBilinear K A.carrier B.carrier D.carrier).FullSubcategory :=
    ⟨Hom.toBifunctor g, hg'⟩
  let G := E.objPreimage Y
  have e : T ⋙ (Functor.whiskeringRight B.carrier P.carrier D.carrier).obj G.obj ≅
      Hom.toBifunctor g :=
    (cocontinuousBilinear K A.carrier B.carrier D.carrier).ι.mapIso (E.objObjPreimageIso Y)
  refine ⟨Hom.ofFunctor G.obj G.property, rfl,
    (exists_two_simplex_iff_comp _ _ g).2 ⟨funext fun i => hg i, ?_⟩⟩
  rw [← Hom.functor_comp]
  refine (Hom.nonempty_functor_iso_iff _ _).2 ⟨?_⟩
  exact (uncurry₂ToBifunctorIso g).symm ≪≫
    Functor.isoWhiskerLeft _ (Functor.uncurry.mapIso e.symm) ≪≫ uncurry₂CompIso T G.obj

/-- Let `T` exhibit `P` as a Deligne–Kelly product of `A` and `B`, and let `t` be the morphism
from the family `(A, B)` to `(P)` defined by `T`.  Two morphisms `h` and `h'` from `(P)` to a
one-member family that send the index to the index and whose composites with `t` have
isomorphic functors have isomorphic functors. -/
theorem nonempty_functor_iso_of_isDeligneKellyProduct {A B P D : Pr.{w, w, w+1} K}
    (T : A.carrier ⥤ B.carrier ⥤ P.carrier) (hT : IsDeligneKellyProduct K T)
    (h h' : Fam.single P ⟶ Fam.single D) (hh : Hom.index h 0 = some 0)
    (hh' : Hom.index h' 0 = some 0)
    (H : Nonempty (Hom.functor (Hom.ofBifunctor T hT.isCocontinuousBilinear.2
        hT.isCocontinuousBilinear.1 ≫ h) ≅
      Hom.functor (Hom.ofBifunctor T hT.isCocontinuousBilinear.2
        hT.isCocontinuousBilinear.1 ≫ h'))) :
    Nonempty (Hom.functor h ≅ Hom.functor h') := by
  have := hT.isEquivalence D.carrier
  let E := postcompBilinear K D.carrier T hT.isCocontinuousBilinear
  let X : (cocontinuousLinear K P.carrier D.carrier).FullSubcategory :=
    ⟨Hom.toFunctor h, Hom.additive_linear_preservesColimits_toFunctor h hh⟩
  let X' : (cocontinuousLinear K P.carrier D.carrier).FullSubcategory :=
    ⟨Hom.toFunctor h', Hom.additive_linear_preservesColimits_toFunctor h' hh'⟩
  obtain ⟨φ⟩ := (Hom.nonempty_functor_iso_iff _ _).1 H
  have φ' : uncurry₂ T ⋙ Hom.toFunctor h ≅ uncurry₂ T ⋙ Hom.toFunctor h' := by
    have e₁ : Hom.multi (Hom.ofBifunctor T hT.isCocontinuousBilinear.2
        hT.isCocontinuousBilinear.1 ≫ h) = uncurry₂ T ⋙ Hom.toFunctor h := by
      rw [Hom.multi_comp, Hom.multi_eq_eval_comp_toFunctor]
      rfl
    have e₂ : Hom.multi (Hom.ofBifunctor T hT.isCocontinuousBilinear.2
        hT.isCocontinuousBilinear.1 ≫ h') = uncurry₂ T ⋙ Hom.toFunctor h' := by
      rw [Hom.multi_comp, Hom.multi_eq_eval_comp_toFunctor]
      rfl
    exact eqToIso e₁.symm ≪≫ φ ≪≫ eqToIso e₂
  have ψ : E.obj X ≅ E.obj X' :=
    ObjectProperty.isoMk _ ((curryPairFunctorCompIso T (Hom.toFunctor h)).symm ≪≫
      Functor.curry.mapIso (Functor.isoWhiskerLeft (pairFunctor A B) φ') ≪≫
        curryPairFunctorCompIso T (Hom.toFunctor h'))
  have χ : Hom.toFunctor h ≅ Hom.toFunctor h' :=
    (cocontinuousLinear K P.carrier D.carrier).ι.mapIso (E.preimageIso ψ)
  refine (Hom.nonempty_functor_iso_iff _ _).2 ⟨?_⟩
  rw [Hom.multi_eq_eval_comp_toFunctor h, Hom.multi_eq_eval_comp_toFunctor h']
  exact Functor.isoWhiskerLeft _ χ

end PrOp

end PrTensor
