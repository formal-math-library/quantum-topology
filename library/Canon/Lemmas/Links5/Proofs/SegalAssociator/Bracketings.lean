import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorFunctor

/-!
# Two bracketings of products of functors

Functors that have images of an object as values are compared along the two bracketings of a triple:
the isomorphism between the bracketed products that is determined on the images of one category is
the one that is determined on those of another, if the parts have the same components.

## Main results

* `Published5.leftBracketing_eq`, `rightBracketing_eq`: the bracketed products.
* `Published5.associator_bracketings`: the isomorphisms between them.
-/

open CategoryTheory CobordismLow.DimensionTwo.DualPart

namespace Published5

variable {X X' Y A B D E F G : Type*} [Category* X] [Category* X'] [Category* Y] [Category* A]
  [Category* B] [Category* D] [Category* E] [Category* F] [Category* G]

/-- The left-bracketed product of functors, in terms of triples bracketed to the right. -/
theorem leftBracketing_eq {S S' : A × B ⥤ E} {U U' : E × D ⥤ G} (h : S' = S) (k : U' = U) :
    S.prod (𝟭 _) ⋙ U = prod.associator A B D ⋙
      (((𝟭 _).prod (CategoryTheory.Prod.fst _ _) ⋙ S').prod'
        (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _) ⋙ U') := by
  subst h k
  rfl

/-- The right-bracketed product of functors, in terms of triples bracketed to the right. -/
theorem rightBracketing_eq {S S' : B × D ⥤ F} {U U' : A × F ⥤ G} (h : S' = S) (k : U' = U) :
    prod.associator A B D ⋙ (𝟭 _).prod S ⋙ U = prod.associator A B D ⋙
      ((CategoryTheory.Prod.fst _ _).prod' (CategoryTheory.Prod.snd _ _ ⋙ S') ⋙ U') := by
  subst h k
  rfl

/-- Equal equivalences have equal inverses. -/
theorem inv_eq_inverse {F G : A ⥤ B} [F.IsEquivalence] [G.IsEquivalence] (h : F = G) :
    F.inv = G.asEquivalence.inverse := by
  subst h
  rfl

/-- The comparison of the image of a pair with the value at the pair of images has the unit of the
equivalence with the pairs as components. -/
theorem pairComparison_heq {I : X ⥤ Y} {p : Y ⥤ A} {q : Y ⥤ B} {f : Y ⥤ D}
    (i : (p.prod' q).IsEquivalence) {a : X ⥤ A} {b : X ⥤ B} {d : X ⥤ D} (ea : I ⋙ p = a)
    (eb : I ⋙ q = b) (ed : I ⋙ f = d) (h) (x : X) :
    (Functor.isoWhiskerRight (NatIso.ofComponents (F := a.prod' b) (G := I ⋙ p.prod' q)
        (fun x => Iso.prod ((eqToIso ea).app x).symm ((eqToIso eb).app x).symm) h)
        ((p.prod' q).inv ⋙ f) ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft I
          ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
            (p.prod' q).asEquivalence.unitIso.symm f ≪≫ Functor.leftUnitor _) ≪≫ eqToIso ed :
      a.prod' b ⋙ (p.prod' q).inv ⋙ f ≅ d).hom.app x ≍
    f.map ((p.prod' q).asEquivalence.unitIso.inv.app (I.obj x)) := by
  subst ea eb ed
  refine heq_of_eq ?_
  have h := ((p.prod' q).inv ⋙ f).map_id ((I ⋙ p.prod' q).obj x)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app, eqToIso_refl]
  erw [h]
  simp
  exact Category.comp_id _

/-- The isomorphism of the left-bracketed to the right-bracketed product that is determined on the
images of `X` is the one that is determined on the images of `X'`. -/
theorem associator_bracketings (M : X' ⥤ X) {a : X ⥤ A} {a' : X' ⥤ A}
    (ha : M ⋙ a = a') {b : X ⥤ B} {b' : X' ⥤ B} (hb : M ⋙ b = b') {d : X ⥤ D} {d' : X' ⥤ D}
    (hd : M ⋙ d = d') {ab : X ⥤ E} {ab' : X' ⥤ E} (hab : M ⋙ ab = ab') {bd : X ⥤ F} {bd' : X' ⥤ F}
    (hbd : M ⋙ bd = bd') {abd : X ⥤ G} {abd' : X' ⥤ G} (habd : M ⋙ abd = abd')
    {S S' : A × B ⥤ E} (hS : S' = S) {U U' : E × D ⥤ G} (hU : U' = U) {V V' : B × D ⥤ F}
    (hV : V' = V) {W W' : A × F ⥤ G} (hW : W' = W)
    {i : a.prod' b ⋙ S ≅ ab} {i' : a'.prod' b' ⋙ S' ≅ ab'}
    (hi : ∀ x, i'.hom.app x ≍ i.hom.app (M.obj x))
    {j : ab.prod' d ⋙ U ≅ abd} {j' : ab'.prod' d' ⋙ U' ≅ abd'}
    (hj : ∀ x, j'.hom.app x ≍ j.hom.app (M.obj x))
    {k : b.prod' d ⋙ V ≅ bd} {k' : b'.prod' d' ⋙ V' ≅ bd'}
    (hk : ∀ x, k'.hom.app x ≍ k.hom.app (M.obj x))
    {l : a.prod' bd ⋙ W ≅ abd} {l' : a'.prod' bd' ⋙ W' ≅ abd'}
    (hl : ∀ x, l'.hom.app x ≍ l.hom.app (M.obj x))
    (t : ((a.prod' b).prod' d).IsEquivalence) (t' : (a'.prod' (b'.prod' d')).IsEquivalence) :
    ((a.prod' b).prod' d).asEquivalence.congrLeft.inverse.preimageIso
      (X := S.prod (𝟭 _) ⋙ U) (Y := prod.associator A B D ⋙ (𝟭 _).prod V ⋙ W)
      ((Functor.isoWhiskerRight (NatIso.ofComponents (F := (a.prod' b ⋙ S).prod' d)
          (G := ab.prod' d) (fun x => (i.app x).prod (Iso.refl _)) fun f => Prod.hom_ext
            (i.hom.naturality f) ((Category.comp_id _).trans (Category.id_comp _).symm)) U ≪≫ j) ≪≫
        (Functor.isoWhiskerRight (NatIso.ofComponents (F := a.prod' (b.prod' d ⋙ V))
          (G := a.prod' bd) (fun x => (Iso.refl _).prod (k.app x)) fun f => Prod.hom_ext
            ((Category.comp_id _).trans (Category.id_comp _).symm) (k.hom.naturality f)) W ≪≫
              l).symm) =
      eqToIso (leftBracketing_eq hS hU) ≪≫ Functor.isoWhiskerLeft (prod.associator A B D)
        (((Functor.whiskeringLeft _ _ _).obj (a'.prod' (b'.prod' d'))).preimageIso
          (X := ((𝟭 _).prod (CategoryTheory.Prod.fst _ _) ⋙ S').prod'
            (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _) ⋙ U')
          (Y := (CategoryTheory.Prod.fst _ _).prod' (CategoryTheory.Prod.snd _ _ ⋙ V') ⋙ W')
          (Functor.isoWhiskerRight (NatIso.prodPair i' (Iso.refl d')) U' ≪≫ j' ≪≫ l'.symm ≪≫
            Functor.isoWhiskerRight (NatIso.prodPair (Iso.refl a') k'.symm) W')) ≪≫
        eqToIso (rightBracketing_eq hV hW).symm := by
  subst ha hb hd hab hbd habd hS hU hV hW
  obtain rfl : i' = Functor.isoWhiskerLeft M i :=
    Iso.ext (NatTrans.ext (funext fun x => eq_of_heq (hi x)))
  obtain rfl : j' = Functor.isoWhiskerLeft M j :=
    Iso.ext (NatTrans.ext (funext fun x => eq_of_heq (hj x)))
  obtain rfl : k' = Functor.isoWhiskerLeft M k :=
    Iso.ext (NatTrans.ext (funext fun x => eq_of_heq (hk x)))
  obtain rfl : l' = Functor.isoWhiskerLeft M l :=
    Iso.ext (NatTrans.ext (funext fun x => eq_of_heq (hl x)))
  let Q := (M ⋙ a).prod' ((M ⋙ b).prod' (M ⋙ d))
  have hQ : (Q ⋙ prod.inverseAssociator A B D).IsEquivalence := inferInstance
  refine Iso.ext ((Q ⋙ prod.inverseAssociator A B D).asEquivalence.congrLeft.inverse.map_injective
    (NatTrans.ext (funext fun x => ?_)))
  let L := ((𝟭 A).prod (CategoryTheory.Prod.fst B D) ⋙ S').prod'
    (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _) ⋙ U'
  let R := (CategoryTheory.Prod.fst _ _).prod' (CategoryTheory.Prod.snd A (B × D) ⋙ V') ⋙ W'
  let K := (Functor.whiskeringLeft _ _ G).obj Q
  let g : K.obj L ≅ K.obj R :=
    Functor.isoWhiskerRight (NatIso.prodPair (Functor.isoWhiskerLeft M i) (Iso.refl (M ⋙ d))) U' ≪≫
      Functor.isoWhiskerLeft M j ≪≫ (Functor.isoWhiskerLeft M l).symm ≪≫ Functor.isoWhiskerRight
        (NatIso.prodPair (Iso.refl (M ⋙ a)) (Functor.isoWhiskerLeft M k).symm) W'
  have h : (K.preimageIso g).hom.app (Q.obj x) = g.hom.app x :=
    congrArg (fun η => η.app x) (K.map_preimage g.hom)
  refine Eq.trans ?_ ((Category.id_comp _).trans ((Category.comp_id _).trans h)).symm
  have h₀ {L₀ R₀ : (A × B) × D ⥤ G} (g₀ : ((a.prod' b).prod' d) ⋙ L₀ ≅ ((a.prod' b).prod' d) ⋙ R₀) :
      (((a.prod' b).prod' d).asEquivalence.congrLeft.inverse.preimageIso (X := L₀) (Y := R₀)
        g₀).hom.app (((a.prod' b).prod' d).obj (M.obj x)) = g₀.hom.app (M.obj x) :=
    congrArg (fun η => η.app (M.obj x)) (Functor.map_preimage
      ((a.prod' b).prod' d).asEquivalence.congrLeft.inverse (X := L₀) (Y := R₀) g₀.hom)
  exact (h₀ _).trans (Category.assoc (U'.map _) (j.hom.app (M.obj x)) _)

end Published5
