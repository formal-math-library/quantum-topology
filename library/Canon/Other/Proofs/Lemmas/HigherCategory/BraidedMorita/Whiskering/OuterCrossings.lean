import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.CrossingTransport
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.ProjectionExtension

/-!
# Crossings of the central structures of an iterated composite

The central structures of an iterated composite, read on triples, cross the triples by the
half-braidings of the outer factors, and so does the middle isomorphism of the first composite.
For a factorisation of the projection of triples through pairs of an object of `C` and one of `Q`
these crossings are crossings of pairs, and they only need checking on triples.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]
  (P : C × D ⥤ T) [P.Monoidal]

/-- The crossing past pairs is natural in the pair. -/
theorem pairCrossing_naturality_pair (Z : DrinfeldCenter C) (W : DrinfeldCenter D) {p p' : C × D}
    (f : p ⟶ p') :
    P.obj (Z.1, W.1) ◁ P.map f ≫ pairCrossing P Z W p' =
      pairCrossing P Z W p ≫ P.map f ▷ P.obj (Z.1, W.1) := by
  have h : ((Z.1, W.1) : C × D) ◁ f ≫ Prod.mkHom (Z.2.β p'.1).hom (W.2.β p'.2).hom =
      Prod.mkHom (Z.2.β p.1).hom (W.2.β p.2).hom ≫ f ▷ (Z.1, W.1) :=
    Prod.ext (Z.2.naturality f.1) (W.2.naturality f.2)
  simp only [pairCrossing, Category.assoc]
  rw [μ_natural_right_assoc, ← P.map_comp_assoc, h, P.map_comp_assoc, δ_natural_left]

end

namespace CentralAlgebraComposition

variable {k : Type w} [CommRing k] {A B E F : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {G : CentralAlgebra E F}
  {P : CentralAlgebra A E} {Q : CentralAlgebra B F} {T : CentralAlgebra A F}
  (γP : CentralAlgebraComposition C D P) (γT : CentralAlgebraComposition P G T)
  (γQ : CentralAlgebraComposition D G Q)

/-- The image in the iterated composite of the crossing of a triple of central objects past a
triple. -/
noncomputable def tripleCrossing (Z : DrinfeldCenter C.carrier) (W : DrinfeldCenter D.carrier)
    (V : DrinfeldCenter G.carrier) (y : C.carrier × (D.carrier × G.carrier)) :
    (tripleProj γP γT).obj (Z.1, (W.1, V.1)) ⊗ (tripleProj γP γT).obj y ⟶
      (tripleProj γP γT).obj y ⊗ (tripleProj γP γT).obj (Z.1, (W.1, V.1)) :=
  μ (tripleProj γP γT) (Z.1, (W.1, V.1)) y ≫
    (tripleProj γP γT).map ((Z.2.β y.1).hom ×ₘ ((W.2.β y.2.1).hom ×ₘ (V.2.β y.2.2).hom)) ≫
      δ (tripleProj γP γT) y (Z.1, (W.1, V.1))

/-- The crossing past triples is the crossing in the second composite of that in the first. -/
theorem tripleCrossing_eq (Z : DrinfeldCenter C.carrier) (W : DrinfeldCenter D.carrier)
    (V : DrinfeldCenter G.carrier) (y : C.carrier × (D.carrier × G.carrier)) :
    tripleCrossing γP γT Z W V y =
      μ γT.proj (γP.proj.obj (Z.1, W.1), V.1) (γP.proj.obj (y.1, y.2.1), y.2.2) ≫
        γT.proj.map (pairCrossing γP.proj Z W (y.1, y.2.1) ×ₘ (V.2.β y.2.2).hom) ≫
          δ γT.proj (γP.proj.obj (y.1, y.2.1), y.2.2) (γP.proj.obj (Z.1, W.1), V.1) := by
  rw [tripleCrossing, tripleProj_μ, tripleProj_δ]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ?_))
  refine (congrArg (_ ≫ ·) (γT.proj.map_comp _ _).symm).trans
    ((γT.proj.map_comp _ _).symm.trans ?_)
  refine congrArg γT.proj.map (Prod.ext rfl ?_)
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The middle isomorphism over `B` crosses triples. -/
theorem tripleMiddleB_crossing (b : B.carrier) (y : C.carrier × (D.carrier × G.carrier)) :
    tripleCrossing γP γT (C.central.right.obj b) (𝟙_ _) (𝟙_ _) y ≫
        (tripleProj γP γT).obj y ◁ tripleMiddleB γP γT b =
      tripleMiddleB γP γT b ▷ (tripleProj γP γT).obj y ≫
        tripleCrossing γP γT (𝟙_ _) (D.central.left.obj b) (𝟙_ _) y := by
  refine crossing_of_whiskered (tripleProj γP γT) ?_ (tripleMiddleB_crosses γP γT b y)
  exact Prod.ext (Iso.inv_hom_id _) (Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _))

/-- The central structure of the iterated composite for `A`, read on triples. -/
noncomputable def tripleLeft (a : A.carrier) :
    T.leftFunctor.obj a ⟶ (tripleProj γP γT).obj
      (C.leftFunctor.obj a, (𝟙_ D.carrier, 𝟙_ G.carrier)) :=
  γT.leftIso.hom.app a ≫ γT.proj.map (γP.leftIso.hom.app a ×ₘ 𝟙 (𝟙_ G.carrier))

/-- The central structure of the iterated composite for `A` crosses triples. -/
theorem tripleLeft_crossing (a : A.carrier) (y : C.carrier × (D.carrier × G.carrier)) :
    ((T.central.left.obj a).2.β ((tripleProj γP γT).obj y)).hom ≫
        (tripleProj γP γT).obj y ◁ tripleLeft γP γT a =
      tripleLeft γP γT a ▷ (tripleProj γP γT).obj y ≫
        tripleCrossing γP γT (C.central.left.obj a) (𝟙_ _) (𝟙_ _) y := by
  let w : P.carrier × G.carrier := (γP.proj.obj (y.1, y.2.1), y.2.2)
  let h : (((P.central.left.obj a).1, 𝟙_ G.carrier) : P.carrier × G.carrier) ⟶
      (γP.proj.obj ((C.central.left.obj a).1, 𝟙_ D.carrier), 𝟙_ G.carrier) :=
    γP.leftIso.hom.app a ×ₘ 𝟙 (𝟙_ G.carrier)
  let κ : (((P.central.left.obj a).1, 𝟙_ G.carrier) : P.carrier × G.carrier) ⊗ w ⟶
      w ⊗ ((P.central.left.obj a).1, 𝟙_ G.carrier) :=
    ((P.central.left.obj a).2.β w.1).hom ×ₘ ((𝟙_ (DrinfeldCenter G.carrier)).2.β w.2).hom
  have hκ : κ ≫ w ◁ h = h ▷ w ≫ (pairCrossing γP.proj (C.central.left.obj a) (𝟙_ _) (y.1, y.2.1)
      ×ₘ ((𝟙_ (DrinfeldCenter G.carrier)).2.β y.2.2).hom) := by
    refine Prod.ext (γP.leftIso_crossing a (y.1, y.2.1)) ?_
    change ((λ_ _).hom ≫ (ρ_ _).inv) ≫ w.2 ◁ 𝟙 _ = 𝟙 _ ▷ w.2 ≫ (λ_ _).hom ≫ (ρ_ _).inv
    simp [w]
  have h₁ : ((T.central.left.obj a).2.β (γT.proj.obj w)).hom ≫
      γT.proj.obj w ◁ γT.leftIso.hom.app a = _ := γT.leftIso_crossing a w
  rw [tripleCrossing_eq]
  change _ ≫ γT.proj.obj w ◁ (_ ≫ γT.proj.map h) = (_ ≫ γT.proj.map h) ▷ γT.proj.obj w ≫ _
  refine (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp (γT.proj.obj w) _ _)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans
    ((Category.assoc _ _ _).trans ?_)
  refine Eq.trans ?_ (((congrArg (· ≫ _) (comp_whiskerRight _ _ (γT.proj.obj w))).trans
    (Category.assoc _ _ _)).symm)
  exact congrArg (_ ≫ ·) (crossing_map γT.proj hκ)

/-- The central structure of the iterated composite for `F`, read on triples. -/
noncomputable def tripleRight (x : F.carrier) :
    T.rightFunctor.obj x ⟶ (tripleProj γP γT).obj
      (𝟙_ C.carrier, (𝟙_ D.carrier, G.rightFunctor.obj x)) :=
  γT.rightIso.hom.app x ≫ γT.proj.map (ε γP.proj ×ₘ 𝟙 (G.rightFunctor.obj x))

/-- The central structure of the iterated composite for `F` crosses triples. -/
theorem tripleRight_crossing (x : F.carrier) (y : C.carrier × (D.carrier × G.carrier)) :
    ((T.central.right.obj x).2.β ((tripleProj γP γT).obj y)).hom ≫
        (tripleProj γP γT).obj y ◁ tripleRight γP γT x =
      tripleRight γP γT x ▷ (tripleProj γP γT).obj y ≫
        tripleCrossing γP γT (𝟙_ _) (𝟙_ _) (G.central.right.obj x) y := by
  let w : P.carrier × G.carrier := (γP.proj.obj (y.1, y.2.1), y.2.2)
  let h : ((𝟙_ P.carrier, (G.central.right.obj x).1) : P.carrier × G.carrier) ⟶
      (γP.proj.obj (𝟙_ C.carrier, 𝟙_ D.carrier), (G.central.right.obj x).1) :=
    ε γP.proj ×ₘ 𝟙 (G.central.right.obj x).1
  let κ : ((𝟙_ P.carrier, (G.central.right.obj x).1) : P.carrier × G.carrier) ⊗ w ⟶
      w ⊗ (𝟙_ P.carrier, (G.central.right.obj x).1) :=
    ((𝟙_ (DrinfeldCenter P.carrier)).2.β w.1).hom ×ₘ ((G.central.right.obj x).2.β w.2).hom
  have hκ : κ ≫ w ◁ h = h ▷ w ≫ (pairCrossing γP.proj (𝟙_ _) (𝟙_ _) (y.1, y.2.1)
      ×ₘ ((G.central.right.obj x).2.β y.2.2).hom) := by
    refine Prod.ext (crossing_ε γP.proj (y.1, y.2.1)) ?_
    change _ ≫ w.2 ◁ 𝟙 _ = 𝟙 _ ▷ w.2 ≫ _
    simp [κ, w]
  have h₁ : ((T.central.right.obj x).2.β (γT.proj.obj w)).hom ≫
      γT.proj.obj w ◁ γT.rightIso.hom.app x = _ := γT.rightIso_crossing x w
  rw [tripleCrossing_eq]
  change _ ≫ γT.proj.obj w ◁ (_ ≫ γT.proj.map h) = (_ ≫ γT.proj.map h) ▷ γT.proj.obj w ≫ _
  refine (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp (γT.proj.obj w) _ _)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans
    ((Category.assoc _ _ _).trans ?_)
  refine Eq.trans ?_ (((congrArg (· ≫ _) (comp_whiskerRight _ _ (γT.proj.obj w))).trans
    (Category.assoc _ _ _)).symm)
  exact congrArg (_ ≫ ·) (crossing_map γT.proj hκ)

variable {K : C.carrier × Q.carrier ⥤ T.carrier} [K.Monoidal]
  (α : pairBox (C := C) γQ ⋙ K ≅ tripleProj γP γT) [NatTrans.IsMonoidal α.hom]

/-- A crossing of pairs becomes the crossing of triples it comes from. -/
theorem pairCrossing_junction (Z : DrinfeldCenter C.carrier) (W : DrinfeldCenter Q.carrier)
    (W₁ : DrinfeldCenter D.carrier) (W₂ : DrinfeldCenter G.carrier)
    (i : W.1 ⟶ γQ.proj.obj (W₁.1, W₂.1)) (y : C.carrier × (D.carrier × G.carrier))
    (hi : (W.2.β (γQ.proj.obj y.2)).hom ≫ γQ.proj.obj y.2 ◁ i =
      i ▷ γQ.proj.obj y.2 ≫ pairCrossing γQ.proj W₁ W₂ y.2) :
    pairCrossing K Z W ((pairBox (C := C) γQ).obj y) ≫
        (α.hom.app y ⊗ₘ (K.map (𝟙 Z.1 ×ₘ i) ≫ α.hom.app (Z.1, (W₁.1, W₂.1)))) =
      ((K.map (𝟙 Z.1 ×ₘ i) ≫ α.hom.app (Z.1, (W₁.1, W₂.1))) ⊗ₘ α.hom.app y) ≫
        tripleCrossing γP γT Z W₁ W₂ y := by
  refine crossing_junction α (r₀ := (Z.1, (W₁.1, W₂.1))) (r := (Z.1, W.1))
    (κ₀ := (Z.2.β y.1).hom ×ₘ ((W₁.2.β y.2.1).hom ×ₘ (W₂.2.β y.2.2).hom)) (Prod.ext ?_ hi)
  change (Z.2.β y.1).hom ≫ y.1 ◁ 𝟙 _ = 𝟙 _ ▷ y.1 ≫ 𝟙 _ ≫ (Z.2.β y.1).hom ≫ 𝟙 _
  simp

omit [K.Monoidal] in
/-- Crossings past pairs are determined on triples. -/
theorem crossing_ext (hK : ∀ c, IsCocontinuousLinear k ((Functor.curry.obj K).obj c))
    {r r' : T.carrier} (m : r ⟶ r') (cl : ∀ p, r ⊗ K.obj p ⟶ K.obj p ⊗ r)
    (cr : ∀ p, r' ⊗ K.obj p ⟶ K.obj p ⊗ r')
    (hl : ∀ {p p'} (f : p ⟶ p'), r ◁ K.map f ≫ cl p' = cl p ≫ K.map f ▷ r)
    (hr : ∀ {p p'} (f : p ⟶ p'), r' ◁ K.map f ≫ cr p' = cr p ≫ K.map f ▷ r')
    (h : ∀ y, cl ((pairBox (C := C) γQ).obj y) ≫ K.obj ((pairBox (C := C) γQ).obj y) ◁ m =
      m ▷ K.obj ((pairBox (C := C) γQ).obj y) ≫ cr ((pairBox (C := C) γQ).obj y))
    (p : C.carrier × Q.carrier) : cl p ≫ K.obj p ◁ m = m ▷ K.obj p ≫ cr p := by
  refine (extendsAlong_pairBox (C := C) γQ T.toTensorCat).app_eq
    (G := K ⋙ tensorLeft r) (G' := K ⋙ tensorRight r')
    (fun c ↦ (hK c).comp (T.toTensorCat.isCocontinuousLinear_tensorLeft r))
    (fun c ↦ (hK c).comp (T.toTensorCat.isCocontinuousLinear_tensorRight r'))
    (fun p ↦ cl p ≫ K.obj p ◁ m) (fun p ↦ m ▷ K.obj p ≫ cr p)
    (fun {p p'} u ↦ ?_) (fun {p p'} u ↦ ?_) h p
  · change r ◁ K.map u ≫ cl p' ≫ _ = (cl p ≫ _) ≫ K.map u ▷ r'
    rw [reassoc_of% (hl u), Category.assoc, whisker_exchange]
  · change r ◁ K.map u ≫ m ▷ _ ≫ cr p' = (_ ≫ cr p) ≫ K.map u ▷ r'
    rw [whisker_exchange_assoc, hr, Category.assoc]

end CentralAlgebraComposition

end Canon
