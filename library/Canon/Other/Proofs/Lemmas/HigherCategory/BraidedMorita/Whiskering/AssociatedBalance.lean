import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.CompositeComparisons
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.CompositeIsos

/-!
# The balancings of an iterated composite on pairs

When the projection of triples to an iterated composite factors through pairs of an object of `C`
and one of `Q`, the identification on triples commutes with the balancings over `B` and over `E`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

/-- A conjugate by images of morphisms is moved along a factorisation. -/
theorem map_junction {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    {T : Type u₃} [Category.{v₃} T] {box : X ⥤ Y} {K : Y ⥤ T} {Φ : X ⥤ T} (α : box ⋙ K ≅ Φ)
    {x y x' y' : X} {x₁ y₁ : Y} {a : x₁ ⟶ box.obj x'} {a' : y₁ ⟶ box.obj y'}
    {p : box.obj x ⟶ x₁} {p' : y₁ ⟶ box.obj y} {f : x ⟶ x'} {f' : y' ⟶ y}
    {W : K.obj x₁ ⟶ K.obj y₁} {W₀ : Φ.obj x' ⟶ Φ.obj y'}
    (hW : W ≫ K.map a' ≫ α.hom.app y' = K.map a ≫ α.hom.app x' ≫ W₀)
    (hf : p ≫ a = box.map f) (hf' : p' = a' ≫ box.map f') :
    α.inv.app x ≫ K.map p ≫ W ≫ K.map p' = Φ.map f ≫ W₀ ≫ Φ.map f' ≫ α.inv.app y := by
  have e : W ≫ K.map a' = K.map a ≫ α.hom.app x' ≫ W₀ ≫ α.inv.app y' := by
    rw [← reassoc_of% hW]
    simp
  have h₁ : α.inv.app x ≫ K.map (box.map f) = Φ.map f ≫ α.inv.app x' :=
    (α.inv.naturality f).symm
  have h₂ : α.inv.app y' ≫ K.map (box.map f') = Φ.map f' ≫ α.inv.app y :=
    (α.inv.naturality f').symm
  rw [hf', K.map_comp, reassoc_of% e, ← K.map_comp_assoc p a, hf, reassoc_of% h₁, h₂]
  simp

namespace CentralAlgebraComposition

variable {k : Type w} [CommRing k] {A B E F : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {G : CentralAlgebra E F}
  {P : CentralAlgebra A E} {Q : CentralAlgebra B F} {T : CentralAlgebra A F}
  (γP : CentralAlgebraComposition C D P) (γT : CentralAlgebraComposition P G T)
  (γQ : CentralAlgebraComposition D G Q)

/-- Absorbing after undoing a half-braiding is absorbing on the other side. -/
theorem braiding_inv_absorbLeft (b : B.carrier) (d : D.carrier) (g : G.carrier) :
    ((Q.central.left.obj b).2.β (γQ.proj.obj (d, g))).inv ≫
        (absorbLeft γQ.proj (H := Q.leftFunctor) (F := D.leftFunctor)
          (fun b ↦ γQ.leftIso.app b) b d g).hom =
      γQ.proj.obj (d, g) ◁ γQ.leftIso.hom.app b ≫
        μ γQ.proj (d, g) (D.leftFunctor.obj b, 𝟙_ G.carrier) ≫
          γQ.proj.map (((D.central.left.obj b).2.β d).inv ×ₘ (ρ_ g).hom) := by
  let p : D.carrier × G.carrier := (d, g)
  let l : D.carrier × G.carrier := ((D.central.left.obj b).1, 𝟙_ G.carrier)
  let c₁ : l ⊗ p ⟶ p ⊗ l :=
    ((D.central.left.obj b).2.β d).hom ×ₘ ((𝟙_ (DrinfeldCenter G.carrier)).2.β g).hom
  let c₂ : p ⊗ l ⟶ ((D.central.left.obj b).1 ⊗ d, g) :=
    ((D.central.left.obj b).2.β d).inv ×ₘ (ρ_ g).hom
  have hc : c₁ ≫ c₂ = 𝟙 _ ×ₘ (λ_ g).hom := by
    refine Prod.ext (Iso.hom_inv_id _) ?_
    change ((λ_ g).hom ≫ (ρ_ g).inv) ≫ (ρ_ g).hom = (λ_ g).hom
    simp
  have h : ((Q.central.left.obj b).2.β (γQ.proj.obj p)).hom ≫
      γQ.proj.obj p ◁ γQ.leftIso.hom.app b =
        γQ.leftIso.hom.app b ▷ γQ.proj.obj p ≫
          μ γQ.proj l p ≫ γQ.proj.map c₁ ≫ δ γQ.proj p l :=
    γQ.leftIso_crossing b p
  refine (Iso.inv_comp_eq _).2 ?_
  change γQ.leftIso.hom.app b ▷ γQ.proj.obj p ≫ μ γQ.proj l p ≫
      γQ.proj.map (𝟙 _ ×ₘ (λ_ g).hom) =
    ((Q.central.left.obj b).2.β (γQ.proj.obj p)).hom ≫
      γQ.proj.obj p ◁ γQ.leftIso.hom.app b ≫ μ γQ.proj p l ≫ γQ.proj.map c₂
  erw [reassoc_of% h, Category.assoc, Category.assoc, Category.assoc,
    Functor.Monoidal.δ_μ_assoc, ← γQ.proj.map_comp, hc]
  rfl

variable {K : C.carrier × Q.carrier ⥤ T.carrier} [K.Monoidal]
  (α : pairBox (C := C) γQ ⋙ K ≅ tripleProj γP γT) [NatTrans.IsMonoidal α.hom]
  (hK : ∀ c, IsCocontinuousLinear k ((Functor.curry.obj K).obj c))

include hK in
/-- The middle isomorphism on pairs crosses pairs, as a pairing of central functors. -/
theorem compositeMiddle_middleCrosses :
    MiddleCrosses (F := C.central.right) (G := Q.central.left)
      (compositeMiddle γP γT γQ α) :=
  fun b y ↦ CompositeMiddle.middle_whiskerRight (T := T.toTensorCat) (compositeMiddle γP γT γQ α)
    (compositeMiddle_crossing γP γT γQ α hK) b y

include hK in
/-- The identification on triples commutes with the balancings over `B`. -/
theorem compositeMiddle_balance (c : C.carrier) (b : B.carrier) (d : D.carrier) (g : G.carrier) :
    γT.proj.map ((middleBalance γP.middle c b d).hom ×ₘ 𝟙 g) ≫
        α.inv.app (c, ((D.central.left.obj b).1 ⊗ d, g)) =
      α.inv.app (c ⊗ (C.central.right.obj b).1, (d, g)) ≫
        (middleBalance (compositeMiddle γP γT γQ α) c b (γQ.proj.obj (d, g))).hom ≫
          K.map (𝟙 c ×ₘ (absorbLeft γQ.proj (H := Q.leftFunctor) (F := D.leftFunctor)
            (fun b ↦ γQ.leftIso.app b) b d g).hom) := by
  let Φ := tripleProj γP γT
  let box := pairBox (C := C) γQ
  let q := γQ.proj.obj (d, g)
  let z : C.carrier × (D.carrier × G.carrier) := (c, (d, g))
  let il : ((C.central.right.obj b).1, 𝟙_ Q.carrier) ⟶ box.obj (leftB b) :=
    𝟙 (C.central.right.obj b).1 ×ₘ ε γQ.proj
  let ir : (𝟙_ C.carrier, (Q.central.left.obj b).1) ⟶ box.obj (rightB b) :=
    𝟙 (𝟙_ C.carrier) ×ₘ γQ.leftIso.hom.app b
  let f : (c ⊗ (C.central.right.obj b).1, (d, g)) ⟶ z ⊗ leftB b :=
    𝟙 _ ×ₘ ((ρ_ d).inv ×ₘ (ρ_ g).inv)
  let f' : z ⊗ rightB b ⟶ (c, ((D.central.left.obj b).1 ⊗ d, g)) :=
    (ρ_ c).hom ×ₘ (((D.central.left.obj b).2.β d).inv ×ₘ (ρ_ g).hom)
  have hf : (𝟙 (c ⊗ (C.central.right.obj b).1) ×ₘ (ρ_ q).inv) ≫
      (box.obj z ◁ il ≫ μ box z (leftB b)) = box.map f := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ c ◁ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      simp
    · change (ρ_ q).inv ≫ q ◁ ε γQ.proj ≫ μ γQ.proj (d, g) (𝟙_ _) =
        γQ.proj.map (ρ_ (d, g)).inv
      simp [q]
  have hf' : (box.obj z ◁ ir ≫ μ box z (rightB b)) ≫ box.map f' =
      ((ρ_ c).hom ×ₘ ((Q.central.left.obj b).2.β q).inv) ≫
        (𝟙 c ×ₘ (absorbLeft γQ.proj (H := Q.leftFunctor) (F := D.leftFunctor)
          (fun b ↦ γQ.leftIso.app b) b d g).hom) := by
    refine Prod.ext ?_ ?_
    · change (c ◁ 𝟙 _ ≫ 𝟙 _) ≫ (ρ_ c).hom = (ρ_ c).hom ≫ 𝟙 c
      simp
    · change (q ◁ γQ.leftIso.hom.app b ≫ μ γQ.proj _ _) ≫ γQ.proj.map _ =
        ((Q.central.left.obj b).2.β q).inv ≫ _
      exact (Category.assoc _ _ _).trans (braiding_inv_absorbLeft γQ b d g).symm
  have hW := whiskeredMiddle_junction α (z := z) (il := il) (ir := ir)
    (m := (compositeMiddle γP γT γQ α).hom.app b) (M := tripleMiddleB γP γT b)
    (compositeMiddle_junction γP γT γQ α b)
  rw [middleBalance_eq_whiskeredMiddle (fun b y ↦ γP.middle_whiskerRight b y),
    middleBalance_eq_whiskeredMiddle (compositeMiddle_middleCrosses γP γT γQ α hK)]
  refine Eq.trans ?_ (?_ : Φ.map f ≫ whiskeredMiddle Φ (tripleMiddleB γP γT) z b ≫
    Φ.map f' ≫ α.inv.app (c, ((D.central.left.obj b).1 ⊗ d, g)) = _)
  swap
  · refine (map_junction α hW hf hf'.symm).symm.trans ?_
    refine congrArg (_ ≫ ·) ?_
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (K.map_comp _ _))).trans ?_
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  rw [whiskeredMiddle_tripleMiddleB]
  change _ = γT.proj.map _ ≫ γT.proj.map _ ≫ γT.proj.map _ ≫ _
  refine Eq.trans ?_ ((γT.proj.map_comp_assoc _ _ _).trans
    (congrArg (_ ≫ ·) (γT.proj.map_comp_assoc _ _ _)))
  refine congrArg (· ≫ _) (congrArg γT.proj.map (Prod.ext ?_ ?_))
  · rfl
  · change 𝟙 g = (ρ_ g).inv ≫ 𝟙 _ ≫ (ρ_ g).hom
    simp

omit [NatTrans.IsMonoidal α.hom] [K.Monoidal] in
/-- The identification on triples commutes with the balancings over `E`. -/
theorem pairExtension_balance
    (hα : ∀ z e, K.map (whiskeredMiddle (pairBox (C := C) γQ) (pairBoxMiddle γQ) z e) ≫
        α.hom.app (z ⊗ rightE e) =
      α.hom.app (z ⊗ leftE e) ≫
        whiskeredMiddle (tripleProj γP γT) (tripleMiddleE γP γT) z e)
    (c : C.carrier) (d : D.carrier) (e : E.carrier) (g : G.carrier) :
    (middleBalance γT.middle (γP.proj.obj (c, d)) e g).hom ≫
        α.inv.app (c, (d, (G.central.left.obj e).1 ⊗ g)) =
      γT.proj.map ((absorbRight γP.proj (H := P.rightFunctor) (G := D.rightFunctor)
          (fun e ↦ γP.rightIso.app e) c d e).hom ×ₘ 𝟙 g) ≫
        α.inv.app (c, (d ⊗ (D.central.right.obj e).1, g)) ≫
          K.map (𝟙 c ×ₘ (middleBalance γQ.middle d e g).hom) := by
  let Φ := tripleProj γP γT
  let box := pairBox (C := C) γQ
  let z : C.carrier × (D.carrier × G.carrier) := (c, (d, g))
  let f : (c, (d ⊗ (D.central.right.obj e).1, g)) ⟶ z ⊗ leftE e :=
    (ρ_ c).inv ×ₘ (𝟙 _ ×ₘ (ρ_ g).inv)
  let f' : z ⊗ rightE e ⟶ (c, (d, (G.central.left.obj e).1 ⊗ g)) :=
    (ρ_ c).hom ×ₘ ((ρ_ d).hom ×ₘ ((G.central.left.obj e).2.β g).inv)
  let W := whiskeredMiddle box (pairBoxMiddle γQ) z e
  have hQ : (𝟙 c ×ₘ (middleBalance γQ.middle d e g).hom) = box.map f ≫ W ≫ box.map f' := by
    have hw : W = (𝟙 (c ⊗ 𝟙_ C.carrier) ×ₘ _) := whiskeredMiddle_pairBoxMiddle γQ z e
    rw [hw, middleBalance_eq_whiskeredMiddle (fun e y ↦ γQ.middle_whiskerRight e y)]
    refine Prod.ext ?_ rfl
    change 𝟙 c = (ρ_ c).inv ≫ 𝟙 _ ≫ (ρ_ c).hom
    simp
  have hR : α.inv.app (c, (d ⊗ (D.central.right.obj e).1, g)) ≫
      K.map (𝟙 c ×ₘ (middleBalance γQ.middle d e g).hom) =
    Φ.map f ≫ whiskeredMiddle Φ (tripleMiddleE γP γT) z e ≫ Φ.map f' ≫
      α.inv.app (c, (d, (G.central.left.obj e).1 ⊗ g)) := by
    refine (congrArg (fun t ↦ α.inv.app _ ≫ K.map t) hQ).trans ?_
    refine (congrArg (_ ≫ ·) ((K.map_comp _ _).trans (congrArg (_ ≫ ·) (K.map_comp _ _)))).trans ?_
    refine map_junction α (a := 𝟙 _) (a' := 𝟙 _) (W := K.map W) ?_ (Category.comp_id _)
      (Category.id_comp _).symm
    rw [K.map_id, K.map_id, Category.id_comp]
    exact (hα z e).trans (Category.id_comp _).symm
  refine Eq.trans ?_ (congrArg (γT.proj.map ((absorbRight γP.proj (H := P.rightFunctor)
    (G := D.rightFunctor) (fun e ↦ γP.rightIso.app e) c d e).hom ×ₘ 𝟙 g) ≫ ·) hR).symm
  rw [middleBalance_eq_whiskeredMiddle (fun e y ↦ γT.middle_whiskerRight e y),
    whiskeredMiddle_tripleMiddleE]
  let w : P.carrier × G.carrier := (γP.proj.obj (c, d), g)
  let M := whiskeredMiddle (l := fun e ↦ (P.rightFunctor.obj e, 𝟙_ G.carrier))
    (r := fun e ↦ (𝟙_ P.carrier, G.leftFunctor.obj e)) γT.proj
    (fun e ↦ γT.middle.hom.app e) w e
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  change γT.proj.map _ ≫ M ≫ γT.proj.map _ ≫ _ =
    γT.proj.map _ ≫ γT.proj.map _ ≫ (γT.proj.map _ ≫ M ≫ γT.proj.map _) ≫ γT.proj.map _ ≫ _
  simp only [Category.assoc]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (γT.proj.map_comp_assoc _ _ _))
  refine Eq.trans ?_ (γT.proj.map_comp_assoc _ _ _)
  refine congr_arg₂ (fun a b ↦ a ≫ M ≫ b) (congrArg γT.proj.map (Prod.ext ?_ ?_))
    (Eq.trans ?_ (γT.proj.map_comp_assoc _ _ _))
  · let u : C.carrier × D.carrier := (c, d)
    let r : C.carrier × D.carrier := (𝟙_ C.carrier, D.rightFunctor.obj e)
    let v : u ⊗ r ⟶ (c, d ⊗ D.rightFunctor.obj e) := (ρ_ c).hom ×ₘ 𝟙 _
    let v' : (c, d ⊗ D.rightFunctor.obj e) ⟶ u ⊗ r := (ρ_ c).inv ×ₘ 𝟙 _
    have hv : v ≫ v' = 𝟙 _ := Prod.ext (ρ_ c).hom_inv_id (Category.id_comp _)
    let i : P.rightFunctor.obj e ≅ γP.proj.obj r := γP.rightIso.app e
    have h : (γP.proj.obj u ◁ i.hom ≫ μ γP.proj u r ≫ γP.proj.map v) ≫ γP.proj.map v' ≫
        δ γP.proj u r ≫ γP.proj.obj u ◁ i.inv = 𝟙 _ := by
      simp only [Category.assoc]
      rw [← γP.proj.map_comp_assoc, hv, γP.proj.map_id, Category.id_comp,
        Functor.Monoidal.μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id]
    exact h.symm
  · change (ρ_ g).inv = 𝟙 g ≫ (ρ_ g).inv ≫ 𝟙 _
    simp
  · refine congrArg (fun t ↦ γT.proj.map t ≫ _) (Prod.ext ?_ ?_)
    · exact Functor.LaxMonoidal.right_unitality γP.proj (c, d) |>.trans (Category.assoc _ _ _).symm
    · exact (Category.id_comp _).symm

end CentralAlgebraComposition

end Canon
