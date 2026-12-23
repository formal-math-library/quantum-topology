/-
The evaluation functor of Reshetikhin and Turaev on the centred objects of the category of
ribbon diagrams over the square is a braided monoidal functor that preserves the twist (Cooke,
Excision of skein categories and factorisation homology, Proposition 1.8; Turaev,
Theorem I.2.5).
-/
import Canon.Lemmas.RibbonGraph.Eval.ArcHom
import Canon.Lemmas.RibbonGraph.Eval.Functor
import Canon.Lemmas.TensorCat.BraidedFunctorGenerators
import Canon.Lemmas.TensorCat.NaturalLeft

/-!
# The evaluation functor on centred objects is a ribbon functor

Let `ev` be an evaluation of the `V`-coloured ribbon diagrams over the square between centred
objects, for a linear ribbon category `V`. The evaluation functor on the full subcategory of
centred objects is monoidal for the juxtaposition of diagrams, with the comparison of the
evaluation of a juxtaposition of objects with the tensor product of their evaluations as
tensorator. It carries the braiding of crossings to the braiding of `V` and the full turn to the
twist of `V`: this holds for single points by the conditions on `ev`, and every centred object
is isomorphic to a juxtaposition of single points.

The conditions on `ev` give the value of a juxtaposition with vertical ribbons only: on the
left of any diagram, and on the right of a diagram without coupons and without annular ribbons.
So the tensorator is natural in its second variable, and in its first variable along the
morphisms that consist of arcs. It is natural in its first variable along every morphism
because a morphism whiskered on the right by a single point is the morphism whiskered on the
left between two braidings, which consist of arcs and are preserved.

## Main definitions and results

* `RibbonGraphB.RibbonCat.centredTwist`: the full turn, as an automorphism of the identity
  functor of the category of centred objects.
* `RibbonGraphB.IsCentredEvaluation.evalHom_tensorHom_idHom_left`,
  `RibbonGraphB.IsCentredEvaluation.evalHom_tensorHom_idHom_right`: the evaluation of the
  juxtaposition of a morphism with an identity.
* `RibbonGraphB.IsCentredEvaluation.evalObjTensor_natural_left`,
  `RibbonGraphB.IsCentredEvaluation.evalObjTensor_natural_right`: the tensorator is natural.
* `RibbonGraphB.IsCentredEvaluation.functorMonoidal`: the monoidal structure of the evaluation
  functor.
* `RibbonGraphB.IsCentredEvaluation.functorBraided`: the evaluation functor is braided.
* `RibbonGraphB.IsCentredEvaluation.functor_map_twist`: the evaluation functor carries the
  full turn to the twist.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

namespace RibbonCat

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory

/-- The full turn of the centred objects: the twist of the category of ribbon diagrams over the
square, as an automorphism of the identity functor of its full subcategory of centred
objects. -/
def centredTwist : 𝟭 (centred k C).FullSubcategory ≅ 𝟭 (centred k C).FullSubcategory :=
  NatIso.ofComponents (fun A => (centred k C).isoMk ((twistIso k C).app A.obj))
    (fun f => ObjectProperty.hom_ext _ ((twistIso k C).hom.naturality f.hom))

/-- The full turn of the centred objects is a twist. -/
theorem isTwist_centredTwist : TensorCat.IsTwist (centredTwist k C) :=
  fun X Y => ObjectProperty.hom_ext _ (isTwist_twistIso k C X.obj Y.obj)

end RibbonCat

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [RightRigidCategory V]

open Boundary

namespace IsCentredEvaluation

variable {θ : 𝟭 V ≅ 𝟭 V}
  {ev : ∀ {A B : Boundary V}, A.IsCentred → B.IsCentred → Diagram A B →
    (A.evalObj ⟶ B.evalObj)}
  (hev : IsCentredEvaluation θ ev) (k : Type w) [CommRing k] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]

include hev

/-- The evaluation of the juxtaposition of the identity of a centred object with a morphism, on
its right, is the evaluation of the morphism whiskered on the left by the evaluation of the
object, between the tensor products of the evaluations of the objects. -/
theorem evalHom_tensorHom_idHom_left {X A B : Boundary V} (hX : X.IsCentred) (hA : A.IsCentred)
    (hB : B.IsCentred) (h : (X.tensor A).IsCentred) (h' : (X.tensor B).IsCentred)
    (g : RibbonCat.Hom k A B) :
    hev.evalHom k h h' (RibbonCat.tensorHom k (RibbonCat.idHom k X) g) =
      (evalObjTensor X A).inv ≫ X.evalObj ◁ hev.evalHom k hA hB g ≫ (evalObjTensor X B).hom := by
  obtain ⟨E, hE⟩ := X.exists_isVertical
  rw [RibbonCat.idHom_eq k hE]
  induction g using RibbonCat.hom_induction with
  | zero => simp
  | add g g' hg hg' =>
    simp only [map_add, hg, hg', MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
      Preadditive.comp_add]
  | smul y G =>
    obtain ⟨H, hH⟩ := E.exists_isTensor G
    simp only [map_smul, RibbonCat.tensorHom_toHom k hH, evalHom_toHom,
      hev.tensorLeft hX hA hB h h' hE hH, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul]

omit [MonoidalPreadditive V] [MonoidalLinear k V] in
/-- The evaluation of the juxtaposition of a morphism that consists of arcs with the identity
of a centred object, on its right, is the evaluation of the morphism whiskered on the right by
the evaluation of the object, between the tensor products of the evaluations of the objects. -/
theorem evalHom_tensorHom_idHom_right {A B X : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hX : X.IsCentred) (h : (A.tensor X).IsCentred) (h' : (B.tensor X).IsCentred)
    {f : RibbonCat.Hom k A B} (hf : RibbonCat.IsArcHom k f) :
    hev.evalHom k h h' (RibbonCat.tensorHom k f (RibbonCat.idHom k X)) =
      (evalObjTensor A X).inv ≫ hev.evalHom k hA hB f ▷ X.evalObj ≫ (evalObjTensor B X).hom := by
  obtain ⟨F, h0, hann, rfl⟩ := hf
  obtain ⟨E, hE⟩ := X.exists_isVertical
  obtain ⟨H, hH⟩ := F.exists_isTensor E
  rw [RibbonCat.idHom_eq k hE, RibbonCat.tensorHom_toHom k hH, evalHom_toHom, evalHom_toHom,
    hev.tensorRight hA hB hX h h' h0 hann hE hH]

omit [MonoidalPreadditive V] [MonoidalLinear k V] in
/-- The evaluation of morphisms on the associator. -/
theorem evalHom_assocHom {A B D : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hD : D.IsCentred) (h : ((A.tensor B).tensor D).IsCentred)
    (h' : (A.tensor (B.tensor D)).IsCentred) :
    hev.evalHom k h h' (RibbonCat.assocHom k A B D) = eqToHom (evalObj_assoc A B D) := by
  obtain ⟨E, hE⟩ := exists_diagram_associator A B D
  rw [RibbonCat.assocHom_eq k A B D hE, evalHom_toHom, hev.assoc hA hB hD h h' E hE]

omit [MonoidalPreadditive V] [MonoidalLinear k V] in
/-- The evaluation of morphisms on the left unitor. -/
theorem evalHom_leftUnitorHom {A : Boundary V} (hA : A.IsCentred)
    (h : (Boundary.empty.tensor A).IsCentred) :
    hev.evalHom k h hA (RibbonCat.leftUnitorHom k A) = eqToHom (evalObj_empty_tensor A) := by
  obtain ⟨E, hE⟩ := exists_diagram_leftUnitor A
  rw [RibbonCat.leftUnitorHom_eq k A hE, evalHom_toHom, hev.leftUnitor hA h E hE]

omit [MonoidalPreadditive V] [MonoidalLinear k V] in
/-- The evaluation of morphisms on the right unitor. -/
theorem evalHom_rightUnitorHom {A : Boundary V} (hA : A.IsCentred)
    (h : (A.tensor Boundary.empty).IsCentred) :
    hev.evalHom k h hA (RibbonCat.rightUnitorHom k A) = eqToHom (evalObj_tensor_empty A) := by
  obtain ⟨E, hE⟩ := exists_diagram_rightUnitor A
  rw [RibbonCat.rightUnitorHom_eq k A hE, evalHom_toHom, hev.rightUnitor hA h E hE]

/-- The tensorator is natural in the second variable. -/
theorem evalObjTensor_natural_right {A B X' : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hX' : X'.IsCentred) (h : (X'.tensor A).IsCentred) (h' : (X'.tensor B).IsCentred)
    (f : RibbonCat.Hom k A B) :
    evalObj X' ◁ hev.evalHom k hA hB f ≫ (evalObjTensor X' B).hom =
      (evalObjTensor X' A).hom ≫
        hev.evalHom k h h' (RibbonCat.tensorHom k (RibbonCat.idHom k X') f) := by
  rw [hev.evalHom_tensorHom_idHom_left k hX' hA hB h h', Iso.hom_inv_id_assoc]

omit [MonoidalPreadditive V] [MonoidalLinear k V] in
/-- The tensorator is natural in the first variable along the morphisms that consist of
arcs. -/
theorem evalObjTensor_natural_left_of_isArcHom {A B X' : Boundary V} (hA : A.IsCentred)
    (hB : B.IsCentred) (hX' : X'.IsCentred) (h : (A.tensor X').IsCentred)
    (h' : (B.tensor X').IsCentred) {f : RibbonCat.Hom k A B} (hf : RibbonCat.IsArcHom k f) :
    hev.evalHom k hA hB f ▷ evalObj X' ≫ (evalObjTensor B X').hom =
      (evalObjTensor A X').hom ≫
        hev.evalHom k h h' (RibbonCat.tensorHom k f (RibbonCat.idHom k X')) := by
  rw [hev.evalHom_tensorHom_idHom_right k hA hB hX' h h' hf, Iso.hom_inv_id_assoc]

omit [MonoidalPreadditive V] [MonoidalLinear k V] in
/-- The evaluation of the braiding of two single points at the centre of the square, framed by
the first coordinate direction, is the braiding of their evaluations, between the
tensorators. -/
theorem evalObjTensor_comp_evalHom_braidHom {P Q : Boundary V} {X Y : V} {d e : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hQ : Q.pts = {((1 / 2, 1 / 2), (1, 0), Y, e)}) (h : (P.tensor Q).IsCentred)
    (h' : (Q.tensor P).IsCentred) :
    (evalObjTensor P Q).hom ≫ hev.evalHom k h h' (RibbonCat.braidHom k P Q) =
      (β_ (evalObj P) (evalObj Q)).hom ≫ (evalObjTensor Q P).hom := by
  obtain ⟨E, hE⟩ := exists_diagram_braiding P Q
  rw [RibbonCat.braidHom_eq k P Q hE, evalHom_toHom, hev.braid P Q X Y d e hP hQ h h' E hE,
    Iso.hom_inv_id_assoc]

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory

omit [MonoidalPreadditive V] [MonoidalLinear k V] in
/-- The tensorator is compatible with the associators. -/
theorem evalObjTensor_associativity (A B D : (RibbonCat.centred k V).FullSubcategory) :
    (evalObjTensor A.obj B.obj).hom ▷ (hev.functor k).obj D ≫
        (evalObjTensor (A ⊗ B).obj D.obj).hom ≫ (hev.functor k).map (α_ A B D).hom =
      (α_ ((hev.functor k).obj A) ((hev.functor k).obj B) ((hev.functor k).obj D)).hom ≫
        (hev.functor k).obj A ◁ (evalObjTensor B.obj D.obj).hom ≫
          (evalObjTensor A.obj (B ⊗ D).obj).hom :=
  (congrArg (fun g => (evalObjTensor A.obj B.obj).hom ▷ evalObj D.obj ≫
    (evalObjTensor (A.obj.tensor B.obj) D.obj).hom ≫ g)
    (hev.evalHom_assocHom k A.property B.property D.property ((A ⊗ B) ⊗ D).property
      (A ⊗ (B ⊗ D)).property)).trans (evalObjTensor_assoc A.obj B.obj D.obj)

omit [MonoidalPreadditive V] [MonoidalLinear k V] in
/-- The tensorator is compatible with the left unitors. -/
theorem evalObjTensor_left_unitality (A : (RibbonCat.centred k V).FullSubcategory) :
    (λ_ ((hev.functor k).obj A)).hom =
      eqToHom evalObj_empty.symm ▷ (hev.functor k).obj A ≫
        (evalObjTensor (𝟙_ (RibbonCat.centred k V).FullSubcategory).obj A.obj).hom ≫
          (hev.functor k).map (λ_ A).hom :=
  ((congrArg (fun g => eqToHom evalObj_empty.symm ▷ evalObj A.obj ≫
    (evalObjTensor empty A.obj).hom ≫ g)
    (hev.evalHom_leftUnitorHom k A.property (𝟙_ _ ⊗ A).property)).trans
      (evalObjTensor_empty_left A.obj)).symm

omit [MonoidalPreadditive V] [MonoidalLinear k V] in
/-- The tensorator is compatible with the right unitors. -/
theorem evalObjTensor_right_unitality (A : (RibbonCat.centred k V).FullSubcategory) :
    (ρ_ ((hev.functor k).obj A)).hom =
      (hev.functor k).obj A ◁ eqToHom evalObj_empty.symm ≫
        (evalObjTensor A.obj (𝟙_ (RibbonCat.centred k V).FullSubcategory).obj).hom ≫
          (hev.functor k).map (ρ_ A).hom :=
  ((congrArg (fun g => evalObj A.obj ◁ eqToHom evalObj_empty.symm ≫
    (evalObjTensor A.obj empty).hom ≫ g)
    (hev.evalHom_rightUnitorHom k A.property (A ⊗ 𝟙_ _).property)).trans
      (evalObjTensor_empty_right A.obj)).symm

/-- **The tensorator is natural in the first variable.** It is so along the morphisms that
consist of arcs; every centred object is obtained from single points at the centre of the
square by juxtaposition and by isomorphisms that consist of arcs; and the braidings of two such
points consist of arcs and are preserved. -/
theorem evalObjTensor_natural_left {A B X' : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hX' : X'.IsCentred) (h : (A.tensor X').IsCentred) (h' : (B.tensor X').IsCentred)
    (f : RibbonCat.Hom k A B) :
    hev.evalHom k hA hB f ▷ evalObj X' ≫ (evalObjTensor B X').hom =
      (evalObjTensor A X').hom ≫
        hev.evalHom k h h' (RibbonCat.tensorHom k f (RibbonCat.idHom k X')) :=
  TensorCat.natural_left_of_generators (hev.functor k) (eqToIso evalObj_empty.symm)
    (fun A B => evalObjTensor A.obj B.obj)
    (fun {A B} X' f => hev.evalObjTensor_natural_right k A.property B.property X'.property
      (X' ⊗ A).property (X' ⊗ B).property f.hom)
    (hev.evalObjTensor_associativity k) (hev.evalObjTensor_left_unitality k)
    (hev.evalObjTensor_right_unitality k)
    (fun P => ∃ (X : V) (d : Bool), Boundary.pts P.obj = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (fun {_ _} f => RibbonCat.IsArcHom k f.hom)
    (fun {A B} _ hf X' => hev.evalObjTensor_natural_left_of_isArcHom k A.property B.property
      X'.property (A ⊗ X').property (B ⊗ X').property hf)
    (fun _ empty tensor iso => RibbonCat.induction_points_centred_of_arcs k empty
      (fun P B X d hP hB => tensor P B ⟨X, d, hP⟩ hB) iso)
    (fun P Q _ _ => RibbonCat.isArcHom_braidHom k P.obj Q.obj)
    (fun P Q ⟨_, _, hP⟩ ⟨_, _, hQ⟩ => hev.evalObjTensor_comp_evalHom_braidHom k hP hQ
      (P ⊗ Q).property (Q ⊗ P).property)
    (A := ⟨A, hA⟩) (B := ⟨B, hB⟩) (ObjectProperty.homMk f) ⟨X', hX'⟩

/-- The data of the monoidal structure of the evaluation functor on centred objects: the unit
object is sent to the unit object, and the evaluation of a juxtaposition is the tensor product
of the evaluations. -/
def coreMonoidal : (hev.functor k).CoreMonoidal where
  εIso := eqToIso evalObj_empty.symm
  μIso A B := evalObjTensor A.obj B.obj
  μIso_hom_natural_left {A B} f X' :=
    hev.evalObjTensor_natural_left k A.property B.property X'.property (A ⊗ X').property
      (B ⊗ X').property f.hom
  μIso_hom_natural_right {A B} X' f :=
    hev.evalObjTensor_natural_right k A.property B.property X'.property (X' ⊗ A).property
      (X' ⊗ B).property f.hom
  associativity := hev.evalObjTensor_associativity k
  left_unitality := hev.evalObjTensor_left_unitality k
  right_unitality := hev.evalObjTensor_right_unitality k

/-- **The monoidal structure of the evaluation functor** on centred objects, for the
juxtaposition of diagrams. -/
@[instance_reducible]
def functorMonoidal : (hev.functor k).Monoidal :=
  (hev.coreMonoidal k).toMonoidal

attribute [local instance] functorMonoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The evaluation functor preserves the braiding of two single points at the centre of the
square, framed by the first coordinate direction. -/
theorem functor_braidedAt_point (P Q : (RibbonCat.centred k V).FullSubcategory) {X Y : V}
    {d e : Bool} (hP : Boundary.pts P.obj = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hQ : Boundary.pts Q.obj = {((1 / 2, 1 / 2), (1, 0), Y, e)}) :
    μ (hev.functor k) P Q ≫ (hev.functor k).map (β_ P Q).hom =
      (β_ ((hev.functor k).obj P) ((hev.functor k).obj Q)).hom ≫ μ (hev.functor k) Q P :=
  hev.evalObjTensor_comp_evalHom_braidHom k hP hQ (P ⊗ Q).property (Q ⊗ P).property

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- **The evaluation functor preserves the braiding**: it carries the crossing of two centred
objects to the braiding of their evaluations. -/
theorem functor_braidedAt (A B : (RibbonCat.centred k V).FullSubcategory) :
    μ (hev.functor k) A B ≫ (hev.functor k).map (β_ A B).hom =
      (β_ ((hev.functor k).obj A) ((hev.functor k).obj B)).hom ≫ μ (hev.functor k) B A := by
  have step : ∀ (P : (RibbonCat.centred k V).FullSubcategory) (X : V) (d : Bool),
      Boundary.pts P.obj = {((1 / 2, 1 / 2), (1, 0), X, d)} →
      ∀ B : (RibbonCat.centred k V).FullSubcategory,
        μ (hev.functor k) P B ≫ (hev.functor k).map (β_ P B).hom =
          (β_ ((hev.functor k).obj P) ((hev.functor k).obj B)).hom ≫ μ (hev.functor k) B P := by
    intro P X d hP B
    refine RibbonCat.induction_points_centred k
      (motive := fun B : (RibbonCat.centred k V).FullSubcategory =>
        μ (hev.functor k) P B ≫ (hev.functor k).map (β_ P B).hom =
          (β_ ((hev.functor k).obj P) ((hev.functor k).obj B)).hom ≫ μ (hev.functor k) B P)
      ?_ ?_ ?_ B
    · exact TensorCat.braidedAt_unit_right (hev.functor k) P
    · intro Q B' Y e hQ hB'
      exact TensorCat.braidedAt_tensor_right (hev.functor k) (X := P) (Y := Q) (Z := B')
        (hev.functor_braidedAt_point k P Q hP hQ) hB'
    · rintro B₁ B₂ ⟨i⟩ h
      exact TensorCat.braidedAt_of_iso (hev.functor k) (Iso.refl P) i h
  refine RibbonCat.induction_points_centred k
    (motive := fun A : (RibbonCat.centred k V).FullSubcategory =>
      μ (hev.functor k) A B ≫ (hev.functor k).map (β_ A B).hom =
        (β_ ((hev.functor k).obj A) ((hev.functor k).obj B)).hom ≫ μ (hev.functor k) B A)
    ?_ ?_ ?_ A
  · exact TensorCat.braidedAt_unit_left (hev.functor k) B
  · intro P A' X d hP hA'
    exact TensorCat.braidedAt_tensor_left (hev.functor k) (X := P) (Y := A') (Z := B)
      (step P X d hP B) hA'
  · rintro A₁ A₂ ⟨i⟩ h
    exact TensorCat.braidedAt_of_iso (hev.functor k) i (Iso.refl B) h

/-- **The evaluation functor on centred objects is braided.** -/
@[instance_reducible]
def functorBraided : (hev.functor k).Braided :=
  { hev.functorMonoidal k with braided := hev.functor_braidedAt k }

/-- **The evaluation functor preserves the twist**: it carries the full turn of a centred
object to the component of the twist `θ` of `V` at its evaluation, when `θ` is a twist. -/
theorem functor_map_twist (hθ : TensorCat.IsTwist θ)
    (A : (RibbonCat.centred k V).FullSubcategory) :
    (hev.functor k).map ((RibbonCat.centredTwist k V).hom.app A) =
      θ.hom.app ((hev.functor k).obj A) := by
  refine RibbonCat.induction_points_centred k
    (motive := fun A : (RibbonCat.centred k V).FullSubcategory =>
      (hev.functor k).map ((RibbonCat.centredTwist k V).hom.app A) =
        θ.hom.app ((hev.functor k).obj A)) ?_ ?_ ?_ A
  · exact TensorCat.map_twist_unit (RibbonCat.isTwist_centredTwist k V) hθ
  · intro P B X d hP hB
    have hPt : hev.evalHom k P.property P.property (RibbonCat.twistHom k P.obj) =
        θ.hom.app (evalObj P.obj) := by
      obtain ⟨E, hE⟩ := exists_diagram_twist P.obj
      rw [RibbonCat.twistHom_eq k P.obj hE]
      exact (hev.evalHom_toHom k _ _ E).trans (hev.twist P.obj X d hP _ E hE)
    exact TensorCat.map_twist_tensor (RibbonCat.isTwist_centredTwist k V) hθ (X := P) (Y := B)
      (hev.functor_braidedAt k P B) (hev.functor_braidedAt k B P) hPt hB
  · rintro A₁ A₂ ⟨i⟩ h
    exact TensorCat.map_twist_of_iso i h

end IsCentredEvaluation

end RibbonGraphB

end
