import Canon.Lemmas.Tangle.Ribbon.Braiding
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal functors on the presented ribbon category which agree on the generating object

Two monoidal functors from the ribbon category presented by crossings, cups and caps to a braided
monoidal category, which send the crossings to the braiding, have the same value at the strand
`[true]` and send the positive curl of that strand to morphisms which correspond under this
equality, are isomorphic by exactly one monoidal natural isomorphism which is the identity at
the strand `[true]`. This is the uniqueness half of the universal property of the category of
framed tangles.

The isomorphism at the strand `[false]` is the mate of the identity, for the pairings which are
the images of the cup and the cap of sign `true`. It is natural at the crossings because both
functors send them to the braiding. It is natural at the cup and the cap of sign `false` because
the cap of sign `false` closes the positive curl of the strand `[true]`, and a morphism which
closes a curl is determined by the curl (`CategoryTheory.ExactPairing.curl_injective`).

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open CategoryTheory MonoidalCategory

universe v u v₁ u₁

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace ExactPairing

variable {A B A' B' : C} [ExactPairing A B] [ExactPairing A' B']

/-- The curl of the left partner `A` of an exact pairing `(A, B)` in a braided monoidal category,
closed by a morphism `c : A ⊗ B ⟶ 𝟙_ C`: insert the coevaluation on the right of `A`, braid the
two copies of `A`, and contract the second copy with `B` through `c`. -/
def curl (c : A ⊗ B ⟶ 𝟙_ C) : A ⟶ A :=
  (ρ_ A).inv ≫ A ◁ η_ A B ≫ (α_ A A B).inv ≫ (β_ A A).hom ▷ B ≫ (α_ A A B).hom ≫ A ◁ c ≫
    (ρ_ A).hom

/-- The curl closed by `c` is the morphism which corresponds to `c` composed with the inverse
braiding under the adjunction of the pairing. -/
theorem curl_eq (c : A ⊗ B ⟶ 𝟙_ C) :
    curl c = (λ_ A).inv ≫ η_ A B ▷ A ≫ (α_ A B A).hom ≫ A ◁ ((β_ A B).inv ≫ c) ≫ (ρ_ A).hom := by
  have h : (β_ A A).hom ▷ B = (α_ A A B).hom ≫ (β_ A (A ⊗ B)).hom ≫ (α_ A B A).hom ≫
      A ◁ (β_ A B).inv ≫ (α_ A A B).inv := by
    rw [← cancel_mono (α_ A A B).hom, ← cancel_mono (A ◁ (β_ A B).hom)]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← MonoidalCategory.whiskerLeft_comp]
    simp
  unfold curl
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right]
  simp

/-- A morphism which closes a curl is determined by the curl. -/
theorem curl_injective : Function.Injective (curl : (A ⊗ B ⟶ 𝟙_ C) → (A ⟶ A)) := by
  intro c c' h
  rw [curl_eq, curl_eq] at h
  have h' : (tensorLeftHomEquiv A A B (𝟙_ C)) ((β_ A B).inv ≫ c) =
      (tensorLeftHomEquiv A A B (𝟙_ C)) ((β_ A B).inv ≫ c') := by
    simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
    rw [← cancel_mono (ρ_ A).hom]
    simpa using h
  exact (cancel_epi _).mp ((tensorLeftHomEquiv A A B (𝟙_ C)).injective h')

/-- Morphisms `u : A ⟶ A'` and `v : B ⟶ B'` which carry the coevaluation of one exact pairing to
that of another intertwine the curl closed by `(u ⊗ₘ v) ≫ c'` with the curl closed by `c'`. -/
theorem curl_naturality (u : A ⟶ A') (v : B ⟶ B') (hη : η_ A B ≫ (u ⊗ₘ v) = η_ A' B')
    (c' : A' ⊗ B' ⟶ 𝟙_ C) : curl ((u ⊗ₘ v) ≫ c') ≫ u = u ≫ curl c' := by
  have h1 : u ≫ (ρ_ A').inv ≫ A' ◁ η_ A' B' = (ρ_ A).inv ≫ A ◁ η_ A B ≫ (u ⊗ₘ (u ⊗ₘ v)) := by
    rw [← hη, tensorHom_def' u (u ⊗ₘ v), ← MonoidalCategory.whiskerLeft_comp_assoc,
      whisker_exchange, rightUnitor_inv_naturality_assoc]
  have h2 : (u ⊗ₘ (u ⊗ₘ v)) ≫ (α_ A' A' B').inv ≫ (β_ A' A').hom ▷ B' ≫ (α_ A' A' B').hom =
      (α_ A A B).inv ≫ (β_ A A).hom ▷ B ≫ (α_ A A B).hom ≫ (u ⊗ₘ (u ⊗ₘ v)) := by
    rw [associator_inv_naturality_assoc, ← associator_naturality, tensorHom_def (u ⊗ₘ u) v]
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality, whisker_exchange_assoc]
  have h3 : (u ⊗ₘ (u ⊗ₘ v)) ≫ A' ◁ c' ≫ (ρ_ A').hom = A ◁ ((u ⊗ₘ v) ≫ c') ≫ (ρ_ A).hom ≫ u := by
    rw [tensorHom_def u (u ⊗ₘ v), Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← rightUnitor_naturality, ← whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
  unfold curl
  simp only [Category.assoc]
  rw [← h3, ← reassoc_of% h2, reassoc_of% h1]

/-- If an isomorphism `u : A ⟶ A'` and a morphism `v : B ⟶ B'` carry the coevaluation of one
exact pairing to that of another, and `u` intertwines the curls closed by `c` and by `c'`, then
`u` and `v` carry `c'` to `c`. -/
theorem tensorHom_comp_eq_of_curl (u : A ⟶ A') [IsIso u] (v : B ⟶ B')
    (hη : η_ A B ≫ (u ⊗ₘ v) = η_ A' B') (c : A ⊗ B ⟶ 𝟙_ C) (c' : A' ⊗ B' ⟶ 𝟙_ C)
    (h : curl c ≫ u = u ≫ curl c') : (u ⊗ₘ v) ≫ c' = c := by
  refine curl_injective ?_
  rw [← cancel_mono u, h, curl_naturality u v hη c']

end ExactPairing

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

/-- A monoidal functor to a braided monoidal category which sends an endomorphism `x` of `P ⊗ P`
to the braiding sends the curl of `P` through `x`, for an exact pairing `(P, Q)`, closed by a
morphism `c`, to the curl of the image pairing closed by the image of `c`. -/
theorem Functor.Monoidal.map_curl (F : D ⥤ C) [F.Monoidal] (P Q : D) [ExactPairing P Q]
    (x : P ⊗ P ⟶ P ⊗ P) (c : P ⊗ Q ⟶ 𝟙_ D)
    (hx : F.map x = δ F P P ≫ (β_ (F.obj P) (F.obj P)).hom ≫ μ F P P) :
    F.map ((ρ_ P).inv ≫ P ◁ η_ P Q ≫ (α_ P P Q).inv ≫ x ▷ Q ≫ (α_ P P Q).hom ≫ P ◁ c ≫
      (ρ_ P).hom) =
      @ExactPairing.curl C _ _ _ (F.obj P) (F.obj Q) (Functor.Monoidal.mapExactPairing F P Q)
        (μ F P Q ≫ F.map c ≫ η F) := by
  have hη : @ExactPairing.coevaluation C _ _ (F.obj P) (F.obj Q)
      (Functor.Monoidal.mapExactPairing F P Q) = ε F ≫ F.map (η_ P Q) ≫ δ F P Q := rfl
  unfold ExactPairing.curl
  rw [hη]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_rightUnitor_inv, hx, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc]

/-- A monoidal family between two monoidal functors to a braided monoidal category is natural at
every morphism `x : P ⊗ Q ⟶ Q ⊗ P` which both functors send to the braiding. -/
theorem IsMonoidalFamily.natural_of_map_eq_braiding {F G : D ⥤ C} [F.Monoidal] [G.Monoidal]
    {a : ∀ X, F.obj X ⟶ G.obj X} (ha : IsMonoidalFamily a) {P Q : D} (x : P ⊗ Q ⟶ Q ⊗ P)
    (hF : F.map x = δ F P Q ≫ (β_ (F.obj P) (F.obj Q)).hom ≫ μ F Q P)
    (hG : G.map x = δ G P Q ≫ (β_ (G.obj P) (G.obj Q)).hom ≫ μ G Q P) :
    F.map x ≫ a (Q ⊗ P) = a (P ⊗ Q) ≫ G.map x := by
  rw [ha.app_tensor, ha.app_tensor, hF, hG]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← BraidedCategory.braiding_naturality_assoc]

end CategoryTheory

namespace TangleB

namespace RibbonCat

open Autonomous.WordCat Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Proj

variable (F : RibbonCat ⥤ C) [F.Monoidal]

/-- The tensor comparison of the composite of the projection with a monoidal functor is that of
the functor: the projection is strict. -/
theorem μ_proj_comp (X Y : Diag) : μ (proj ⋙ F) X Y = μ F (proj.obj X) (proj.obj Y) :=
  (Functor.LaxMonoidal.comp_μ proj F X Y).trans
    ((congrArg (fun k => μ F (proj.obj X) (proj.obj Y) ≫ k) (F.map_id _)).trans
      (Category.comp_id _))

/-- The inverse tensor comparison of the composite of the projection with a monoidal functor is
that of the functor. -/
theorem δ_proj_comp (X Y : Diag) : δ (proj ⋙ F) X Y = δ F (proj.obj X) (proj.obj Y) :=
  (Functor.OplaxMonoidal.comp_δ proj F X Y).trans
    ((congrArg (fun k => k ≫ δ F (proj.obj X) (proj.obj Y)) (F.map_id _)).trans
      (Category.id_comp _))

/-- The unit comparison of the composite of the projection with a monoidal functor is that of
the functor. -/
theorem ε_proj_comp : ε (proj ⋙ F) = ε F :=
  (Functor.LaxMonoidal.comp_ε proj F).trans
    ((congrArg (fun k => ε F ≫ k) (F.map_id _)).trans (Category.comp_id _))

end Proj

section Uniqueness

variable (F G : RibbonCat ⥤ C) [F.Monoidal] [G.Monoidal]

/-- The exact pairing of the strand `[true]` with the strand `[false]`, by the cup and the cap
of sign `true`. -/
abbrev strandPairing : ExactPairing (Obj.mk [true] : Diag) (Obj.mk [false]) :=
  exactPairingOfEq (S := sig) true false rfl

/-- The image of the pairing of the strands `[true]` and `[false]` under a monoidal functor. -/
abbrev imagePairing (F' : Diag ⥤ C) [F'.Monoidal] :
    ExactPairing (F'.obj (Obj.mk [true])) (F'.obj (Obj.mk [false])) :=
  @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F' _ (Obj.mk [true]) (Obj.mk [false]) strandPairing

variable {F G} (e : F.obj (pt true) = G.obj (pt true))

/-- The isomorphisms between the values of two monoidal functors at the one-strand objects: the
given equality at the strand `[true]`, and its mate at the strand `[false]`. -/
def strandIso : ∀ x : sig.Label, (proj ⋙ F).obj (Obj.mk [x]) ≅ (proj ⋙ G).obj (Obj.mk [x])
  | true => eqToIso e
  | false => @ExactPairing.rightMateIso C _ _ _ _ _ _ (imagePairing (proj ⋙ F))
      (imagePairing (proj ⋙ G)) (eqToIso e)

/-- The family of isomorphisms on all objects which extends `strandIso`. -/
def strandFamily (X : Diag) : (proj ⋙ F).obj X ⟶ (proj ⋙ G).obj X :=
  (extendIso (proj ⋙ F) (proj ⋙ G) (strandIso e) X.as).hom

theorem strandFamily_isMonoidalFamily :
    IsMonoidalFamily (F := proj ⋙ F) (G := proj ⋙ G) (strandFamily e) :=
  extendIso_isMonoidalFamily (strandIso e)

/-- The isomorphisms at the two strands carry the coevaluation of the image under the first
functor of the pairing of the strands `[true]` and `[false]` to that of its image under the
second. -/
theorem strandIso_coevaluation :
    @ExactPairing.coevaluation C _ _ _ _ (imagePairing (proj ⋙ F)) ≫
        ((strandIso e true).hom ⊗ₘ (strandIso e false).hom) =
      @ExactPairing.coevaluation C _ _ _ _ (imagePairing (proj ⋙ G)) :=
  @ExactPairing.coevaluation_comp_rightMateIso C _ _ _ _ _ _ (imagePairing (proj ⋙ F))
    (imagePairing (proj ⋙ G)) (eqToIso e)

/-- The isomorphisms at the two strands carry the evaluation of the image under the second
functor of the pairing of the strands `[true]` and `[false]` to that of its image under the
first. -/
theorem strandIso_evaluation :
    ((strandIso e false).hom ⊗ₘ (strandIso e true).hom) ≫
        @ExactPairing.evaluation C _ _ _ _ (imagePairing (proj ⋙ G)) =
      @ExactPairing.evaluation C _ _ _ _ (imagePairing (proj ⋙ F)) :=
  @ExactPairing.rightMateIso_comp_evaluation C _ _ _ _ _ _ (imagePairing (proj ⋙ F))
    (imagePairing (proj ⋙ G)) (eqToIso e)

variable [BraidedCategory C]
  (hF : ∀ s t : Bool, F.map (X s t).hom =
    δ F (pt s) (pt t) ≫ (β_ (F.obj (pt s)) (F.obj (pt t))).hom ≫ μ F (pt t) (pt s))
  (hG : ∀ s t : Bool, G.map (X s t).hom =
    δ G (pt s) (pt t) ≫ (β_ (G.obj (pt s)) (G.obj (pt t))).hom ≫ μ G (pt t) (pt s))

include hF in
/-- The composite of the projection with a functor which sends the crossings to the braiding
sends the positive crossings of the planar diagrams to the braiding. -/
theorem map_cross_true (s t : Bool) : (proj ⋙ F).map (Diag.cross true s t) =
    δ (proj ⋙ F) (Diag.pt s) (Diag.pt t) ≫
      (β_ ((proj ⋙ F).obj (Diag.pt s)) ((proj ⋙ F).obj (Diag.pt t))).hom ≫
        μ (proj ⋙ F) (Diag.pt t) (Diag.pt s) := by
  rw [δ_proj_comp, μ_proj_comp]
  exact hF s t

include hF hG in
/-- The family is natural at the positive crossings. -/
theorem strandFamily_natural_cross_true (s t : Bool) :
    (proj ⋙ F).map (Diag.cross true s t) ≫ strandFamily e (Diag.pt t ⊗ Diag.pt s) =
      strandFamily e (Diag.pt s ⊗ Diag.pt t) ≫ (proj ⋙ G).map (Diag.cross true s t) :=
  (strandFamily_isMonoidalFamily e).natural_of_map_eq_braiding _ (map_cross_true hF s t)
    (map_cross_true hG s t)

include hF hG in
/-- The family is natural at the negative crossings. -/
theorem strandFamily_natural_cross_false (s t : Bool) :
    (proj ⋙ F).map (Diag.cross false s t) ≫ strandFamily e (Diag.pt t ⊗ Diag.pt s) =
      strandFamily e (Diag.pt s ⊗ Diag.pt t) ≫ (proj ⋙ G).map (Diag.cross false s t) :=
  Functor.family_natural_inv (F := F) (G := G) (fun Y : RibbonCat => strandFamily e Y.as) (X t s)
    (strandFamily_natural_cross_true e hF hG t s)

variable (hθ : F.map (proj.map (Diag.curlR true true)) ≫ eqToHom e =
    eqToHom e ≫ G.map (proj.map (Diag.curlR true true)))

include hF hG hθ in
/-- The isomorphisms at the two strands carry the image under the second functor of the cap of
sign `false` to its image under the first. -/
theorem strandIso_cap_false :
    ((strandIso e true).hom ⊗ₘ (strandIso e false).hom) ≫
        (μ (proj ⋙ G) (Obj.mk [true]) (Obj.mk [false]) ≫ (proj ⋙ G).map (Diag.cap' true) ≫
          η (proj ⋙ G)) =
      μ (proj ⋙ F) (Obj.mk [true]) (Obj.mk [false]) ≫ (proj ⋙ F).map (Diag.cap' true) ≫
        η (proj ⋙ F) := by
  have h1 := @Functor.Monoidal.map_curl C _ _ _ Diag _ _ (proj ⋙ F) _ (Obj.mk [true])
    (Obj.mk [false]) strandPairing (Diag.cross true true true) (Diag.cap' true)
    (map_cross_true hF true true)
  have h2 := @Functor.Monoidal.map_curl C _ _ _ Diag _ _ (proj ⋙ G) _ (Obj.mk [true])
    (Obj.mk [false]) strandPairing (Diag.cross true true true) (Diag.cap' true)
    (map_cross_true hG true true)
  have : IsIso (strandIso e true).hom := inferInstance
  refine @ExactPairing.tensorHom_comp_eq_of_curl C _ _ _ _ _ _ _ (imagePairing (proj ⋙ F))
    (imagePairing (proj ⋙ G)) (strandIso e true).hom _ (strandIso e false).hom
    (strandIso_coevaluation e) _ _ ?_
  exact (congrArg (fun k => k ≫ (strandIso e true).hom) h1.symm).trans
    (hθ.trans (congrArg (fun k => (strandIso e true).hom ≫ k) h2))

/-- The exact pairing of the strand `[false]` with the strand `[true]`, by the cup and the cap
of sign `false`. -/
abbrev strandPairing' : ExactPairing (Obj.mk [false] : Diag) (Obj.mk [true]) :=
  exactPairingOfEq (S := sig) false true rfl

/-- The image of the pairing of the strands `[false]` and `[true]` under a monoidal functor. -/
abbrev imagePairing' (F' : Diag ⥤ C) [F'.Monoidal] :
    ExactPairing (F'.obj (Obj.mk [false])) (F'.obj (Obj.mk [true])) :=
  @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F' _ (Obj.mk [false]) (Obj.mk [true])
    strandPairing'

include hF hG hθ in
/-- The isomorphisms at the two strands carry the image under the first functor of the cup of
sign `false` to its image under the second. -/
theorem strandIso_cup_false :
    @ExactPairing.coevaluation C _ _ _ _ (imagePairing' (proj ⋙ F)) ≫
        ((strandIso e false).hom ⊗ₘ (strandIso e true).hom) =
      @ExactPairing.coevaluation C _ _ _ _ (imagePairing' (proj ⋙ G)) := by
  have h := @ExactPairing.eq_mateIso_hom C _ _ _ _ _ _ (imagePairing' (proj ⋙ F))
    (imagePairing' (proj ⋙ G)) (strandIso e true) (strandIso e false).hom
    (strandIso_cap_false e hF hG hθ)
  rw [h]
  exact @ExactPairing.coevaluation_comp_mateIso C _ _ _ _ _ _ (imagePairing' (proj ⋙ F))
    (imagePairing' (proj ⋙ G)) (strandIso e true)

include hF hG hθ in
/-- The family is natural at every generator. -/
theorem strandFamily_natural_genHom (g : Gen sig) :
    (proj ⋙ F).map (genHom g) ≫ (extendIso (proj ⋙ F) (proj ⋙ G) (strandIso e) g.cod).hom =
      (extendIso (proj ⋙ F) (proj ⋙ G) (strandIso e) g.dom).hom ≫ (proj ⋙ G).map (genHom g) := by
  cases g with
  | box b =>
    obtain ⟨p, s, t⟩ := b
    cases p
    · exact strandFamily_natural_cross_false e hF hG s t
    · exact strandFamily_natural_cross_true e hF hG s t
  | cup x =>
    refine (extendIso_natural_cup_iff (strandIso e) x).mpr ?_
    revert x
    intro (x : Bool)
    cases x
    · exact strandIso_cup_false e hF hG hθ
    · exact strandIso_coevaluation e
  | cap x =>
    refine (extendIso_natural_cap_iff (strandIso e) x).mpr ?_
    revert x
    intro (x : Bool)
    cases x
    · exact strandIso_cap_false e hF hG hθ
    · exact strandIso_evaluation e

include hF hG hθ in
/-- The family is natural at every morphism of the presented ribbon category. -/
theorem strandFamily_natural {Y Z : RibbonCat} (f : Y ⟶ Z) :
    F.map f ≫ strandFamily e Z.as = strandFamily e Y.as ≫ G.map f := by
  induction f using MonoidalQuotient.hom_induction with | _ f =>
  exact natural_of_genHom (strandFamily_isMonoidalFamily e)
    (strandFamily_natural_genHom e hF hG hθ) f

/-- The natural isomorphism between two monoidal functors on the presented ribbon category which
send the crossings to the braiding, have the same value at the strand `[true]` and whose values
at the positive curl of this strand correspond: its component at the strand `[true]` is the
given equality, and its component at the strand `[false]` is the mate of this equality. -/
def strandNatIso : F ≅ G :=
  NatIso.ofComponents
    (fun Y : RibbonCat => extendIso (proj ⋙ F) (proj ⋙ G) (strandIso e) Y.as.as)
    (fun f => strandFamily_natural e hF hG hθ f)

/-- The natural isomorphism `strandNatIso` is the given equality at the strand `[true]`. -/
theorem strandNatIso_hom_app_pt_true : (strandNatIso e hF hG hθ).hom.app (pt true) = eqToHom e :=
  rfl

/-- The natural isomorphism `strandNatIso` is monoidal. -/
theorem strandNatIso_isMonoidal : NatTrans.IsMonoidal (strandNatIso e hF hG hθ).hom where
  unit := by
    have h := (strandFamily_isMonoidalFamily e).unit
    rw [ε_proj_comp, ε_proj_comp] at h
    exact h
  tensor Y Z := by
    have h := (strandFamily_isMonoidalFamily e).tensor Y.as Z.as
    rw [μ_proj_comp, μ_proj_comp] at h
    exact h

omit [BraidedCategory C] in
/-- Two monoidal natural transformations between monoidal functors on the presented ribbon
category which agree at the strand `[true]` are equal. -/
theorem natTrans_ext_of_pt_true (α β : F ⟶ G) [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β]
    (h : α.app (pt true) = β.app (pt true)) : α = β := by
  have h' : Functor.whiskerLeft proj α = Functor.whiskerLeft proj β := by
    refine natTrans_ext_of_singleton _ _ ?_
    intro (x : Bool)
    cases x
    · exact (app_dual_eq_iff (Functor.whiskerLeft proj α) (Functor.whiskerLeft proj β)
        (S := sig) true).mpr h
    · exact h
  ext Y
  exact congrArg (fun τ : proj ⋙ F ⟶ proj ⋙ G => τ.app Y.as) h'

include hF hG hθ in
/-- **Uniqueness of monoidal functors on the presented ribbon category.** Two monoidal functors
from the presented ribbon category to a braided monoidal category which send the crossings to
the braiding, have the same value at the strand `[true]` and whose values at the positive curl
of this strand correspond under this equality are isomorphic by exactly one monoidal natural
isomorphism whose component at the strand `[true]` is the given equality. -/
theorem existsUnique_monoidal_natIso :
    ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧ α.hom.app (pt true) = eqToHom e := by
  refine ⟨strandNatIso e hF hG hθ, ⟨strandNatIso_isMonoidal e hF hG hθ,
    strandNatIso_hom_app_pt_true e hF hG hθ⟩, ?_⟩
  rintro α ⟨hα, hα'⟩
  have := strandNatIso_isMonoidal e hF hG hθ
  exact Iso.ext (natTrans_ext_of_pt_true _ _
    (hα'.trans (strandNatIso_hom_app_pt_true e hF hG hθ).symm))

/-- Two braided monoidal functors from the presented ribbon category to a braided monoidal
category which have the same value at the strand `[true]` and whose values at the positive curl
of this strand correspond under this equality are isomorphic by exactly one monoidal natural
isomorphism whose component at the strand `[true]` is the given equality. -/
theorem existsUnique_monoidal_natIso_of_braided (F G : RibbonCat ⥤ C) [F.Braided] [G.Braided]
    (e : F.obj (pt true) = G.obj (pt true))
    (hθ : F.map (proj.map (Diag.curlR true true)) ≫ eqToHom e =
      eqToHom e ≫ G.map (proj.map (Diag.curlR true true))) :
    ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧ α.hom.app (pt true) = eqToHom e :=
  existsUnique_monoidal_natIso e
    (fun s t => by rw [← braiding_pt_pt]; exact Functor.map_braiding F _ _)
    (fun s t => by rw [← braiding_pt_pt]; exact Functor.map_braiding G _ _) hθ

/-- Two braided monoidal functors from the presented ribbon category to a braided monoidal
category with an automorphism `θ` of the identity functor, which have the same value at the
strand `[true]` and send the positive curl of this strand to the component of `θ` at this value,
are isomorphic by exactly one monoidal natural isomorphism whose component at the strand `[true]`
is the given equality. -/
theorem existsUnique_monoidal_natIso_of_map_curl (θ : 𝟭 C ≅ 𝟭 C) (F G : RibbonCat ⥤ C)
    [F.Braided] [G.Braided] (e : F.obj (pt true) = G.obj (pt true))
    (hF : F.map (proj.map (Diag.curlR true true)) = θ.hom.app (F.obj (pt true)))
    (hG : G.map (proj.map (Diag.curlR true true)) = θ.hom.app (G.obj (pt true))) :
    ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧ α.hom.app (pt true) = eqToHom e :=
  existsUnique_monoidal_natIso_of_braided F G e
    ((congrArg (fun k => k ≫ eqToHom e) hF).trans
      ((θ.hom.naturality (eqToHom e)).symm.trans (congrArg (fun k => eqToHom e ≫ k) hG.symm)))

end Uniqueness

end RibbonCat

end TangleB
