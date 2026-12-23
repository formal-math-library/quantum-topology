/-
The multiplication opposites of a central algebra and the opposites with which the duality proofs
of the Morita theory of braided tensor categories compute.
-/
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Pairing
import Canon.Lemmas.BraidedDualizability.ProductSections
import Canon.Published5.CentralOpposite

/-!
# The two multiplication opposites of a central algebra

A central algebra `C` over the braided tensor categories `A` and `B` has two multiplication
opposites, `Published5.mulOppositeAlg` and `Published5.mulOppositeInvAlg`.  The duality proofs
compute with the adjoints of `C`, `BraidedDualizability.mopInvAlg` and
`BraidedDualizability.mopAlg`.  These have the same tensor category and the same central functor
with the same half-braidings.  Only the tensor comparisons of the central functors differ.  Those of
the opposites end with the braiding of `A` and the inverse braiding of `B`, or the other way round.
Those of the adjoints end with both braidings, or with both inverse braidings.

So the first opposite becomes the first adjoint when it is restricted along the identity functor of
`B` with the double braiding `b ⊗ b' ⟶ b ⊗ b'` as tensor comparison, a braided autoequivalence of
`B`, and the second opposite becomes the second adjoint with the inverse of the double braiding.  If
the braiding of `B` is symmetric, the opposites are the adjoints.

## Main definitions

* `Links5.IsCentralEquivalent D E`: the central algebras `D` and `E` are equivalent.
* `Links5.restrictId D G`: the central algebra `D` restricted along the identity functor of `B` with
  the braided structure `G`.

## Main results

* `Links5.isCentralEquivalent_mopInvAlg`, `Links5.isCentralEquivalent_mopAlg`: the opposites,
  restricted along the double braiding and its inverse, are equivalent to the adjoints.
* `Links5.isCentralEquivalent_of_symmetric`: for a symmetric braiding of `B` the opposites are
  equivalent to the adjoints.
-/

universe u

namespace Links5

open CategoryTheory MonoidalCategory MonoidalOpposite PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal
open BraidedDualizability Published5Lemmas
open Canon.Bridge.PrTensorCells BraidedCategory

attribute [local instance] sectLMonoidal sectRMonoidal

section Double

variable {X : Type*} [Category X] [MonoidalCategory X] [BraidedCategory X]

/-- The double braiding is compatible with the associator. -/
theorem doubleBraiding_associator (x y z : X) :
    ((β_ x y).hom ≫ (β_ y x).hom) ▷ z ≫ ((β_ (x ⊗ y) z).hom ≫ (β_ z (x ⊗ y)).hom) ≫
        (α_ x y z).hom =
      (α_ x y z).hom ≫ x ◁ ((β_ y z).hom ≫ (β_ z y).hom) ≫
        (β_ x (y ⊗ z)).hom ≫ (β_ (y ⊗ z) x).hom := by
  have h₁ : z ◁ (β_ y x).hom ≫ (β_ z (x ⊗ y)).hom ≫ (α_ x y z).hom =
      (α_ z y x).inv ≫ (β_ z y).hom ▷ x ≫ (β_ (y ⊗ z) x).hom := by
    simp [yang_baxter]
  have h₂ : (β_ x y).hom ▷ z ≫ (β_ (y ⊗ x) z).hom ≫ (α_ z y x).inv =
      (α_ x y z).hom ≫ x ◁ (β_ y z).hom ≫ (β_ x (z ⊗ y)).hom := by
    rw [← cancel_epi (α_ x y z).inv, ← cancel_mono (α_ z y x).hom]
    simpa using yang_baxter x y z
  rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [braiding_naturality_left_assoc, h₁, reassoc_of% h₂,
    braiding_naturality_right_assoc x (β_ z y).hom]

variable (X) in
/-- The identity functor of a braided category with the double braiding `x ⊗ y ⟶ x ⊗ y` as tensor
comparison. -/
@[instance_reducible]
def doubleMonoidal : (𝟭 X).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun x y => β_ x y ≪≫ β_ y x
      μIso_hom_natural_left := fun f z => by simp
      μIso_hom_natural_right := fun z f => by simp
      associativity := doubleBraiding_associator
      left_unitality := fun x => by simp
      right_unitality := fun x => by simp }

variable (X) in
/-- The identity functor with the double braiding is braided. -/
@[instance_reducible]
def doubleBraided : (𝟭 X).Braided where
  toMonoidal := doubleMonoidal X
  braided _ _ := Category.assoc _ _ _

variable (X) in
/-- The identity functor with the inverse of the double braiding is braided. -/
@[instance_reducible]
def doubleInvBraided : (𝟭 X).Braided where
  toMonoidal := @doubleMonoidal X _ _ (reverseBraiding X)
  braided x y := by
    have h : ((β_ y x).inv ≫ (β_ x y).inv) ≫ (β_ x y).hom =
        (β_ x y).hom ≫ (β_ x y).inv ≫ (β_ y x).inv := by simp
    exact h

end Double

/-- In the monoidal opposite, one morphism between identities. -/
theorem mop_comp_id {D : Type*} [Category D] [MonoidalCategory D] {U V W : D} {f g : V ⊗ U ⟶ W}
    (h : f = g) :
    Quiver.Hom.mop f ≫ 𝟙 (mop W) = (𝟙 (mop U) ⊗ₘ 𝟙 (mop V)) ≫ Quiver.Hom.mop g := by
  rw [h, id_tensorHom_id, Category.comp_id]
  exact (Category.id_comp _).symm

variable {k : Type u} [Field k]

section Center

variable (T : TensCat k)

/-- The functor from the multiplication opposite of a tensor category to Mathlib's monoidal
opposite that is the identity on objects and on morphisms. -/
def toMop : T.mulOpposite.carrier ⥤ T.carrierᴹᵒᵖ := mopFunctor T.carrier

instance : (toMop T).Monoidal := PrTensorLemmas.mopFunctorMonoidal T.carrier

/-- The functor from the centre of the multiplication opposite to the centre of Mathlib's monoidal
opposite that is the identity on objects, half-braidings and morphisms. -/
noncomputable def centerToMop : Center T.mulOpposite.carrier ⥤ Center T.carrierᴹᵒᵖ where
  obj z :=
    ⟨mop z.1,
      { β := fun U => ⟨Quiver.Hom.mop (z.2.β U.unmop).hom, Quiver.Hom.mop (z.2.β U.unmop).inv,
          Quiver.Hom.unmop_inj (z.2.β U.unmop).hom_inv_id,
          Quiver.Hom.unmop_inj (z.2.β U.unmop).inv_hom_id⟩
        monoidal := fun U U' => Quiver.Hom.unmop_inj (z.2.monoidal U.unmop U'.unmop)
        naturality := fun f => Quiver.Hom.unmop_inj (z.2.naturality f.unmop) }⟩
  map f := ⟨Quiver.Hom.mop f.f, fun U => Quiver.Hom.unmop_inj (f.comm U.unmop)⟩

noncomputable instance : (centerToMop T).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (Center T.carrierᴹᵒᵖ))
      μIso := fun z w => Iso.refl ((centerToMop T).obj z ⊗ (centerToMop T).obj w)
      μIso_hom_natural_left := fun f w => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun w f => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun x y z => by
        let X := (centerToMop T).obj x
        let Y := (centerToMop T).obj y
        let Z := (centerToMop T).obj z
        have h : 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
            (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ Y ⊗ Z) := by simp
        exact h
      left_unitality := fun x => by
        let X := (centerToMop T).obj x
        have h : (λ_ X).hom = 𝟙 (𝟙_ _) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom := by simp
        exact h
      right_unitality := fun x => by
        let X := (centerToMop T).obj x
        have h : (ρ_ X).hom = X ◁ 𝟙 (𝟙_ _) ≫ 𝟙 _ ≫ (ρ_ X).hom := by simp
        exact h }
  braided := fun x y => (Category.id_comp _).trans (Category.comp_id _).symm

variable {T} {X Y : Type (u + 1)} [Category.{u} X] [MonoidalCategory X] [Category.{u} Y]
  [MonoidalCategory Y]

/-- An isomorphism to a functor to the centre of Mathlib's monoidal opposite is monoidal if the
underlying morphisms are compatible with the structure morphisms. -/
theorem isMonoidal_of_f {F : X ⥤ Center T.mulOpposite.carrier} [F.Monoidal]
    {G : X ⥤ Center T.carrierᴹᵒᵖ} [G.Monoidal] (e : F ⋙ centerToMop T ≅ G)
    (hε : Quiver.Hom.mop (ε F).f ≫ (e.hom.app (𝟙_ X)).f = (ε G).f)
    (hμ : ∀ x y, Quiver.Hom.mop (μ F x y).f ≫ (e.hom.app (x ⊗ y)).f =
      ((e.hom.app x).f ⊗ₘ (e.hom.app y).f) ≫ (μ G x y).f) :
    NatTrans.IsMonoidal e.hom where
  unit := Center.ext _ _ ((congrArg (· ≫ (e.hom.app (𝟙_ X)).f) (Category.id_comp _)).trans hε)
  tensor x y := Center.ext _ _
    ((congrArg (· ≫ (e.hom.app (x ⊗ y)).f) (Category.id_comp _)).trans (hμ x y))

variable [BraidedCategory X] [BraidedCategory Y]

/-- A braided functor `K` of two variables to the centre of the multiplication opposite, and two
functors `L` and `R` to the centre of Mathlib's monoidal opposite that are its restrictions to the
two factors: then `K` is the tensor product of `L` and `R`, monoidally and compatibly with the
half-braidings. -/
theorem exists_iso_tensor {K : X × Y ⥤ Center T.mulOpposite.carrier} [K.Monoidal]
    (hK : TensorCat.IsProdBraided K) {L : X ⥤ Center T.carrierᴹᵒᵖ} {R : Y ⥤ Center T.carrierᴹᵒᵖ}
    [L.Monoidal] [R.Monoidal] (hLR : TensorCat.IsProdBraided (L.prod R ⋙ tensor _))
    (a : (Prod.sectL X (𝟙_ Y) ⋙ K) ⋙ centerToMop T ≅ L) (ha : NatTrans.IsMonoidal a.hom)
    (b : (Prod.sectR (𝟙_ X) Y ⋙ K) ⋙ centerToMop T ≅ R) (hb : NatTrans.IsMonoidal b.hom) :
    ∃ e : (K ⋙ Center.forget T.mulOpposite.carrier) ⋙ toMop T ≅
        (L.prod R ⋙ tensor _) ⋙ Center.forget T.carrierᴹᵒᵖ,
      NatTrans.IsMonoidal e.hom ∧
      ∀ (p : X × Y) (q : T.mulOpposite.carrier),
        e.hom.app p ▷ (toMop T).obj q ≫
            (((L.prod R ⋙ tensor _).obj p).2.β ((toMop T).obj q)).hom =
          μ (toMop T) (K.obj p).1 q ≫ (toMop T).map ((K.obj p).2.β q).hom ≫
            δ (toMop T) q (K.obj p).1 ≫ (toMop T).obj q ◁ e.hom.app p := by
  have h₁ := PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso L R rfl (fun _ _ => rfl)
  have h₂ := PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso L R rfl (fun _ _ => rfl)
  let a' := (Functor.associator _ _ _).symm ≪≫ a ≪≫
    (PrTensorLemmas.sectLCompProdCompTensorIso L R).symm
  let b' := (Functor.associator _ _ _).symm ≪≫ b ≪≫
    (PrTensorLemmas.sectRCompProdCompTensorIso L R).symm
  have ha' : NatTrans.IsMonoidal a'.hom := by
    simp only [a', Iso.trans_hom, Iso.symm_hom]
    infer_instance
  have hb' : NatTrans.IsMonoidal b'.hom := by
    simp only [b', Iso.trans_hom, Iso.symm_hom]
    infer_instance
  obtain ⟨e, he⟩ :=
    exists_monoidal_natIso_of_sections (isProdBraided_comp hK (centerToMop T)) hLR a' b'
  have h : NatTrans.IsMonoidal (Functor.isoWhiskerRight e (Center.forget T.carrierᴹᵒᵖ)).hom := by
    rw [Functor.isoWhiskerRight_hom]
    infer_instance
  exact ⟨Functor.isoWhiskerRight e (Center.forget T.carrierᴹᵒᵖ), ⟨h.unit, h.tensor⟩, fun p q =>
    ((e.hom.app p).comm ((toMop T).obj q)).trans
      ((Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _))).symm⟩

end Center

variable {A B : BrTensCat k}

/-- Two central algebras `D` and `E` are equivalent: there is a cocontinuous linear monoidal
equivalence `F` from the tensor category of `D` to that of `E` that carries the central functor
of `D` to that of `E`, monoidally and compatibly with the half-braidings. -/
def IsCentralEquivalent (D E : CentralAlg A B) : Prop :=
  ∃ (F : D.carrier ⥤ E.carrier) (_ : F.Monoidal),
    F.IsEquivalence ∧ IsCocontinuousLinear k F ∧
    ∃ e : (D.functor ⋙ Center.forget D.carrier) ⋙ F ≅ E.functor ⋙ Center.forget E.carrier,
      NatTrans.IsMonoidal e.hom ∧
      ∀ (p : A.carrier × B.bop.carrier) (q : D.carrier),
        e.hom.app p ▷ F.obj q ≫ ((E.functor.obj p).2.β (F.obj q)).hom =
          μ F (D.functor.obj p).1 q ≫ F.map ((D.functor.obj p).2.β q).hom ≫
            δ F q (D.functor.obj p).1 ≫ F.obj q ◁ e.hom.app p

variable (C : CentralAlg A B)

/-- The inverse half-braiding of the image of `b` with the image of `b'`, followed by the tensor
comparison, is the tensor comparison in the other order followed by the braiding. -/
theorem right_β_inv_μ (b b' : B.carrier) :
    ((C.right.obj b).2.β (C.right.obj b').1).inv ≫ (μ C.right b b').f =
      (μ C.right b' b ≫ C.right.map (β_ b' b).hom).f := by
  have h : μ C.right b b' = (β_ (C.right.obj b) (C.right.obj b')).hom ≫
      μ C.right b' b ≫ C.right.map (B.braided.braiding b' b).hom := by
    rw [← Category.assoc, ← right_braided C b b', Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id]
    exact ((congrArg (μ C.right b b' ≫ ·) (C.right.map_id _)).trans (Category.comp_id _)).symm
  exact (Iso.inv_comp_eq _).2 (congrArg Center.Hom.f h)

/-- The inverse half-braiding of the image of `a` with the image of `a'`, followed by the tensor
comparison, is the tensor comparison in the other order followed by the inverse braiding. -/
theorem left_β_inv_μ (a a' : A.carrier) :
    ((C.left.obj a).2.β (C.left.obj a').1).inv ≫ (μ C.left a a').f =
      (μ C.left a' a ≫ C.left.map (β_ a a').inv).f := by
  have h : μ C.left a a' = (β_ (C.left.obj a) (C.left.obj a')).hom ≫
      μ C.left a' a ≫ C.left.map (β_ a a').inv := by
    have h : μ C.left a a' ≫ C.left.map (β_ a a').hom =
        (β_ (C.left.obj a) (C.left.obj a')).hom ≫ μ C.left a' a := (leftBraided C).braided a a'
    rw [← Category.assoc, ← h, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id]
    exact ((congrArg (μ C.left a a' ≫ ·) (C.left.map_id _)).trans (Category.comp_id _)).symm
  exact (Iso.inv_comp_eq _).2 (congrArg Center.Hom.f h)

/-- The central algebra `D` over `B` and `A`, with its central functor restricted along the identity
functor of `B` with the braided structure `G`. -/
noncomputable def restrictId (D : CentralAlg B A) (G : (𝟭 B.carrier).Braided) : CentralAlg B A where
  toTensCat := D.toTensCat
  functor := (𝟭 B.carrier).prod (𝟭 A.bop.carrier) ⋙ D.functor
  monoidal :=
    let _ := G.toMonoidal
    inferInstance
  isProdBraided := isProdBraided_prod_comp D.isProdBraided _ _
  isCocontinuousBilinear := D.isCocontinuousBilinear

/-- The opposite formed with the braiding compares tensor products as `C` does in the other order,
followed by the braiding of `A` and the inverse braiding of `B`. -/
theorem μ_mulOppositeAlg_f (a a' : A.carrier) (b b' : B.carrier) :
    (μ (Published5.mulOppositeAlg C).functor (b, a) (b', a')).f =
      (μ C.functor (a', b') (a, b) ≫
        C.functor.map (Prod.mkHom (β_ a' a).hom (β_ b b').inv)).f := by
  let _ := (Published5.centerMulOppositeBraided C.toTensCat).toMonoidal
  exact (congrArg Center.Hom.f (μ_swap_comp (A := A.carrier) (B := B.carrier) C.functor
    (Published5.centerMulOpposite C.toTensCat).functor (b, a) (b', a'))).trans
      (congrArg Center.Hom.f (C.isProdBraided a' a b' b)).symm

/-- The opposite formed with the inverse braiding does so with the inverse braiding of `A` and the
braiding of `B`. -/
theorem μ_mulOppositeInvAlg_f (a a' : A.carrier) (b b' : B.carrier) :
    (μ (Published5.mulOppositeInvAlg C).functor (b, a) (b', a')).f =
      (μ C.functor (a', b') (a, b) ≫
        C.functor.map (Prod.mkHom (β_ a a').inv (β_ b' b).hom)).f := by
  let _ := (Published5.centerMulOppositeInvBraided C.toTensCat).toMonoidal
  let e : (a, b) ⊗ (a', b') ≅ (a', b') ⊗ (a, b) :=
    (β_ a a').prod (@braiding B.carrier _ _ _ b' b).symm
  have h : μ C.functor (a, b) (a', b') ≫ C.functor.map e.hom =
      (β_ (C.functor.obj (a, b)) (C.functor.obj (a', b'))).hom ≫ μ C.functor (a', b') (a, b) :=
    C.isProdBraided a a' b b'
  refine (congrArg Center.Hom.f (μ_swap_comp (A := A.carrier) (B := B.carrier) C.functor
    (Published5.centerMulOpposite C.toTensCat).functor (b, a) (b', a'))).trans ?_
  refine congrArg Center.Hom.f (?_ : (β_ (C.functor.obj (a, b)) (C.functor.obj (a', b'))).inv ≫
    μ C.functor (a, b) (a', b') = _ ≫ C.functor.map e.inv)
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, ← C.functor.map_comp,
    Iso.hom_inv_id]
  exact ((congrArg (μ C.functor (a, b) (a', b') ≫ ·) (C.functor.map_id _)).trans
    (Category.comp_id _)).symm

/-- The opposites have the unit comparison of `C`. -/
theorem ε_mulOppositeAlg_f : (ε (Published5.mulOppositeAlg C).functor).f = (ε C.functor).f ∧
    (ε (Published5.mulOppositeInvAlg C).functor).f = (ε C.functor).f := by
  constructor
  · let _ := (Published5.centerMulOppositeBraided C.toTensCat).toMonoidal
    exact (congrArg Center.Hom.f (ε_swap_comp (A := A.carrier) (B := B.carrier) C.functor
      (Published5.centerMulOpposite C.toTensCat).functor)).trans (Category.id_comp _)
  · let _ := (Published5.centerMulOppositeInvBraided C.toTensCat).toMonoidal
    exact (congrArg Center.Hom.f (ε_swap_comp (A := A.carrier) (B := B.carrier) C.functor
      (Published5.centerMulOpposite C.toTensCat).functor)).trans (Category.id_comp _)

/-- The tensor comparison of the opposite, restricted along the double braiding: that of `C` in the
other order, followed by the braidings of `A` and `B`. -/
theorem μ_restrictId_mulOppositeAlg_f (a a' : A.carrier) (b b' : B.carrier) :
    (μ (restrictId (Published5.mulOppositeAlg C) (doubleBraided B.carrier)).functor
        (b, a) (b', a')).f =
      (μ C.functor (a', b') (a, b) ≫
        C.functor.map (Prod.mkHom (β_ a' a).hom (β_ b' b).hom)).f := by
  have h : Prod.mkHom (β_ a' a).hom (β_ b b').inv ≫
      Prod.mkHom (𝟙 (a ⊗ a')) ((β_ b b').hom ≫ (β_ b' b).hom) =
      Prod.mkHom (β_ a' a).hom (β_ b' b).hom := Prod.ext (Category.comp_id _) (by simp)
  rw [← h, C.functor.map_comp, ← Category.assoc]
  exact congrArg (· ≫ (C.functor.map
    (Prod.mkHom (𝟙 (a ⊗ a')) ((β_ b b').hom ≫ (β_ b' b).hom))).f)
    (μ_mulOppositeAlg_f C a a' b b')

/-- The same for the opposite formed with the inverse braiding, restricted along the inverse of the
double braiding. -/
theorem μ_restrictId_mulOppositeInvAlg_f (a a' : A.carrier) (b b' : B.carrier) :
    (μ (restrictId (Published5.mulOppositeInvAlg C) (doubleInvBraided B.carrier)).functor
        (b, a) (b', a')).f =
      (μ C.functor (a', b') (a, b) ≫
        C.functor.map (Prod.mkHom (β_ a a').inv (β_ b b').inv)).f := by
  have h : Prod.mkHom (β_ a a').inv (β_ b' b).hom ≫
      Prod.mkHom (𝟙 (a ⊗ a')) ((β_ b' b).inv ≫ (β_ b b').inv) =
      Prod.mkHom (β_ a a').inv (β_ b b').inv := Prod.ext (Category.comp_id _) (by simp)
  rw [← h, C.functor.map_comp, ← Category.assoc]
  exact congrArg (· ≫ (C.functor.map
    (Prod.mkHom (𝟙 (a ⊗ a')) ((β_ b' b).inv ≫ (β_ b b').inv))).f)
    (μ_mulOppositeInvAlg_f C a a' b b')

section Sections

variable {X Y Z : Type*} [Category X] [MonoidalCategory X] [Category Y] [MonoidalCategory Y]
  [Category Z] [MonoidalCategory Z] (F : X × Y ⥤ Z) [F.Monoidal]

/-- The tensor comparison of a functor of two variables in the other order, restricted to the second
variable. -/
theorem μ_comp_map_sectR {y y' : Y} {u : 𝟙_ X ⊗ 𝟙_ X ⟶ 𝟙_ X ⊗ 𝟙_ X} (hu : u = 𝟙 _)
    (g : y' ⊗ y ⟶ y ⊗ y') :
    (μ F (𝟙_ X, y') (𝟙_ X, y) ≫ F.map (Prod.mkHom u g)) ≫
        F.map (Prod.mkHom (λ_ (𝟙_ X)).hom (𝟙 (y ⊗ y'))) =
      μ (Prod.sectR (𝟙_ X) Y ⋙ F) y' y ≫ (Prod.sectR (𝟙_ X) Y ⋙ F).map g := by
  have h : Prod.mkHom u g ≫ Prod.mkHom (λ_ (𝟙_ X)).hom (𝟙 (y ⊗ y')) =
      Prod.mkHom (λ_ (𝟙_ X)).hom (𝟙 (y' ⊗ y)) ≫ Prod.mkHom (𝟙 (𝟙_ X)) g := by
    rw [hu]
    exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  rw [Category.assoc, ← F.map_comp, h, F.map_comp, ← Category.assoc]
  rfl

/-- The tensor comparison of a functor of two variables in the other order, restricted to the first
variable. -/
theorem μ_comp_map_sectL {x x' : X} {u : 𝟙_ Y ⊗ 𝟙_ Y ⟶ 𝟙_ Y ⊗ 𝟙_ Y} (hu : u = 𝟙 _)
    (g : x' ⊗ x ⟶ x ⊗ x') :
    (μ F (x', 𝟙_ Y) (x, 𝟙_ Y) ≫ F.map (Prod.mkHom g u)) ≫
        F.map (Prod.mkHom (𝟙 (x ⊗ x')) (λ_ (𝟙_ Y)).hom) =
      μ (Prod.sectL X (𝟙_ Y) ⋙ F) x' x ≫ (Prod.sectL X (𝟙_ Y) ⋙ F).map g := by
  have h : Prod.mkHom g u ≫ Prod.mkHom (𝟙 (x ⊗ x')) (λ_ (𝟙_ Y)).hom =
      Prod.mkHom (𝟙 (x' ⊗ x)) (λ_ (𝟙_ Y)).hom ≫ Prod.mkHom g (𝟙 (𝟙_ Y)) := by
    rw [hu]
    exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  rw [Category.assoc, ← F.map_comp, h, F.map_comp, ← Category.assoc]
  rfl

end Sections

attribute [local instance] brBraided

/-- The unit comparison of the opposites restricted along the double braidings. -/
theorem ε_restrictId_f {D : CentralAlg B A} {G : (𝟭 B.carrier).Braided}
    (hG : G.ε = 𝟙 (𝟙_ B.carrier)) :
    ε (restrictId D G).functor = ε D.functor := by
  have h : ε (restrictId D G).functor =
      ε D.functor ≫ D.functor.map (Prod.mkHom G.ε (𝟙 (𝟙_ A.carrier))) := rfl
  rw [h, hG]
  exact (congrArg (ε D.functor ≫ ·) (D.functor.map_id _)).trans (Category.comp_id _)

/-- **The first opposite**, restricted along the double braiding, is
`BraidedDualizability.mopInvAlg`. -/
theorem isCentralEquivalent_mopInvAlg :
    IsCentralEquivalent (restrictId (Published5.mulOppositeAlg C) (doubleBraided B.carrier))
      (mopInvAlg C) := by
  let K : B.carrier × A.bop.carrier ⥤ Center C.toTensCat.mulOpposite.carrier :=
    (restrictId (Published5.mulOppositeAlg C) (doubleBraided B.carrier)).functor
  let _ : K.Monoidal :=
    (restrictId (Published5.mulOppositeAlg C) (doubleBraided B.carrier)).monoidal
  let L : B.carrier ⥤ Center C.carrierᴹᵒᵖ := (alg C).mopInv.central.left
  let _ : L.Monoidal := (alg C).mopInv.central.leftBraided.toMonoidal
  let R : A.bop.carrier ⥤ Center C.carrierᴹᵒᵖ := (alg C).mopInv.central.right
  let _ : R.Monoidal := (alg C).mopInv.central.rightMonoidal
  let a : (Prod.sectL B.carrier (𝟙_ A.bop.carrier) ⋙ K) ⋙ centerToMop C.toTensCat ≅ L :=
    Iso.refl _
  let b : (Prod.sectR (𝟙_ B.carrier) A.bop.carrier ⋙ K) ⋙ centerToMop C.toTensCat ≅ R :=
    Iso.refl _
  have hε : (ε K).f = (ε C.functor).f :=
    (congrArg Center.Hom.f (ε_restrictId_f (D := Published5.mulOppositeAlg C)
      (G := doubleBraided B.carrier) rfl)).trans (ε_mulOppositeAlg_f C).1
  have hA : (β_ (𝟙_ A.carrier) (𝟙_ A.carrier)).hom = 𝟙 _ := by simp [← unitors_equal]
  have hB : (β_ (𝟙_ B.carrier) (𝟙_ B.carrier)).hom = 𝟙 _ := by simp [← unitors_equal]
  refine ⟨toMop C.toTensCat, (inferInstance : (toMop C.toTensCat).Monoidal),
    (mopEquiv C.carrier).isEquivalence_functor, ⟨⟨rfl⟩, { map_smul := fun _ _ ↦ rfl },
      (inferInstance : Limits.PreservesColimitsOfSize.{u, u} (mopEquiv C.carrier).functor)⟩,
    exists_iso_tensor (T := C.toTensCat) (K := K) (L := L) (R := R)
      (restrictId (Published5.mulOppositeAlg C) (doubleBraided B.carrier)).isProdBraided
      (mopInvAlg C).isProdBraided
      a (isMonoidal_of_f a ?_ fun x y => ?_) b (isMonoidal_of_f b ?_ fun x y => ?_)⟩
  · exact Quiver.Hom.unmop_inj ((Category.comp_id _).trans ((congrArg
      (· ≫ (C.functor.map (ε (Prod.sectR (𝟙_ A.carrier) B.carrier))).f) hε).trans
        (Category.id_comp _).symm))
  · exact mop_comp_id (((congrArg
      (· ≫ (C.functor.map (Prod.mkHom (λ_ (𝟙_ A.carrier)).hom (𝟙 (x ⊗ y)))).f)
        (μ_restrictId_mulOppositeAlg_f C (𝟙_ _) (𝟙_ _) x y)).trans
          (congrArg Center.Hom.f (μ_comp_map_sectR C.functor hA (β_ y x).hom))).trans
      ((congrArg (· ≫ (μ C.right x y).f) (Canon.DrinfeldCenter.mopμInvIso_hom _ _)).trans
        (right_β_inv_μ C x y)).symm)
  · exact Quiver.Hom.unmop_inj ((Category.comp_id _).trans ((congrArg
      (· ≫ (C.functor.map (ε (Prod.sectL A.carrier (𝟙_ B.carrier)))).f) hε).trans
        (Category.id_comp _).symm))
  · exact mop_comp_id (((congrArg
      (· ≫ (C.functor.map (Prod.mkHom (𝟙 (x ⊗ y)) (λ_ (𝟙_ B.carrier)).hom)).f)
        (μ_restrictId_mulOppositeAlg_f C x y (𝟙_ _) (𝟙_ _))).trans
          (congrArg Center.Hom.f
            (μ_comp_map_sectL C.functor hB (@braiding A.carrier _ _ _ y x).hom))).trans
      (congrArg Center.Hom.f ((leftBraided C).braided y x)))

/-- **The second opposite**, restricted along the inverse of the double braiding, is
`BraidedDualizability.mopAlg`. -/
theorem isCentralEquivalent_mopAlg :
    IsCentralEquivalent (restrictId (Published5.mulOppositeInvAlg C) (doubleInvBraided B.carrier))
      (mopAlg C) := by
  let K : B.carrier × A.bop.carrier ⥤ Center C.toTensCat.mulOpposite.carrier :=
    (restrictId (Published5.mulOppositeInvAlg C) (doubleInvBraided B.carrier)).functor
  let _ : K.Monoidal :=
    (restrictId (Published5.mulOppositeInvAlg C) (doubleInvBraided B.carrier)).monoidal
  let L : B.carrier ⥤ Center C.carrierᴹᵒᵖ := (alg C).mop.central.left
  let _ : L.Monoidal := (alg C).mop.central.leftBraided.toMonoidal
  let R : A.bop.carrier ⥤ Center C.carrierᴹᵒᵖ := (alg C).mop.central.right
  let _ : R.Monoidal := (alg C).mop.central.rightMonoidal
  let a : (Prod.sectL B.carrier (𝟙_ A.bop.carrier) ⋙ K) ⋙ centerToMop C.toTensCat ≅ L :=
    Iso.refl _
  let b : (Prod.sectR (𝟙_ B.carrier) A.bop.carrier ⋙ K) ⋙ centerToMop C.toTensCat ≅ R :=
    Iso.refl _
  have hε : (ε K).f = (ε C.functor).f :=
    (congrArg Center.Hom.f (ε_restrictId_f (D := Published5.mulOppositeInvAlg C)
      (G := doubleInvBraided B.carrier) rfl)).trans (ε_mulOppositeAlg_f C).2
  have hA : (β_ (𝟙_ A.carrier) (𝟙_ A.carrier)).inv = 𝟙 _ := by simp [unitors_equal]
  have hB : (β_ (𝟙_ B.carrier) (𝟙_ B.carrier)).inv = 𝟙 _ := by simp [unitors_equal]
  refine ⟨toMop C.toTensCat, (inferInstance : (toMop C.toTensCat).Monoidal),
    (mopEquiv C.carrier).isEquivalence_functor, ⟨⟨rfl⟩, { map_smul := fun _ _ ↦ rfl },
      (inferInstance : Limits.PreservesColimitsOfSize.{u, u} (mopEquiv C.carrier).functor)⟩,
    exists_iso_tensor (T := C.toTensCat) (K := K) (L := L) (R := R)
      (restrictId (Published5.mulOppositeInvAlg C) (doubleInvBraided B.carrier)).isProdBraided
      (mopAlg C).isProdBraided
      a (isMonoidal_of_f a ?_ fun x y => ?_) b (isMonoidal_of_f b ?_ fun x y => ?_)⟩
  · exact Quiver.Hom.unmop_inj ((Category.comp_id _).trans ((congrArg
      (· ≫ (C.functor.map (ε (Prod.sectR (𝟙_ A.carrier) B.carrier))).f) hε).trans
        (Category.id_comp _).symm))
  · exact mop_comp_id (((congrArg
      (· ≫ (C.functor.map (Prod.mkHom (λ_ (𝟙_ A.carrier)).hom (𝟙 (x ⊗ y)))).f)
        (μ_restrictId_mulOppositeInvAlg_f C (𝟙_ _) (𝟙_ _) x y)).trans
          (congrArg Center.Hom.f (μ_comp_map_sectR C.functor hA (β_ x y).inv))).trans
      (congrArg Center.Hom.f (right_braided C y x)))
  · exact Quiver.Hom.unmop_inj ((Category.comp_id _).trans ((congrArg
      (· ≫ (C.functor.map (ε (Prod.sectL A.carrier (𝟙_ B.carrier)))).f) hε).trans
        (Category.id_comp _).symm))
  · exact mop_comp_id (((congrArg
      (· ≫ (C.functor.map (Prod.mkHom (𝟙 (x ⊗ y)) (λ_ (𝟙_ B.carrier)).hom)).f)
        (μ_restrictId_mulOppositeInvAlg_f C x y (𝟙_ _) (𝟙_ _))).trans
          (congrArg Center.Hom.f
            (μ_comp_map_sectL C.functor hB (@braiding A.carrier _ _ _ x y).inv))).trans
      ((congrArg (· ≫ (μ C.left x y).f) (Canon.DrinfeldCenter.mopμInvIso_hom _ _)).trans
        (left_β_inv_μ C x y)).symm)

/-- The restriction along the identity functor with identities as tensor comparisons. -/
theorem restrictId_eq_self {D : CentralAlg B A} {G : (𝟭 B.carrier).Braided}
    (hG : G.ε = 𝟙 (𝟙_ B.carrier)) (h : ∀ x y, G.μ x y = 𝟙 (x ⊗ y)) : restrictId D G = D := by
  have key {m : D.functor.Monoidal} (hm : m = D.monoidal) (h₁) (h₂) :
      @CentralAlg.mk k _ B A D.toTensCat D.functor m h₁ h₂ = D := by
    subst hm
    rfl
  refine key (Functor.Monoidal.toLaxMonoidal_injective _ (Functor.LaxMonoidal.ext
    (ε_restrictId_f hG) (funext fun p => funext fun q => ?_))) _ _
  have e : μ (restrictId D G).functor p q =
      μ D.functor p q ≫ D.functor.map (Prod.mkHom (G.μ p.1 q.1) (𝟙 (p.2 ⊗ q.2))) := rfl
  refine e.trans ?_
  rw [h]
  exact (congrArg (μ D.functor p q ≫ ·) (D.functor.map_id _)).trans (Category.comp_id _)

/-- **The opposites for a symmetric braiding** of `B` are those of the proofs. -/
theorem isCentralEquivalent_of_symmetric
    (hB : ∀ x y : B.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y)) :
    IsCentralEquivalent (Published5.mulOppositeAlg C) (mopInvAlg C) ∧
      IsCentralEquivalent (Published5.mulOppositeInvAlg C) (mopAlg C) := by
  have hB' : ∀ x y : B.carrier, (β_ y x).inv ≫ (β_ x y).inv = 𝟙 (x ⊗ y) := fun x y => by
    rw [← cancel_mono ((β_ x y).hom ≫ (β_ y x).hom), Category.id_comp, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, hB]
  refine ⟨?_, ?_⟩
  · rw [← restrictId_eq_self (D := Published5.mulOppositeAlg C)
      (G := doubleBraided B.carrier) rfl hB]
    exact isCentralEquivalent_mopInvAlg C
  · rw [← restrictId_eq_self (D := Published5.mulOppositeInvAlg C)
      (G := doubleInvBraided B.carrier) rfl hB']
    exact isCentralEquivalent_mopAlg C

end Links5
