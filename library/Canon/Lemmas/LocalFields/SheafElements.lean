/-
The elements of a sheaf of sets form a stack in groupoids.
-/
import Canon.Lemmas.LocalFields.FiberSquare
import Canon.Lemmas.CategoryTheory.FiberedCategory.StackCriterion
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Sites.SheafOfTypes

/-!
# The elements of a sheaf of sets

A presheaf of sets on a category `𝒮` gives a category over `𝒮`, whose objects over `U` are the
elements of the set at `U` and whose only maps are the restrictions.  It is fibred in groupoids, it
is a stack when the presheaf is a sheaf, and it takes a fibre square of presheaves of sets to a
fibre square of categories over `𝒮`.

## Main definitions and results

* `FurtherNotions.basedElements P`: the elements of the presheaf `P`, as a category over the base.
* `FurtherNotions.isStackInGroupoids_elements`: the elements of a sheaf form a stack.
* `FurtherNotions.isEquivalence_elementsSquare`: fibre squares are kept.
-/

universe w v u

open CategoryTheory Opposite
open BasedFunctor.IsRepresentable (FiberProduct)

namespace FurtherNotions

variable {𝒮 : Type u} [Category.{v} 𝒮]

/-- The elements of a presheaf of sets on `𝒮`, as a category over `𝒮`: an object over `U` is an
element of `P U`, and a map from `x` to `y` is a map `f` of `𝒮` with `P f y = x`. -/
abbrev basedElements (P : 𝒮ᵒᵖ ⥤ Type w) : BasedCategory.{v, max u w} 𝒮 :=
  BasedCategory.ofFunctor (CategoryOfElements.π P).leftOp

variable {P Q R Z : 𝒮ᵒᵖ ⥤ Type w}

namespace basedElements

/-- The object over `U` of an element of `P U`. -/
def mk {U : 𝒮} (x : P.obj (op U)) : (basedElements P).obj :=
  op ⟨op U, x⟩

/-- The element of an object. -/
def val (a : (basedElements P).obj) : P.obj (op ((basedElements P).p.obj a)) :=
  a.unop.2

/-- The map over `f` between two elements that correspond under `f`. -/
def homMk {a b : (basedElements P).obj} (f : (basedElements P).p.obj a ⟶ (basedElements P).p.obj b)
    (h : P.map f.op (val b) = val a) : a ⟶ b :=
  Quiver.Hom.op ⟨f.op, h⟩

/-- The projection of a map between elements. -/
@[simp]
theorem p_map_homMk {a b : (basedElements P).obj}
    (f : (basedElements P).p.obj a ⟶ (basedElements P).p.obj b)
    (h : P.map f.op (val b) = val a) : (basedElements P).p.map (homMk f h) = f :=
  rfl

/-- The elements at the two ends of a map correspond. -/
theorem map_val {a b : (basedElements P).obj} (φ : a ⟶ b) :
    P.map ((basedElements P).p.map φ).op (val b) = val a :=
  φ.unop.2

/-- A map between elements is determined by its projection. -/
theorem hom_ext {a b : (basedElements P).obj} {φ ψ : a ⟶ b}
    (h : (basedElements P).p.map φ = (basedElements P).p.map ψ) : φ = ψ :=
  Quiver.Hom.unop_inj (Subtype.ext (Quiver.Hom.unop_inj h))

end basedElements

open basedElements

/-- The elements of a presheaf of sets are fibred in groupoids. -/
instance isFiberedInGroupoids_elements : (basedElements P).p.IsFiberedInGroupoids where
  exists_lift {a R} f := by
    let b : (basedElements P).obj := basedElements.mk (P.map f.op (val a))
    let φ : b ⟶ a := homMk f rfl
    exact ⟨b, φ, (IsHomLift.map (basedElements P).p φ :)⟩
  isStronglyCartesian {a b} φ :=
    { toIsHomLift := IsHomLift.map (basedElements P).p φ
      universal_property' := by
        intro c g ψ hψ
        have e : g ≫ (basedElements P).p.map φ = (basedElements P).p.map ψ :=
          IsHomLift.eq_of_isHomLift (basedElements P).p _ ψ
        refine ⟨homMk g ?_, ⟨(IsHomLift.map (basedElements P).p (homMk g _) :), hom_ext ?_⟩, ?_⟩
        · rw [← map_val φ, ← map_val ψ, ← e]
          simp
        · rw [Functor.map_comp, p_map_homMk, e]
        · rintro χ ⟨hχ, -⟩
          exact hom_ext (IsHomLift.eq_of_isHomLift (basedElements P).p g χ).symm }

/-- The objects over `U` are the elements of `P U`. -/
def fiberEquiv (U : 𝒮) : (basedElements P).p.Fiber U ≃ P.obj (op U) where
  toFun a := P.map (eqToHom a.2.symm).op (val a.1)
  invFun x := ⟨basedElements.mk x, rfl⟩
  left_inv := by
    rintro ⟨a, rfl⟩
    exact Subtype.ext (congrArg basedElements.mk (P.map_id_apply _ _))
  right_inv x := P.map_id_apply _ _

/-- There is a map over the identity between two elements of `P U` only if they are equal. -/
theorem nonempty_hom_iff {U : 𝒮} {a b : (basedElements P).p.Fiber U} :
    Nonempty (a ⟶ b) ↔ fiberEquiv U a = fiberEquiv U b := by
  constructor
  · rintro ⟨φ⟩
    have e : (basedElements P).p.map φ.1 = eqToHom (a.2.trans b.2.symm) :=
      Functor.map_eq_eqToHom_of_isHomLift φ.2
    have h := map_val φ.1
    rw [e] at h
    change P.map (eqToHom a.2.symm).op (val a.1) = P.map (eqToHom b.2.symm).op (val b.1)
    rw [← h, ← Functor.map_comp_apply, ← op_comp, eqToHom_trans]
  · intro h
    rw [(fiberEquiv U).injective h]
    exact ⟨𝟙 b⟩

section Stack

variable {J : GrothendieckTopology 𝒮}

/-- Maps between the elements of a sheaf of sets glue. -/
theorem gluesHom_elements (hP : Presieve.IsSheaf J P) : (basedElements P).p.GluesHom J := by
  intro a b g R hR m hm _
  have h : P.map g.op (val b) = val a := by
    refine (hP R hR).isSeparatedFor.ext fun V f hf => ?_
    let c : (basedElements P).obj := basedElements.mk (P.map f.op (val a))
    let φ : c ⟶ a := homMk f rfl
    have e := map_val (m c φ hf)
    rw [hm c φ hf, op_comp, Functor.map_comp] at e
    exact e
  refine ⟨homMk g h, ⟨p_map_homMk g h, fun c φ hφ => hom_ext ?_⟩, fun n hn => hom_ext hn.1⟩
  rw [Functor.map_comp, p_map_homMk, hm]

/-- Elements of a sheaf of sets glue. -/
theorem gluesObj_elements (hP : Presieve.IsSheaf J P) : (basedElements P).p.GluesObj J := by
  intro S R hR D hD _
  let e (j : R.arrows.category) : (basedElements P).p.obj (D.obj j) = j.obj.left :=
    Functor.congr_obj hD j
  have map_D {i j : R.arrows.category} (u : i ⟶ j) : (basedElements P).p.map (D.map u) =
      eqToHom (e i) ≫ u.hom.left ≫ eqToHom (e j).symm := Functor.congr_hom hD u
  let x : Presieve.FamilyOfElements P R.arrows := fun V f hf =>
    P.map (eqToHom (e (R.arrows.categoryMk f hf)).symm).op (val (D.obj (R.arrows.categoryMk f hf)))
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V W f g hf
    let u : R.arrows.categoryMk (g ≫ f) (R.downward_closed hf g) ⟶ R.arrows.categoryMk f hf :=
      ObjectProperty.homMk (Over.homMk g rfl)
    have h := map_val (D.map u)
    rw [map_D u] at h
    simp only [x, ← h, ← Functor.map_comp_apply, ← op_comp]
    congr 3
    simp [u]
  obtain ⟨t, ht, -⟩ := hP R hR x hx
  have ht' (j : R.arrows.category) :
      P.map (eqToHom (e j) ≫ j.obj.hom).op t = val (D.obj j) := by
    rw [op_comp, Functor.map_comp_apply, ht j.obj.hom j.property]
    simp only [x, ← Functor.map_comp_apply, ← op_comp]
    rw [eqToHom_trans]
    exact P.map_id_apply _ _
  refine ⟨basedElements.mk t, rfl, fun j => homMk (eqToHom (e j) ≫ j.obj.hom) (ht' j), fun j => ?_,
    fun j => inferInstance, fun {i j} u => hom_ext ?_⟩
  · exact congrArg (eqToHom (e j) ≫ ·) (Category.comp_id j.obj.hom).symm
  · have h : (eqToHom (e i) ≫ u.hom.left ≫ eqToHom (e j).symm) ≫ eqToHom (e j) ≫ j.obj.hom =
        eqToHom (e i) ≫ i.obj.hom := by simp
    rw [Functor.map_comp, map_D u]
    exact h

/-- **The elements of a sheaf of sets form a stack.** -/
theorem isStackInGroupoids_elements (hP : Presieve.IsSheaf J P) :
    (basedElements P).p.IsStackInGroupoids J :=
  Functor.isStackInGroupoids_of_descent (gluesHom_elements hP) (gluesObj_elements hP)

end Stack

section Square

/-- A map of presheaves of sets gives a functor between their elements. -/
def basedElementsMap (η : P ⟶ Q) : basedElements P ⟶ basedElements Q where
  toFunctor := (NatTrans.mapElements η).op
  w := rfl

variable {f : P ⟶ R} {g : Q ⟶ R} {p : Z ⟶ P} {q : Z ⟶ Q} (h : p ≫ f = q ≫ g)

/-- A commuting square of presheaves of sets gives a commuting square of their elements. -/
def elementsSquare :
    basedElementsMap p ≫ basedElementsMap f ≅ basedElementsMap q ≫ basedElementsMap g :=
  eqToIso (congrArg basedElementsMap h)

/-- The isomorphism in the image of an element in the fibre product lies over an identity. -/
theorem map_iso_elementsSquare (a : (basedElements Z).obj) :
    (basedElements R).p.map ((toFiberProduct (elementsSquare h)).obj a).iso.hom =
      𝟙 ((basedElements Z).p.obj a) :=
  Functor.map_eq_eqToHom_of_isHomLift (e := rfl)
    ((toFiberProduct (elementsSquare h)).obj a).2.2.2

/-- **Fibre squares of presheaves of sets give fibre squares of their elements.** -/
theorem isEquivalence_elementsSquare
    (hz : ∀ (U : 𝒮) (x : P.obj (op U)) (y : Q.obj (op U)), f.app (op U) x = g.app (op U) y →
      ∃! z : Z.obj (op U), p.app (op U) z = x ∧ q.app (op U) z = y) :
    (toFiberProduct (elementsSquare h)).IsEquivalence where
  faithful := ⟨fun {a b φ ψ} e => hom_ext
    (congrArg (fun k : FiberProduct.Hom _ _ => (basedElements P).p.map k.fst) e)⟩
  full := ⟨fun {a b} φ => by
    let k : (basedElements Z).p.obj a ⟶ (basedElements Z).p.obj b := (basedElements P).p.map φ.fst
    have hk : (basedElements Q).p.map φ.snd = k := by
      have e := congrArg (basedElements R).p.map φ.w
      rw [Functor.map_comp, Functor.map_comp, map_iso_elementsSquare, map_iso_elementsSquare] at e
      exact ((Category.comp_id _).symm.trans (e.trans (Category.id_comp _))).symm
    have hb : Z.map k.op (val b) = val a := by
      refine (hz _ (p.app _ (val a)) (q.app _ (val a)) congr($(h).app _ (val a))).unique
        ⟨?_, ?_⟩ ⟨rfl, rfl⟩
      · exact (p.naturality_apply k.op (val b)).trans (map_val φ.fst)
      · have e := map_val φ.snd
        rw [hk] at e
        exact (q.naturality_apply k.op (val b)).trans e
    exact ⟨homMk k hb, Subtype.ext (Prod.ext (hom_ext rfl) (hom_ext hk.symm))⟩⟩
  essSurj := ⟨fun X => by
    let k : (basedElements P).p.obj X.fst ≅ (basedElements Q).p.obj X.snd :=
      (basedElements R).p.mapIso X.iso
    obtain ⟨z, ⟨hz₁, hz₂⟩, -⟩ := hz _ (P.map k.inv.op (val X.fst)) (val X.snd)
      ((f.naturality_apply k.inv.op (val X.fst)).trans (map_val X.iso.inv))
    let a : ((toFiberProduct (elementsSquare h)).obj (basedElements.mk z)).fst ⟶ X.fst :=
      homMk k.inv hz₁.symm
    let b : ((toFiberProduct (elementsSquare h)).obj (basedElements.mk z)).snd ⟶ X.snd :=
      homMk (𝟙 _) ((Q.map_id_apply _ _).trans hz₂.symm)
    have : IsIso ((basedElements P).p.map a) := inferInstanceAs (IsIso k.inv)
    have : IsIso ((basedElements Q).p.map b) :=
      inferInstanceAs (IsIso (𝟙 ((basedElements Q).p.obj X.snd)))
    have : IsIso a := Functor.isIso_of_isIso_map (p := (basedElements P).p) a
    have : IsIso b := Functor.isIso_of_isIso_map (p := (basedElements Q).p) b
    refine ⟨basedElements.mk z, ⟨isoMk (asIso a) (asIso b) (hom_ext ?_)⟩⟩
    rw [Functor.map_comp, Functor.map_comp, map_iso_elementsSquare]
    exact k.inv_hom_id.trans (Category.comp_id _).symm⟩

end Square

end FurtherNotions
