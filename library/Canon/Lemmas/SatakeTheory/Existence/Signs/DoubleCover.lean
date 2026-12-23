import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.LanglandsTheory.HalfTwist.SignedGerbe

/-!
# Double covers of a prestack with an involution of its points

Let an involution act on the points of a prestack in groupoids, as the change of sign of a square
root does.  A functor of sets on the points is a double cover when the involution moves its
elements, any two elements are exchanged by it on clopen parts of the spectrum, and elements exist
smooth locally.  The elements up to sign are then, over non-zero algebras, the elements with signs
as further maps.

## Main definitions and results

* `SatakeTheory.signed`: maps of points with a sign.
* `SatakeTheory.IsDoubleCover`: double covers.
* `SatakeTheory.signClasses`: elements up to sign, with
  `SatakeTheory.IsDoubleCover.exists_idempotents_signClasses`.
* `SatakeTheory.signedToClasses`: the elements with signs, as classes, with
  `SatakeTheory.IsDoubleCover.bijective_map_signedToClasses` and `SatakeTheory.exists_signedToClasses`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsTheory (signedPoints signOfHom)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {Q : ClassicalPrestack k} {β : Q.baseCenter} (hβ : β * β = 1)

/-- The powers of an involution of the points. -/
def signPower : ℤˣ →* Q.baseCenter where
  toFun σ := if σ = 1 then 1 else β
  map_one' := if_pos rfl
  map_mul' σ τ := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl <;>
      simp [hβ]

/-- A map of points followed by a power of the involution. -/
def signed {x y : Q.obj} (m : x ⟶ y) (σ : ℤˣ) : x ⟶ y :=
  m ≫ (signPower hβ σ).1.app y

@[simp]
theorem signed_one {x y : Q.obj} (m : x ⟶ y) : signed hβ m 1 = m :=
  (congrArg (fun γ : Q.baseCenter => m ≫ γ.1.app y) (map_one (signPower hβ))).trans
    (Category.comp_id m)

theorem signed_neg_one {x y : Q.obj} (m : x ⟶ y) : signed hβ m (-1) = m ≫ β.1.app y :=
  rfl

theorem signed_comp_signed {x y z : Q.obj} (m : x ⟶ y) (n : y ⟶ z) (σ τ : ℤˣ) :
    signed hβ m σ ≫ signed hβ n τ = signed hβ (m ≫ n) (τ * σ) := by
  have h : (signPower hβ (τ * σ)).1.app z =
      (signPower hβ σ).1.app z ≫ (signPower hβ τ).1.app z :=
    congrArg (fun γ : Q.baseCenter => γ.1.app z) (map_mul (signPower hβ) τ σ)
  have h' : n ≫ (signPower hβ σ).1.app z = (signPower hβ σ).1.app y ≫ n :=
    (signPower hβ σ).1.naturality n
  simp only [signed, h, Category.assoc]
  rw [← reassoc_of% h']

theorem signed_comp {x y z : Q.obj} (m : x ⟶ y) (n : y ⟶ z) (σ : ℤˣ) :
    signed hβ m σ ≫ n = signed hβ (m ≫ n) σ := by
  simpa using signed_comp_signed hβ m n σ 1

theorem comp_signed {x y z : Q.obj} (m : x ⟶ y) (n : y ⟶ z) (σ : ℤˣ) :
    m ≫ signed hβ n σ = signed hβ (m ≫ n) σ :=
  (Category.assoc _ _ _).symm

theorem signed_signed {x y : Q.obj} (m : x ⟶ y) (σ τ : ℤˣ) :
    signed hβ (signed hβ m σ) τ = signed hβ m (τ * σ) := by
  simpa [comp_signed] using signed_comp_signed hβ m (𝟙 y) σ τ

/-- Signs do not change the map of algebras. -/
theorem map_p_signed {x y : Q.obj} (m : x ⟶ y) (σ : ℤˣ) : Q.p.map (signed hβ m σ) = Q.p.map m :=
  (Q.p.map_comp _ _).trans ((congrArg (Q.p.map m ≫ ·) ((signPower hβ σ).2 y)).trans
    (Category.comp_id _))

variable (F : Q.obj ⥤ Type u)

variable (β) in
/-- **Double covers**: sets on the points on which the involution acts freely, and transitively on
clopen parts, and which are not empty smooth locally. -/
structure IsDoubleCover : Prop where
  /-- The involution moves all elements. -/
  map_ne (y : Q.obj) (s : F.obj y) : Nontrivial (Q.p.obj y) → F.map (β.1.app y) s ≠ s
  /-- Two elements agree on one part of the spectrum and are exchanged on the other. -/
  exists_idempotent (y : Q.obj) (s t : F.obj y) : IsReduced (Q.p.obj y) →
    ∃ e : Q.p.obj y, IsIdempotentElem e ∧ ∀ {z : Q.obj} (φ : y ⟶ z),
      ((Q.p.map φ).hom e = 1 → F.map φ t = F.map φ s) ∧
        ((Q.p.map φ).hom e = 0 → F.map φ t = F.map (φ ≫ β.1.app z) s)
  /-- Elements exist smooth locally. -/
  exists_smooth (y : Q.obj) (p : PrimeSpectrum (Q.p.obj y)) : IsReduced (Q.p.obj y) →
    ∃ (z : Q.obj) (m : y ⟶ z), Nonempty (F.obj z) ∧ (Q.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (Q.p.map m).hom.toRingHom)

/-- Elements that agree up to sign. -/
def signSetoid (y : Q.obj) : Setoid (F.obj y) where
  r s t := ∃ σ : ℤˣ, F.map (signed hβ (𝟙 y) σ) s = t
  iseqv :=
    ⟨fun s => ⟨1, by simp⟩,
      fun {s t} ⟨σ, h⟩ => ⟨σ, by
        rw [← h, ← Functor.map_comp_apply, signed_comp_signed, Category.comp_id,
          Int.units_mul_self, signed_one, Functor.map_id_apply]⟩,
      fun {s t r} ⟨σ, h⟩ ⟨τ, h'⟩ => ⟨τ * σ, by
        rw [← h', ← h, ← Functor.map_comp_apply, signed_comp_signed, Category.comp_id]⟩⟩

/-- The elements up to sign. -/
def signClasses : Q.obj ⥤ Type u where
  obj y := Quotient (signSetoid hβ F y)
  map φ := TypeCat.ofHom <| Quotient.map (F.map φ) fun s t ⟨σ, h⟩ => ⟨σ, by
    rw [← h, ← Functor.map_comp_apply, ← Functor.map_comp_apply, signed_comp, Category.id_comp]
    simp [signed]⟩
  map_id y := ConcreteCategory.hom_ext _ _ fun c => by
    induction c using Quotient.ind with
    | _ s => exact congrArg (Quotient.mk (signSetoid hβ F y)) (Functor.map_id_apply F y s)
  map_comp {_ _ z} φ ψ := ConcreteCategory.hom_ext _ _ fun c => by
    induction c using Quotient.ind with
    | _ s => exact congrArg (Quotient.mk (signSetoid hβ F z)) (Functor.map_comp_apply F φ ψ s)

/-- **Elements agree up to sign on clopen parts.** -/
theorem IsDoubleCover.exists_idempotents_signClasses {F : Q.obj ⥤ Type u} (hF : IsDoubleCover β F)
    {y : Q.obj} (hy : IsReduced (Q.p.obj y)) (v w : (signClasses hβ F).obj y) :
    ∃ (n : ℕ) (r : Fin n → Q.p.obj y), CompleteOrthogonalIdempotents r ∧
      ∀ (i : Fin n) {z : Q.obj} (φ : y ⟶ z), (Q.p.map φ).hom (r i) = 1 →
        (signClasses hβ F).map φ v = (signClasses hβ F).map φ w := by
  induction v using Quotient.ind with | _ s => ?_
  induction w using Quotient.ind with | _ t => ?_
  obtain ⟨e, he, h⟩ := hF.exists_idempotent y s t hy
  refine ⟨2, _, CompleteOrthogonalIdempotents.of_isIdempotentElem he, fun i z φ hi => ?_⟩
  have key : ∀ σ : ℤˣ, F.map φ t = F.map (signed hβ φ σ) s →
      (signClasses hβ F).map φ (Quotient.mk _ s) = (signClasses hβ F).map φ (Quotient.mk _ t) :=
    fun σ hσ => Quotient.sound ⟨σ, by
      rw [hσ, ← Functor.map_comp_apply, comp_signed, Category.comp_id]⟩
  fin_cases i
  · exact key 1 (((h φ).1 hi).trans (by rw [signed_one]))
  · refine key (-1) (((h φ).2 ?_).trans (by rw [signed_neg_one]))
    have h₁ : (Q.p.map φ).hom (1 - e) = 1 := hi
    rwa [map_sub, map_one, sub_eq_self] at h₁

/-- The points that have elements. -/
def hasElement : ObjectProperty Q.obj := fun y => Nonempty (F.obj y)

variable {F} in
theorem hasElement_of_hom {y z : Q.obj} (φ : y ⟶ z) (h : hasElement F y) : hasElement F z :=
  h.map (F.map φ)

/-- The elements up to sign, at the points that have elements. -/
abbrev reachedClasses : (restrictPoints Q (hasElement F) hasElement_of_hom).obj ⥤ Type u :=
  (restrictPointsι Q (hasElement F) hasElement_of_hom).toFunctor ⋙ signClasses hβ F

/-- The image of an element along a map with a sign. -/
theorem map_signed {y z : Q.obj} (φ : y ⟶ z) (σ : ℤˣ) (s : F.obj y) :
    F.map (signed hβ φ σ) s = F.map (signed hβ (𝟙 z) σ) (F.map φ s) := by
  rw [← Functor.map_comp_apply, comp_signed, Category.comp_id]

/-- The elements with signs, as classes up to sign. -/
def signedToClasses : (signedPoints (elementsPrestack Q F)).toBasedCategory ⥤ᵇ
    (elementsPrestack (restrictPoints Q (hasElement F) hasElement_of_hom)
      (reachedClasses hβ F)).toBasedCategory where
  toFunctor :=
    { obj a := ⟨⟨a.1.1, ⟨a.1.2⟩⟩, Quotient.mk _ a.1.2⟩
      map {a b} f := CategoryOfElements.homMk _ _
        ((hasElement F).homMk (signed hβ f.1.1 (signOfHom f)))
        (Quotient.sound ((signSetoid hβ F _).symm ⟨signOfHom f, by
          exact (congrArg (F.map (signed hβ (𝟙 b.1.1) (signOfHom f))) f.1.2.symm).trans
            (map_signed hβ F f.1.1 (signOfHom f) a.1.2).symm⟩))
      map_id a := CategoryOfElements.ext _ _ _ ((hasElement F).hom_ext (signed_one hβ _))
      map_comp f g := CategoryOfElements.ext _ _ _ ((hasElement F).hom_ext
        (signed_comp_signed hβ f.1.1 g.1.1 (signOfHom f) (signOfHom g)).symm) }
  w := CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (map_p_signed hβ _ _)

/-- Every class of elements is reached. -/
theorem exists_signedToClasses (b : (elementsPrestack (restrictPoints Q (hasElement F)
    hasElement_of_hom) (reachedClasses hβ F)).obj) :
    ∃ a, Nonempty ((signedToClasses hβ F).obj a ⟶ b) := by
  obtain ⟨⟨y, hy⟩, c⟩ := b
  induction c using Quotient.ind with | _ s => ?_
  exact ⟨(⟨y, s⟩, SingleObj.star _), ⟨𝟙 _⟩⟩

/-- **Into a non-zero algebra maps of elements with signs are those of the classes.** -/
theorem IsDoubleCover.bijective_map_signedToClasses {F : Q.obj ⥤ Type u} (hF : IsDoubleCover β F)
    (a b : (signedPoints (elementsPrestack Q F)).obj) (hb : Nontrivial (Q.p.obj b.1.1)) :
    Function.Bijective ((signedToClasses hβ F).map :
      (a ⟶ b) → ((signedToClasses hβ F).obj a ⟶ (signedToClasses hβ F).obj b)) := by
  have hne : ∀ f g : a ⟶ b, signed hβ f.1.1 1 ≠ signed hβ g.1.1 (-1) := fun f g h =>
    hF.map_ne b.1.1 b.1.2 hb <| by
      have h₁ := congrArg (fun m => F.map m a.1.2) h
      simp only [signed_one, signed_neg_one, Functor.map_comp_apply] at h₁
      exact (congrArg (F.map (β.1.app b.1.1)) g.1.2).symm.trans (h₁.symm.trans f.1.2)
  refine ⟨fun f g hfg => ?_, fun m => ?_⟩
  · have hm : signed hβ f.1.1 (signOfHom f) = signed hβ g.1.1 (signOfHom g) :=
      congrArg (fun m => m.1.hom) hfg
    have hs : signOfHom f = signOfHom g := by
      rcases Int.units_eq_one_or (signOfHom f) with hf | hf <;>
        rcases Int.units_eq_one_or (signOfHom g) with hg | hg <;> rw [hf, hg] at hm ⊢
      · exact absurd hm (hne f g)
      · exact absurd hm.symm (hne g f)
    refine Prod.ext (CategoryOfElements.ext _ _ _ ?_) (ULift.ext _ _ hs)
    rw [hs] at hm
    simpa [signed_signed] using congrArg (signed hβ · (signOfHom g)) hm
  · obtain ⟨σ, hσ⟩ := Quotient.exact m.2
    let m' : a.1.1 ⟶ b.1.1 := m.1.hom
    refine ⟨(CategoryOfElements.homMk _ _ (signed hβ m' σ) ((map_signed hβ F m' σ a.1.2).trans hσ),
      ULift.up σ), CategoryOfElements.ext _ _ _ ((hasElement F).hom_ext ?_)⟩
    exact (signed_signed hβ m' σ σ).trans
      ((congrArg (signed hβ m') (Int.units_mul_self σ)).trans (signed_one hβ m'))

end SatakeTheory

end
