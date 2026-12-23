import Canon.Lemmas.SatakeTheory.Existence.Exchange.Tuples
import Canon.Lemmas.SatakeTheory.Existence.KeepsAt
import Canon.Lemmas.SatakeTheory.Unique.Scalars.BesideStep

/-!
# Endomorphisms given by the unit over a base colour

In a category over the operators of the factorisation operad the unit over a base colour acts
trivially on the objects over one step, so its endomorphisms act on these objects.  In a family of
sheaves over a field these are the scalars.  They commute with all maps, and functors that keep
universal images carry them to each other.

## Main definitions and results

* `SatakeTheory.BesideUnit P η x`: an object `x` over one step beside the unit `η`, which acts on it.
* `SatakeTheory.IsUnitScalar P η u s`: the endomorphism `s` is given by the endomorphism `u` of the
  unit `η`.
* `SatakeTheory.IsUnitScalar.comp_eq`: naturality.
* `SatakeTheory.IsUnitScalar.map`: images under functors.
* `SatakeTheory.exists_besideUnit`: existence.
-/

universe w v₂ u₂ v₃ u₃

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] (P : 𝒳 ⥤ FactorisationOperad.{w})

/-- An object `x` over one step beside the unit `η` over the base colour, which acts on it. -/
structure BesideUnit {E B : 𝒳} (η : E ⟶ B) (x : 𝒳) where
  /-- The unit beside the object. -/
  pair : 𝒳
  /-- The object is forgotten. -/
  forget : x ⟶ E
  /-- The object is put beside the unit. -/
  put : x ⟶ pair
  /-- The unit alone. -/
  base : pair ⟶ B
  /-- The object alone. -/
  self : pair ⟶ x
  /-- The unit acts. -/
  act : pair ⟶ x
  isHomLift_forget : P.IsHomLift BesideStep.forget forget
  isStronglyCocartesian_put : P.IsStronglyCocartesian BesideStep.put put
  isStronglyCocartesian_base : P.IsStronglyCocartesian BesideStep.base base
  isStronglyCocartesian_self : P.IsStronglyCocartesian BesideStep.step self
  isHomLift_act : P.IsHomLift BesideStep.act act
  put_base : put ≫ base = forget ≫ η
  put_self : put ≫ self = 𝟙 x
  put_act : put ≫ act = 𝟙 x

/-- An endomorphism `s` of an object over one step is given by an endomorphism `u` of the unit `η`
over the base colour: on the unit beside the object `u` acts through the first. -/
def IsUnitScalar {E B x : 𝒳} (η : E ⟶ B) (u : B ⟶ B) (s : x ⟶ x) : Prop :=
  ∃ (d : BesideUnit P η x) (e : d.pair ⟶ d.pair), P.IsHomLift (𝟙 BesideStep.colours) e ∧
    e ≫ d.base = d.base ≫ u ∧ e ≫ d.self = d.self ∧ e ≫ d.act = d.act ≫ s

variable {P}

/-- There is one arrow to an object over no colours. -/
theorem HasTuples.existsUnique_hom_zero (hP : HasTuples P) {R : FactorisationOperad.{w}} {x E : 𝒳}
    (g : R ⟶ steps 0) (hx : P.obj x = R) (hE : P.obj E = steps 0) :
    ∃! φ : x ⟶ E, P.IsHomLift g φ := by
  obtain ⟨φ, ⟨hφ, -⟩, h⟩ := hP.hasMembers g hx hE (E := fun a : Fin 0 => a.elim0)
    (fun a : Fin 0 => a.elim0) (fun a : Fin 0 => a.elim0) (fun a : Fin 0 => a.elim0)
    fun a : Fin 0 => a.elim0
  exact ⟨φ, hφ, fun ψ hψ => h ψ ⟨hψ, fun a : Fin 0 => a.elim0⟩⟩

/-- **Endomorphisms given by one endomorphism of the unit commute with all maps** over one step. -/
theorem IsUnitScalar.comp_eq (hP : HasTuples P) {E B x y : 𝒳} {η : E ⟶ B} {u : B ⟶ B}
    {s : x ⟶ x} {t : y ⟶ y} (hs : IsUnitScalar P η u s) (ht : IsUnitScalar P η u t) (f : x ⟶ y)
    [hf : P.IsHomLift (𝟙 (steps 1)) f] : s ≫ f = f ≫ t := by
  obtain ⟨d, e, he, e₀, e₁, e₂⟩ := hs
  obtain ⟨d', e', he', e₀', e₁', e₂'⟩ := ht
  have hp := d.isStronglyCocartesian_put
  have hp' := d'.isStronglyCocartesian_put
  have hκ := d.isHomLift_forget
  have hκ' := d'.isHomLift_forget
  -- the map of pairs
  obtain ⟨φ, hφ, h⟩ := exists_fac (g := 𝟙 BesideStep.colours) (f' := BesideStep.put) hp
    (isHomLift_comp hf hp'.toIsHomLift (Category.id_comp _).symm) (Category.comp_id _).symm
  have hκf : f ≫ d'.forget = d.forget := (hP.existsUnique_hom_zero BesideStep.forget
    (IsHomLift.domain_eq P BesideStep.forget d.forget)
    (IsHomLift.codomain_eq P BesideStep.forget d.forget)).unique
      (isHomLift_comp hf hκ' (Category.id_comp _).symm) hκ
  have h₀ : φ ≫ d'.base = d.base := eq_of_fac hp
    (isHomLift_comp hφ d'.isStronglyCocartesian_base.toIsHomLift (Category.id_comp _).symm)
    d.isStronglyCocartesian_base.toIsHomLift
    (by rw [reassoc_of% h, d'.put_base, reassoc_of% hκf, d.put_base])
  have h₁ : φ ≫ d'.self = d.self ≫ f := eq_of_fac hp
    (isHomLift_comp hφ d'.isStronglyCocartesian_self.toIsHomLift (Category.id_comp _).symm)
    (isHomLift_comp d.isStronglyCocartesian_self.toIsHomLift hf (Category.comp_id _).symm)
    (by rw [reassoc_of% h, d'.put_self, reassoc_of% d.put_self, Category.comp_id])
  have h₂ : φ ≫ d'.act = d.act ≫ f := eq_of_fac hp
    (isHomLift_comp hφ d'.isHomLift_act (Category.id_comp _).symm)
    (isHomLift_comp d.isHomLift_act hf (Category.comp_id _).symm)
    (by rw [reassoc_of% h, d'.put_act, reassoc_of% d.put_act, Category.comp_id])
  have key : e ≫ φ = φ ≫ e' := hP.hom_ext_pair BesideStep.eq_zero_or_one
    (show (0 : Fin 2) ≠ 1 by decide) d'.isStronglyCocartesian_base d'.isStronglyCocartesian_self
    (by rw [Category.assoc, h₀, e₀, Category.assoc, e₀', reassoc_of% h₀])
    (by rw [Category.assoc, h₁, reassoc_of% e₁, Category.assoc, e₁', h₁])
  calc s ≫ f = d.put ≫ (d.act ≫ s) ≫ f := by simp [reassoc_of% d.put_act]
    _ = d.put ≫ φ ≫ e' ≫ d'.act := by rw [← e₂, Category.assoc, ← h₂, reassoc_of% key]
    _ = f ≫ t := by rw [e₂', reassoc_of% h, reassoc_of% d'.put_act]

/-- Equal units have equal endomorphisms. -/
theorem IsUnitScalar.of_arrow_eq {E B E' B' x : 𝒳} {η : E ⟶ B} {η' : E' ⟶ B'} {u : B ⟶ B}
    {u' : B' ⟶ B'} {s : x ⟶ x} (h : IsUnitScalar P η u s) (hη : Arrow.mk η = Arrow.mk η')
    (hu : Arrow.mk u = Arrow.mk u') : IsUnitScalar P η' u' s := by
  cases hη
  cases hu
  exact h

section Map

variable {𝒴 : Type u₃} [Category.{v₃} 𝒴] {Q : 𝒴 ⥤ FactorisationOperad.{w}} {T : 𝒳 ⥤ 𝒴}
  (hT : T ⋙ Q = P)
  (hk : ∀ ⦃R S : FactorisationOperad.{w}⦄ (f : R ⟶ S) (x : 𝒳), KeepsAt P Q T f x) {E B x : 𝒳}
  {η : E ⟶ B}

/-- The image of an object beside the unit. -/
def BesideUnit.map (d : BesideUnit P η x) : BesideUnit Q (T.map η) (T.obj x) where
  pair := T.obj d.pair
  forget := T.map d.forget
  put := T.map d.put
  base := T.map d.base
  self := T.map d.self
  act := T.map d.act
  isHomLift_forget :=
    have : (T ⋙ Q).IsHomLift BesideStep.forget d.forget := hT ▸ d.isHomLift_forget
    isHomLift_map_of_comp T Q _ _
  isStronglyCocartesian_put := hk _ _ _ d.isStronglyCocartesian_put
  isStronglyCocartesian_base := hk _ _ _ d.isStronglyCocartesian_base
  isStronglyCocartesian_self := hk _ _ _ d.isStronglyCocartesian_self
  isHomLift_act :=
    have : (T ⋙ Q).IsHomLift BesideStep.act d.act := hT ▸ d.isHomLift_act
    isHomLift_map_of_comp T Q _ _
  put_base := by rw [← T.map_comp, d.put_base, T.map_comp]
  put_self := by rw [← T.map_comp, d.put_self, T.map_id]
  put_act := by rw [← T.map_comp, d.put_act, T.map_id]

include hT hk in
/-- **Functors that keep universal images keep the scalars** given by units. -/
theorem IsUnitScalar.map {u : B ⟶ B} {s : x ⟶ x} (hs : IsUnitScalar P η u s) :
    IsUnitScalar Q (T.map η) (T.map u) (T.map s) := by
  obtain ⟨d, e, he, e₀, e₁, e₂⟩ := hs
  have : (T ⋙ Q).IsHomLift (𝟙 BesideStep.colours) e := hT ▸ he
  exact ⟨d.map hT hk, T.map e, isHomLift_map_of_comp T Q _ _,
    (T.map_comp _ _).symm.trans ((congrArg T.map e₀).trans (T.map_comp _ _)),
    (T.map_comp _ _).symm.trans (congrArg T.map e₁),
    (T.map_comp _ _).symm.trans ((congrArg T.map e₂).trans (T.map_comp _ _))⟩

end Map

/-- Arrows to objects over no colours are universal. -/
theorem HasTuples.isStronglyCocartesian_zero (hP : HasTuples P) {R : FactorisationOperad.{w}}
    {x E : 𝒳} (g : R ⟶ steps 0) (φ : x ⟶ E) [hφ : P.IsHomLift g φ] :
    P.IsStronglyCocartesian g φ := by
  obtain ⟨E', ψ, hψ⟩ := hP.hasImages g x (IsHomLift.domain_eq P g φ)
  have hE := IsHomLift.codomain_eq P g φ
  have hE' := IsHomLift.codomain_eq P g ψ
  have := IsHomLift.id hE
  have := IsHomLift.id hE'
  obtain ⟨i, hi, h⟩ := exists_fac hψ hφ (Category.comp_id g).symm
  obtain ⟨j, hj, -⟩ := hP.existsUnique_hom_zero (𝟙 (steps 0)) hE hE'
  have : IsIso i := ⟨j,
    (hP.existsUnique_hom_zero (𝟙 _) hE' hE').unique
      (isHomLift_comp hi hj (Category.comp_id _).symm) inferInstance,
    (hP.existsUnique_hom_zero (𝟙 _) hE hE).unique
      (isHomLift_comp hj hi (Category.comp_id _).symm) inferInstance⟩
  exact h ▸ isStronglyCocartesian_comp (g := 𝟙 _) hψ inferInstance (Category.comp_id g).symm

/-- **An object over one step has a copy beside the unit**, which acts on it. -/
theorem exists_besideUnit (hP : HasTuples P) {E B x : 𝒳} (η : E ⟶ B)
    [hη : P.IsStronglyCocartesian BesideStep.add η] (hx : P.obj x = steps 1) :
    Nonempty (BesideUnit P η x) := by
  obtain ⟨d, ι, hι⟩ := hP.hasImages BesideStep.put x hx
  obtain ⟨κ, hκ, -⟩ := hP.existsUnique_hom_zero BesideStep.forget hx
    (IsHomLift.domain_eq P BesideStep.add η)
  have hκη : P.IsStronglyCocartesian (BesideStep.forget ≫ BesideStep.add) (κ ≫ η) :=
    isStronglyCocartesian_comp (hP.isStronglyCocartesian_zero BesideStep.forget κ) hη rfl
  have hid : P.IsStronglyCocartesian (𝟙 (steps 1)) (𝟙 x) :=
    have := IsHomLift.id hx
    inferInstance
  obtain ⟨β, hβ, hβ'⟩ := exists_fac hι hκη.toIsHomLift BesideStep.put_base.symm
  obtain ⟨σ, hσ, hσ'⟩ := exists_fac hι hid.toIsHomLift BesideStep.put_step.symm
  obtain ⟨α, hα, hα'⟩ := exists_fac hι hid.toIsHomLift BesideStep.put_act.symm
  exact ⟨{
    pair := d, forget := κ, put := ι, base := β, self := σ, act := α
    isHomLift_forget := hκ
    isStronglyCocartesian_put := hι
    isStronglyCocartesian_base :=
      isStronglyCocartesian_of_fac hι hβ (hβ' ▸ hκη) BesideStep.put_base.symm
    isStronglyCocartesian_self :=
      isStronglyCocartesian_of_fac hι hσ (hσ' ▸ hid) BesideStep.put_step.symm
    isHomLift_act := hα
    put_base := hβ'
    put_self := hσ'
    put_act := hα' }⟩

end SatakeTheory
