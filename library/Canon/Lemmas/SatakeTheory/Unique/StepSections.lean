import Canon.Lemmas.SatakeTheory.Existence.ExteriorValues
import Canon.Lemmas.SatakeTheory.Unique.StrataSections

/-!
# Sections known over one label

Let a category lie over the operators of the factorisation operad, and let two functors from the
operators have exterior products of their values at one label as values at separate labels.  A map
of the values at one label that respects convolution extends in one way to the values at separate
labels, and to all values if these are rigid over the strata.

## Main definitions and results

* `SatakeTheory.IsExteriorSection`: the values at separate labels are exterior products.
* `SatakeTheory.IsExteriorSection.exists_separate`: maps at separate labels.
* `SatakeTheory.IsExteriorSection.existsUnique_natTrans`: maps at all labels.
-/

universe w v v' u u'

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] (P : 𝒳 ⥤ FactorisationOperad.{w})

/-- A functor from the operators whose values at separate labels are the exterior products of its
value at one label. -/
structure IsExteriorSection (H : FactorisationOperad.{w} ⥤ 𝒳) : Prop where
  isHomLift_map {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) : P.IsHomLift f (H.map f)
  isStronglyCocartesian_step {p : ℕ} (i : Fin p) :
    P.IsStronglyCocartesian (singleStep i) (H.map (singleStep i))
  isStronglyCocartesian_join {X : FactorisationOperad.{w}} (hX : IsSeparate X) :
    P.IsStronglyCocartesian (joinLabels X) (H.map (joinLabels X))

namespace IsExteriorSection

variable {P} {H H' : FactorisationOperad.{w} ⥤ 𝒳} (hP : HasMembers P) (hH : IsExteriorSection P H)
  (hH' : IsExteriorSection P H')

include hP hH

/-- Maps to a value at steps are families of maps to the value at one step. -/
theorem existsUnique_steps {D : 𝒳} {R : FactorisationOperad.{w}} {p : ℕ} (g : R ⟶ steps p)
    (hD : P.obj D = R) (φ : Fin p → (D ⟶ H.obj (steps 1)))
    (hφ : ∀ i, P.IsHomLift (g ≫ singleStep i) (φ i)) :
    ∃! θ : D ⟶ H.obj (steps p), P.IsHomLift g θ ∧ ∀ i, θ ≫ H.map (singleStep i) = φ i := by
  have := hH.isHomLift_map (𝟙 (steps p))
  refine hP g hD (IsHomLift.domain_eq P (𝟙 (steps p)) (H.map (𝟙 (steps p))))
    (fun i => H.map (singleStep i)) (fun i => ?_) φ fun i => ?_
  · exact (positionMap_steps i).symm ▸ hH.isStronglyCocartesian_step i
  · exact (positionMap_steps i).symm ▸ hφ i

variable {e : H.obj (steps 1) ⟶ H'.obj (steps 1)} (he : P.IsHomLift (𝟙 (steps 1)) e)
  (hmul : ∀ t : H.obj (steps 2) ⟶ H'.obj (steps 2), P.IsHomLift (𝟙 (steps 2)) t →
    (∀ i, t ≫ H'.map (singleStep i) = H.map (singleStep i) ≫ e) →
      t ≫ H'.map convolvePair = H.map convolvePair ≫ e)

include hH' he hmul

/-- A map of the values at one label that respects convolution gives maps of the values at all
steps. -/
theorem exists_steps : ∃ α : ∀ p, H.obj (steps p) ⟶ H'.obj (steps p),
    (∀ p, P.IsHomLift (𝟙 (steps p)) (α p)) ∧
      (∀ {p : ℕ} (i : Fin p), α p ≫ H'.map (singleStep i) = H.map (singleStep i) ≫ e) ∧
        ∀ {p q : ℕ} (g : steps.{w} p ⟶ steps q), H.map g ≫ α q = α p ≫ H'.map g := by
  have hD : ∀ X, P.obj (H.obj X) = X := fun X =>
    have := hH.isHomLift_map (𝟙 X)
    IsHomLift.domain_eq P (𝟙 X) (H.map (𝟙 X))
  have hs := fun {p : ℕ} (i : Fin p) => (hH.isStronglyCocartesian_step i).toIsHomLift
  choose α hα _ using fun p : ℕ => hH'.existsUnique_steps hP (𝟙 (steps p)) (hD _)
    (fun i => H.map (singleStep i) ≫ e) fun i => by
      have := hs i
      infer_instance
  have hα₁ := fun p => (hα p).1
  have ext : ∀ {p q : ℕ} (g : steps.{w} p ⟶ steps q), (∀ i,
      H.map (g ≫ singleStep i) ≫ e = α p ≫ H'.map (g ≫ singleStep i)) →
        H.map g ≫ α q = α p ≫ H'.map g := fun {p q} g h => by
    have := hH.isHomLift_map g
    have := hH'.isHomLift_map g
    have := fun i : Fin q => hH'.isHomLift_map (g ≫ singleStep i)
    refine (hH'.existsUnique_steps hP g (hD _) (fun i => α p ≫ H'.map (g ≫ singleStep i))
      fun i => inferInstance).unique ⟨inferInstance, fun i => ?_⟩ ⟨inferInstance, fun i => ?_⟩
    · rw [← h, Category.assoc, (hα q).2, H.map_comp, Category.assoc]
    · rw [H'.map_comp, Category.assoc]
  have one : ∀ {p : ℕ} (g : steps.{w} p ⟶ steps 1), H.map g ≫ e = α p ≫ H'.map g := by
    intro p g
    induction hn : StepAlgebra.inputCount g using Nat.strong_induction_on generalizing g with
    | _ n ih =>
      obtain ⟨i, rfl | ⟨θ, h, rfl⟩⟩ := exists_first_step g
      · exact ((hα p).2 i).symm
      · have hθ := ext θ (Fin.forall_fin_two.2 ⟨h ▸ ((hα p).2 i).symm,
          ih _ (hn ▸ StepAlgebra.inputCount_lt h) _ rfl⟩)
        rw [H.map_comp, Category.assoc, ← hmul _ (hα₁ 2) (hα 2).2, reassoc_of% hθ, H'.map_comp]
  exact ⟨α, hα₁, fun i => (hα _).2 i, fun g => ext g fun i => one _⟩

/-- **A map of the values at one label that respects convolution** gives maps of the values at all
separate labels. -/
theorem exists_separate : ∃ α : ∀ {U : FactorisationOperad.{w}}, IsSeparate U →
    (H.obj U ⟶ H'.obj U), (∀ {U : FactorisationOperad.{w}} (hU : IsSeparate U),
      P.IsHomLift (𝟙 U) (α hU)) ∧ (∀ {U V : FactorisationOperad.{w}} (hU : IsSeparate U)
        (hV : IsSeparate V) (f : U ⟶ V), H.map f ≫ α hV = α hU ≫ H'.map f) ∧
          α (separateSteps 1).property = e := by
  obtain ⟨α, hα, hαe, hαn⟩ := hH.exists_steps hP hH' he hmul
  have hm := fun {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) => hH.isHomLift_map f
  have hm' := fun {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) => hH'.isHomLift_map f
  choose β hβ hβα using fun {U : FactorisationOperad.{w}} (hU : IsSeparate U) =>
    exists_factor (g := 𝟙 U) (hH.isStronglyCocartesian_join hU)
      (ψ := α (labelCount U) ≫ H'.map (joinLabels U)) inferInstance
  refine ⟨β, hβ, fun {U V} hU hV f => ?_, ?_⟩
  · obtain ⟨g, hg, -⟩ := existsUnique_comp_joinLabels (joinLabels U ≫ f) hV
    have := hβ hU
    have := hβ hV
    refine eq_of_factor (hH.isStronglyCocartesian_join hU) (g := f) inferInstance inferInstance ?_
    rw [← H.map_comp_assoc, ← hg, H.map_comp_assoc, hβα, reassoc_of% hαn, ← H'.map_comp, hg,
      H'.map_comp, reassoc_of% hβα]
  · have h₁ : singleStep (0 : Fin 1) = 𝟙 (steps.{w} 1) :=
      (Category.id_comp _).symm.trans (comp_singleStep_zero (𝟙 _))
    have h₂ : α 1 = e := by
      have := hαe (0 : Fin 1)
      rwa [h₁, H.map_id, H'.map_id, Category.comp_id, Category.id_comp] at this
    exact eq_of_factor (hH.isStronglyCocartesian_join (separateSteps 1).property) (g := 𝟙 _)
      (hβ _) he ((hβα _).trans (h₂ ▸ (hαn (joinLabels (steps 1))).symm))

omit he hmul in
/-- Transformations at separate labels are known from their maps at one label. -/
theorem eq_of_step {α α' : ∀ {U : FactorisationOperad.{w}}, IsSeparate U → (H.obj U ⟶ H'.obj U)}
    (hα : ∀ {U : FactorisationOperad.{w}} (hU : IsSeparate U), P.IsHomLift (𝟙 U) (α hU))
    (hα' : ∀ {U : FactorisationOperad.{w}} (hU : IsSeparate U), P.IsHomLift (𝟙 U) (α' hU))
    (hαn : ∀ {U V : FactorisationOperad.{w}} (hU : IsSeparate U) (hV : IsSeparate V) (f : U ⟶ V),
      H.map f ≫ α hV = α hU ≫ H'.map f)
    (hαn' : ∀ {U V : FactorisationOperad.{w}} (hU : IsSeparate U) (hV : IsSeparate V) (f : U ⟶ V),
      H.map f ≫ α' hV = α' hU ≫ H'.map f)
    (h₁ : α (separateSteps 1).property = α' (separateSteps 1).property)
    {U : FactorisationOperad.{w}} (hU : IsSeparate U) : α hU = α' hU := by
  have hs : ∀ p, α (separateSteps p).property = α' (separateSteps p).property := fun p => by
    have := hα (separateSteps p).property
    have := hα' (separateSteps p).property
    have := fun i : Fin p => hH'.isHomLift_map (singleStep i)
    refine (hH'.existsUnique_steps hP (𝟙 (steps p)) (IsHomLift.domain_eq P (𝟙 (steps p))
      (α (separateSteps p).property)) (fun i => α (separateSteps p).property ≫
        H'.map (singleStep i)) fun i => inferInstance).unique ⟨inferInstance, fun _ => rfl⟩
          ⟨inferInstance, fun i => ?_⟩
    rw [← hαn' _ (separateSteps 1).property, ← h₁, hαn]
  refine eq_of_factor (hH.isStronglyCocartesian_join hU) (hα hU) (hα' hU) ?_
  rw [hαn (separateSteps _).property, hαn' (separateSteps _).property, hs]

section Strata

open Limits Pretriangulated

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {S : Stratification 𝒯} {M : S.Realisation P} {𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)}
  (h : S.IsSeparated 𝒥 𝒩 IsSeparate) (hc : M.IsCovered H joinLabels 𝒥 𝒩 IsSeparate)
  (hc' : M.IsLocal H' 𝒩 IsSeparate)

include h hc hc'

omit he hmul in
/-- Transformations of all values are known from their maps at one label. -/
theorem natTrans_ext {β β' : H ⟶ H'} (hβ : ∀ X, P.IsHomLift (𝟙 X) (β.app X))
    (hβ' : ∀ X, P.IsHomLift (𝟙 X) (β'.app X)) (h₁ : β.app (steps 1) = β'.app (steps 1)) :
    β = β' := by
  refine (hc.existsUnique_natTrans h hc' (fun X => (separateSteps _).property)
    (α := fun {U} _ => β'.app U) (fun _ => hβ' _) fun _ _ f => β'.naturality f).unique
      ⟨hβ, fun hU => ?_⟩ ⟨hβ', fun _ => rfl⟩
  exact hH.eq_of_step hP hH' (α := fun {U} _ => β.app U) (α' := fun {U} _ => β'.app U)
    (fun _ => hβ _) (fun _ => hβ' _) (fun _ _ f => β.naturality f) (fun _ _ f => β'.naturality f)
      h₁ hU

/-- **Maps of the values at one label that respect convolution** extend in one way to all values. -/
theorem existsUnique_natTrans :
    ∃! β : H ⟶ H', (∀ X, P.IsHomLift (𝟙 X) (β.app X)) ∧ β.app (steps 1) = e := by
  obtain ⟨α, hα, hαn, rfl⟩ := hH.exists_separate hP hH' he hmul
  obtain ⟨β, ⟨hβ, hβα⟩, -⟩ := hc.existsUnique_natTrans h hc'
    (fun X => (separateSteps _).property) hα hαn
  exact ⟨β, ⟨hβ, hβα _⟩, fun β' ⟨hβ', e'⟩ =>
    hH.natTrans_ext hP hH' h hc hc' hβ' hβ (e'.trans (hβα _).symm)⟩

end Strata

end IsExteriorSection

end SatakeTheory
