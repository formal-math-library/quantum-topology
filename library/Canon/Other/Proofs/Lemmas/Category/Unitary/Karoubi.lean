import Canon.Other.Proofs.Category.Unitary
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Rigid
import Canon.Other.Proofs.Lemmas.Category.Unitary.PositiveDefinite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Unitary idempotent completions

Let a unitary category have finite-dimensional endomorphisms and definite sums of `f ≫ f†`. By
Kaplansky's formula each idempotent `p` has a range projection, the self-adjoint `q` with
`p ≫ q = p` and `q ≫ p = q`. It is unique, hence compatible with tensor products, and
`p' ≫ f† ≫ q` is a dagger on the idempotent completion.
-/

noncomputable section

namespace Canon

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory ComplexConjugate

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

namespace MonoidalUnitaryStructure

variable (U : MonoidalUnitaryStructure C)

/-- Daggers fix identities. -/
theorem dagger_one (X : C) : U.dagger (𝟙 X) = 𝟙 X := by
  have h := U.dagger_comp (U.dagger (𝟙 X)) (𝟙 X)
  rw [Category.comp_id, U.dagger_dagger, Category.comp_id] at h
  exact h.symm

/-- Daggers commute with differences. -/
theorem dagger_diff {X Y : C} (f g : X ⟶ Y) : U.dagger (f - g) = U.dagger f - U.dagger g := by
  rw [sub_eq_add_neg, U.dagger_add, ← neg_one_smul ℂ g, U.dagger_smul]
  simp [sub_eq_add_neg]

variable {U} (hU : U.IsSumPositive)
  [∀ X : C, Module.Finite ℂ (X ⟶ X)]

include hU

/-- An idempotent has a range projection. -/
theorem IsSumPositive.exists_rangeProjection {X : C} {p : X ⟶ X} (hp : p ≫ p = p) :
    ∃ q : X ⟶ X, U.dagger q = q ∧ p ≫ q = p ∧ q ≫ p = q := by
  set s := U.dagger p with hs
  have hss : s ≫ s = s := by rw [hs, ← U.dagger_comp, hp]
  set w := p - s with hw
  have hws : U.dagger w = -w := by rw [hw, U.dagger_diff, hs, U.dagger_dagger, neg_sub]
  set z := 𝟙 X + w ≫ U.dagger w with hz
  have hinj : Function.Injective (Linear.rightComp ℂ X z : (X ⟶ X) →ₗ[ℂ] (X ⟶ X)) := by
    refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
    change h ≫ z = 0 at hh
    have e : ∑ i : Bool, (if i then h else h ≫ w) ≫ U.dagger (if i then h else h ≫ w) =
        (h ≫ z) ≫ U.dagger h := by
      simp [hz, U.dagger_comp, Preadditive.comp_add, Preadditive.add_comp]
    rw [hh, Limits.zero_comp] at e
    simpa using hU X Bool (fun _ => X) (fun i => if i then h else h ≫ w) e true
  obtain ⟨zi, hzi⟩ := LinearMap.injective_iff_surjective.1 hinj (𝟙 X)
  change zi ≫ z = 𝟙 X at hzi
  have hzi' : z ≫ zi = 𝟙 X := hinj <| by
    change (z ≫ zi) ≫ z = 𝟙 X ≫ z
    rw [Category.assoc, hzi, Category.comp_id, Category.id_comp]
  have hz' : z = 𝟙 X - w ≫ w := by rw [hz, hws, Preadditive.comp_neg, sub_eq_add_neg]
  have hzp : z ≫ p = p ≫ s ≫ p := by
    simp [hz', hw, Preadditive.sub_comp, Preadditive.comp_sub, hp, hss]
  have hpz : p ≫ z = p ≫ s ≫ p := by
    simp [hz', hw, Preadditive.sub_comp, Preadditive.comp_sub, hp, hss, reassoc_of% hp]
  have hdz : U.dagger z = z := by
    rw [hz, U.dagger_add, U.dagger_one, U.dagger_comp, U.dagger_dagger]
  have hsd : U.dagger s = p := by rw [hs, U.dagger_dagger]
  have hzs : z ≫ s = s ≫ p ≫ s := by
    have := congrArg U.dagger hpz
    simpa only [U.dagger_comp, hdz, hsd, ← hs, Category.assoc] using this
  have hsz : s ≫ z = s ≫ p ≫ s := by
    have := congrArg U.dagger hzp
    simpa only [U.dagger_comp, hdz, hsd, ← hs, Category.assoc] using this
  have hcp : zi ≫ p = p ≫ zi := by
    calc zi ≫ p = zi ≫ (p ≫ z) ≫ zi := by rw [Category.assoc, hzi', Category.comp_id]
      _ = p ≫ zi := by rw [hpz, ← hzp, Category.assoc, reassoc_of% hzi]
  have hcs : zi ≫ s = s ≫ zi := by
    calc zi ≫ s = zi ≫ (s ≫ z) ≫ zi := by rw [Category.assoc, hzi', Category.comp_id]
      _ = s ≫ zi := by rw [hsz, ← hzs, Category.assoc, reassoc_of% hzi]
  have hdzi : U.dagger zi = zi := by
    have h := congrArg U.dagger hzi'
    rw [U.dagger_comp, hdz, U.dagger_one] at h
    rw [← Category.comp_id (U.dagger zi), ← hzi', reassoc_of% h]
  refine ⟨zi ≫ s ≫ p, ?_, ?_, ?_⟩
  · simp only [U.dagger_comp, hdzi, Category.assoc]
    rw [hs, U.dagger_dagger, ← hs, ← hcp, ← reassoc_of% hcs]
  · rw [← reassoc_of% hcp, ← hzp, reassoc_of% hzi]
  · simp [hp]

omit hU [∀ X : C, Module.Finite ℂ (X ⟶ X)] in
/-- A range projection is unique. -/
theorem rangeProjection_unique {X : C} {p q q' : X ⟶ X} (h : U.dagger q = q ∧ p ≫ q = p ∧ q ≫ p = q)
    (h' : U.dagger q' = q' ∧ p ≫ q' = p ∧ q' ≫ p = q') : q = q' := by
  have e : q ≫ q' = q := by rw [← h.2.2, Category.assoc, h'.2.1]
  have e' : q' ≫ q = q' := by rw [← h'.2.2, Category.assoc, h.2.1]
  calc q = U.dagger (q ≫ q') := by rw [e, h.1]
    _ = q' := by rw [U.dagger_comp, h.1, h'.1, e']

/-- The range projection of an object of the idempotent completion. -/
def IsSumPositive.range (P : Karoubi C) : P.X ⟶ P.X :=
  (hU.exists_rangeProjection P.idem).choose

/-- The range projection is self-adjoint. -/
theorem IsSumPositive.dagger_range (P : Karoubi C) : U.dagger (hU.range P) = hU.range P :=
  (hU.exists_rangeProjection P.idem).choose_spec.1

/-- The range projection contains the range. -/
@[reassoc]
theorem IsSumPositive.p_range (P : Karoubi C) : P.p ≫ hU.range P = P.p :=
  (hU.exists_rangeProjection P.idem).choose_spec.2.1

/-- The range projection lies in the range. -/
@[reassoc]
theorem IsSumPositive.range_p (P : Karoubi C) : hU.range P ≫ P.p = hU.range P :=
  (hU.exists_rangeProjection P.idem).choose_spec.2.2

/-- The range projection is idempotent. -/
@[reassoc]
theorem IsSumPositive.range_range (P : Karoubi C) : hU.range P ≫ hU.range P = hU.range P := by
  nth_rewrite 1 [← hU.range_p P]
  rw [Category.assoc, hU.p_range, hU.range_p]

/-- The adjoint of the idempotent, cut down by the range projection, is the range projection. -/
@[reassoc]
theorem IsSumPositive.dagger_p_range (P : Karoubi C) :
    U.dagger P.p ≫ hU.range P = hU.range P := by
  have h := congrArg U.dagger (hU.range_p P)
  rwa [U.dagger_comp, hU.dagger_range] at h

/-- Maps into an object are unchanged by its range projection. -/
@[reassoc]
theorem IsSumPositive.comp_range {P Q : Karoubi C} (f : P ⟶ Q) : f.f ≫ hU.range Q = f.f := by
  rw [← Karoubi.comp_p f, Category.assoc, hU.p_range, Karoubi.comp_p]

/-- The dagger on the idempotent completion. -/
def IsSumPositive.karoubiDagger {P Q : Karoubi C} (f : P ⟶ Q) : Q ⟶ P :=
  ⟨Q.p ≫ U.dagger f.f ≫ hU.range P, by simp [hU.range_p]⟩

/-- The range projection of a tensor product is the tensor product of the range projections. -/
theorem IsSumPositive.range_tensor (P Q : Karoubi C) :
    letI := karoubiMonoidal C
    hU.range (P ⊗ Q) = hU.range P ⊗ₘ hU.range Q :=
  let := karoubiMonoidal C
  rangeProjection_unique (p := (P ⊗ Q).p) ⟨hU.dagger_range _, hU.p_range _, hU.range_p _⟩
    ⟨by rw [U.dagger_tensorHom, hU.dagger_range, hU.dagger_range],
      (tensorHom_comp_tensorHom _ _ _ _).trans (by rw [hU.p_range, hU.p_range]; rfl),
      (tensorHom_comp_tensorHom _ _ _ _).trans (by rw [hU.range_p, hU.range_p])⟩

/-- The range projection of the unit is the identity. -/
theorem IsSumPositive.range_tensorUnit :
    letI := karoubiMonoidal C
    hU.range (𝟙_ (Karoubi C)) = 𝟙 (𝟙_ C) :=
  let := karoubiMonoidal C
  rangeProjection_unique (p := (𝟙_ (Karoubi C)).p) ⟨hU.dagger_range _, hU.p_range _, hU.range_p _⟩
    ⟨U.dagger_one _, Category.comp_id _, Category.id_comp _⟩

/-- The idempotent completion of a unitary category with definite sums is unitary. -/
def IsSumPositive.karoubiUnitaryStructure :
    @MonoidalUnitaryStructure (Karoubi C) _ _ (karoubiLinear ℂ C) (karoubiMonoidal C) :=
  letI := karoubiLinear ℂ C
  letI := karoubiMonoidal C
  { dagger := hU.karoubiDagger
    dagger_comp := fun {P Q R} f g => Karoubi.hom_ext _ _ <| by
      change R.p ≫ U.dagger (f.f ≫ g.f) ≫ hU.range P =
        (R.p ≫ U.dagger g.f ≫ hU.range Q) ≫ Q.p ≫ U.dagger f.f ≫ hU.range P
      simp only [Category.assoc]
      rw [hU.range_p_assoc]
      conv_lhs => rw [← hU.comp_range f]
      simp [U.dagger_comp, hU.dagger_range]
    dagger_dagger := fun {P Q} f => Karoubi.hom_ext _ _ <| by
      change P.p ≫ U.dagger (Q.p ≫ U.dagger f.f ≫ hU.range P) ≫ hU.range Q = f.f
      simp only [U.dagger_comp, U.dagger_dagger, hU.dagger_range, Category.assoc]
      rw [hU.dagger_p_range, hU.p_range_assoc, hU.comp_range, Karoubi.p_comp]
    dagger_add := fun {P Q} f g => Karoubi.hom_ext _ _ <| by
      change Q.p ≫ U.dagger (f.f + g.f) ≫ _ = Q.p ≫ U.dagger f.f ≫ _ + Q.p ≫ U.dagger g.f ≫ _
      simp [U.dagger_add, Preadditive.add_comp, Preadditive.comp_add]
    dagger_smul := fun {P Q} z f => Karoubi.hom_ext _ _ <| by
      change Q.p ≫ U.dagger (z • f.f) ≫ _ = conj z • (Q.p ≫ U.dagger f.f ≫ _)
      simp [U.dagger_smul, Linear.smul_comp, Linear.comp_smul]
    eq_zero_of_dagger_comp_self := fun {P Q} f h => Karoubi.hom_ext _ _ <| by
      have h' : (Q.p ≫ U.dagger f.f ≫ hU.range P) ≫ f.f = 0 := congrArg Karoubi.Hom.f h
      have hq : hU.range Q ≫ U.dagger f.f = U.dagger f.f := by
        rw [← hU.dagger_range Q, ← U.dagger_comp, hU.comp_range]
      have h'' : U.dagger (hU.range P ≫ f.f) ≫ hU.range P ≫ f.f = 0 := by
        have := congrArg (fun t => hU.range Q ≫ t) h'
        simp only [Category.assoc, hU.range_p_assoc, reassoc_of% hq, Limits.comp_zero] at this
        simpa [U.dagger_comp, hU.dagger_range, hU.range_range_assoc] using this
      have h0 := U.eq_zero_of_dagger_comp_self _ h''
      change f.f = 0
      rw [← Karoubi.p_comp f, ← hU.p_range P, Category.assoc, h0, Limits.comp_zero]
    dagger_tensorHom := fun {P Q P' Q'} f g => Karoubi.hom_ext _ _ <| by
      change (Q.p ⊗ₘ Q'.p) ≫ U.dagger (f.f ⊗ₘ g.f) ≫ hU.range (P ⊗ P') =
        (Q.p ≫ U.dagger f.f ≫ hU.range P) ⊗ₘ (Q'.p ≫ U.dagger g.f ≫ hU.range P')
      simp [hU.range_tensor, U.dagger_tensorHom]
    dagger_associator := fun X Y Z => Karoubi.hom_ext _ _ <| by
      change (X.p ⊗ₘ (Y.p ⊗ₘ Z.p)) ≫ U.dagger (((X.p ⊗ₘ Y.p) ⊗ₘ Z.p) ≫ (α_ X.X Y.X Z.X).hom) ≫
        hU.range ((X ⊗ Y) ⊗ Z) = (X.p ⊗ₘ (Y.p ⊗ₘ Z.p)) ≫ (α_ X.X Y.X Z.X).inv
      rw [hU.range_tensor, hU.range_tensor, U.dagger_comp, U.dagger_associator,
        U.dagger_tensorHom, U.dagger_tensorHom]
      simp only [Category.assoc, tensorHom_comp_tensorHom]
      simp [hU.dagger_p_range, hU.p_range]
    dagger_leftUnitor := fun X => Karoubi.hom_ext _ _ <| by
      change X.p ≫ U.dagger ((λ_ X.X).hom ≫ X.p) ≫ hU.range (𝟙_ (Karoubi C) ⊗ X) =
        X.p ≫ (λ_ X.X).inv
      rw [hU.range_tensor, hU.range_tensorUnit, U.dagger_comp, U.dagger_leftUnitor, Category.assoc]
      change X.p ≫ U.dagger X.p ≫ (λ_ X.X).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ hU.range X) = _
      rw [id_tensorHom, ← leftUnitor_inv_naturality, hU.dagger_p_range_assoc, hU.p_range_assoc]
    dagger_rightUnitor := fun X => Karoubi.hom_ext _ _ <| by
      change X.p ≫ U.dagger ((ρ_ X.X).hom ≫ X.p) ≫ hU.range (X ⊗ 𝟙_ (Karoubi C)) =
        X.p ≫ (ρ_ X.X).inv
      rw [hU.range_tensor, hU.range_tensorUnit, U.dagger_comp, U.dagger_rightUnitor, Category.assoc]
      change X.p ≫ U.dagger X.p ≫ (ρ_ X.X).inv ≫ (hU.range X ⊗ₘ 𝟙 (𝟙_ C)) = _
      rw [tensorHom_id, ← rightUnitor_inv_naturality, hU.dagger_p_range_assoc, hU.p_range_assoc] }

/-- Sums of `f ≫ f†` stay definite on the idempotent completion. -/
theorem IsSumPositive.karoubi :
    letI := karoubiLinear ℂ C
    letI := karoubiMonoidal C
    hU.karoubiUnitaryStructure.IsSumPositive := by
  let := karoubiLinear ℂ C
  let := karoubiMonoidal C
  intro P ι _ Y f h i
  have h' : ∑ j, (f j).f ≫ U.dagger (f j).f ≫ hU.range P = 0 := by
    have e := congrArg (fun t => (Karoubi.inclusionHom P P) t) h
    simp only [map_sum, map_zero] at e
    refine (Finset.sum_congr rfl fun j _ => ?_).trans e
    change _ = (f j).f ≫ (Y j).p ≫ U.dagger (f j).f ≫ hU.range P
    rw [Karoubi.comp_p_assoc]
  have h'' : ∑ j, (hU.range P ≫ (f j).f) ≫ U.dagger (hU.range P ≫ (f j).f) = 0 := by
    have e := congrArg (fun t => hU.range P ≫ t) h'
    simpa [Preadditive.comp_sum, U.dagger_comp, hU.dagger_range] using e
  have h0 := hU _ ι _ _ h'' i
  refine Karoubi.hom_ext _ _ ?_
  change (f i).f = 0
  rw [← Karoubi.p_comp (f i), ← hU.p_range P, Category.assoc, h0, Limits.comp_zero]

end MonoidalUnitaryStructure

end Canon
