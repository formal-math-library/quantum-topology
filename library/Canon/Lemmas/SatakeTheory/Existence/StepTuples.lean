import Canon.Lemmas.SatakeTheory.Existence.Exchange.Operations
import Canon.Lemmas.SatakeTheory.Existence.Exchange.Tuples
import Canon.Lemmas.SatakeTheory.Existence.StepMaps

/-!
# Tuples over several steps

Let a category lie over the operators of the factorisation operad.  It has tuples over steps when
its universal images exist, any objects over one step are the members of an object over several
steps, and the arrows to an object over several steps are the families of arrows to its members.

## Main definitions and results

* `SatakeTheory.HasStepTuples P`: a category over the operators has tuples over steps.
* `SatakeTheory.HasStepTuples.existsUnique_pair`: arrows to a pair.
* `SatakeTheory.HasStepTuples.isStronglyCocartesian_pair`: an arrow to a pair is universal when its
  members are.
-/

universe w v u

open CategoryTheory Functor InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap joinFirst joinLast surjective_joinFirst
  surjective_joinLast)

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] (P : 𝒳 ⥤ FactorisationOperad.{w})

/-- Universal images exist, objects over one step have tuples, and an arrow to an object over
several steps is a family of arrows to its members. -/
structure HasStepTuples : Prop where
  exists_lift {R S : FactorisationOperad.{w}} (f : R ⟶ S) {D : 𝒳} (hD : P.obj D = R) :
    ∃ (E : 𝒳) (φ : D ⟶ E), P.IsStronglyCocartesian f φ
  exists_tuple {p : ℕ} (A : Fin p → 𝒳) (hA : ∀ i, P.obj (A i) = steps 1) :
    ∃ (Z : 𝒳) (a : ∀ i, Z ⟶ A i), P.obj Z = steps p ∧
      ∀ i, P.IsStronglyCocartesian (singleStep i) (a i)
  existsUnique_lift {p : ℕ} {Z : 𝒳} {A : Fin p → 𝒳} (a : ∀ i, Z ⟶ A i) (hZ : P.obj Z = steps p)
    (ha : ∀ i, P.IsStronglyCocartesian (singleStep i) (a i)) {D : 𝒳} {R : FactorisationOperad.{w}}
    (g : R ⟶ steps p) (hD : P.obj D = R) (φ : ∀ i, D ⟶ A i)
    (hφ : ∀ i, P.IsHomLift (g ≫ singleStep i) (φ i)) :
    ∃! θ : D ⟶ Z, P.IsHomLift g θ ∧ ∀ i, θ ≫ a i = φ i

/-- Categories with tuples over all operators have tuples over steps. -/
theorem HasTuples.hasStepTuples {P : 𝒳 ⥤ FactorisationOperad.{w}} (hP : HasTuples P) :
    HasStepTuples P where
  exists_lift f D hD := hP.hasImages f D hD
  exists_tuple {p} A hA := by
    have key : ∀ i : Fin p, singleStep.{w} i = positionMap (steps p) i := fun i =>
      selectSteps_eq_positionMap _
    simp only [key]
    exact hP.exists_tuple (steps p) A hA
  existsUnique_lift {p} Z A a hZ ha D R g hD φ hφ := by
    have key : ∀ i : Fin p, singleStep.{w} i = positionMap (steps p) i := fun i =>
      selectSteps_eq_positionMap _
    simp only [key] at ha hφ
    exact hP.hasMembers g hD hZ a ha φ hφ

/-- The first of two steps. -/
theorem firstSteps_one : firstSteps.{w} 1 = singleStep 0 :=
  congrArg selectSteps (DFunLike.ext _ _ (Fin.forall_fin_one.2 rfl))

/-- The last of two steps. -/
theorem lastSteps_one : lastSteps.{w} 1 = singleStep 1 :=
  congrArg selectSteps (DFunLike.ext _ _ (Fin.forall_fin_one.2 rfl))

/-- Three steps bracketed to the left: the first member. -/
theorem joinFirst_firstSteps : stepsMap.{w} joinFirst surjective_joinFirst ≫ firstSteps 1 =
    firstSteps 2 ≫ convolveSteps 1 :=
  firstSteps_one ▸ joinFirst_singleStep_zero

/-- Three steps bracketed to the left: the last member. -/
theorem joinFirst_lastSteps : stepsMap.{w} joinFirst surjective_joinFirst ≫ lastSteps 1 =
    lastSteps 2 ≫ lastSteps 1 :=
  lastSteps_one ▸ joinFirst_singleStep_one.trans (selectSteps_singleStep (Fin.succEmb 2) 1).symm

/-- Three steps bracketed to the right: the first member. -/
theorem joinLast_firstSteps : stepsMap.{w} joinLast surjective_joinLast ≫ firstSteps 1 =
    firstSteps 2 ≫ firstSteps 1 :=
  firstSteps_one ▸ joinLast_singleStep_zero.trans (selectSteps_singleStep Fin.castSuccEmb 0).symm

/-- Three steps bracketed to the right: the last member. -/
theorem joinLast_lastSteps : stepsMap.{w} joinLast surjective_joinLast ≫ lastSteps 1 =
    lastSteps 2 ≫ convolveSteps 1 :=
  lastSteps_one ▸ joinLast_singleStep_one

variable {P} (hP : HasStepTuples P) {Z A B : 𝒳} (a : Z ⟶ A) (b : Z ⟶ B)
  [P.IsStronglyCocartesian (firstSteps 1) a] [P.IsStronglyCocartesian (lastSteps 1) b]

namespace HasStepTuples

include hP

/-- **An arrow to a pair is a pair of arrows** to its members. -/
theorem existsUnique_pair {D : 𝒳} {R : FactorisationOperad.{w}} (g : R ⟶ steps 2) (φ : D ⟶ A)
    (ψ : D ⟶ B) [hφ : P.IsHomLift (g ≫ firstSteps 1) φ] [hψ : P.IsHomLift (g ≫ lastSteps 1) ψ] :
    ∃! θ : D ⟶ Z, P.IsHomLift g θ ∧ θ ≫ a = φ ∧ θ ≫ b = ψ := by
  have ha : P.IsStronglyCocartesian (firstSteps 1) a := inferInstance
  have hb : P.IsStronglyCocartesian (lastSteps 1) b := inferInstance
  rw [firstSteps_one] at ha hφ
  rw [lastSteps_one] at hb hψ
  exact (existsUnique_congr fun θ => and_congr_right' Fin.forall_fin_two).1
    (hP.existsUnique_lift (A := ![A, B]) (Fin.cons a (Fin.cons b finZeroElim))
      (IsHomLift.domain_eq P (firstSteps 1) a) (Fin.forall_fin_two.2 ⟨ha, hb⟩) g
      (IsHomLift.domain_eq P (g ≫ singleStep 0) φ) (Fin.cons φ (Fin.cons ψ finZeroElim))
      (Fin.forall_fin_two.2 ⟨hφ, hψ⟩))

/-- Arrows to a pair agree when their members do. -/
theorem pair_ext {D : 𝒳} {R : FactorisationOperad.{w}} (g : R ⟶ steps 2) {θ θ' : D ⟶ Z}
    [P.IsHomLift g θ] [P.IsHomLift g θ'] (h : θ ≫ a = θ' ≫ a) (h' : θ ≫ b = θ' ≫ b) : θ = θ' :=
  (hP.existsUnique_pair a b g (θ' ≫ a) (θ' ≫ b)).unique ⟨inferInstance, h, h'⟩
    ⟨inferInstance, rfl, rfl⟩

/-- **An arrow to a pair is universal** when its members are. -/
theorem isStronglyCocartesian_pair {D : 𝒳} {R : FactorisationOperad.{w}} (g : R ⟶ steps 2)
    (θ : D ⟶ Z) [P.IsHomLift g θ] [P.IsStronglyCocartesian (g ≫ firstSteps 1) (θ ≫ a)]
    [P.IsStronglyCocartesian (g ≫ lastSteps 1) (θ ≫ b)] : P.IsStronglyCocartesian g θ := by
  obtain ⟨E, l, hl⟩ := hP.exists_lift g (IsHomLift.domain_eq P g θ)
  obtain ⟨x, ⟨hx, rfl⟩, -⟩ := IsStronglyCocartesian.universal_property P g l (𝟙 (steps 2)) g
    (Category.comp_id g).symm θ
  have h₁ : P.IsStronglyCocartesian (firstSteps 1) (x ≫ a) := by
    have : P.IsStronglyCocartesian (g ≫ firstSteps 1) (l ≫ x ≫ a) := by
      rwa [← Category.assoc]
    exact .of_comp P (f := g) (φ := l)
  have h₂ : P.IsStronglyCocartesian (lastSteps 1) (x ≫ b) := by
    have : P.IsStronglyCocartesian (g ≫ lastSteps 1) (l ≫ x ≫ b) := by
      rwa [← Category.assoc]
    exact .of_comp P (f := g) (φ := l)
  obtain ⟨y, ⟨hy, ha, hb⟩, -⟩ := hP.existsUnique_pair (x ≫ a) (x ≫ b) (𝟙 (steps 2)) a b
  have := IsHomLift.id (p := P) (IsHomLift.domain_eq P (𝟙 (steps 2)) x)
  have := IsHomLift.id (p := P) (IsHomLift.codomain_eq P (𝟙 (steps 2)) x)
  have hxy : x ≫ y = 𝟙 E := hP.pair_ext (x ≫ a) (x ≫ b) (𝟙 (steps 2))
    (by rw [Category.assoc, ha, Category.id_comp]) (by rw [Category.assoc, hb, Category.id_comp])
  have hyx : y ≫ x = 𝟙 Z := hP.pair_ext a b (𝟙 (steps 2))
    (by rw [Category.assoc, ha, Category.id_comp]) (by rw [Category.assoc, hb, Category.id_comp])
  have : IsIso x := ⟨y, hxy, hyx⟩
  have := IsStronglyCocartesian.comp (p := P) (f := g) (g := 𝟙 (steps 2)) (φ := l) (ψ := x)
  rwa [Category.comp_id] at this

include a in
/-- **Two pairs with a common member** come from a triple. -/
theorem exists_triple {Z' B' : 𝒳} (a' : Z' ⟶ B) (b' : Z' ⟶ B')
    [P.IsStronglyCocartesian (firstSteps 1) a'] [P.IsStronglyCocartesian (lastSteps 1) b'] :
    ∃ (T : 𝒳) (x : T ⟶ Z) (y : T ⟶ Z'), P.IsStronglyCocartesian (firstSteps 2) x ∧
      P.IsStronglyCocartesian (lastSteps 2) y ∧ x ≫ b = y ≫ a' := by
  have hA := IsHomLift.codomain_eq P (firstSteps 1) a
  have hB := IsHomLift.codomain_eq P (lastSteps 1) b
  have hB' := IsHomLift.codomain_eq P (lastSteps 1) b'
  obtain ⟨T, t, -, ht⟩ := hP.exists_tuple ![A, B, B']
    (Fin.forall_fin_succ.2 ⟨hA, Fin.forall_fin_two.2 ⟨hB, hB'⟩⟩)
  obtain ⟨t₀, h₀⟩ : ∃ t₀ : T ⟶ A, P.IsStronglyCocartesian (singleStep 0) t₀ := ⟨t 0, ht 0⟩
  obtain ⟨t₁, h₁⟩ : ∃ t₁ : T ⟶ B, P.IsStronglyCocartesian (singleStep 1) t₁ := ⟨t 1, ht 1⟩
  obtain ⟨t₂, h₂⟩ : ∃ t₂ : T ⟶ B', P.IsStronglyCocartesian (singleStep 2) t₂ := ⟨t 2, ht 2⟩
  have e₀ : firstSteps 2 ≫ firstSteps 1 = singleStep 0 := firstSteps_one ▸ selectSteps_singleStep _ 0
  have e₁ : firstSteps 2 ≫ lastSteps 1 = singleStep 1 := lastSteps_one ▸ selectSteps_singleStep _ 1
  have e₁' : lastSteps 2 ≫ firstSteps 1 = singleStep 1 := firstSteps_one ▸ selectSteps_singleStep _ 0
  have e₂ : lastSteps 2 ≫ lastSteps 1 = singleStep 2 := lastSteps_one ▸ selectSteps_singleStep _ 1
  have h₁' := h₁
  rw [← e₀] at h₀
  rw [← e₁] at h₁
  rw [← e₁'] at h₁'
  rw [← e₂] at h₂
  obtain ⟨x, ⟨hx, hx₀, hx₁⟩, -⟩ := hP.existsUnique_pair a b (firstSteps 2) t₀ t₁
  obtain ⟨y, ⟨hy, hy₁, hy₂⟩, -⟩ := hP.existsUnique_pair a' b' (lastSteps 2) t₁ t₂
  rw [← hx₀] at h₀
  rw [← hx₁] at h₁
  rw [← hy₁] at h₁'
  rw [← hy₂] at h₂
  exact ⟨T, x, y, hP.isStronglyCocartesian_pair a b _ x,
    hP.isStronglyCocartesian_pair a' b' _ y, hx₁.trans hy₁.symm⟩

end HasStepTuples

end SatakeTheory
