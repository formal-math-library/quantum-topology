import Canon.Lemmas.SatakeTheory.Existence.StepTuples

/-!
# Monoidal functors over one label from universal triples

Over a category with tuples over steps, convolution of the values of a functor is natural and
associative as soon as it is for one choice of maps of pairs and of triples.

## Main definition

* `SatakeTheory.HasStepTuples.oneLabelFunctor`: the monoidal functor.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad Functor
open LanglandsTheory.UnitAssociative (steps stepsMap joinFirst joinLast surjective_joinFirst
  surjective_joinLast)

noncomputable section

namespace SatakeTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}}

/-- An object over three steps with an arrow to each of two pairs with a common member maps to a
universal one. -/
theorem HasStepTuples.exists_toTriple (hP : HasStepTuples P) {T T' Z Z' A B B' : 𝒳} {a : Z ⟶ A}
    {b : Z ⟶ B} {c : Z' ⟶ B} {d : Z' ⟶ B'} (ha : P.IsStronglyCocartesian (firstSteps 1) a)
    (hb : P.IsStronglyCocartesian (lastSteps 1) b) (hc : P.IsStronglyCocartesian (firstSteps 1) c)
    (hd : P.IsStronglyCocartesian (lastSteps 1) d) {x : T ⟶ Z} {y : T ⟶ Z'}
    (hx : P.IsStronglyCocartesian (firstSteps 2) x) (hy : P.IsStronglyCocartesian (lastSteps 2) y)
    (h : x ≫ b = y ≫ c) {x' : T' ⟶ Z} {y' : T' ⟶ Z'} (hx' : P.IsHomLift (firstSteps 2) x')
    (hy' : P.IsHomLift (lastSteps 2) y') (h' : x' ≫ b = y' ≫ c) :
    ∃ t : T' ⟶ T, P.IsHomLift (𝟙 (steps 3)) t ∧ t ≫ x = x' ∧ t ≫ y = y' := by
  have e₀ : firstSteps.{w} 2 ≫ firstSteps 1 = singleStep 0 :=
    firstSteps_one ▸ selectSteps_singleStep _ 0
  have e₁ : firstSteps.{w} 2 ≫ lastSteps 1 = singleStep 1 :=
    lastSteps_one ▸ selectSteps_singleStep _ 1
  have e₂ : lastSteps.{w} 2 ≫ lastSteps 1 = singleStep 2 :=
    lastSteps_one ▸ selectSteps_singleStep _ 1
  obtain ⟨t, ⟨ht, hm⟩, -⟩ := hP.existsUnique_lift (A := ![A, B, B'])
    (Fin.cons (x ≫ a) (Fin.cons (x ≫ b) (Fin.cons (y ≫ d) finZeroElim)))
    (IsHomLift.domain_eq P (firstSteps 2) x)
    (Fin.forall_fin_succ.2 ⟨isStronglyCocartesian_comp hx ha e₀.symm, Fin.forall_fin_two.2
      ⟨isStronglyCocartesian_comp hx hb e₁.symm, isStronglyCocartesian_comp hy hd e₂.symm⟩⟩)
    (𝟙 (steps 3)) (IsHomLift.domain_eq P (firstSteps 2) x')
    (Fin.cons (x' ≫ a) (Fin.cons (x' ≫ b) (Fin.cons (y' ≫ d) finZeroElim)))
    (Fin.forall_fin_succ.2
      ⟨isHomLift_comp hx' ha.toIsHomLift ((Category.id_comp _).trans e₀.symm), Fin.forall_fin_two.2
        ⟨isHomLift_comp hx' hb.toIsHomLift ((Category.id_comp _).trans e₁.symm),
          isHomLift_comp hy' hd.toIsHomLift ((Category.id_comp _).trans e₂.symm)⟩⟩)
  have h₀ : t ≫ x ≫ a = x' ≫ a := hm 0
  have h₁ : t ≫ x ≫ b = x' ≫ b := hm 1
  have h₂ : t ≫ y ≫ d = y' ≫ d := hm 2
  have hx₁ : P.IsHomLift (firstSteps 2) (t ≫ x) :=
    isHomLift_comp ht hx.toIsHomLift (Category.id_comp _).symm
  have hy₁ : P.IsHomLift (lastSteps 2) (t ≫ y) :=
    isHomLift_comp ht hy.toIsHomLift (Category.id_comp _).symm
  exact ⟨t, ht, hP.pair_ext a b (firstSteps 2) ((Category.assoc _ _ _).trans h₀)
    ((Category.assoc _ _ _).trans h₁), hP.pair_ext c d (lastSteps 2)
      (by rw [Category.assoc, ← h, h₁, h']) ((Category.assoc _ _ _).trans h₂)⟩

/-- **A monoidal functor over one label** from one map for each pair of maps and one triple for
each three objects. -/
def HasStepTuples.oneLabelFunctor (hP : HasStepTuples P) (F : C ⥤ 𝒳)
    (hF : ∀ {V W : C} (f : V ⟶ W), P.IsHomLift (𝟙 (steps 1)) (F.map f)) (pair : C → C → 𝒳)
    (fst : ∀ V W, pair V W ⟶ F.obj V) (snd : ∀ V W, pair V W ⟶ F.obj W)
    (hfst : ∀ V W, P.IsStronglyCocartesian (firstSteps 1) (fst V W))
    (hsnd : ∀ V W, P.IsStronglyCocartesian (lastSteps 1) (snd V W))
    (mul : ∀ V W, pair V W ⟶ F.obj (V ⊗ W))
    (hmul : ∀ V W, P.IsStronglyCocartesian (convolveSteps 1) (mul V W))
    (hnat : ∀ {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W'), ∃ h : pair V W ⟶ pair V' W',
      P.IsHomLift (𝟙 (steps 2)) h ∧ h ≫ fst V' W' = fst V W ≫ F.map f ∧
        h ≫ snd V' W' = snd V W ≫ F.map g ∧ h ≫ mul V' W' = mul V W ≫ F.map (f ⊗ₘ g))
    (hassoc : ∀ U V W : C, ∃ (T : 𝒳) (a : T ⟶ pair U V) (b : T ⟶ pair V W)
      (l : T ⟶ pair (U ⊗ V) W) (r : T ⟶ pair U (V ⊗ W)), P.IsStronglyCocartesian (firstSteps 2) a ∧
        P.IsStronglyCocartesian (lastSteps 2) b ∧
        P.IsHomLift (stepsMap joinFirst surjective_joinFirst) l ∧
        P.IsHomLift (stepsMap joinLast surjective_joinLast) r ∧ a ≫ snd U V = b ≫ fst V W ∧
        l ≫ fst (U ⊗ V) W = a ≫ mul U V ∧ l ≫ snd (U ⊗ V) W = b ≫ snd V W ∧
        r ≫ fst U (V ⊗ W) = a ≫ fst U V ∧ r ≫ snd U (V ⊗ W) = b ≫ mul V W ∧
        l ≫ mul (U ⊗ V) W ≫ F.map (α_ U V W).hom = r ≫ mul U (V ⊗ W)) :
    OneLabelFunctor C P where
  toFunctor := F
  isHomLift_map := hF
  pair := pair
  fst := fst
  snd := snd
  isStronglyCocartesian_fst := hfst
  isStronglyCocartesian_snd := hsnd
  mul := mul
  isStronglyCocartesian_mul := hmul
  mul_natural {V V' W W'} f g h _ h₁ h₂ := by
    obtain ⟨h', hh', h₁', h₂', hm⟩ := hnat f g
    have := hfst V' W'
    have := hsnd V' W'
    rw [hP.pair_ext (fst V' W') (snd V' W') (𝟙 (steps 2)) (h₁.trans h₁'.symm)
      (h₂.trans h₂'.symm), hm]
  mul_assoc {U V W T'} a' b' l' r' _ _ _ _ hab' l₁' l₂' r₁' r₂' := by
    obtain ⟨T, a, b, l, r, ha, hb, hl, hr, hab, l₁, l₂, r₁, r₂, h⟩ := hassoc U V W
    obtain ⟨t, ht, rfl, rfl⟩ := hP.exists_toTriple (hfst U V) (hsnd U V) (hfst V W) (hsnd V W) ha hb
      hab ‹_› ‹_› hab'
    have := hfst (U ⊗ V) W
    have := hsnd (U ⊗ V) W
    have := hfst U (V ⊗ W)
    have := hsnd U (V ⊗ W)
    have := isHomLift_comp ht hl (Category.id_comp _).symm
    have := isHomLift_comp ht hr (Category.id_comp _).symm
    rw [hP.pair_ext (fst (U ⊗ V) W) (snd (U ⊗ V) W) (stepsMap joinFirst surjective_joinFirst)
        (θ := l') (θ' := t ≫ l) (by simp [l₁', l₁]) (by simp [l₂', l₂]),
      hP.pair_ext (fst U (V ⊗ W)) (snd U (V ⊗ W)) (stepsMap joinLast surjective_joinLast)
        (θ := r') (θ' := t ≫ r) (by simp [r₁', r₁]) (by simp [r₂', r₂]), Category.assoc, h,
      Category.assoc]

end SatakeTheory
