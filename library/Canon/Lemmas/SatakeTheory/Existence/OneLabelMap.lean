import Canon.Lemmas.SatakeTheory.Existence.Exchange.CommonJoin
import Canon.Lemmas.SatakeTheory.Existence.KeepsAt
import Canon.Lemmas.SatakeTheory.Existence.StepTuples

/-!
# Images of monoidal functors to the objects over one label

Let a functor between categories over the operators of the factorisation operad keep universal
arrows.  It carries monoidal functors to the objects over one label to such functors, and the
commutative ones to commutative ones.

## Main definitions and results

* `SatakeTheory.HasStepTuples.exists_tripleMap`: an arrow to a triple from arrows to its pairs.
* `SatakeTheory.OneLabelFunctor.map`: the image of a monoidal functor.
* `SatakeTheory.OneLabelFunctor.IsExchanged.map`: images of commutative functors are commutative.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Functor MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap joinFirst joinLast surjective_joinFirst
  surjective_joinLast)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}

/-- **Arrows to the two pairs of a triple** that agree on the common member give one arrow to the
triple. -/
theorem HasStepTuples.exists_tripleMap (hP : HasStepTuples P) {T Z Z' A B B' : 𝒳} (a : Z ⟶ A)
    (b : Z ⟶ B) (a' : Z' ⟶ B) (b' : Z' ⟶ B') (x : T ⟶ Z) (y : T ⟶ Z')
    [P.IsStronglyCocartesian (firstSteps 1) a] [P.IsStronglyCocartesian (lastSteps 1) b]
    [P.IsStronglyCocartesian (firstSteps 1) a'] [P.IsStronglyCocartesian (lastSteps 1) b']
    [P.IsStronglyCocartesian (firstSteps 2) x] [P.IsStronglyCocartesian (lastSteps 2) y]
    (h : x ≫ b = y ≫ a') {D : 𝒳} (φ : D ⟶ Z) (ψ : D ⟶ Z') [P.IsHomLift (firstSteps 2) φ]
    [P.IsHomLift (lastSteps 2) ψ] (h' : φ ≫ b = ψ ≫ a') :
    ∃ t : D ⟶ T, P.IsHomLift (𝟙 (steps 3)) t ∧ t ≫ x = φ ∧ t ≫ y = ψ := by
  have e₀ : firstSteps.{w} 2 ≫ firstSteps 1 = singleStep 0 :=
    firstSteps_one ▸ selectSteps_singleStep _ 0
  have e₁ : firstSteps.{w} 2 ≫ lastSteps 1 = singleStep 1 :=
    lastSteps_one ▸ selectSteps_singleStep _ 1
  have e₂ : lastSteps.{w} 2 ≫ lastSteps 1 = singleStep 2 :=
    lastSteps_one ▸ selectSteps_singleStep _ 1
  have h₀ : P.IsStronglyCocartesian (singleStep (0 : Fin 3)) (x ≫ a) := e₀ ▸ inferInstance
  have h₁ : P.IsStronglyCocartesian (singleStep (1 : Fin 3)) (x ≫ b) := e₁ ▸ inferInstance
  have h₂ : P.IsStronglyCocartesian (singleStep (2 : Fin 3)) (y ≫ b') := e₂ ▸ inferInstance
  have k₀ : P.IsHomLift (singleStep (0 : Fin 3)) (φ ≫ a) := e₀ ▸ inferInstance
  have k₁ : P.IsHomLift (singleStep (1 : Fin 3)) (φ ≫ b) := e₁ ▸ inferInstance
  have k₂ : P.IsHomLift (singleStep (2 : Fin 3)) (ψ ≫ b') := e₂ ▸ inferInstance
  obtain ⟨t, ⟨ht, hm⟩, -⟩ := hP.existsUnique_lift (A := ![A, B, B'])
    (Fin.cons (x ≫ a) (Fin.cons (x ≫ b) (Fin.cons (y ≫ b') finZeroElim)))
    (IsHomLift.domain_eq P (firstSteps 2) x)
    (Fin.forall_fin_succ.2 ⟨h₀, Fin.forall_fin_two.2 ⟨h₁, h₂⟩⟩) (𝟙 (steps 3))
    (IsHomLift.domain_eq P (firstSteps 2) φ)
    (Fin.cons (φ ≫ a) (Fin.cons (φ ≫ b) (Fin.cons (ψ ≫ b') finZeroElim))) (by
      simp only [Category.id_comp]
      exact Fin.forall_fin_succ.2 ⟨k₀, Fin.forall_fin_two.2 ⟨k₁, k₂⟩⟩)
  have m₀ : t ≫ x ≫ a = φ ≫ a := hm 0
  have m₁ : t ≫ x ≫ b = φ ≫ b := hm 1
  have m₂ : t ≫ y ≫ b' = ψ ≫ b' := hm 2
  exact ⟨t, ht, hP.pair_ext a b (firstSteps 2) (by simpa using m₀) (by simpa using m₁),
    hP.pair_ext a' b' (lastSteps 2) (by rw [Category.assoc, ← h, m₁, h']) (by simpa using m₂)⟩

namespace OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒴 : Type u₃} [Category.{v₃} 𝒴]
  {Q : 𝒴 ⥤ FactorisationOperad.{w}} {T : 𝒳 ⥤ 𝒴} (hT : T ⋙ Q = P)
  (hk : ∀ ⦃R S : FactorisationOperad.{w}⦄ (f : R ⟶ S) (x : 𝒳), KeepsAt P Q T f x)
  (hP : HasTuples P) (hQ : HasTuples Q) (F : OneLabelFunctor C P)

attribute [local instance] isHomLift_map isStronglyCocartesian_fst isStronglyCocartesian_snd
  isStronglyCocartesian_mul

include hk hQ in
omit hT hP in
/-- Arrows to the image of a pair are equal when their members are. -/
theorem map_pair_ext {V W : C} {x : 𝒴} {h h' : x ⟶ T.obj (F.pair V W)}
    (h₁ : h ≫ T.map (F.fst V W) = h' ≫ T.map (F.fst V W))
    (h₂ : h ≫ T.map (F.snd V W) = h' ≫ T.map (F.snd V W)) : h = h' :=
  hQ.hom_ext_pair (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) (show (0 : Fin 2) ≠ 1 by decide)
    (hk _ _ _ (isStronglyCocartesian_fst' V W)) (hk _ _ _ (isStronglyCocartesian_snd' V W)) h₁ h₂

/-- **The image of a monoidal functor to the objects over one label** under a functor over the
operators that keeps universal arrows. -/
def map : OneLabelFunctor C Q where
  toFunctor := F.toFunctor ⋙ T
  isHomLift_map f := by
    subst hT
    exact isHomLift_map_of_comp T Q _ (F.toFunctor.map f)
  pair V W := T.obj (F.pair V W)
  fst V W := T.map (F.fst V W)
  snd V W := T.map (F.snd V W)
  isStronglyCocartesian_fst V W := hk _ _ (F.fst V W) inferInstance
  isStronglyCocartesian_snd V W := hk _ _ (F.snd V W) inferInstance
  mul V W := T.map (F.mul V W)
  isStronglyCocartesian_mul V W := hk _ _ (F.mul V W) inferInstance
  mul_natural {V V' W W'} f g h hh h₁ h₂ := by
    subst hT
    obtain ⟨t, ⟨ht, t₁, t₂⟩, -⟩ := hP.hasStepTuples.existsUnique_pair (F.fst V' W') (F.snd V' W')
      (𝟙 (steps 2)) (F.fst V W ≫ F.toFunctor.map f) (F.snd V W ≫ F.toFunctor.map g)
    have e : h = T.map t := F.map_pair_ext hk hQ (by rw [h₁, ← T.map_comp, t₁, T.map_comp]; rfl)
      (by rw [h₂, ← T.map_comp, t₂, T.map_comp]; rfl)
    rw [e, ← T.map_comp, F.mul_natural f g t t₁ t₂, T.map_comp]
    rfl
  mul_assoc {U V W D} a b l r ha hb hl hr hab l₁ l₂ r₁ r₂ := by
    subst hT
    obtain ⟨Z, x, y, hx, hy, hxy⟩ :=
      hP.hasStepTuples.exists_triple (F.fst U V) (F.snd U V) (F.fst V W) (F.snd V W)
    have h₁ : (T ⋙ Q).IsHomLift (stepsMap joinFirst surjective_joinFirst ≫ firstSteps 1)
      (x ≫ F.mul U V) := joinFirst_firstSteps ▸ inferInstance
    have h₂ : (T ⋙ Q).IsHomLift (stepsMap joinFirst surjective_joinFirst ≫ lastSteps 1)
      (y ≫ F.snd V W) := joinFirst_lastSteps ▸ inferInstance
    have h₃ : (T ⋙ Q).IsHomLift (stepsMap joinLast surjective_joinLast ≫ firstSteps 1)
      (x ≫ F.fst U V) := joinLast_firstSteps ▸ inferInstance
    have h₄ : (T ⋙ Q).IsHomLift (stepsMap joinLast surjective_joinLast ≫ lastSteps 1)
      (y ≫ F.mul V W) := joinLast_lastSteps ▸ inferInstance
    obtain ⟨l', ⟨hl', l₁', l₂'⟩, -⟩ := hP.hasStepTuples.existsUnique_pair (F.fst (U ⊗ V) W)
      (F.snd (U ⊗ V) W) (stepsMap joinFirst surjective_joinFirst) (x ≫ F.mul U V) (y ≫ F.snd V W)
    obtain ⟨r', ⟨hr', r₁', r₂'⟩, -⟩ := hP.hasStepTuples.existsUnique_pair (F.fst U (V ⊗ W))
      (F.snd U (V ⊗ W)) (stepsMap joinLast surjective_joinLast) (x ≫ F.fst U V) (y ≫ F.mul V W)
    have hx' := hk (firstSteps 2) _ x hx
    have hy' := hk (lastSteps 2) _ y hy
    have i₁ := fun {V W : C} => hk (firstSteps 1) _ (F.fst V W) inferInstance
    have i₂ := fun {V W : C} => hk (lastSteps 1) _ (F.snd V W) inferInstance
    obtain ⟨t, ht, rfl, rfl⟩ := hQ.hasStepTuples.exists_tripleMap (T.map (F.fst U V))
      (T.map (F.snd U V)) (T.map (F.fst V W)) (T.map (F.snd V W)) (T.map x) (T.map y)
      (by rw [← T.map_comp, hxy, T.map_comp]) a b hab
    have hl₀ : l = t ≫ T.map l' := by
      refine F.map_pair_ext hk hQ ?_ ?_
      · rw [l₁, Category.assoc, Category.assoc, ← T.map_comp, ← T.map_comp, l₁']
      · rw [l₂, Category.assoc, Category.assoc, ← T.map_comp, ← T.map_comp, l₂']
    have hr₀ : r = t ≫ T.map r' := by
      refine F.map_pair_ext hk hQ ?_ ?_
      · rw [r₁, Category.assoc, Category.assoc, ← T.map_comp, ← T.map_comp, r₁']
      · rw [r₂, Category.assoc, Category.assoc, ← T.map_comp, ← T.map_comp, r₂']
    rw [hl₀, hr₀]
    simp only [Functor.comp_map, Category.assoc, ← T.map_comp]
    rw [F.mul_assoc x y l' r' hxy l₁' l₂' r₁' r₂']

variable {F} in
/-- **Images of commutative functors are commutative.** -/
theorem IsExchanged.map [BraidedCategory C] (hF : F.IsExchanged) :
    (F.map hT hk hP hQ).IsExchanged := by
  intro V W s h₁ h₂
  obtain ⟨t, -, t₁, t₂⟩ := exists_swap (F := F) hP V W
  obtain rfl : s = T.map t := F.map_pair_ext hk hQ
    (h₁.trans ((congrArg T.map t₁).symm.trans (T.map_comp _ _)))
    (h₂.trans ((congrArg T.map t₂).symm.trans (T.map_comp _ _)))
  obtain ⟨J, J', a, a', ρ, δ, ha, ha', hρ, hδ, e₁, e₂, e₃⟩ := hF V W t t₁ t₂
  refine ⟨T.obj J, T.obj J', T.map a, T.map a', T.map ρ, T.map δ, hk _ _ a ha, hk _ _ a' ha',
    hk _ _ ρ hρ, hk _ _ δ hδ, ?_, ?_, ?_⟩
  · exact (T.map_comp _ _).symm.trans ((congrArg T.map e₁).trans (T.map_comp _ _))
  · exact (T.map_comp _ _).symm.trans (congrArg T.map e₂)
  · refine Eq.trans ?_ ((congrArg T.map e₃).trans (T.map_comp _ _))
    exact (congrArg (T.map a' ≫ ·) (T.map_comp _ _).symm).trans (T.map_comp _ _).symm

end OneLabelFunctor

end SatakeTheory

end
