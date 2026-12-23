import Canon.Lemmas.InfinityCat.Operators.Monoidal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.StepWords
import Canon.Lemmas.SatakeTheory.Existence.Representations.TupleAlgebra

/-!
# Objects of a category of operators over steps

The objects over one point of a category of operators are a monoidal category.  Over steps with one
label they give a monoidal functor to the objects over one label of each category over the operators
of the factorisation operad to which tuples map.

See more: Lurie, *Higher algebra*, Remark 2.1.2.18.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.stepOperators`: the operators of steps with one label.
* `SatakeTheory.CoarseFunctor.exists_colourFunctor`: the monoidal functor.
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Functor Category MonoidalCategory IsHomLift InfinityCat LanglandsStatement
  FactorisationOperad Operators
open LanglandsTheory.UnitAssociative (steps stepsMap stepsMap_comp all surjective_all joinFirst
  joinLast surjective_joinFirst surjective_joinLast)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The operators all of whose steps have one label. -/
def stepOperators : ObjectProperty FactorisationOperad.{w} := fun σ =>
  ∀ b, σ.colour b = FactorisationColour.whole 0 true

/-- Several steps with one label. -/
abbrev stepOperator (n : ℕ) : stepOperators.{w}.FullSubcategory := ⟨steps n, fun _ => rfl⟩

variable {E : Type u₁} [Category.{v₁} E] {P : E ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)

/-- An arrow to a pair with given members. -/
theorem exists_toPair {a : E} {m : FinPtd.{w}} (φ : m ⟶ FinPtd.of 2) {x y : Colour P} (f : a ⟶ x.1)
    (g : a ⟶ y.1) (hf : P.IsHomLift (φ ≫ FinPtd.rho.{w} 2 0) f)
    (hg : P.IsHomLift (φ ≫ FinPtd.rho.{w} 2 1) g) : ∃ h : a ⟶ pairObj hP x y,
      P.IsHomLift φ h ∧ h ≫ pairFst hP x y = f ∧ h ≫ pairSnd hP x y = g := by
  obtain rfl := domain_eq P (φ ≫ FinPtd.rho.{w} 2 0) f
  obtain ⟨ha, hπ⟩ := pairObj_spec hP x y
  obtain ⟨h, ⟨hh, hi⟩, -⟩ := hP.existsUnique_components (pairProj hP x y) ha hπ a φ
    (Fin.cons f (Fin.cons g finZeroElim)) (Fin.forall_fin_two.2 ⟨hf, hg⟩)
  exact ⟨h, hh, hi 0, hi 1⟩

/-- The tensor product of a pair is universal. -/
theorem isStronglyCocartesian_mul (x y : Colour P) :
    P.IsStronglyCocartesian (FinPtd.fold.{w} 2) (mul hP x y) :=
  (isUniversalArrow_mul hP x y).isStronglyCocartesian ((lift_eqToHom_comp_iff ..).1
    (hP.exists_lift _ _).choose_spec.choose_spec.toIsHomLift)

/-- The convolution of two steps folds their positions. -/
theorem map_convolveSteps : toFinPtd.map (convolveSteps.{w} 1) = FinPtd.fold.{w} 2 :=
  funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- Maps of objects give a map of their pairs. -/
theorem exists_map_pairObj {x x' y y' : Colour P} (f : x ⟶ x') (g : y ⟶ y') :
    ∃ h : pairObj hP x y ⟶ pairObj hP x' y', P.IsHomLift (𝟙 (FinPtd.of 2)) h ∧
      h ≫ pairFst hP x' y' = pairFst hP x y ≫ f.1 ∧ h ≫ pairSnd hP x' y' = pairSnd hP x y ≫ g.1 ∧
      h ≫ mul hP x' y' = mul hP x y ≫ (tensorMap hP f g).1 := by
  have hfst : P.IsStronglyCocartesian (FinPtd.rho.{w} 2 0) (pairFst hP x y) :=
    (pairObj_spec hP x y).2 0
  have hsnd : P.IsStronglyCocartesian (FinPtd.rho.{w} 2 1) (pairSnd hP x y) :=
    (pairObj_spec hP x y).2 1
  have := f.2
  have := g.2
  obtain ⟨h, hh, h₁, h₂⟩ := exists_toPair hP (𝟙 _) (pairFst hP x y ≫ f.1) (pairSnd hP x y ≫ g.1)
    ((id_comp (FinPtd.rho.{w} 2 0)).symm ▸ inferInstance)
    ((id_comp (FinPtd.rho.{w} 2 1)).symm ▸ inferInstance)
  refine ⟨h, hh, h₁, h₂, ?_⟩
  rw [← combine_eq hP (by simpa using disjoint_pairProj hP x y) h₁ h₂,
    ← combine_pairProj hP x y (disjoint_pairProj hP x y)]
  exact (combine_tensorMap hP _ _ _ f g).symm

/-- A triple maps to the pairs of its members and of their tensor products. -/
theorem exists_map_tripleObj (x y z : Colour P) : ∃ (a : tripleObj hP x y z ⟶ pairObj hP x y)
    (b : tripleObj hP x y z ⟶ pairObj hP y z)
    (l : tripleObj hP x y z ⟶ pairObj hP (tensorColour hP x y) z)
    (r : tripleObj hP x y z ⟶ pairObj hP x (tensorColour hP y z)),
      P.IsStronglyCocartesian (toFinPtd.map (firstSteps.{w} 2)) a ∧
      P.IsStronglyCocartesian (toFinPtd.map (lastSteps.{w} 2)) b ∧
      P.IsHomLift (toFinPtd.map (stepsMap.{w} joinFirst surjective_joinFirst)) l ∧
      P.IsHomLift (toFinPtd.map (stepsMap.{w} joinLast surjective_joinLast)) r ∧
      a ≫ pairSnd hP x y = b ≫ pairFst hP y z ∧ l ≫ pairFst hP _ z = a ≫ mul hP x y ∧
      l ≫ pairSnd hP _ z = b ≫ pairSnd hP y z ∧ r ≫ pairFst hP x _ = a ≫ pairFst hP x y ∧
      r ≫ pairSnd hP x _ = b ≫ mul hP y z ∧
      l ≫ mul hP _ z ≫ (assocIso hP x y z).hom.1 = r ≫ mul hP x _ := by
  obtain ⟨-, hπ⟩ := tripleObj_spec hP x y z
  have key {m : FactorisationOperad.{w}} {g : m ⟶ steps 2} {i : Fin 2} {h : m ⟶ steps 1}
      (e : g ≫ singleStep i = h) : toFinPtd.map g ≫ FinPtd.rho.{w} 2 i = toFinPtd.map h :=
    ((toFinPtd.map_comp g (singleStep i)).trans
      (congrArg (_ ≫ ·) (StepTuple.map_singleStep i))).symm.trans (congrArg toFinPtd.map e)
  have h₀ : P.IsStronglyCocartesian (toFinPtd.map (singleStep.{w} (0 : Fin 3)))
    (tripleFst hP x y z) := (StepTuple.map_singleStep (0 : Fin 3)).symm ▸ hπ 0
  have h₁ : P.IsStronglyCocartesian (toFinPtd.map (singleStep.{w} (1 : Fin 3)))
    (tripleMid hP x y z) := (StepTuple.map_singleStep (1 : Fin 3)).symm ▸ hπ 1
  have h₂ : P.IsStronglyCocartesian (toFinPtd.map (singleStep.{w} (2 : Fin 3)))
    (tripleLast hP x y z) := (StepTuple.map_singleStep (2 : Fin 3)).symm ▸ hπ 2
  have e₀ := key (selectSteps_singleStep.{w} (Fin.castSuccEmb (n := 2)) 0)
  have e₁ := key (selectSteps_singleStep.{w} (Fin.castSuccEmb (n := 2)) 1)
  have e₁' := key (selectSteps_singleStep.{w} (Fin.succEmb 2) 0)
  have e₂ := key (selectSteps_singleStep.{w} (Fin.succEmb 2) 1)
  obtain ⟨a, ha, a₁, a₂⟩ := exists_toPair hP (toFinPtd.map (firstSteps.{w} 2)) (tripleFst hP x y z)
    (tripleMid hP x y z) (e₀ ▸ h₀.toIsHomLift) (e₁ ▸ h₁.toIsHomLift)
  obtain ⟨b, hb, b₁, b₂⟩ := exists_toPair hP (toFinPtd.map (lastSteps.{w} 2)) (tripleMid hP x y z)
    (tripleLast hP x y z) (e₁' ▸ h₁.toIsHomLift) (e₂ ▸ h₂.toIsHomLift)
  have hxy : P.IsHomLift (toFinPtd.map (convolveSteps.{w} 1)) (mul hP x y) :=
    map_convolveSteps.symm ▸ (isStronglyCocartesian_mul hP x y).toIsHomLift
  have hyz : P.IsHomLift (toFinPtd.map (convolveSteps.{w} 1)) (mul hP y z) :=
    map_convolveSteps.symm ▸ (isStronglyCocartesian_mul hP y z).toIsHomLift
  have l₀ := (key joinFirst_singleStep_zero).trans
    (toFinPtd.map_comp (firstSteps.{w} 2) (convolveSteps 1))
  have r₀ := (key joinLast_singleStep_one).trans
    (toFinPtd.map_comp (lastSteps.{w} 2) (convolveSteps 1))
  have hl₀ := @IsHomLift.comp _ _ _ _ P _ _ _ _ _ _ _ _ a (mul hP x y) ha hxy
  have hr₀ := @IsHomLift.comp _ _ _ _ P _ _ _ _ _ _ _ _ b (mul hP y z) hb hyz
  obtain ⟨l, hl, l₁, l₂⟩ := exists_toPair hP
    (toFinPtd.map (stepsMap.{w} joinFirst surjective_joinFirst)) (a ≫ mul hP x y)
    (tripleLast hP x y z) (l₀ ▸ hl₀) (key joinFirst_singleStep_one ▸ h₂.toIsHomLift)
  obtain ⟨r, hr, r₁, r₂⟩ := exists_toPair hP
    (toFinPtd.map (stepsMap.{w} joinLast surjective_joinLast)) (tripleFst hP x y z)
    (b ≫ mul hP y z) (key joinLast_singleStep_zero ▸ h₀.toIsHomLift) (r₀ ▸ hr₀)
  refine ⟨a, b, l, r, ?_, ?_, hl, hr, a₂.trans b₁.symm, l₁, l₂.trans b₂.symm, r₁.trans a₁.symm, r₂,
    ?_⟩
  · refine IsUniversalArrow.isStronglyCocartesian ?_ ha
    refine (pairObj_spec hP x y).2.isUniversalArrow_of_components hP (pairObj_spec hP x y).1 a
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact a₁ ▸ isUniversalArrow_of_isStronglyCocartesian h₀
    · exact a₂ ▸ isUniversalArrow_of_isStronglyCocartesian h₁
  · refine IsUniversalArrow.isStronglyCocartesian ?_ hb
    refine (pairObj_spec hP y z).2.isUniversalArrow_of_components hP (pairObj_spec hP y z).1 b
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact b₁ ▸ isUniversalArrow_of_isStronglyCocartesian h₁
    · exact b₂ ▸ isUniversalArrow_of_isStronglyCocartesian h₂
  · have h := bracketLeft_assocIso hP x y z
    rw [bracketLeft, bracketRight, combine_eq hP _ (h := l) (l₁.trans (combine_eq hP _ a₁ a₂).symm)
      l₂, combine_eq hP _ (h := r) r₁ (r₂.trans (combine_eq hP _ b₁ b₂).symm)] at h
    exact (Category.assoc _ _ _).symm.trans h

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {𝒴 : Type u₃} [Category.{v₃} 𝒴] {Φ : 𝒳 ⥤ E}
  {p : 𝒳 ⥤ stepOperators.{w}.FullSubcategory}
  (h : IsPullbackFunctor Φ p (stepOperators.ι ⋙ toFinPtd) P) {Q : 𝒴 ⥤ FactorisationOperad.{w}}
  (hQ : HasStepTuples Q) (T : 𝒳 ⥤ 𝒴)
  (hT : ∀ {R S} (f : R ⟶ S) {x y : 𝒳} (φ : x ⟶ y), p.IsHomLift f φ → Q.IsHomLift f.hom (T.map φ))
  (hc : ∀ {R S} (f : R ⟶ S) {x y : 𝒳} (φ : x ⟶ y), p.IsStronglyCocartesian f φ →
    Q.IsStronglyCocartesian f.hom (T.map φ))
include h hQ hT hc

/-- **The objects over one point of a category of operators give a monoidal functor** to the objects
over one label. -/
theorem exists_colourFunctor : ∃ F : OneLabelFunctor (Colours hP) Q, ∀ V : Colours hP,
    ∃ x : ObjectOver Φ p (stepOperator 1) V.1, F.toFunctor.obj V = T.obj x.total := by
  let δ {n m : ℕ} (f : steps.{w} n ⟶ steps m) : stepOperator n ⟶ stepOperator m :=
    ObjectProperty.homMk f
  let x (V : Colours hP) := (ObjectOver.nonempty h (d := stepOperator 1) (b := V.1) V.2).some
  let y (V W : Colours hP) :=
    (ObjectOver.nonempty h (d := stepOperator 2) (pairObj_spec hP V W).1).some
  have hfst (V W : Colours hP) : P.IsStronglyCocartesian
      ((stepOperators.ι ⋙ toFinPtd).map (δ (firstSteps 1))) (pairFst hP V W) :=
    ((congrArg toFinPtd.map firstSteps_one).trans (StepTuple.map_singleStep (0 : Fin 2))).symm ▸
      (pairObj_spec hP V W).2 0
  have hsnd (V W : Colours hP) : P.IsStronglyCocartesian
      ((stepOperators.ι ⋙ toFinPtd).map (δ (lastSteps 1))) (pairSnd hP V W) :=
    ((congrArg toFinPtd.map lastSteps_one).trans (StepTuple.map_singleStep (1 : Fin 2))).symm ▸
      (pairObj_spec hP V W).2 1
  have hmul (V W : Colours hP) : P.IsStronglyCocartesian
      ((stepOperators.ι ⋙ toFinPtd).map (δ (convolveSteps 1))) (mul hP V W) :=
    map_convolveSteps.symm ▸ isStronglyCocartesian_mul hP V W
  choose φ hφ using fun (V W : Colours hP) (f : V ⟶ W) => (x V).exists_hasMembers h (x W)
    (𝟙 (stepOperator 1)) f.1 ((toFinPtd.map_id (steps.{w} 1)).symm ▸ f.2)
  choose a ha using fun V W : Colours hP =>
    (y V W).exists_hasMembers h (x V) (δ (firstSteps 1)) _ (hfst V W).toIsHomLift
  choose b hb using fun V W : Colours hP =>
    (y V W).exists_hasMembers h (x W) (δ (lastSteps 1)) _ (hsnd V W).toIsHomLift
  choose c hc' using fun V W : Colours hP =>
    (y V W).exists_hasMembers h (x (V ⊗ W)) (δ (convolveSteps 1)) _ (hmul V W).toIsHomLift
  let word : Colours hP ⥤ p.Fiber (stepOperator 1) := {
    obj V := (x V).obj
    map f := ⟨φ _ _ f, (hφ _ _ f).isHomLift⟩
    map_id V := Fiber.hom_ext ((hφ V V (𝟙 V)).unique h (x V).hasMembers_id rfl rfl)
    map_comp f g := Fiber.hom_ext ((hφ _ _ (f ≫ g)).unique h ((hφ _ _ f).comp (hφ _ _ g))
      (id_comp _).symm rfl) }
  have key {X Y Y' Z : 𝒳} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
      (h : f ≫ g = f' ≫ g') : T.map f ≫ T.map g = T.map f' ≫ T.map g' := by
    rw [← T.map_comp, h, T.map_comp]
  refine ⟨hQ.oneLabelFunctor (word ⋙ Fiber.fiberInclusion ⋙ T)
    (fun f => hT (𝟙 _) _ (hφ _ _ f).isHomLift) (fun V W => T.obj (y V W).total)
    (fun V W => T.map (a V W)) (fun V W => T.map (b V W))
    (fun V W => hc _ _ ((ha V W).isStronglyCocartesian h (hfst V W)))
    (fun V W => hc _ _ ((hb V W).isStronglyCocartesian h (hsnd V W))) (fun V W => T.map (c V W))
    (fun V W => hc _ _ ((hc' V W).isStronglyCocartesian h (hmul V W)))
    (fun {V V' W W'} f g => ?_) fun U V W => ?_, fun V => ⟨x V, rfl⟩⟩
  · obtain ⟨t, ht, h₁, h₂, h₃⟩ := exists_map_pairObj hP f g
    obtain ⟨θ, hθ⟩ := (y V W).exists_hasMembers h (y V' W') (𝟙 (stepOperator 2)) t
      ((toFinPtd.map_id (steps.{w} 2)).symm ▸ ht)
    refine ⟨T.map θ, hT (𝟙 _) _ hθ.isHomLift, key ?_, key ?_, key ?_⟩
    · exact (hθ.comp (ha V' W')).unique h ((ha V W).comp (hφ _ _ f))
        ((id_comp _).trans (comp_id _).symm) h₁
    · exact (hθ.comp (hb V' W')).unique h ((hb V W).comp (hφ _ _ g))
        ((id_comp _).trans (comp_id _).symm) h₂
    · exact (hθ.comp (hc' V' W')).unique h ((hc' V W).comp (hφ _ _ (f ⊗ₘ g)))
        ((id_comp _).trans (comp_id _).symm) h₃
  · obtain ⟨a', b', l, r, ha', hb', hl, hr, e₁, l₁, l₂, r₁, r₂, e⟩ := exists_map_tripleObj hP U V W
    let t := (ObjectOver.nonempty h (d := stepOperator 3) (tripleObj_spec hP U V W).1).some
    obtain ⟨A, hA⟩ := t.exists_hasMembers h (y U V) (δ (firstSteps 2)) a' ha'.toIsHomLift
    obtain ⟨B, hB⟩ := t.exists_hasMembers h (y V W) (δ (lastSteps 2)) b' hb'.toIsHomLift
    obtain ⟨L, hL⟩ := t.exists_hasMembers h (y (U ⊗ V) W)
      (δ (stepsMap joinFirst surjective_joinFirst)) l hl
    obtain ⟨R, hR⟩ := t.exists_hasMembers h (y U (V ⊗ W))
      (δ (stepsMap joinLast surjective_joinLast)) r hr
    have h₁ : firstSteps.{w} 2 ≫ lastSteps 1 = lastSteps 2 ≫ firstSteps 1 := by
      rw [firstSteps_one, lastSteps_one]
      exact (selectSteps_singleStep Fin.castSuccEmb 1).trans
        (selectSteps_singleStep (Fin.succEmb 2) 0).symm
    have h₂ : stepsMap.{w} joinFirst surjective_joinFirst ≫ convolveSteps 1 =
        stepsMap joinLast surjective_joinLast ≫ convolveSteps 1 :=
      (stepsMap_comp joinFirst surjective_joinFirst (all 2) (surjective_all 1)).trans
        (stepsMap_comp joinLast surjective_joinLast (all 2) (surjective_all 1)).symm
    refine ⟨T.obj t.total, T.map A, T.map B, T.map L, T.map R,
      hc _ _ (hA.isStronglyCocartesian h ha'), hc _ _ (hB.isStronglyCocartesian h hb'),
      hT _ _ hL.isHomLift, hT _ _ hR.isHomLift, key ?_, key ?_, key ?_, key ?_, key ?_, ?_⟩
    · exact (hA.comp (hb U V)).unique h (hB.comp (ha V W)) (ObjectProperty.hom_ext _ h₁) e₁
    · exact (hL.comp (ha (U ⊗ V) W)).unique h (hA.comp (hc' U V))
        (ObjectProperty.hom_ext _ joinFirst_firstSteps) l₁
    · exact (hL.comp (hb (U ⊗ V) W)).unique h (hB.comp (hb V W))
        (ObjectProperty.hom_ext _ joinFirst_lastSteps) l₂
    · exact (hR.comp (ha U (V ⊗ W))).unique h (hA.comp (ha U V))
        (ObjectProperty.hom_ext _ joinLast_firstSteps) r₁
    · exact (hR.comp (hb U (V ⊗ W))).unique h (hB.comp (hc' V W))
        (ObjectProperty.hom_ext _ joinLast_lastSteps) r₂
    · refine (congrArg (T.map L ≫ ·) (T.map_comp _ _).symm).trans (key ?_)
      exact (hL.comp ((hc' (U ⊗ V) W).comp (hφ _ _ _))).unique h (hR.comp (hc' U (V ⊗ W)))
        ((congrArg _ (comp_id _)).trans (ObjectProperty.hom_ext _ h₂)) e

end SatakeTheory.CoarseFunctor
