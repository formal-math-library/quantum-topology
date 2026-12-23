import Canon.Lemmas.ShortProofs.WittVertices.PositiveGray
import Canon.Lemmas.ShortProofs.WittVertices.WordEval

/-!
# Strict functors on positive words

A linear monoidal functor from a multifusion category `C` to the endomorphisms of an object `y` of a
linear strict 2-category extends in exactly one way to a strict 2-functor on the positive words of
`C`: evaluate words.

## Main definitions

* `ShortProofs.HigherFusion.WittVertices.wordFun F`: the strict 2-functor.
* `ShortProofs.HigherFusion.WittVertices.singleWordIso F`: its values at words of one letter.

## Main results

* `ShortProofs.HigherFusion.WittVertices.functor_eq_of_single`: a strict monoidal functor on
  positive words is determined by its values at words of one letter.
-/

universe w v₁ v₂ u₁ u₂ u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter HigherFusion
  HigherFusion.LinearTwoCat

namespace ShortProofs.HigherFusion.WittVertices

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Evaluation of words -/

section Extension

/-- Evaluation of positive words as a 2-functor. -/
noncomputable def wordFun {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [TensorCat.IsMultifusion k C] {B : LinearTwoCat.{w, u} k} {y : B} (F : C ⥤ (y ⟶ y)) [F.Monoidal]
    [F.Additive] [F.Linear k] : LinearTwoFun (positiveTwoCat C k) B (fun _ => y) where
  map _ _ := (positive C).ι ⋙ eval F
  linear _ _ := by
    have h : (eval F).Additive := Functor.additive_of_iso (evalIso F)
    have h' : (eval F).Linear k := ⟨fun g r => by
      change _ ≫ F.map (r • g.hom) ≫ _ = r • (_ ≫ F.map g.hom ≫ _)
      exact ((congrArg (fun t => _ ≫ t ≫ _) (F.map_smul r g.hom)).trans
        (congrArg (_ ≫ ·) (Linear.smul_comp _ _ _ r _ _))).trans (Linear.comp_smul _ _ _ _ r _)⟩
    exact ⟨inferInstanceAs ((positive C).ι ⋙ eval F).Additive,
      inferInstanceAs (((positive C).ι ⋙ eval F).Linear k)⟩
  map_id _ := rfl
  map_comp p q := evalObj_append F _ _
  map_whiskerLeft p _ _ θ := eval_whiskerLeft F p.obj θ.hom
  map_whiskerRight η q := eval_whiskerRight F η.hom q.obj

variable {B : Type u₂} [Bicategory.{v₁, v₂} B] [Bicategory.Strict B] {y : B} (F : C ⥤ (y ⟶ y))
  [F.Monoidal]

/-- The word of one letter is evaluated to the value of the letter. -/
noncomputable def singleWordIso : single C ⋙ (positive C).ι ⋙ eval F ≅ F :=
  Functor.isoWhiskerLeft (single C)
      (Functor.isoWhiskerLeft (positive C).ι (evalIso F).symm ≪≫
        (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (singleForgetIso C) F ≪≫
    F.leftUnitor

instance singleWordIso_isMonoidal : NatTrans.IsMonoidal (singleWordIso F).hom := by
  unfold singleWordIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

/-- The word of one letter is evaluated, on the nose, to the value of the letter. -/
theorem singleWord_obj (a : C) :
    (single C ⋙ (positive C).ι ⋙ eval F).obj a = F.obj a :=
  Category.comp_id (F.obj a)

/-- The components of the evaluation of a word of one letter are identifications. -/
theorem singleWordIso_app (a : C) :
    (singleWordIso F).hom.app a = eqToHom (singleWord_obj F a) := by
  change ((MonoidalCategoryStruct.whiskerLeft (F.obj a)
      (Functor.LaxMonoidal.ε F) ≫ Functor.LaxMonoidal.μ F a (𝟙_ C)) ≫ 𝟙 _) ≫ 𝟙 _ ≫
        F.map (ρ_ a).hom ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  refine (Functor.LaxMonoidal.right_unitality F a).symm.trans ?_
  exact congrArg Iso.hom (Bicategory.Strict.rightUnitor_eqToIso _)

/-- The comparison of a word of one letter with its value, backwards. -/
theorem evalIso_inv_app_single (a : C) : (evalIso F).inv.app ((single C).obj a).obj =
    eqToHom (singleWord_obj F a) ≫ F.map ((singleForgetIso C).inv.app a) := by
  rw [← singleWordIso_app, show (singleWordIso F).hom.app a =
      (evalIso F).inv.app ((single C).obj a).obj ≫ F.map ((singleForgetIso C).hom.app a) by
    simp [singleWordIso], Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
  exact ((congrArg (_ ≫ ·) (F.map_id _)).trans (Category.comp_id _)).symm

/-- The comparison of a word of one letter with its value. -/
theorem evalIso_hom_app_single (a : C) : (evalIso F).hom.app ((single C).obj a).obj =
    F.map ((singleForgetIso C).hom.app a) ≫ eqToHom (singleWord_obj F a).symm := by
  rw [← cancel_mono ((evalIso F).inv.app _), Iso.hom_inv_id_app, evalIso_inv_app_single]
  simp [← Functor.map_comp]

end Extension

/-! ### Strict monoidal functors -/

section Strict

variable {D E E' : Type*} [Category D] [MonoidalCategory D] [Category E] [MonoidalCategory E]
  [Category E'] [MonoidalCategory E']

/-- A monoidal functor is strict when its structure morphisms are identifications. -/
def IsStrictFunctor (P : D ⥤ E) [P.Monoidal] : Prop :=
  (∃ p, Functor.LaxMonoidal.ε P = eqToHom p) ∧ ∀ v v', ∃ p, Functor.LaxMonoidal.μ P v v' = eqToHom p

/-- Strict monoidal functors compose. -/
theorem IsStrictFunctor.comp {P : D ⥤ E} [P.Monoidal] {Q : E ⥤ E'} [Q.Monoidal]
    (hP : IsStrictFunctor P) (hQ : IsStrictFunctor Q) : IsStrictFunctor (P ⋙ Q) := by
  obtain ⟨⟨p, hp⟩, hP⟩ := hP
  obtain ⟨⟨q, hq⟩, hQ⟩ := hQ
  refine ⟨⟨q.trans (congrArg Q.obj p), ?_⟩, fun v v' => ?_⟩
  · rw [Functor.LaxMonoidal.comp_ε, hp, hq, eqToHom_map, eqToHom_trans]
  · obtain ⟨p, hp⟩ := hP v v'
    obtain ⟨q, hq⟩ := hQ (P.obj v) (P.obj v')
    exact ⟨q.trans (congrArg Q.obj p), by
      rw [Functor.LaxMonoidal.comp_μ, hp, hq, eqToHom_map, eqToHom_trans]⟩

/-- The structure morphisms of a strict monoidal functor are identifications. -/
theorem IsStrictFunctor.δ {P : D ⥤ E} [P.Monoidal] (hP : IsStrictFunctor P) (v v' : D) :
    ∃ p, Functor.OplaxMonoidal.δ P v v' = eqToHom p := by
  obtain ⟨p, hp⟩ := hP.2 v v'
  refine ⟨p.symm, ?_⟩
  rw [← cancel_epi (Functor.LaxMonoidal.μ P v v'), Functor.Monoidal.μ_δ, hp, eqToHom_trans,
    eqToHom_refl]

/-- Equal strict monoidal functors are equal as monoidal functors. -/
theorem IsStrictFunctor.isMonoidal_eqToIso {P Q : D ⥤ E} [P.Monoidal] [Q.Monoidal]
    (hP : IsStrictFunctor P) (hQ : IsStrictFunctor Q) (h : P = Q) :
    NatTrans.IsMonoidal (eqToIso h).hom := by
  refine ⟨?_, fun a b => ?_⟩
  · obtain ⟨p, hp⟩ := hP.1
    obtain ⟨q, hq⟩ := hQ.1
    simp [hp, hq, eqToHom_app]
  · obtain ⟨p, hp⟩ := hP.2 a b
    obtain ⟨q, hq⟩ := hQ.2 a b
    simp [hp, hq, eqToHom_app, MonoidalCategory.tensorHom_def,
      MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.whiskerLeft_eqToHom]

/-- Monoidal functors joined by a monoidal isomorphism with identifications as components are
equal. -/
theorem eq_of_monoidalIso {P Q : D ⥤ E} [P.Monoidal] [Q.Monoidal] (θ : P ≅ Q)
    [NatTrans.IsMonoidal θ.hom] (hθ : ∀ a, ∃ p, θ.hom.app a = eqToHom p) :
    P = Q ∧ HEq (Functor.LaxMonoidal.ε P) (Functor.LaxMonoidal.ε Q) ∧
      ∀ a b, HEq (Functor.LaxMonoidal.μ P a b) (Functor.LaxMonoidal.μ Q a b) := by
  choose h hθ using hθ
  refine ⟨CategoryTheory.Functor.ext h fun a b m => ?_, ?_, fun a b => ?_⟩
  · have := θ.hom.naturality m
    rw [hθ, hθ] at this
    rw [← Category.assoc, ← comp_eqToHom_iff (h b)]
    exact this
  · have := NatTrans.IsMonoidal.unit (τ := θ.hom)
    rw [hθ] at this
    exact (comp_eqToHom_heq _ _).symm.trans (heq_of_eq this)
  · have := NatTrans.IsMonoidal.tensor (τ := θ.hom) a b
    rw [hθ, hθ, hθ] at this
    refine (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq this).trans ?_)
    have key : ∀ {x y x' y' : E} (p : x = x') (q : y = y') {z : E} (m : x' ⊗ y' ⟶ z),
        HEq ((eqToHom p ⊗ₘ eqToHom q) ≫ m) m := by
      intro x y x' y' p q z m
      subst p; subst q
      simp
    exact key _ _ _

/-- The inclusion of the positive words is strict. -/
theorem isStrictFunctor_ι : IsStrictFunctor (positive C).ι := ⟨⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Evaluation of words is strict. -/
theorem isStrictFunctor_eval {B : Type u₂} [Bicategory.{v₁, v₂} B] [Bicategory.Strict B] {y : B}
    (F : C ⥤ (y ⟶ y)) [F.Monoidal] : IsStrictFunctor (eval F) :=
  ⟨⟨rfl, eval_ε F⟩, fun v w => ⟨_, eval_μ F v w⟩⟩

variable {P Q : PositiveWord C ⥤ E} [P.Monoidal] [Q.Monoidal]

/-- A monoidal isomorphism of strict monoidal functors on positive words consists of identifications
if it does so at words of one letter. -/
theorem exists_app_eq_eqToHom (hP : IsStrictFunctor P) (hQ : IsStrictFunctor Q) (θ : P ≅ Q)
    [NatTrans.IsMonoidal θ.hom] (h₀ : ∀ a, ∃ p, θ.hom.app ((single C).obj a) = eqToHom p)
    (v : PositiveWord C) : ∃ p, θ.hom.app v = eqToHom p := by
  obtain ⟨⟨l⟩, hl⟩ := v
  induction l with
  | nil =>
    obtain ⟨p, hp⟩ := hP.1
    obtain ⟨q, hq⟩ := hQ.1
    have e := NatTrans.IsMonoidal.unit (τ := θ.hom)
    rw [hp, hq] at e
    exact ⟨p.symm.trans q, ((eqToHom_comp_iff p _ _).1 e).trans (eqToHom_trans _ _)⟩
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    obtain rfl : b = true := hl (a, b) List.mem_cons_self
    let v : PositiveWord C := ⟨⟨l⟩, fun y hy => hl y (List.mem_cons_of_mem _ hy)⟩
    change ∃ p, θ.hom.app ((single C).obj a ⊗ v) = eqToHom p
    obtain ⟨p, hp⟩ := hP.2 ((single C).obj a) v
    obtain ⟨q, hq⟩ := hQ.2 ((single C).obj a) v
    obtain ⟨r, hr⟩ := h₀ a
    obtain ⟨s, hs⟩ := ih v.property
    have e := NatTrans.IsMonoidal.tensor (τ := θ.hom) ((single C).obj a) v
    rw [hp, hq, hr, show θ.hom.app v = eqToHom s from hs, MonoidalCategory.tensorHom_def,
      MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.whiskerLeft_eqToHom, eqToHom_trans,
      eqToHom_trans] at e
    exact ⟨_, ((eqToHom_comp_iff p _ _).1 e).trans (eqToHom_trans _ _)⟩

/-- Strict monoidal functors with monoidally isomorphic values on words of one letter, by
identifications, agree on all positive words. -/
theorem functor_eq_of_single (hP : IsStrictFunctor P) (hQ : IsStrictFunctor Q)
    (θ₀ : single C ⋙ P ≅ single C ⋙ Q) [NatTrans.IsMonoidal θ₀.hom]
    (h₀ : ∀ a, ∃ p, θ₀.hom.app a = eqToHom p) : P = Q := by
  let u := singleUnitIso C
  let θ : P ≅ Q :=
    P.leftUnitor.symm ≪≫ Functor.isoWhiskerRight u _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (forgetPositive C) θ₀ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight u.symm _ ≪≫ Q.leftUnitor
  have hm : NatTrans.IsMonoidal θ.hom := by
    simp only [θ, u, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  have hsingle : ∀ a, θ.hom.app ((single C).obj a) = θ₀.hom.app a := fun a => by
    have hu : u.hom.app ((single C).obj a) = (single C).map (ρ_ a).inv :=
      ObjectProperty.hom_ext _ (SignedWord.hom_ext (by
        change (ρ_ (a ⊗ 𝟙_ C)).inv = (ρ_ a).hom ≫ (ρ_ a).inv ≫ (ρ_ (a ⊗ 𝟙_ C)).inv
        simp))
    have hu' : u.inv.app ((single C).obj a) = (single C).map (ρ_ a).hom :=
      ObjectProperty.hom_ext _ (SignedWord.hom_ext (by
        change (ρ_ (a ⊗ 𝟙_ C)).hom = (ρ_ (a ⊗ 𝟙_ C)).hom ≫ (ρ_ a).hom ≫ (ρ_ a).inv
        simp))
    have n := θ₀.hom.naturality (ρ_ a).inv
    change 𝟙 _ ≫ P.map (u.hom.app _) ≫ 𝟙 _ ≫
      θ₀.hom.app ((forgetPositive C).obj ((single C).obj a)) ≫ 𝟙 _ ≫
      Q.map (u.inv.app _) ≫ 𝟙 _ = _
    rw [hu, hu']
    simp only [Category.id_comp, Category.comp_id]
    change (single C ⋙ P).map (ρ_ a).inv ≫ θ₀.hom.app (a ⊗ 𝟙_ C) ≫
      (single C ⋙ Q).map (ρ_ a).hom = _
    rw [← Category.assoc, n, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have all := exists_app_eq_eqToHom hP hQ θ fun a => by
    rw [hsingle]
    exact h₀ a
  refine CategoryTheory.Functor.ext (fun v => (all v).choose) fun v v' m => ?_
  obtain ⟨p, hp⟩ := all v
  obtain ⟨q, hq⟩ := all v'
  have n := θ.hom.naturality m
  rw [hp, hq] at n
  rw [← Category.assoc, ← comp_eqToHom_iff q]
  exact n

/-- Strict monoidal functors that agree on the words of one letter agree on all words. -/
theorem comp_eq_of_single {w : PositiveWord C ⥤ D} [w.Monoidal] (hw : IsStrictFunctor w)
    {P Q : D ⥤ E} [P.Monoidal] [Q.Monoidal] (hP : IsStrictFunctor P) (hQ : IsStrictFunctor Q)
    (θ : (single C ⋙ w) ⋙ P ≅ (single C ⋙ w) ⋙ Q) [NatTrans.IsMonoidal θ.hom]
    (hθ : ∀ a, ∃ p, θ.hom.app a = eqToHom p) : w ⋙ P = w ⋙ Q := by
  have : NatTrans.IsMonoidal ((Functor.associator (single C) w P).symm ≪≫ θ ≪≫
      Functor.associator _ _ _).hom := by
    simp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  refine functor_eq_of_single (hw.comp hP) (hw.comp hQ) ((Functor.associator _ _ _).symm ≪≫ θ ≪≫
    Functor.associator _ _ _) fun a => ?_
  obtain ⟨p, hp⟩ := hθ a
  exact ⟨p, (Category.id_comp _).trans ((Category.comp_id _).trans hp)⟩

end Strict

section Single

instance : (single C).IsEquivalence := inferInstanceAs (positiveEquiv C).inverse.IsEquivalence

variable {B : Type u₂} [Bicategory.{v₁, v₂} B] [Bicategory.Strict B] {y : B} {F : C ⥤ (y ⟶ y)}
  [F.Monoidal] {P : PositiveWord C ⥤ (y ⟶ y)} (h : P = (positive C).ι ⋙ eval F)

/-- A functor that evaluates words has the values of the letters at the words of one letter. -/
noncomputable def singleIso : single C ⋙ P ≅ F :=
  Functor.isoWhiskerLeft (single C) (eqToIso h) ≪≫ singleWordIso F

/-- The comparison with the values of the letters is monoidal. -/
theorem isMonoidal_singleIso [P.Monoidal] (hP : IsStrictFunctor P) :
    NatTrans.IsMonoidal (singleIso h).hom := by
  have := hP.isMonoidal_eqToIso (isStrictFunctor_ι.comp (isStrictFunctor_eval F)) h
  simp only [singleIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

/-- The comparison with the values of the letters consists of identifications. -/
theorem singleIso_app (a : C) : ∃ p, (singleIso h).hom.app a = eqToHom p := by
  refine ⟨(Functor.congr_obj h _).trans (singleWord_obj F a), ?_⟩
  simp [singleIso, eqToHom_app, singleWordIso_app]

/-- The comparison with the values of the letters, backwards. -/
theorem singleIso_inv_app (a : C) : ∃ p, (singleIso h).inv.app a = eqToHom p := by
  obtain ⟨p, hp⟩ := singleIso_app h a
  refine ⟨p.symm, ?_⟩
  rw [← cancel_epi ((singleIso h).hom.app a), Iso.hom_inv_id_app, hp, eqToHom_trans, eqToHom_refl]

end Single

end ShortProofs.HigherFusion.WittVertices
