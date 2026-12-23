import Canon.Lemmas.CategoryTheory.FiberedCategory.PullbackFunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.DualWords
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.StepAction
import Canon.Lemmas.SatakeTheory.Existence.Exchange.CommonJoin
import Canon.Lemmas.SatakeTheory.Existence.StepTuples
import Canon.Lemmas.SatakeTheory.Tori.Mates.KeptColours
import Canon.Lemmas.SatakeTheory.Tori.Mates.WordFamilies

/-!
# Words of steps at a label of a module

The values of a monoidal functor over one label act on a module at one of its labels.  Their words
have natural and associative products, those of the tensor products.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.ObjectOver`: objects of a pullback of categories with given members.
* `SatakeTheory.CoarseFunctor.stepWord`: several steps as a word.
* `SatakeTheory.CoarseFunctor.exists_monoidalWords`: the words of the values.
-/

universe w v₀ v₁ v₂ v₃ v₄ u₀ u₁ u₂ u₃ u₄

open CategoryTheory Functor Category MonoidalCategory IsHomLift SegalAction InfinityCat
  LanglandsStatement LanglandsTheory FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Members

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {ℬ : Type u₃} [Category.{v₃} ℬ] {𝒮 : Type u₄} [Category.{v₄} 𝒮]

/-- An object of a pullback of categories with given members. -/
structure ObjectOver (Φ : 𝒜 ⥤ ℬ) (q : 𝒜 ⥤ 𝒟) (d : 𝒟) (b : ℬ) where
  /-- The object. -/
  obj : q.Fiber d
  map_obj : Φ.obj (Fiber.fiberInclusion.obj obj) = b

namespace ObjectOver

variable {Φ : 𝒜 ⥤ ℬ} {q : 𝒜 ⥤ 𝒟} {κ : 𝒟 ⥤ 𝒮} {P : ℬ ⥤ 𝒮} {d d' d'' : 𝒟} {b b' b'' : ℬ}

/-- The object of the pullback. -/
abbrev total (x : ObjectOver Φ q d b) : 𝒜 := Fiber.fiberInclusion.obj x.obj

/-- An arrow of a pullback of categories has given members. -/
structure HasMembers (x : ObjectOver Φ q d b) (y : ObjectOver Φ q d' b') (f : d ⟶ d') (ψ : b ⟶ b')
    (φ : x.total ⟶ y.total) : Prop where
  isHomLift : q.IsHomLift f φ
  map_eq : Φ.map φ = eqToHom x.map_obj ≫ ψ ≫ eqToHom y.map_obj.symm

variable {x : ObjectOver Φ q d b} {y : ObjectOver Φ q d' b'} {z : ObjectOver Φ q d'' b''}

theorem hasMembers_id (x : ObjectOver Φ q d b) : x.HasMembers x (𝟙 d) (𝟙 b) (𝟙 x.total) :=
  ⟨IsHomLift.id x.obj.2, by simp⟩

theorem HasMembers.comp {f : d ⟶ d'} {ψ : b ⟶ b'} {φ : x.total ⟶ y.total} {g : d' ⟶ d''}
    {χ : b' ⟶ b''} {θ : y.total ⟶ z.total} (h₁ : x.HasMembers y f ψ φ)
    (h₂ : y.HasMembers z g χ θ) : x.HasMembers z (f ≫ g) (ψ ≫ χ) (φ ≫ θ) :=
  have := h₁.isHomLift
  have := h₂.isHomLift
  ⟨inferInstance, by simp [h₁.map_eq, h₂.map_eq]⟩

variable (h : IsPullbackFunctor Φ q κ P)
include h

theorem nonempty (e : P.obj b = κ.obj d) : Nonempty (ObjectOver Φ q d b) :=
  let ⟨a, ha, hb⟩ := h.exists_obj d b e
  ⟨⟨⟨a, ha⟩, hb⟩⟩

theorem exists_hasMembers (x : ObjectOver Φ q d b) (y : ObjectOver Φ q d' b') (f : d ⟶ d')
    (ψ : b ⟶ b') (hψ : P.IsHomLift (κ.map f) ψ) : ∃ φ, x.HasMembers y f ψ φ :=
  let ⟨φ, ⟨h₁, h₂⟩, _⟩ := h.existsUnique_hom f x.obj.2 y.obj.2 _
    ((comp_eqToHom_lift_iff ..).2 ((eqToHom_comp_lift_iff ..).2 hψ))
  ⟨φ, h₁, h₂⟩

/-- Arrows with the same members are equal. -/
theorem HasMembers.unique {f f' : d ⟶ d'} {ψ ψ' : b ⟶ b'} {φ φ' : x.total ⟶ y.total}
    (h₁ : x.HasMembers y f ψ φ) (h₂ : x.HasMembers y f' ψ' φ') (e : f = f') (e' : ψ = ψ') :
    φ = φ' := by
  subst e e'
  exact h.hom_ext f h₁.isHomLift h₂.isHomLift (h₁.map_eq.trans h₂.map_eq.symm)

theorem HasMembers.isStronglyCocartesian {f : d ⟶ d'} {ψ : b ⟶ b'} {φ : x.total ⟶ y.total}
    (h₁ : x.HasMembers y f ψ φ) (hψ : P.IsStronglyCocartesian (κ.map f) ψ) :
    q.IsStronglyCocartesian f φ := by
  refine h.isStronglyCocartesian f φ h₁.isHomLift ?_
  obtain ⟨x, rfl⟩ := x
  obtain ⟨y, rfl⟩ := y
  rwa [h₁.map_eq, eqToHom_refl, eqToHom_refl, id_comp, comp_id]

/-- Objects of a pullback of categories with isomorphic members are isomorphic. -/
theorem nonempty_iso (x : ObjectOver Φ q d b) (y : ObjectOver Φ q d b') (i : b ≅ b')
    (hi : P.IsHomLift (𝟙 (κ.obj d)) i.hom) : Nonempty (x.obj ≅ y.obj) := by
  have hi' : P.IsHomLift (𝟙 (κ.obj d)) i.inv := inferInstance
  rw [← κ.map_id] at hi hi'
  obtain ⟨φ, hφ⟩ := x.exists_hasMembers h y (𝟙 d) i.hom hi
  obtain ⟨ψ, hψ⟩ := y.exists_hasMembers h x (𝟙 d) i.inv hi'
  have := hφ.isHomLift
  have := hψ.isHomLift
  exact ⟨⟨⟨φ, hφ.isHomLift⟩, ⟨ψ, hψ.isHomLift⟩,
    Fiber.hom_ext ((hφ.comp hψ).unique h x.hasMembers_id (id_comp _) i.hom_inv_id),
    Fiber.hom_ext ((hψ.comp hφ).unique h y.hasMembers_id (id_comp _) i.inv_hom_id)⟩⟩

end ObjectOver

end Members

section Steps

open LabelledOperator PlainOperator
open LanglandsTheory.UnitAssociative (stepsMap joinFirst joinLast surjective_joinFirst
  surjective_joinLast)

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] {ℬ : Type u₂} [Category.{v₂} ℬ] {Φ : 𝒜 ⥤ ℬ}
  {q : 𝒜 ⥤ LabelledOperator.{w}} {P : ℬ ⥤ FactorisationOperad.{w}} {C : Type u₃} [Category.{v₃} C]
  [MonoidalCategory C] {k m n : ℕ} (j : Fin (m + 1))

/-- Several steps as a word, all of which act at the label `j` of a module. -/
def stepWord (n : ℕ) : q.Fiber (labelled (steps n) m) ⥤
    Word q (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m) :=
  fibreWord (actUpTo j (Fin.last n)) (t := actUpTo j 0) ⟨steps n, by rw [actUpTo_zero]⟩

variable {j}

/-- An arrow over an action of steps, followed by the steps before a place. -/
theorem ObjectOver.HasMembers.map_comp_actUpTo {b b' : ℬ}
    {x : ObjectOver Φ q (labelled (steps n) m) b} {y : ObjectOver Φ q (labelled (steps k) m) b'}
    {α : Fin (k + 1) ↪o Fin (n + 1)} {ψ : b ⟶ b'} {φ : x.total ⟶ y.total}
    (h : x.HasMembers y (stepMap j α) ψ φ) {i : Fin (k + 1)} {i' : Fin (n + 1)} (hi : α i = i') :
    q.map φ ≫ eqToHom y.obj.2 ≫ actUpTo j i = eqToHom x.obj.2 ≫ actUpTo j i' :=
  (map_comp_eqToHom h.isHomLift _).trans (congrArg _ ((stepMap_comp_actUpTo j α i).trans
    (congrArg _ hi)))

variable (F : OneLabelFunctor C P) (hP : HasStepTuples P)
include hP

/-- Maps of values give a map of their pairs. -/
theorem exists_pairMap {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W') :
    ∃ θ : F.pair V W ⟶ F.pair V' W', P.IsHomLift (𝟙 (steps 2)) θ ∧
      θ ≫ F.fst V' W' = F.fst V W ≫ F.toFunctor.map f ∧
      θ ≫ F.snd V' W' = F.snd V W ≫ F.toFunctor.map g := by
  have := F.isStronglyCocartesian_fst V W
  have := F.isStronglyCocartesian_snd V W
  have := F.isStronglyCocartesian_fst V' W'
  have := F.isStronglyCocartesian_snd V' W'
  have := F.isHomLift_map f
  have := F.isHomLift_map g
  have h₁ : P.IsHomLift (𝟙 (steps 2) ≫ firstSteps 1) (F.fst V W ≫ F.toFunctor.map f) := by
    rw [id_comp]; infer_instance
  have h₂ : P.IsHomLift (𝟙 (steps 2) ≫ lastSteps 1) (F.snd V W ≫ F.toFunctor.map g) := by
    rw [id_comp]; infer_instance
  exact (hP.existsUnique_pair (F.fst V' W') (F.snd V' W') (𝟙 (steps 2)) _ _).exists

/-- Three values have a triple. -/
theorem exists_stepTriple (U V W : C) : ∃ (T : ℬ) (a : T ⟶ F.pair U V) (b : T ⟶ F.pair V W)
    (l : T ⟶ F.pair (U ⊗ V) W) (r : T ⟶ F.pair U (V ⊗ W)), P.obj T = steps 3 ∧
      P.IsStronglyCocartesian (firstSteps 2) a ∧ P.IsStronglyCocartesian (lastSteps 2) b ∧
      P.IsStronglyCocartesian (stepsMap joinFirst surjective_joinFirst) l ∧
      P.IsHomLift (stepsMap joinLast surjective_joinLast) r ∧ a ≫ F.snd U V = b ≫ F.fst V W ∧
      l ≫ F.fst (U ⊗ V) W = a ≫ F.mul U V ∧ l ≫ F.snd (U ⊗ V) W = b ≫ F.snd V W ∧
      r ≫ F.fst U (V ⊗ W) = a ≫ F.fst U V ∧ r ≫ F.snd U (V ⊗ W) = b ≫ F.mul V W ∧
      l ≫ F.mul (U ⊗ V) W ≫ F.toFunctor.map (α_ U V W).hom = r ≫ F.mul U (V ⊗ W) := by
  have i₁ (V W : C) := F.isStronglyCocartesian_fst V W
  have i₂ (V W : C) := F.isStronglyCocartesian_snd V W
  have i₃ (V W : C) := F.isStronglyCocartesian_mul V W
  obtain ⟨T, a, b, ha, hb, hab⟩ := hP.exists_triple (F.fst U V) (F.snd U V) (F.fst V W) (F.snd V W)
  have h₁ : P.IsStronglyCocartesian (stepsMap joinFirst surjective_joinFirst ≫ firstSteps 1)
    (a ≫ F.mul U V) := joinFirst_firstSteps ▸ inferInstance
  have h₂ : P.IsStronglyCocartesian (stepsMap joinFirst surjective_joinFirst ≫ lastSteps 1)
    (b ≫ F.snd V W) := joinFirst_lastSteps ▸ inferInstance
  have h₃ : P.IsHomLift (stepsMap joinLast surjective_joinLast ≫ firstSteps 1) (a ≫ F.fst U V) :=
    joinLast_firstSteps ▸ inferInstance
  have h₄ : P.IsHomLift (stepsMap joinLast surjective_joinLast ≫ lastSteps 1) (b ≫ F.mul V W) :=
    joinLast_lastSteps ▸ inferInstance
  obtain ⟨l, ⟨hl, l₁, l₂⟩, -⟩ := hP.existsUnique_pair (F.fst (U ⊗ V) W) (F.snd (U ⊗ V) W) _ _ _
    (hφ := h₁.toIsHomLift) (hψ := h₂.toIsHomLift)
  obtain ⟨r, ⟨hr, r₁, r₂⟩, -⟩ := hP.existsUnique_pair (F.fst U (V ⊗ W)) (F.snd U (V ⊗ W)) _ _ _
    (hφ := h₃) (hψ := h₄)
  rw [← l₁] at h₁
  rw [← l₂] at h₂
  exact ⟨T, a, b, l, r, IsHomLift.domain_eq P (firstSteps 2) a, ha, hb,
    hP.isStronglyCocartesian_pair (F.fst _ _) (F.snd _ _) _ l, hr, hab, l₁, l₂, r₁, r₂,
    F.mul_assoc a b l r hab l₁ l₂ r₁ r₂⟩

variable (h : IsPullbackFunctor Φ q (relabel ⋙ colours) P) (j)
include h

/-- **The values of a monoidal functor over one label have words** that act at the label `j` of a
module. -/
theorem exists_monoidalWords :
    ∃ M : MonoidalWords q (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m) C,
      ∀ V, ∃ x : ObjectOver Φ q (labelled (steps 1) m) (F.toFunctor.obj V),
        M.word.obj V = (stepWord j 1).obj x.obj := by
  let δ {n : ℕ} (i : Fin (n + 1 + 1)) := stepMap.{w} (m := m) j (Fin.succAboveOrderEmb i)
  let x (V : C) := (ObjectOver.nonempty h (d := labelled (steps 1) m) (F.obj_toFunctor V)).some
  let y (V W : C) := (ObjectOver.nonempty h (d := labelled (steps 2) m) (F.obj_pair V W)).some
  have hfst (V W : C) : P.IsStronglyCocartesian
      (stepColours (Fin.succAboveOrderEmb (2 : Fin 3))) (F.fst V W) :=
    (stepColours_last 1).symm ▸ F.isStronglyCocartesian_fst V W
  have hsnd (V W : C) : P.IsStronglyCocartesian
      (stepColours (Fin.succAboveOrderEmb (0 : Fin 3))) (F.snd V W) :=
    (stepColours_zero 1).symm ▸ F.isStronglyCocartesian_snd V W
  have hmul (V W : C) : P.IsStronglyCocartesian
      (stepColours (Fin.succAboveOrderEmb (1 : Fin 3))) (F.mul V W) :=
    stepColours_convolve.symm ▸ F.isStronglyCocartesian_mul V W
  choose φ hφ using fun (V W : C) (f : V ⟶ W) => (x V).exists_hasMembers h (x W)
    (𝟙 (labelled (steps 1) m)) (F.toFunctor.map f)
    (((relabel ⋙ colours).map_id _).symm ▸ F.isHomLift_map f)
  choose a ha using fun V W : C => (y V W).exists_hasMembers h (x V) (δ 2) _ (hfst V W).toIsHomLift
  choose b hb using fun V W : C => (y V W).exists_hasMembers h (x W) (δ 0) _ (hsnd V W).toIsHomLift
  choose c hc using fun V W : C =>
    (y V W).exists_hasMembers h (x (V ⊗ W)) (δ 1) _ (hmul V W).toIsHomLift
  have e {k k' : Fin 4} {i i' : Fin 3} (e : ∀ a : Fin 2, k.succAbove (i.succAbove a) =
      k'.succAbove (i'.succAbove a)) : δ k ≫ δ i = δ k' ≫ δ i' :=
    (stepMap_comp ..).trans ((congrArg (stepMap j) (DFunLike.ext _ _ e)).trans
      (stepMap_comp ..).symm)
  let word : C ⥤ q.Fiber (labelled (steps 1) m) := {
    obj V := (x V).obj
    map f := ⟨φ _ _ f, (hφ _ _ f).isHomLift⟩
    map_id V := Fiber.hom_ext
      ((hφ V V (𝟙 V)).unique h (x V).hasMembers_id rfl (F.toFunctor.map_id V))
    map_comp f g := Fiber.hom_ext ((hφ _ _ (f ≫ g)).unique h ((hφ _ _ f).comp (hφ _ _ g))
      (id_comp _).symm (F.toFunctor.map_comp f g)) }
  refine ⟨{
    word := word ⋙ stepWord j 1
    product V W := {
      pair := (stepWord j 2).obj (y V W).obj
      cut := {
        left := b V W
        right := a V W
        left_s := (hb V W).map_comp_actUpTo (i := 1) (i' := 2) (by decide)
        left_t := ((hb V W).map_comp_actUpTo (i := 0) (i' := 1) (by decide)).trans
          ((ha V W).map_comp_actUpTo (i := 1) (i' := 1) (by decide)).symm
        right_t := (ha V W).map_comp_actUpTo (i := 0) (i' := 0) (by decide)
        cocartesian_left :=
          isStronglyCocartesian_map_self ((hb V W).isStronglyCocartesian h (hsnd V W))
        cocartesian_right :=
          isStronglyCocartesian_map_self ((ha V W).isStronglyCocartesian h (hfst V W)) }
      toProduct := ⟨c V W, (hc V W).map_comp_actUpTo (i := 1) (i' := 2) (by decide),
        (hc V W).map_comp_actUpTo (i := 0) (i' := 0) (by decide)⟩
      cocartesian := isStronglyCocartesian_map_self ((hc V W).isStronglyCocartesian h (hmul V W)) }
    exists_pairMap {V V' W W'} f g := by
      obtain ⟨θ, hθ, h₁, h₂⟩ := exists_pairMap F hP f g
      obtain ⟨t, ht⟩ := (y V W).exists_hasMembers h (y V' W') (𝟙 _) θ
        (((relabel ⋙ colours).map_id _).symm ▸ hθ)
      exact ⟨(stepWord j 2).map ⟨t, ht.isHomLift⟩,
        WordHom.ext (((hc V W).comp (hφ _ _ (f ⊗ₘ g))).unique h (ht.comp (hc V' W'))
          ((comp_id _).trans (id_comp _).symm) (F.mul_natural f g θ h₁ h₂).symm),
        ((hb V W).comp (hφ _ _ g)).unique h (ht.comp (hb V' W'))
          ((comp_id _).trans (id_comp _).symm) h₂.symm,
        ((ha V W).comp (hφ _ _ f)).unique h (ht.comp (ha V' W'))
          ((comp_id _).trans (id_comp _).symm) h₁.symm⟩
    exists_triple U V W := by
      obtain ⟨T, a', b', l, r, hT, ha', hb', hl, hr, hab, l₁, l₂, r₁, r₂, hm⟩ :=
        exists_stepTriple F hP U V W
      have hT₀ := (stepColours_zero 2).symm ▸ hb'
      have hT₃ := (stepColours_last 2).symm ▸ ha'
      have hT₁ := stepColours_joinFirst.symm ▸ hl
      have hT₂ := stepColours_joinLast.symm ▸ hr
      let t := (ObjectOver.nonempty h (d := labelled (steps 3) m) hT).some
      obtain ⟨A, hA⟩ := t.exists_hasMembers h (y U V) (δ 3) a' hT₃.toIsHomLift
      obtain ⟨B, hB⟩ := t.exists_hasMembers h (y V W) (δ 0) b' hT₀.toIsHomLift
      obtain ⟨L, hL⟩ := t.exists_hasMembers h (y (U ⊗ V) W) (δ 1) l hT₁.toIsHomLift
      obtain ⟨R, hR⟩ := t.exists_hasMembers h (y U (V ⊗ W)) (δ 2) r hT₂
      have hA' := stepMap_comp j (Fin.succAboveOrderEmb (3 : Fin 4)) (Fin.succAboveOrderEmb 2) ▸
        hA.comp (ha U V)
      have hB' := stepMap_comp j (Fin.succAboveOrderEmb (0 : Fin 4)) (Fin.succAboveOrderEmb 0) ▸
        hB.comp (hb V W)
      have hA'' := isStronglyCocartesian_comp hT₃ (hfst U V) (stepColours_comp _ _).symm
      have hB'' := isStronglyCocartesian_comp hT₀ (hsnd V W) (stepColours_comp _ _).symm
      refine ⟨(stepWord j 3).obj t.obj, {
          left := B
          right := A ≫ a U V
          left_s := hB.map_comp_actUpTo (i := 2) (i' := 3) (by decide)
          left_t := (hB.map_comp_actUpTo (i := 0) (i' := 1) (by decide)).trans
            (hA'.map_comp_actUpTo (i := 1) (i' := 1) (by decide)).symm
          right_t := hA'.map_comp_actUpTo (i := 0) (i' := 0) (by decide)
          cocartesian_left := isStronglyCocartesian_map_self (hB.isStronglyCocartesian h hT₀)
          cocartesian_right :=
            isStronglyCocartesian_map_self (hA'.isStronglyCocartesian h hA'') }, {
          left := B ≫ b V W
          right := A
          left_s := hB'.map_comp_actUpTo (i := 1) (i' := 3) (by decide)
          left_t := (hB'.map_comp_actUpTo (i := 0) (i' := 2) (by decide)).trans
            (hA.map_comp_actUpTo (i := 2) (i' := 2) (by decide)).symm
          right_t := hA.map_comp_actUpTo (i := 0) (i' := 0) (by decide)
          cocartesian_left := isStronglyCocartesian_map_self (hB'.isStronglyCocartesian h hB'')
          cocartesian_right := isStronglyCocartesian_map_self (hA.isStronglyCocartesian h hT₃) },
        ⟨R, hR.map_comp_actUpTo (i := 2) (i' := 3) (by decide),
          hR.map_comp_actUpTo (i := 0) (i' := 0) (by decide)⟩,
        ⟨L, hL.map_comp_actUpTo (i := 2) (i' := 3) (by decide),
          hL.map_comp_actUpTo (i := 0) (i' := 0) (by decide)⟩,
        ⟨rfl, ?_, rfl⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, WordHom.ext ?_,
        isStronglyCocartesian_map_self (hL.isStronglyCocartesian h hT₁)⟩
      · exact (hB.comp (ha V W)).unique h (hA.comp (hb U V)) (e (by decide)) hab.symm
      · exact (hB.comp (hc V W)).unique h (hR.comp (hb U (V ⊗ W))) (e (by decide)) r₂.symm
      · exact (hA.comp (ha U V)).unique h (hR.comp (ha U (V ⊗ W))) (e (by decide)) r₁.symm
      · exact (hB.comp (hb V W)).unique h (hL.comp (hb (U ⊗ V) W)) (e (by decide)) l₂.symm
      · exact (hA.comp (hc U V)).unique h (hL.comp (ha (U ⊗ V) W)) (e (by decide)) l₁.symm
      · exact (hL.comp ((hc (U ⊗ V) W).comp (hφ _ _ _))).unique h (hR.comp (hc U (V ⊗ W)))
          ((congrArg _ (comp_id _)).trans (e (by decide))) hm }, fun V => ⟨x V, rfl⟩⟩

end Steps

end SatakeTheory.CoarseFunctor
