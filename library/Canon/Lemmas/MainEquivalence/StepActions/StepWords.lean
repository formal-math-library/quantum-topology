import Canon.Lemmas.MainEquivalence.StepActions.StepShape
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.StepWords

/-!
# Words of the values of a monoidal functor

The values of a monoidal functor over one label act as steps on a module with one label.  Their
words have natural and associative products, those of the tensor products.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main definitions

* `SatakeTheory.CoarseFunctor.ObjectOver.arrow`: the arrow of a pullback with given members.
* `SatakeTheory.OneLabelFunctor.stepWords`: the words of the values.
-/

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Functor Category MonoidalCategory SegalAction InfinityCat LanglandsStatement
  SatakeTheory.LabelledOperator

noncomputable section

namespace SatakeTheory

namespace CoarseFunctor.ObjectOver

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {ℬ : Type u₃} [Category.{v₃} ℬ] {𝒮 : Type u₄} [Category.{v₄} 𝒮] {Φ : 𝒜 ⥤ ℬ} {q : 𝒜 ⥤ 𝒟}
  {κ : 𝒟 ⥤ 𝒮} {P : ℬ ⥤ 𝒮} (h : IsPullbackFunctor Φ q κ P) {d d' : 𝒟} {b b' : ℬ}
  (x : ObjectOver Φ q d b) (y : ObjectOver Φ q d' b') (f : d ⟶ d') (ψ : b ⟶ b')
  (hψ : P.IsHomLift (κ.map f) ψ)

/-- The arrow of a pullback of categories with given members. -/
def arrow : x.total ⟶ y.total := (x.exists_hasMembers h y f ψ hψ).choose

theorem hasMembers_arrow : x.HasMembers y f ψ (x.arrow h y f ψ hψ) :=
  (x.exists_hasMembers h y f ψ hψ).choose_spec

end CoarseFunctor.ObjectOver

open CoarseFunctor MainEquivalence

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] {ℬ : Type u₂} [Category.{v₂} ℬ] {Φ : 𝒜 ⥤ ℬ}
  {q : 𝒜 ⥤ StepShape.{w}} {P : ℬ ⥤ FactorisationOperad.{w}}

namespace MainEquivalence.StepShape

/-- A division of steps, followed by a place. -/
theorem map_comp_place {k n : ℕ} {b b' : ℬ} {x : ObjectOver Φ q (⟨n⟩ : StepShape.{w}) b}
    {y : ObjectOver Φ q (⟨k⟩ : StepShape.{w}) b'} {α : Fin (k + 1) ↪o Fin (n + 1)} {ψ : b ⟶ b'}
    {φ : x.total ⟶ y.total} (h : x.HasMembers y α ψ φ) {i : Fin (k + 1)} {i' : Fin (n + 1)}
    (hi : α i = i') : q.map φ ≫ eqToHom y.obj.2 ≫ (place i : (⟨k⟩ : StepShape.{w}) ⟶ ⟨0⟩) =
      eqToHom x.obj.2 ≫ (place i' : (⟨n⟩ : StepShape.{w}) ⟶ ⟨0⟩) :=
  (map_comp_eqToHom h.isHomLift _).trans (congrArg (eqToHom x.obj.2 ≫ ·)
    (DFunLike.ext ((place i).trans α) (place i') fun _ => hi))

variable (n : ℕ) in
/-- Steps without one of the places. -/
abbrev omitPlace (i : Fin (n + 1 + 1)) : (⟨n + 1⟩ : StepShape.{w}) ⟶ ⟨n⟩ := Fin.succAboveOrderEmb i

theorem omitPlace_comp {n : ℕ} {i i' : Fin (n + 1 + 1 + 1)} {j j' : Fin (n + 1 + 1)}
    (e : ∀ a, i.succAbove (j.succAbove a) = i'.succAbove (j'.succAbove a)) :
    omitPlace.{w} (n + 1) i ≫ omitPlace n j = omitPlace (n + 1) i' ≫ omitPlace n j' :=
  DFunLike.ext ((omitPlace.{w} n j).trans (omitPlace.{w} (n + 1) i))
    ((omitPlace.{w} n j').trans (omitPlace.{w} (n + 1) i')) e

/-- The operations of the colours of steps. -/
abbrev operations : StepShape.{w} ⥤ FactorisationOperad.{w} := operators ⋙ PlainOperator.colours

end MainEquivalence.StepShape

open StepShape

namespace OneLabelFunctor

variable {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C] (F : OneLabelFunctor C P)

theorem isStronglyCocartesian_stepFst (V W : C) :
    P.IsStronglyCocartesian (operations.map (omitPlace.{w} 1 2)) (F.fst V W) :=
  (congrArg (P.IsStronglyCocartesian · (F.fst V W)) (stepColours_last 1).symm).mp
    (F.isStronglyCocartesian_fst V W)

theorem isStronglyCocartesian_stepSnd (V W : C) :
    P.IsStronglyCocartesian (operations.map (omitPlace.{w} 1 0)) (F.snd V W) :=
  (congrArg (P.IsStronglyCocartesian · (F.snd V W)) (stepColours_zero 1).symm).mp
    (F.isStronglyCocartesian_snd V W)

theorem isStronglyCocartesian_stepMul (V W : C) :
    P.IsStronglyCocartesian (operations.map (omitPlace.{w} 1 1)) (F.mul V W) :=
  (congrArg (P.IsStronglyCocartesian · (F.mul V W)) stepColours_convolve.symm).mp
    (F.isStronglyCocartesian_mul V W)

variable (h : IsPullbackFunctor Φ q (StepShape.operators ⋙ PlainOperator.colours) P)

/-- A value over one step. -/
def stepValue (V : C) : ObjectOver Φ q (⟨1⟩ : StepShape.{w}) (F.toFunctor.obj V) :=
  (ObjectOver.nonempty h (F.obj_toFunctor V)).some

/-- A pair of values over two steps. -/
def twoStepValue (V W : C) : ObjectOver Φ q (⟨2⟩ : StepShape.{w}) (F.pair V W) :=
  (ObjectOver.nonempty h (F.obj_pair V W)).some

/-- A map of values over one step. -/
def stepMap {V W : C} (f : V ⟶ W) : (F.stepValue h V).total ⟶ (F.stepValue h W).total :=
  (F.stepValue h V).arrow h (F.stepValue h W) (𝟙 _) (F.toFunctor.map f)
    ((operations.map_id _).symm ▸ F.isHomLift_map f)

theorem hasMembers_stepMap {V W : C} (f : V ⟶ W) :
    (F.stepValue h V).HasMembers (F.stepValue h W) (𝟙 _) (F.toFunctor.map f) (F.stepMap h f) :=
  ObjectOver.hasMembers_arrow ..

/-- The first value of a pair. -/
def stepFst (V W : C) : (F.twoStepValue h V W).total ⟶ (F.stepValue h V).total :=
  (F.twoStepValue h V W).arrow h (F.stepValue h V) (omitPlace.{w} 1 2) (F.fst V W)
    (F.isStronglyCocartesian_stepFst V W).toIsHomLift

theorem hasMembers_stepFst (V W : C) : (F.twoStepValue h V W).HasMembers (F.stepValue h V)
    (omitPlace.{w} 1 2) (F.fst V W) (F.stepFst h V W) :=
  ObjectOver.hasMembers_arrow ..

/-- The last value of a pair. -/
def stepSnd (V W : C) : (F.twoStepValue h V W).total ⟶ (F.stepValue h W).total :=
  (F.twoStepValue h V W).arrow h (F.stepValue h W) (omitPlace.{w} 1 0) (F.snd V W)
    (F.isStronglyCocartesian_stepSnd V W).toIsHomLift

theorem hasMembers_stepSnd (V W : C) : (F.twoStepValue h V W).HasMembers (F.stepValue h W)
    (omitPlace.{w} 1 0) (F.snd V W) (F.stepSnd h V W) :=
  ObjectOver.hasMembers_arrow ..

/-- The convolution of a pair. -/
def stepMul (V W : C) : (F.twoStepValue h V W).total ⟶ (F.stepValue h (V ⊗ W)).total :=
  (F.twoStepValue h V W).arrow h (F.stepValue h (V ⊗ W)) (omitPlace.{w} 1 1) (F.mul V W)
    (F.isStronglyCocartesian_stepMul V W).toIsHomLift

theorem hasMembers_stepMul (V W : C) : (F.twoStepValue h V W).HasMembers (F.stepValue h (V ⊗ W))
    (omitPlace.{w} 1 1) (F.mul V W) (F.stepMul h V W) :=
  ObjectOver.hasMembers_arrow ..

/-- The values over one step. -/
def stepValues : C ⥤ q.Fiber ⟨1⟩ where
  obj V := (F.stepValue h V).obj
  map f := ⟨F.stepMap h f, (F.hasMembers_stepMap h f).isHomLift⟩
  map_id V := Fiber.hom_ext ((F.hasMembers_stepMap h (𝟙 V)).unique h
    (F.stepValue h V).hasMembers_id rfl (F.toFunctor.map_id V))
  map_comp f g := Fiber.hom_ext ((F.hasMembers_stepMap h (f ≫ g)).unique h
    ((F.hasMembers_stepMap h f).comp (F.hasMembers_stepMap h g)) (id_comp _).symm
      (F.toFunctor.map_comp f g))

/-- **The values of a monoidal functor over one label have words** of steps. -/
def stepWords (hP : HasStepTuples P) : MonoidalWords q ⟨0⟩ AtFirstPlace C where
  word := F.stepValues h ⋙ stepWord q 1
  product V W := {
    pair := (stepWord q 2).obj (F.twoStepValue h V W).obj
    cut := {
      left := F.stepSnd h V W
      right := F.stepFst h V W
      left_s := map_comp_place (F.hasMembers_stepSnd h V W) (i := 1) (i' := 2) (by decide)
      left_t := (map_comp_place (F.hasMembers_stepSnd h V W) (i := 0) (i' := 1) (by decide)).trans
        (map_comp_place (F.hasMembers_stepFst h V W) (i := 1) (i' := 1) (by decide)).symm
      right_t := map_comp_place (F.hasMembers_stepFst h V W) (i := 0) (i' := 0) (by decide)
      cocartesian_left := isStronglyCocartesian_map_self
        ((F.hasMembers_stepSnd h V W).isStronglyCocartesian h (F.isStronglyCocartesian_stepSnd V W))
      cocartesian_right := isStronglyCocartesian_map_self ((F.hasMembers_stepFst h V
        W).isStronglyCocartesian h (F.isStronglyCocartesian_stepFst V W)) }
    toProduct := ⟨F.stepMul h V W,
      map_comp_place (F.hasMembers_stepMul h V W) (i := 1) (i' := 2) (by decide),
      map_comp_place (F.hasMembers_stepMul h V W) (i := 0) (i' := 0) (by decide)⟩
    cocartesian := isStronglyCocartesian_map_self
      ((F.hasMembers_stepMul h V W).isStronglyCocartesian h (F.isStronglyCocartesian_stepMul V W)) }
  exists_pairMap {V V' W W'} f g := by
    obtain ⟨θ, hθ, h₁, h₂⟩ := exists_pairMap F hP f g
    obtain ⟨t, ht⟩ := (F.twoStepValue h V W).exists_hasMembers h (F.twoStepValue h V' W') (𝟙 _) θ
      ((operations.map_id _).symm ▸ hθ)
    exact ⟨(stepWord q 2).map ⟨t, ht.isHomLift⟩,
      WordHom.ext (((F.hasMembers_stepMul h V W).comp (F.hasMembers_stepMap h (f ⊗ₘ g))).unique h
        (ht.comp (F.hasMembers_stepMul h V' W')) ((comp_id _).trans (id_comp _).symm)
          (F.mul_natural f g θ h₁ h₂).symm),
      ((F.hasMembers_stepSnd h V W).comp (F.hasMembers_stepMap h g)).unique h
        (ht.comp (F.hasMembers_stepSnd h V' W')) ((comp_id _).trans (id_comp _).symm) h₂.symm,
      ((F.hasMembers_stepFst h V W).comp (F.hasMembers_stepMap h f)).unique h
        (ht.comp (F.hasMembers_stepFst h V' W')) ((comp_id _).trans (id_comp _).symm) h₁.symm⟩
  exists_triple U V W := by
    obtain ⟨T, a, b, l, r, hT, ha, hb, hl, hr, hab, l₁, l₂, r₁, r₂, hm⟩ :=
      exists_stepTriple F hP U V W
    have h₀ : P.IsStronglyCocartesian (operations.map (omitPlace.{w} 2 0)) b :=
      (congrArg (P.IsStronglyCocartesian · b) (stepColours_zero 2).symm).mp hb
    have h₃ : P.IsStronglyCocartesian (operations.map (omitPlace.{w} 2 3)) a :=
      (congrArg (P.IsStronglyCocartesian · a) (stepColours_last 2).symm).mp ha
    have h₁ : P.IsStronglyCocartesian (operations.map (omitPlace.{w} 2 1)) l :=
      (congrArg (P.IsStronglyCocartesian · l) stepColours_joinFirst.symm).mp hl
    have h₂ : P.IsHomLift (operations.map (omitPlace.{w} 2 2)) r :=
      (congrArg (P.IsHomLift · r) stepColours_joinLast.symm).mp hr
    let t : ObjectOver Φ q (⟨3⟩ : StepShape.{w}) T := (ObjectOver.nonempty h hT).some
    obtain ⟨A, hA⟩ := t.exists_hasMembers h (F.twoStepValue h U V) _ a h₃.toIsHomLift
    obtain ⟨B, hB⟩ := t.exists_hasMembers h (F.twoStepValue h V W) _ b h₀.toIsHomLift
    obtain ⟨L, hL⟩ := t.exists_hasMembers h (F.twoStepValue h (U ⊗ V) W) _ l h₁.toIsHomLift
    obtain ⟨R, hR⟩ := t.exists_hasMembers h (F.twoStepValue h U (V ⊗ W)) _ r h₂
    have hA' := hA.comp (F.hasMembers_stepFst h U V)
    have hB' := hB.comp (F.hasMembers_stepSnd h V W)
    refine ⟨(stepWord q 3).obj t.obj, {
        left := B
        right := A ≫ F.stepFst h U V
        left_s := map_comp_place hB (i := 2) (i' := 3) (by decide)
        left_t := (map_comp_place hB (i := 0) (i' := 1) (by decide)).trans
          (map_comp_place hA' (i := 1) (i' := 1) (by decide)).symm
        right_t := map_comp_place hA' (i := 0) (i' := 0) (by decide)
        cocartesian_left := isStronglyCocartesian_map_self (hB.isStronglyCocartesian h h₀)
        cocartesian_right := isStronglyCocartesian_map_self (hA'.isStronglyCocartesian h
          (isStronglyCocartesian_comp h₃ (F.isStronglyCocartesian_stepFst U V)
            (operations.map_comp _ _))) }, {
        left := B ≫ F.stepSnd h V W
        right := A
        left_s := map_comp_place hB' (i := 1) (i' := 3) (by decide)
        left_t := (map_comp_place hB' (i := 0) (i' := 2) (by decide)).trans
          (map_comp_place hA (i := 2) (i' := 2) (by decide)).symm
        right_t := map_comp_place hA (i := 0) (i' := 0) (by decide)
        cocartesian_left := isStronglyCocartesian_map_self (hB'.isStronglyCocartesian h
          (isStronglyCocartesian_comp h₀ (F.isStronglyCocartesian_stepSnd V W)
            (operations.map_comp _ _)))
        cocartesian_right := isStronglyCocartesian_map_self (hA.isStronglyCocartesian h h₃) },
      ⟨R, map_comp_place hR (i := 2) (i' := 3) (by decide),
        map_comp_place hR (i := 0) (i' := 0) (by decide)⟩,
      ⟨L, map_comp_place hL (i := 2) (i' := 3) (by decide),
        map_comp_place hL (i := 0) (i' := 0) (by decide)⟩,
      ⟨rfl, ?_, rfl⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, WordHom.ext ?_,
      isStronglyCocartesian_map_self (hL.isStronglyCocartesian h h₁)⟩
    · exact (hB.comp (F.hasMembers_stepFst h V W)).unique h
        (hA.comp (F.hasMembers_stepSnd h U V)) (omitPlace_comp (by decide)) hab.symm
    · exact (hB.comp (F.hasMembers_stepMul h V W)).unique h
        (hR.comp (F.hasMembers_stepSnd h U (V ⊗ W))) (omitPlace_comp (by decide)) r₂.symm
    · exact (hA.comp (F.hasMembers_stepFst h U V)).unique h
        (hR.comp (F.hasMembers_stepFst h U (V ⊗ W))) (omitPlace_comp (by decide)) r₁.symm
    · exact (hB.comp (F.hasMembers_stepSnd h V W)).unique h
        (hL.comp (F.hasMembers_stepSnd h (U ⊗ V) W)) (omitPlace_comp (by decide)) l₂.symm
    · exact (hA.comp (F.hasMembers_stepMul h U V)).unique h
        (hL.comp (F.hasMembers_stepFst h (U ⊗ V) W)) (omitPlace_comp (by decide)) l₁.symm
    · exact (hL.comp ((F.hasMembers_stepMul h (U ⊗ V) W).comp (F.hasMembers_stepMap h _))).unique h
        (hR.comp (F.hasMembers_stepMul h U (V ⊗ W)))
          ((congrArg _ (comp_id _)).trans (omitPlace_comp (by decide))) hm

end OneLabelFunctor

end SatakeTheory

end
