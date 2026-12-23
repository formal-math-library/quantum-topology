import Canon.Lemmas.SatakeTheory.Existence.MergeSteps
import Canon.Lemmas.SatakeTheory.Existence.SeparateTuples

/-!
# Tuples of separate labels covered by steps

A tuple of colours with separate labels is the end of an operator whose inputs are a base colour for
each colour, with the same labels, and a step with one label for each label of Hecke kind.

## Main definitions and results

* `SatakeTheory.IsStepCover`: operators with such inputs.
* `SatakeTheory.exists_isStepCover`
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory

variable {U X : FactorisationOperad.{w}}

/-- An operator whose inputs are steps with one label, no two of which meet, and one colour of base
kind for each colour of the target, with the same labels. -/
structure IsStepCover (u : U ⟶ X) : Prop where
  hasSingleSteps : HasSingleSteps U
  isOrderless : IsOrderless u
  index_ne_none : ∀ a, u.index a ≠ none
  /-- The base colours are copies of those of the target. -/
  exists_copy : ∀ c, ∃ a h, (U.colour a).isHecke = false ∧ (U.colour a).cluster = ⊥ ∧
    Function.Bijective (u.label a c h) ∧
      ∀ a', u.index a' = some c → (U.colour a').isHecke = false → a' = a

namespace stepCover

variable (X)

/-- The inputs: the colours of the tuple and its labels of Hecke kind. -/
abbrev Input : Type :=
  Fin X.index.card ⊕ HeckeLabel X

variable {X}

/-- The colour of an input. -/
def colour : Input X → FactorisationColour.{w}
  | .inl b => { X.colour b with isHecke := false }
  | .inr _ => .whole 0 true

/-- The colour of the tuple to which an input goes. -/
def position : Input X → Fin X.index.card
  | .inl b => b
  | .inr l => l.1.1

/-- The labels of an input in the tuple. -/
def label : ∀ t : Input X, (colour t).Label → (X.colour (position t)).Label
  | .inl _ => id
  | .inr l => fun _ => l.2

variable (X)

/-- The number of an input. -/
def number : Fin (Fintype.card (Input X)) ≃ Input X :=
  (Fintype.equivFin _).symm

/-- The tuple of inputs. -/
def tuple : FactorisationOperad.{w} where
  index := .of (Fintype.card (Input X))
  colour a := colour (number X a)

/-- The inputs join to the tuple. -/
def join : tuple X ⟶ X :=
  rankedMap (X := tuple X) (fun a => some (position (number X a)))
    (fun a b h i => Fin.cast (by rw [Option.some_injective _ h]) (label (number X a) i))
    (fun a b h i i' hi => by
      have key : ∀ (t : Input X) i i', (X.colour (position t)).cluster (label t i) (label t i') →
          (colour t).cluster i i' := by
        rintro (b | l) i i' h
        exacts [h, trivial]
      obtain rfl := Option.some_injective _ h
      exact key _ _ _ hi)
    (fun a b h hb => by
      have key : ∀ t : Input X, (X.colour (position t)).isHecke = false →
          (colour t).isHecke = false := by
        rintro (b | l) h
        exacts [rfl, absurd (l.1.2.symm.trans h) (by decide)]
      obtain rfl := Option.some_injective _ h
      exact key _ hb)
    (fun b hb j => by
      have key : ∀ t : Input X, t = .inr ⟨⟨b, hb⟩, j⟩ → ∃ (h : some (position t) = some b) (i : _),
          (colour t).isHecke = true ∧
            Fin.cast (by rw [Option.some_injective _ h]) (label t i) = j := by
        rintro _ rfl
        exact ⟨rfl, 0, rfl, rfl⟩
      exact ⟨(number X).symm (.inr ⟨⟨b, hb⟩, j⟩), key _ ((number X).apply_symm_apply _)⟩)
    (fun a => Fin.val (n := Fintype.card (Input X)) a) (fun _ _ _ _ _ _ _ h => Fin.ext h)

end stepCover

open stepCover

/-- **Tuples of separate labels are covered by steps.** -/
theorem exists_isStepCover (hX : IsSeparate X) :
    ∃ (U : FactorisationOperad.{w}) (u : U ⟶ X), IsStepCover u := by
  refine ⟨tuple X, join X, fun a ha => ?_, fun b j a a' h => ?_, (fun a h => nomatch h),
    fun c => ?_⟩
  · have key : ∀ t : Input X, (colour t).isHecke = true → (colour t).size = 0 := by
      rintro (b | l) h
      exacts [absurd h Bool.false_ne_true, rfl]
    exact key _ ha
  · have key : ∀ t : Input X, (colour t).isHecke = true → ∀ (h : some (position t) = some b) i,
        Fin.cast (by rw [Option.some_injective _ h]) (label t i) = j →
          ∃ hb, t = .inr ⟨⟨b, hb⟩, j⟩ := by
      rintro (c | l) ht hb i rfl
      · exact absurd ht Bool.false_ne_true
      · obtain rfl := Option.some_injective _ hb
        exact ⟨l.1.2, rfl⟩
    have hj : ∀ {i}, (X.colour b).cluster i j → i = j := fun h => by rwa [hX b] at h
    obtain ⟨⟨h₁, h₂, i, h₃⟩, ⟨h₁', h₂', i', h₃'⟩, hlt⟩ := h
    obtain ⟨hb, e⟩ := key _ h₁ h₂ i (hj h₃)
    obtain ⟨_, e'⟩ := key _ h₁' h₂' i' (hj h₃')
    exact absurd (congrArg Fin.val ((number X).injective (e.trans e'.symm))) hlt.ne
  · have key : ∀ t : Input X, t = .inl c → ∃ h : some (position t) = some c,
        (colour t).isHecke = false ∧ (colour t).cluster = ⊥ ∧ Function.Bijective fun i =>
          (Fin.cast (by rw [Option.some_injective _ h]) (label t i) : (X.colour c).Label) := by
      rintro _ rfl
      exact ⟨rfl, rfl, hX c, Function.bijective_id⟩
    have key' : ∀ t : Input X, some (position t) = some c → (colour t).isHecke = false →
        t = .inl c := by
      rintro (b | l) h h'
      exacts [congrArg _ (Option.some_injective _ h), absurd h'.symm Bool.false_ne_true]
    obtain ⟨h, h₁, h₂, h₃⟩ := key _ ((number X).apply_symm_apply (.inl c))
    exact ⟨(number X).symm (.inl c), h, h₁, h₂, h₃, fun a' h h' =>
      (number X).eq_symm_apply.2 (key' _ h h')⟩

end SatakeTheory
