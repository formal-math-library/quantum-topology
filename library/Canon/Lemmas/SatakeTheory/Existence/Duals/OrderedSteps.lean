import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedSteps
import Canon.Lemmas.SatakeTheory.Existence.StepMaps

/-!
# Steps joined in the order of their positions

Every operation from steps to a colour of Hecke kind chooses some of them, renumbers them and joins
them at labels of the colour in the order of their positions.  Such an operation is known from these
labels, and its first or last step may be attached to the others.

## Main definitions and results

* `SatakeTheory.IsOrdered f φ`: the steps go to the labels `φ` in order.
* `SatakeTheory.exists_select_isOrdered`: every operation is of this form on some of the steps.
* `SatakeTheory.IsOrdered.attachStep`: the first or the last step attached to the others.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {c : FactorisationColour.{w}} {m p : ℕ}

/-- The steps go to the labels `φ` of the output, in the order of their positions. -/
def IsOrdered (f : steps.{w} p ⟶ single c) (φ : Fin p → c.Label) : Prop :=
  (∀ a : Fin p, Sends f a (0 : Fin 1) (0 : Fin 1) (φ a)) ∧ FollowsRank f fun a : Fin p => a

theorem isOrdered_word {φ : Fin p → HeckeLabel (single c)} (hφ : Function.Surjective φ) :
    IsOrdered (word φ hφ 1) fun a => (φ a).2 :=
  ⟨fun _ => ⟨congrArg some (Subsingleton.elim (α := Fin 1) _ _), rfl⟩, fun _ _ _ _ h => h.2.2⟩

/-- Steps can go to all labels in order. -/
theorem exists_isOrdered (hc : c.isHecke = true) {φ : Fin p → c.Label}
    (hφ : Function.Surjective φ) : ∃ f : steps.{w} p ⟶ single c, IsOrdered f φ :=
  ⟨_, isOrdered_word (φ := fun a => ⟨⟨(0 : Fin 1), hc⟩, φ a⟩) fun ⟨⟨b, _⟩, i⟩ => by
    obtain ⟨a, rfl⟩ := hφ i
    obtain rfl := Subsingleton.elim (α := Fin 1) 0 b
    exact ⟨a, rfl⟩⟩

/-- **Every operation joins some of the steps in order.** -/
theorem exists_select_isOrdered (hc : c.isHecke = true) (f : steps.{w} p ⟶ single c) :
    ∃ (m : ℕ) (g : Fin m ↪ Fin p) (φ : Fin m → c.Label) (f' : steps m ⟶ single c),
      Function.Surjective φ ∧ IsOrdered f' φ ∧ selectSteps g ≫ f' = f := by
  obtain ⟨m, g, φ, hφ, o, rfl⟩ := exists_select_word f
  obtain ⟨φ, rfl⟩ : ∃ φ', φ = φ' ∘ o := ⟨φ ∘ o.symm, by simp [Function.comp_assoc]⟩
  have hφ' := hφ.of_comp
  refine ⟨m, o.symm.toEmbedding.trans g, fun a => (φ a).2, word φ hφ' 1, fun i => ?_,
    isOrdered_word hφ', ?_⟩
  · obtain ⟨a, ha⟩ := hφ' ⟨⟨(0 : Fin 1), hc⟩, i⟩
    have key : ∀ x : HeckeLabel (single c), x = ⟨⟨(0 : Fin 1), hc⟩, i⟩ → (x.2 : c.Label) = i := by
      rintro _ rfl
      rfl
    exact ⟨a, key _ ha⟩
  · rw [← selectSteps_comp, Category.assoc]
    exact congrArg (selectSteps g ≫ ·) (selectSteps_word o.symm φ hφ' 1)

/-- Operations with the same labels in order are equal. -/
theorem IsOrdered.eq {f f' : steps.{w} p ⟶ single c} {φ : Fin p → c.Label} (hf : IsOrdered f φ)
    (hf' : IsOrdered f' φ) : f = f' :=
  hom_ext_of_sends (fun (a : Fin p) i => ⟨(0 : Fin 1), φ a, Subsingleton.elim (α := Fin 1) 0 i ▸
    ⟨hf.1 a, hf'.1 a⟩⟩) _ hf.2 hf'.2

/-- The labels and the rank of the chosen steps. -/
theorem IsOrdered.select {f : steps.{w} m ⟶ single c} {φ : Fin p → c.Label} {g : Fin m ↪o Fin p}
    (hf : IsOrdered f (φ ∘ g)) :
    (∀ b : Fin m, Sends (selectSteps g.toEmbedding ≫ f) (g b) (0 : Fin 1) (0 : Fin 1) (φ (g b))) ∧
      FollowsRank (selectSteps g.toEmbedding ≫ f) fun a : Fin p => a := by
  refine ⟨fun b => Sends.comp (b := b) (j := (0 : Fin 1)) ⟨selectSteps_index _ b, rfl⟩ (hf.1 b), ?_⟩
  refine (followsRank_of_injective (fun a a' b h h' => ?_) _).comp hf.2 fun a a' b b' h h' hlt => ?_
  · exact (eq_of_selectSteps_index.{w} h).symm.trans (eq_of_selectSteps_index.{w} h')
  · obtain rfl := eq_of_selectSteps_index.{w} h
    obtain rfl := eq_of_selectSteps_index.{w} h'
    exact g.strictMono hlt

/-- **A step before or after all others is attached to them.** -/
theorem IsOrdered.attachStep {hc : c.isHecke = true} {o : Equiv.Perm (Fin 2)}
    {f : steps.{w} m ⟶ single c} {φ : Fin p → c.Label} {g : Fin m ↪o Fin p}
    (hf : IsOrdered f (φ ∘ g)) {x : Fin p} (hx : ∀ a, a = x ∨ ∃ b, g b = a)
    (ho : ∀ b, (o 1 < o 0 → g b < x) ∧ (o 0 < o 1 → x < g b)) {k : steps p ⟶ addStep (single c)}
    (hk : k ≫ forgetStep (single c) = selectSteps g.toEmbedding ≫ f)
    (hk' : k ≫ addedStep (single c) = positionMap (steps p) x) :
    IsOrdered (k ≫ SatakeTheory.attachStep hc (φ x) o) φ := by
  obtain ⟨h₁, h₂⟩ := hf.select
  refine ⟨fun a => ?_, .attachStep hc (φ x) o (hk ▸ h₂) (hk' ▸ followsRank_of_injective ?_ _) ?_⟩
  · obtain rfl | ⟨b, rfl⟩ := hx a
    · exact .attachStep hc (φ a) o (hk' ▸ index_positionMap.2 rfl)
    · exact .attachStep_of_forgetStep hc (φ x) o (hk ▸ h₁ b)
  · exact fun _ _ _ h h' => (index_positionMap.1 h).trans (index_positionMap.1 h').symm
  · intro a a' h h'
    rw [hk] at h
    rw [hk'] at h'
    obtain ⟨b, hb, -⟩ := exists_of_comp_eq_some h
    rw [← eq_of_selectSteps_index.{w} hb, index_positionMap.1 h']
    exact ho b

end SatakeTheory
