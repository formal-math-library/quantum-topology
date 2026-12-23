import Canon.Lemmas.SatakeTheory.Existence.JoinOperations

/-!
# Maps of steps with one label

A map between tuples of steps with one label is a map of positions that reaches every output, with
an order of the inputs of each output.  So a map to one step is a convolution of some steps in some
order, and it is the convolution of its first step with the convolution of the others.

## Main definitions and results

* `SatakeTheory.singleStep i`: one step alone.
* `SatakeTheory.Precedes f a a'`: two inputs of one output in their order.
* `SatakeTheory.stepsHom_ext`: maps of steps are known from positions and orders.
* `SatakeTheory.regroup`: inputs distributed to new outputs in a given order.
* `SatakeTheory.exists_first_step`: the first step of a convolution.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap all surjective_all joinFirst joinLast
  surjective_joinFirst surjective_joinLast)

noncomputable section

namespace SatakeTheory

variable {p q r : ℕ}

/-- One step alone. -/
abbrev singleStep (i : Fin p) : steps.{w} p ⟶ steps 1 :=
  selectSteps ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The output of an input, if there is one. -/
abbrev output (f : steps.{w} p ⟶ steps q) (a : Fin p) : Option (Fin q) :=
  f.index a

/-- Two inputs of one output in their order. -/
def Precedes (f : steps.{w} p ⟶ steps q) (a a' : Fin p) : Prop :=
  ∃ b : Fin q, f.before b (0 : Fin 1) a a'

variable {f : steps.{w} p ⟶ steps q} {g : steps.{w} q ⟶ steps r}

theorem output_of_before {b : Fin q} {j : Fin 1} {a a' : Fin p} (h : f.before b j a a') :
    output f a = some b ∧ output f a' = some b :=
  ⟨(f.meets_of_before b j a a' h).1.2.choose, (f.meets_of_before b j a a' h).2.2.choose⟩

/-- Every output has an input. -/
theorem exists_output (f : steps.{w} p ⟶ steps q) (b : Fin q) : ∃ a, output f a = some b :=
  (f.exists_eq_label b rfl (0 : Fin 1)).imp fun _ h => h.choose

theorem Precedes.trans {a a' a'' : Fin p} (h : Precedes f a a') (h' : Precedes f a' a'') :
    Precedes f a a'' := by
  obtain ⟨b, h⟩ := h
  obtain ⟨b', h'⟩ := h'
  obtain rfl := Option.some_injective _ ((output_of_before h).2.symm.trans (output_of_before h').1)
  exact ⟨b, f.before_trans b _ _ _ _ h h'⟩

theorem Precedes.irrefl (a : Fin p) : ¬ Precedes f a a :=
  fun ⟨b, h⟩ => Hom.before_irrefl f b _ a h

/-- Of two inputs of one output one precedes the other. -/
theorem precedes_or {a a' : Fin p} {b : Fin q} (h : output f a = some b)
    (h' : output f a' = some b) (hne : a ≠ a') : Precedes f a a' ∨ Precedes f a' a :=
  (f.before_total b (0 : Fin 1) a a' ⟨rfl, h, (0 : Fin 1), trivial⟩
    ⟨rfl, h', (0 : Fin 1), trivial⟩ hne).imp (fun h => ⟨b, h⟩) fun h => ⟨b, h⟩

/-- **Maps of steps are known from positions and orders.** -/
theorem stepsHom_ext {f f' : steps.{w} p ⟶ steps q} (h : ∀ a, output f a = output f' a)
    (h' : ∀ a a', Precedes f a a' ↔ Precedes f' a a') : f = f' := by
  have key : ∀ {f f' : steps.{w} p ⟶ steps q}, (∀ a, output f a = output f' a) →
      (∀ a a', Precedes f a a' → Precedes f' a a') → ∀ b j a a', f.before b j a a' →
        f'.before b j a a' := fun {f f'} h h' b j a a' hb => by
    obtain rfl : (0 : Fin 1) = j := Subsingleton.elim _ _
    obtain ⟨b', hb'⟩ := h' a a' ⟨b, hb⟩
    obtain rfl := Option.some_injective _
      ((output_of_before hb').1.symm.trans ((h a).symm.trans (output_of_before hb).1))
    exact hb'
  exact Hom.ext_of (funext h) (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
    fun b j a a' => ⟨key h (fun a a' => (h' a a').1) b j a a',
      key (fun a => (h a).symm) (fun a a' => (h' a a').2) b j a a'⟩

theorem output_comp (f : steps.{w} p ⟶ steps q) (g : steps.{w} q ⟶ steps r) (a : Fin p) :
    output (f ≫ g) a = (output f a).bind (output g) :=
  rfl

/-- In a composite inputs over different positions are ordered as these, those over one position
as there. -/
theorem precedes_comp {a a' : Fin p} : Precedes (f ≫ g) a a' ↔
    (Precedes f a a' ∧ output (f ≫ g) a ≠ none) ∨
      ∃ b b', output f a = some b ∧ output f a' = some b' ∧ Precedes g b b' := by
  constructor
  · rintro ⟨c, -, -, ⟨b, hc, i, ha, ha', -, h⟩ | ⟨b, b', ha, ha', h⟩⟩
    · obtain rfl : (0 : Fin 1) = i := Subsingleton.elim _ _
      exact Or.inl ⟨⟨b, h⟩, fun h => Option.some_ne_none _ ((comp_eq_some ha hc).symm.trans h)⟩
    · exact Or.inr ⟨b, b', ha, ha', c, h⟩
  · have hm : ∀ {x b c}, output f x = some b → output g b = some c →
        Meets (f.index ≫ g.index) (compLabel f g) c (0 : Fin 1) x := fun {x b c} h h' =>
      (meets_comp_iff f g).2 ⟨rfl, b, h, h', (0 : Fin 1), trivial⟩
    rintro (⟨⟨b, h⟩, hn⟩ | ⟨b, b', ha, ha', c, h⟩)
    · obtain ⟨ha, ha'⟩ := output_of_before h
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hn
      obtain ⟨b', hb', hc'⟩ := exists_of_comp_eq_some hc
      obtain rfl := Option.some_injective _ (ha.symm.trans hb')
      exact ⟨c, hm ha hc', hm ha' hc', Or.inl ⟨b, hc', (0 : Fin 1), ha, ha', trivial, h⟩⟩
    · exact ⟨c, hm ha (output_of_before h).1, hm ha' (output_of_before h).2,
        Or.inr ⟨b, b', ha, ha', h⟩⟩

/-- Inputs of one position are ordered there. -/
theorem precedes_comp_of_eq {a a' : Fin p} {b : Fin q} (h : output f a = some b)
    (h' : output f a' = some b) (hb : output g b ≠ none) :
    Precedes (f ≫ g) a a' ↔ Precedes f a a' := by
  rw [precedes_comp]
  refine ⟨fun hp => hp.elim And.left fun ⟨c, c', hc, hc', hcc⟩ => ?_, fun hp => Or.inl ⟨hp, ?_⟩⟩
  · obtain rfl := Option.some_injective _ (h.symm.trans hc)
    obtain rfl := Option.some_injective _ (h'.symm.trans hc')
    exact (Precedes.irrefl _ hcc).elim
  · rwa [output_comp, h, Option.bind_some]

/-- Inputs of different positions are ordered as these. -/
theorem precedes_comp_of_ne {a a' : Fin p} {b b' : Fin q} (h : output f a = some b)
    (h' : output f a' = some b') (hne : b ≠ b') : Precedes (f ≫ g) a a' ↔ Precedes g b b' := by
  rw [precedes_comp]
  refine ⟨fun hp => hp.elim (fun ⟨⟨c, hc⟩, _⟩ => ?_) fun ⟨c, c', hc, hc', hcc⟩ => ?_,
    fun hp => Or.inr ⟨b, b', h, h', hp⟩⟩
  · exact absurd (Option.some_injective _ (h.symm.trans ((output_of_before hc).1.trans
      ((output_of_before hc).2.symm.trans h')))) hne
  · rwa [Option.some_injective _ (h.symm.trans hc), Option.some_injective _ (h'.symm.trans hc')]

/-- **Inputs distributed to new outputs** in a given order. -/
def regroup (f : steps.{w} p ⟶ steps q) (s : Fin p → Option (Fin r)) (hs : ∀ c, ∃ a, s a = some c)
    (hf : ∀ a a' c, s a = some c → s a' = some c →
      ∃ b, output f a = some b ∧ output f a' = some b) : steps.{w} p ⟶ steps r where
  index := s
  label _ _ _ i := i
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j := (hs b).imp fun _ h => ⟨h, j, rfl, rfl⟩
  before b _ a a' := s a = some b ∧ s a' = some b ∧ Precedes f a a'
  before_congr _ _ _ _ := rfl
  meets_of_before _ j _ _ h := ⟨⟨rfl, h.1, j, trivial⟩, rfl, h.2.1, j, trivial⟩
  acyclic a h := by
    suffices ∀ x y : Fin p, Relation.TransGen (fun a a' : Fin p => ∃ (b : Fin r) (_ : Fin 1),
        s a = some b ∧ s a' = some b ∧ Precedes f a a') x y → Precedes f x y from
      Precedes.irrefl a (this a a h)
    intro x y h
    induction h with
    | single h => obtain ⟨_, _, -, -, h⟩ := h; exact h
    | tail _ h ih => obtain ⟨_, _, -, -, h⟩ := h; exact ih.trans h
  before_trans _ _ _ _ _ h h' := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩
  before_total b _ (a a' : Fin p) h h' hne := by
    obtain ⟨-, ha, -⟩ := h
    obtain ⟨-, ha', -⟩ := h'
    obtain ⟨c, hc, hc'⟩ := hf a a' b ha ha'
    exact (precedes_or hc hc' hne).imp (fun h => ⟨ha, ha', h⟩) fun h => ⟨ha', ha, h⟩

theorem output_selectSteps {g : Fin q ↪ Fin p} {a : Fin p} {b : Fin q} :
    output (selectSteps.{w} g) a = some b ↔ g b = a := by
  change (if h : ∃ b, g b = a then some h.choose else none) = some b ↔ _
  constructor
  · intro h
    split_ifs at h with h'
    exact Option.some_injective _ h ▸ h'.choose_spec
  · rintro rfl
    have h' : ∃ b', g b' = g b := ⟨b, rfl⟩
    rw [dif_pos h', g.injective h'.choose_spec]

theorem not_precedes_selectSteps {g : Fin q ↪ Fin p} {a a' : Fin p} :
    ¬ Precedes (selectSteps.{w} g) a a' :=
  fun ⟨_, h⟩ => h

theorem precedes_stepsMap {s : Fin p →o Fin q} {hs : Function.Surjective s} {a a' : Fin p} :
    Precedes (stepsMap.{w} s hs) a a' ↔ s a = s a' ∧ a < a' :=
  ⟨fun ⟨_, h, h', hlt⟩ => ⟨h.trans h'.symm, hlt⟩, fun h => ⟨s a, rfl, h.1.symm, h.2⟩⟩

/-- Steps chosen twice. -/
theorem selectSteps_comp (g : Fin q ↪ Fin p) (h : Fin r ↪ Fin q) :
    selectSteps.{w} g ≫ selectSteps h = selectSteps (h.trans g) := by
  refine stepsHom_ext (fun a => Option.ext fun c => ?_) fun a a' =>
    iff_of_false (fun ha => ?_) not_precedes_selectSteps
  · rw [output_comp, Option.bind_eq_some_iff, output_selectSteps]
    simp only [output_selectSteps]
    exact ⟨fun ⟨b, hb, hc⟩ => by rw [← hb, ← hc]; rfl, fun ha => ⟨h c, ha, rfl⟩⟩
  · obtain ⟨h, -⟩ | ⟨_, _, -, -, h⟩ := precedes_comp.1 ha
    exacts [not_precedes_selectSteps h, not_precedes_selectSteps h]

theorem precedes_regroup {f : steps.{w} p ⟶ steps q} {s : Fin p → Option (Fin r)}
    {hs : ∀ c, ∃ a, s a = some c} {hf : ∀ a a' c, s a = some c → s a' = some c →
      ∃ b, output f a = some b ∧ output f a' = some b} {a a' : Fin p} {c : Fin r}
    (h : s a = some c) (h' : s a' = some c) : Precedes (regroup f s hs hf) a a' ↔ Precedes f a a' :=
  ⟨fun ⟨_, h⟩ => h.2.2, fun hp => ⟨c, h, h', hp⟩⟩

/-- A step precedes others only where both have one output. -/
theorem Precedes.exists_output {a a' : Fin p} (h : Precedes f a a') :
    ∃ b, output f a = some b ∧ output f a' = some b :=
  h.imp fun _ => output_of_before

/-- Maps of steps with the same outputs, which agree after a map that forgets no output, agree. -/
theorem eq_of_comp_eq {f f' : steps.{w} p ⟶ steps q} {g : steps.{w} q ⟶ steps r}
    (h : ∀ a, output f a = output f' a) (hg : ∀ b, output g b ≠ none) (e : f ≫ g = f' ≫ g) :
    f = f' := by
  refine stepsHom_ext h fun a a' => ⟨fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨b, hb, hb'⟩ := ha.exists_output
    rwa [← precedes_comp_of_eq ((h a).symm.trans hb) ((h a').symm.trans hb') (hg b), ← e,
      precedes_comp_of_eq hb hb' (hg b)]
  · obtain ⟨b, hb, hb'⟩ := ha.exists_output
    rwa [← precedes_comp_of_eq ((h a).trans hb) ((h a').trans hb') (hg b), e,
      precedes_comp_of_eq hb hb' (hg b)]

/-- One of the chosen steps. -/
theorem selectSteps_singleStep (g : Fin q ↪ Fin p) (i : Fin q) :
    selectSteps.{w} g ≫ singleStep i = singleStep (g i) :=
  selectSteps_comp g _

/-- Orders that are contained in one another agree. -/
theorem stepsHom_ext_of_imp {f f' : steps.{w} p ⟶ steps q} (h : ∀ a, output f a = output f' a)
    (h' : ∀ a a', Precedes f a a' → Precedes f' a a') : f = f' := by
  refine stepsHom_ext h fun a a' => ⟨h' a a', fun ha => ?_⟩
  obtain ⟨b, hb, hb'⟩ := ha.exists_output
  refine (precedes_or ((h a).trans hb) ((h a').trans hb') ?_).resolve_right fun h'' =>
    Precedes.irrefl _ (ha.trans (h' _ _ h''))
  rintro rfl
  exact Precedes.irrefl _ ha

/-- The convolution of two steps. -/
abbrev convolvePair : steps.{w} 2 ⟶ steps 1 :=
  stepsMap (all 2) (surjective_all 1)

/-- A map with one input is that input alone. -/
theorem eq_singleStep {g : steps.{w} p ⟶ steps 1} {i : Fin p}
    (h : ∀ a, output g a = some 0 ↔ a = i) : g = singleStep i := by
  refine stepsHom_ext_of_imp (fun a => Option.ext fun c => ?_) fun a a' ha => ?_
  · obtain rfl := Subsingleton.elim 0 c
    rw [h, output_selectSteps]
    exact eq_comm
  · obtain ⟨b, hb, hb'⟩ := ha.exists_output
    obtain rfl := Subsingleton.elim 0 b
    rw [(h a).1 hb, (h a').1 hb'] at ha
    exact (Precedes.irrefl _ ha).elim

/-- One step has no others. -/
theorem comp_singleStep_zero (g : steps.{w} p ⟶ steps 1) : g ≫ singleStep 0 = g := by
  rw [← eq_singleStep (g := 𝟙 (steps 1)) fun _ => ⟨fun _ => Subsingleton.elim _ _,
    fun _ => congrArg some (Subsingleton.elim _ _)⟩, Category.comp_id]

/-- **The first step of a convolution**: a map to one step is one step alone, or the convolution of
one step with others. -/
theorem exists_first_step (g : steps.{w} p ⟶ steps 1) : ∃ i, g = singleStep i ∨
    ∃ θ : steps.{w} p ⟶ steps 2, θ ≫ singleStep 0 = singleStep i ∧ θ ≫ convolvePair = g := by
  have : IsTrans (Fin p) (Precedes g) := ⟨fun _ _ _ => Precedes.trans⟩
  have : Std.Irrefl (Precedes g) := ⟨Precedes.irrefl⟩
  obtain ⟨i, hi, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl (Precedes g)).has_min
    {a | output g a = some 0} (exists_output g 0)
  have hlt : ∀ a, output g a = some 0 → a ≠ i → Precedes g i a := fun a ha hne =>
    (precedes_or hi ha hne.symm).resolve_right (hmin a ha)
  refine ⟨i, ?_⟩
  by_cases hex : ∃ a, output g a = some 0 ∧ a ≠ i
  · right
    obtain ⟨a₁, ha₁, hne⟩ := hex
    let s : Fin p → Option (Fin 2) := fun a => if a = i then some 0 else (output g a).map fun _ => 1
    have hs₀ : ∀ a, s a = some 0 ↔ a = i := fun a => by
      by_cases h : a = i
      · simp [s, h]
      · simp [s, h]
    have hs₁ : ∀ a, s a = some 1 ↔ a ≠ i ∧ output g a = some 0 := fun a => by
      by_cases h : a = i
      · simp [s, h]
      · rcases hg : output g a with _ | b
        · simp [s, h, hg]
        · obtain rfl := Subsingleton.elim 0 b
          simp [s, h, hg]
    have hsg : ∀ a c, s a = some c → output g a = some 0 := fun a => Fin.forall_fin_two.2
      ⟨fun h => (hs₀ a).1 h ▸ hi, fun h => ((hs₁ a).1 h).2⟩
    refine ⟨regroup g s (Fin.forall_fin_two.2 ⟨⟨i, (hs₀ i).2 rfl⟩, a₁, (hs₁ a₁).2 ⟨hne, ha₁⟩⟩)
      fun a a' c h h' => ⟨0, hsg a c h, hsg a' c h'⟩, eq_singleStep fun a => ?_,
        stepsHom_ext_of_imp (fun a => Option.ext fun c => ?_) fun a a' ha => ?_⟩
    · rw [output_comp, Option.bind_eq_some_iff]
      simp only [output_selectSteps]
      exact ⟨fun ⟨b, hb, hb'⟩ => (hs₀ a).1 (hb.trans (congrArg some hb'.symm)),
        fun h => ⟨0, (hs₀ a).2 h, rfl⟩⟩
    · obtain rfl := Subsingleton.elim 0 c
      rw [output_comp, Option.bind_eq_some_iff]
      refine ⟨fun ⟨b, hb, _⟩ => hsg a b hb, fun h => ?_⟩
      by_cases hai : a = i
      · exact ⟨0, (hs₀ a).2 hai, rfl⟩
      · exact ⟨1, (hs₁ a).2 ⟨hai, h⟩, rfl⟩
    · obtain ⟨⟨_, h⟩, -⟩ | ⟨b, b', hb, hb', h⟩ := precedes_comp.1 ha
      · exact h.2.2
      · have hlt' := (precedes_stepsMap.1 h).2
        obtain rfl : b = 0 := by omega
        obtain rfl : b' = 1 := by omega
        obtain rfl := (hs₀ a).1 hb
        exact hlt a' ((hs₁ a').1 hb').2 ((hs₁ a').1 hb').1
  · left
    exact eq_singleStep fun a => ⟨fun ha => by_contra fun h => hex ⟨a, ha, h⟩, fun h => h ▸ hi⟩

theorem output_comp_singleStep {θ : steps.{w} p ⟶ steps q} {b : Fin q} {a : Fin p} :
    output (θ ≫ singleStep b) a = some 0 ↔ output θ a = some b := by
  rw [output_comp, Option.bind_eq_some_iff]
  simp only [output_selectSteps]
  exact ⟨fun ⟨c, hc, hb⟩ => hc.trans (congrArg some hb.symm), fun h => ⟨b, h, rfl⟩⟩

/-- The second input of a pair of steps is any input but the first. -/
theorem output_eq_one_iff {θ : steps.{w} p ⟶ steps 2} {a : Fin p} :
    output θ a = some 1 ↔ output (θ ≫ convolvePair) a = some 0 ∧ output θ a ≠ some 0 := by
  rw [output_comp, Option.bind_eq_some_iff]
  refine ⟨fun h => ⟨⟨1, h, rfl⟩, by simp [h]⟩, fun ⟨⟨b, hb, _⟩, h⟩ => ?_⟩
  rw [hb] at h ⊢
  exact congrArg some (Fin.eq_one_of_ne_zero b fun h' => h (congrArg some h'))

/-- **The first step of a convolution is known from it**, and so are the others. -/
theorem eq_of_first_step {θ θ' : steps.{w} p ⟶ steps 2} {i i' : Fin p}
    (h : θ ≫ singleStep 0 = singleStep i) (h' : θ' ≫ singleStep 0 = singleStep i')
    (e : θ ≫ convolvePair = θ' ≫ convolvePair) : θ = θ' := by
  have key : ∀ {θ : steps.{w} p ⟶ steps 2} {i : Fin p}, θ ≫ singleStep 0 = singleStep i →
      ∀ a, output θ a = some 0 ↔ a = i := fun {θ i} h a => by
    rw [← output_comp_singleStep, h, output_selectSteps]
    exact eq_comm
  have hlt : ∀ {θ : steps.{w} p ⟶ steps 2} {i a : Fin p}, θ ≫ singleStep 0 = singleStep i →
      output (θ ≫ convolvePair) a = some 0 → a ≠ i → Precedes (θ ≫ convolvePair) i a :=
    fun {θ i a} h ha hne => (precedes_comp_of_ne ((key h i).2 rfl)
      (output_eq_one_iff.2 ⟨ha, fun h' => hne ((key h a).1 h')⟩) (by decide)).2
        (precedes_stepsMap.2 ⟨rfl, by decide⟩)
  have hout : ∀ {θ : steps.{w} p ⟶ steps 2} {i : Fin p}, θ ≫ singleStep 0 = singleStep i →
      output (θ ≫ convolvePair) i = some 0 := fun {θ i} h => by
    rw [output_comp, (key h i).2 rfl]
    rfl
  obtain rfl : i = i' := by
    by_contra hne
    exact Precedes.irrefl _ ((hlt h (e ▸ hout h') (Ne.symm hne)).trans
      (e ▸ hlt h' (e ▸ hout h) hne))
  refine eq_of_comp_eq (fun a => Option.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    (fun b => Option.some_ne_none _) e
  · exact (key h a).trans (key h' a).symm
  · rw [output_eq_one_iff, output_eq_one_iff, e]
    exact and_congr_right fun _ => not_congr ((key h a).trans (key h' a).symm)

/-- **Three steps**: a pair whose first member is the convolution of a pair. -/
theorem exists_three_steps {θ θ' : steps.{w} p ⟶ steps 2}
    (h : θ ≫ singleStep 0 = θ' ≫ convolvePair) : ∃ τ : steps.{w} p ⟶ steps 3,
      τ ≫ stepsMap joinFirst surjective_joinFirst = θ ∧ τ ≫ selectSteps Fin.castSuccEmb = θ' := by
  have hθ : ∀ a, output θ a = some 0 ↔ ∃ b, output θ' a = some b := fun a => by
    rw [← output_comp_singleStep, h, output_comp, Option.bind_eq_some_iff]
    exact exists_congr fun b => and_iff_left rfl
  have hp : ∀ {a a'}, output θ a = some 0 → output θ a' = some 0 →
      (Precedes θ a a' ↔ Precedes (θ' ≫ convolvePair) a a') := fun {a a'} ha ha' => by
    rw [← h, precedes_comp_of_eq ha ha' fun h =>
      Option.some_ne_none _ ((output_selectSteps (b := (0 : Fin 1)).2 rfl).symm.trans h)]
  let s : Fin p → Option (Fin 3) := fun a =>
    (output θ' a).elim ((output θ a).map fun _ => 2) fun b => some b.castSucc
  have hne : ∀ b : Fin 2, (2 : Fin 3) ≠ b.castSucc := by decide
  have hs₀ : ∀ a b, s a = some b.castSucc ↔ output θ' a = some b := fun a b => by
    rcases hb : output θ' a with _ | b'
    · rcases hb' : output θ a with _ | b' <;> simp [s, hb, hb', hne]
    · simp [s, hb]
  have hs₂ : ∀ a, s a = some 2 ↔ output θ a = some 1 := fun a => by
    rcases hb : output θ' a with _ | b'
    · rcases hb' : output θ a with _ | b'
      · simp [s, hb, hb']
      · have : b' ≠ 0 := fun h' => by simpa [hb] using (hθ a).1 (hb'.trans (congrArg some h'))
        simp [s, hb, hb', Fin.eq_one_of_ne_zero b' this]
    · simp [s, hb, (hθ a).2 ⟨b', hb⟩, (hne _).symm]
  have cases : ∀ c : Fin 3, c = 2 ∨ ∃ b : Fin 2, c = b.castSucc := by decide
  refine ⟨regroup θ s (fun c => ?_) fun a a' c hc hc' => ?_,
    stepsHom_ext_of_imp (fun a => Option.ext fun c => ?_) fun a a' ha => ?_,
    stepsHom_ext_of_imp (fun a => Option.ext fun c => ?_) fun a a' ha => ?_⟩
  · obtain rfl | ⟨b, rfl⟩ := cases c
    · exact (exists_output θ 1).imp fun a ha => (hs₂ a).2 ha
    · exact (exists_output θ' b).imp fun a ha => (hs₀ a b).2 ha
  · obtain rfl | ⟨b, rfl⟩ := cases c
    · exact ⟨1, (hs₂ a).1 hc, (hs₂ a').1 hc'⟩
    · exact ⟨0, (hθ a).2 ⟨b, (hs₀ a b).1 hc⟩, (hθ a').2 ⟨b, (hs₀ a' b).1 hc'⟩⟩
  · rw [output_comp, Option.bind_eq_some_iff]
    refine ⟨fun ⟨b, hb, hc⟩ => ?_, fun hc => ?_⟩
    · obtain rfl := Option.some_injective _ hc
      obtain rfl | ⟨b, rfl⟩ := cases b
      · exact (hs₂ a).1 hb
      · exact ((hθ a).2 ⟨b, (hs₀ a b).1 hb⟩).trans
          (congrArg some ((by decide : ∀ b : Fin 2, 0 = joinFirst b.castSucc) b))
    · obtain rfl | h' := eq_or_ne c 0
      · obtain ⟨b, hb⟩ := (hθ a).1 hc
        exact ⟨b.castSucc, (hs₀ a b).2 hb,
          congrArg some ((by decide : ∀ b : Fin 2, joinFirst b.castSucc = 0) b)⟩
      · obtain rfl := Fin.eq_one_of_ne_zero c h'
        exact ⟨2, (hs₂ a).2 hc, rfl⟩
  · obtain ⟨⟨_, h⟩, -⟩ | ⟨b, b', hb, hb', hlt⟩ := precedes_comp.1 ha
    · exact h.2.2
    · obtain ⟨h₁, h₂⟩ := precedes_stepsMap.1 hlt
      obtain ⟨rfl, rfl⟩ := (by decide : ∀ b b' : Fin 3, joinFirst b = joinFirst b' → b < b' →
        b = (0 : Fin 2).castSucc ∧ b' = (1 : Fin 2).castSucc) b b' h₁ h₂
      have hc := (hs₀ a 0).1 hb
      have hc' := (hs₀ a' 1).1 hb'
      exact (hp ((hθ a).2 ⟨0, hc⟩) ((hθ a').2 ⟨1, hc'⟩)).2 ((precedes_comp_of_ne hc hc'
        (by decide)).2 (precedes_stepsMap.2 ⟨rfl, by decide⟩))
  · rw [output_comp, Option.bind_eq_some_iff, ← hs₀]
    simp only [output_selectSteps]
    exact ⟨fun ⟨b, hb, hc⟩ => hb.trans (congrArg some hc.symm), fun hc => ⟨_, hc, rfl⟩⟩
  · obtain ⟨⟨c, h₁, h₂, hlt⟩, hn⟩ | ⟨_, _, -, -, h⟩ := precedes_comp.1 ha
    · obtain rfl | ⟨b, rfl⟩ := cases c
      · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hn
        obtain ⟨b, hb, hc⟩ := exists_of_comp_eq_some hc
        exact (hne c ((Option.some_injective _ (h₁.symm.trans hb)).trans
          (output_selectSteps.1 hc).symm)).elim
      · have hc := (hs₀ a b).1 h₁
        have hc' := (hs₀ a' b).1 h₂
        exact (precedes_comp_of_eq hc hc' (Option.some_ne_none _)).1
          ((hp ((hθ a).2 ⟨b, hc⟩) ((hθ a').2 ⟨b, hc'⟩)).1 hlt)
    · exact (not_precedes_selectSteps h).elim

/-- Three steps bracketed to the left: the last one is alone. -/
theorem joinFirst_singleStep_one :
    stepsMap.{w} joinFirst surjective_joinFirst ≫ singleStep 1 = singleStep 2 :=
  eq_singleStep fun a => output_comp_singleStep.trans (Option.some_inj.trans
    ((by decide : ∀ a, joinFirst a = 1 ↔ a = 2) a))

/-- Three steps bracketed to the right: the first one is alone. -/
theorem joinLast_singleStep_zero :
    stepsMap.{w} joinLast surjective_joinLast ≫ singleStep 0 = singleStep 0 :=
  eq_singleStep fun a => output_comp_singleStep.trans (Option.some_inj.trans
    ((by decide : ∀ a, joinLast a = 0 ↔ a = 0) a))

/-- Two of three steps that are joined, read on these two alone. -/
theorem stepsMap_singleStep_eq {s : Fin 3 →o Fin 2} {hs : Function.Surjective s} {b : Fin 2}
    {g : Fin 2 ↪ Fin 3} (h : ∀ a, s a = b ↔ ∃ i, g i = a)
    (hg : ∀ i i', g i < g i' → i < i') :
    stepsMap.{w} s hs ≫ singleStep b = selectSteps g ≫ convolvePair := by
  refine stepsHom_ext_of_imp (fun a => Option.ext fun c => ?_) fun a a' ha => ?_
  · obtain rfl := Subsingleton.elim 0 c
    rw [output_comp_singleStep, output_comp, Option.bind_eq_some_iff]
    simp only [output_selectSteps]
    exact (Option.some_inj.trans (h a)).trans (exists_congr fun i => (and_iff_left rfl).symm)
  · obtain ⟨h₁, hn⟩ | ⟨_, _, -, -, h'⟩ := precedes_comp.1 ha
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hn
      obtain rfl := Subsingleton.elim 0 c
      obtain ⟨he, hlt⟩ := precedes_stepsMap.1 h₁
      have hb := Option.some_injective _ (output_comp_singleStep.1 hc)
      obtain ⟨i, rfl⟩ := (h a).1 hb
      obtain ⟨i', rfl⟩ := (h a').1 (he.symm.trans hb)
      exact precedes_comp.2 (Or.inr ⟨i, i', output_selectSteps.2 rfl, output_selectSteps.2 rfl,
        precedes_stepsMap.2 ⟨rfl, hg i i' hlt⟩⟩)
    · exact (not_precedes_selectSteps h').elim

/-- Three steps bracketed to the left: the first two are joined. -/
theorem joinFirst_singleStep_zero : stepsMap.{w} joinFirst surjective_joinFirst ≫ singleStep 0 =
    selectSteps Fin.castSuccEmb ≫ convolvePair :=
  stepsMap_singleStep_eq (by decide) fun _ _ h => h

/-- Three steps bracketed to the right: the last two are joined. -/
theorem joinLast_singleStep_one : stepsMap.{w} joinLast surjective_joinLast ≫ singleStep 1 =
    selectSteps (Fin.succEmb 2) ≫ convolvePair :=
  stepsMap_singleStep_eq (by decide) fun _ _ h => Fin.succ_lt_succ_iff.1 h

end SatakeTheory
