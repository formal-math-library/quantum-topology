/-
The steps between link diagrams are the steps between their numberings.
-/
import Canon.Lemmas.Links5.Proofs.LinkDiagram.FreeDisc

/-!
# Steps of link diagrams

A link diagram (`Published5.LinkDiagram`) has a component for each pair of basepoints; a move keeps
the components and not the numbers of the pairs.  The numbered diagrams of
`FloerAnalysis.Link.IsLinkStep` keep the numbers too.  The steps are the same up to the numbering.

## Main definitions

* `Links5.reindex`: new numbers in a numbered diagram.
* `Links5.IsNumbering X P`: the numbered diagram `X` is the link diagram `P`.

## Main results

* `Links5.isFreeStabilisation_iff`: free stabilisations agree.
* `Links5.isMove_iff`: moves agree.
* `Links5.isStep_iff`: steps agree.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Links5

open FloerAnalysis FloerAnalysis.BP FloerAnalysis.Link Published5

variable {l : ℕ}

/-- The same diagram with the basepoints of each kind numbered anew. -/
def reindex {k k' : ℕ} (P : LinkPointed k) (ρ θ : Fin k' ≃ Fin k) : LinkPointed k' where
  D := P.D
  w := P.w ∘ ρ
  z := P.z ∘ θ
  w_injective := P.w_injective.comp ρ.injective
  range_w := (ρ.surjective.range_comp _).trans P.range_w

/-- Numberings of link diagrams compose. -/
theorem reindex_numbered {k k' : ℕ} (P : LinkDiagram l) (σ τ : Fin k ≃ Fin P.k)
    (ρ θ : Fin k' ≃ Fin k) : reindex (numbered P σ τ) ρ θ = numbered P (ρ.trans σ) (θ.trans τ) :=
  rfl

/-- The numbered diagram `X` with a component for every pair is the link diagram `P`: only the
numbers of the basepoints of each kind are new, and the pairs of `X` lie on the same components. -/
def IsNumbering (X : OnComponents l) (P : LinkDiagram l) : Prop :=
  ∃ σ τ : Fin X.1 ≃ Fin P.k, X.2.1 = numbered P σ τ ∧ X.2.2 = P.component ∘ σ ∧
    X.2.2 = P.component ∘ τ

/-- The numbers of a link diagram are a numbering. -/
theorem isNumbering_refl (P : LinkDiagram l) :
    IsNumbering ⟨P.k, numbered P (Equiv.refl _) (Equiv.refl _), P.component⟩ P :=
  ⟨Equiv.refl _, Equiv.refl _, rfl, rfl, rfl⟩

section Moves

variable {k k' : ℕ} {P Q : LinkPointed k}

/-- Stabilisations do not depend on the numbers. -/
theorem reindex_isStabilisation (h : P.IsStabilisation Q) (ρ θ : Fin k' ≃ Fin k) :
    (reindex P ρ θ).IsStabilisation (reindex Q ρ θ) := by
  obtain ⟨p, a, b, c, f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨p, a, b, c, f, ?_, h2, h3, h4, h5, h6, h7, h8, h9,
    fun i => ⟨(h10 (ρ i)).1, (h10 (θ i)).2⟩⟩
  rw [show range (reindex P ρ θ).z = range P.z from θ.surjective.range_comp _]
  exact h1

/-- Moves do not depend on the numbers. -/
theorem reindex_isMove (h : P.IsMove Q) (ρ θ : Fin k' ≃ Fin k) :
    (reindex P ρ θ).IsMove (reindex Q ρ θ) := by
  have hm : ∀ {f : P.D.Surface → Q.D.Surface}, P.Matches Q f →
      (reindex P ρ θ).Matches (reindex Q ρ θ) f := fun h i => ⟨(h (ρ i)).1, (h (θ i)).2⟩
  have hz : range (reindex Q ρ θ).z = range Q.z := θ.surjective.range_comp _
  rcases h with ⟨e, he, h1⟩ | ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2⟩ | h | h
  · exact Or.inl ⟨e, he, hm h1⟩
  · refine Or.inr (Or.inl ⟨e, hm h1, ?_, ?_⟩) <;> rw [hz]
    · exact h2
    · exact h3
  · refine Or.inr (Or.inr (Or.inl ⟨e, hm h1, ?_⟩))
    rw [hz]
    exact h2
  · exact Or.inr (Or.inr (Or.inr (Or.inl (reindex_isStabilisation h ρ θ))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (reindex_isStabilisation h ρ θ))))

end Moves

/-- A renumbering extends to one more pair with the last number. -/
theorem exists_equiv_succ {k k' : ℕ} (ρ : Fin k' ≃ Fin k) :
    ∃ ρ' : Fin (k' + 1) ≃ Fin (k + 1), (∀ j, ρ' (Fin.castSucc j) = (ρ j).castSucc) ∧
      ρ' (Fin.last k') = Fin.last k := by
  obtain ⟨ρ', h⟩ := exists_equiv_snoc (f := Fin.castSucc ∘ ρ) (n := Fin.last k)
    ((Fin.castSucc_injective k).comp ρ.injective) (fun j => (Fin.castSucc_lt_last _).ne)
    fun m hm => by
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hm
      exact ⟨ρ.symm j, by simp⟩
  exact ⟨ρ', fun j => by rw [h, Fin.snoc_castSucc]; rfl, by rw [h, Fin.snoc_last]⟩

/-- Renumbering a family with a last element. -/
theorem snoc_comp_equiv {X : Type*} {k k' : ℕ} {ρ : Fin k' ≃ Fin k}
    {ρ' : Fin (k' + 1) ≃ Fin (k + 1)}
    (hρ : (∀ j, ρ' (Fin.castSucc j) = (ρ j).castSucc) ∧ ρ' (Fin.last k') = Fin.last k)
    (f : Fin k → X) (x : X) :
    (Fin.snoc f x : Fin (k + 1) → X) ∘ ρ' = Fin.snoc (f ∘ ρ) x := by
  refine funext fun j => ?_
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [comp_apply, hρ.2, Fin.snoc_last, Fin.snoc_last]
  · rw [comp_apply, hρ.1, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

/-- Free steps do not depend on the numbers, the last pair apart. -/
theorem reindex_isFreeStep {k k' : ℕ} {P : LinkPointed k} {Q : LinkPointed (k + 1)} {i : Fin k}
    (h : P.IsFreeStep i Q) (ρ θ : Fin k' ≃ Fin k) {ρ' θ' : Fin (k' + 1) ≃ Fin (k + 1)}
    (hρ : (∀ j, ρ' (Fin.castSucc j) = (ρ j).castSucc) ∧ ρ' (Fin.last k') = Fin.last k)
    (hθ : (∀ j, θ' (Fin.castSucc j) = (θ j).castSucc) ∧ θ' (Fin.last k') = Fin.last k) :
    (reindex P ρ θ).IsFreeStep (θ.symm i) (reindex Q ρ' θ') := by
  obtain ⟨ψ, O, hf, e, he, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨hf', he'⟩ : ∃ hf' : IsFreeDisc P.D (range (P.z ∘ θ)) (P.z (θ (θ.symm i))) ψ O,
      hf'.stabilised.IsPointedDiffeomorphism Q.D e := by
    have key : ∀ Z p, Z = range P.z → p = P.z i → ∃ hf' : IsFreeDisc P.D Z p ψ O,
        hf'.stabilised.IsPointedDiffeomorphism Q.D e := by
      rintro _ _ rfl rfl
      exact ⟨hf, he⟩
    exact key _ _ (θ.surjective.range_comp _) (congrArg P.z (θ.apply_symm_apply i))
  refine ⟨ψ, O, hf', e, he', fun j => ?_, ?_, fun j hj => ?_, ?_, ?_⟩
  · exact (h1 (ρ j)).trans (congrArg Q.w (hρ.1 j).symm)
  · exact h2.trans (congrArg Q.w hρ.2.symm)
  · exact (h3 (θ j) fun h => hj (h ▸ (θ.symm_apply_apply j).symm)).trans
      (congrArg Q.z (hθ.1 j).symm)
  · refine h4.trans (congrArg Q.z ?_)
    rw [hθ.1, θ.apply_symm_apply]
  · exact h5.trans (congrArg Q.z hθ.2.symm)

/-- A map which carries the basepoints of every component onto those of the same component matches
them for some numbering. -/
theorem exists_equiv_of_image {X Y : Type*} {k k' : ℕ} {f : X → Y} {p : Fin k → X} {q : Fin k' → Y}
    {C : Fin k → Fin l} {C' : Fin k' → Fin l} (hp : Injective (f ∘ p)) (hq : Injective q)
    (h : ∀ c, f '' (p '' {i | C i = c}) = q '' {j | C' j = c ∧ j ∉ (∅ : Set (Fin k'))}) :
    ∃ σ : Fin k ≃ Fin k', C' ∘ σ = C ∧ ∀ i, f (p i) = q (σ i) := by
  have h1 : ∀ i, ∃ j, C' j = C i ∧ f (p i) = q j := fun i => by
    obtain ⟨j, ⟨hj, -⟩, h'⟩ := (h (C i)).subset
      (mem_image_of_mem f (mem_image_of_mem p (show C i = C i from rfl)))
    exact ⟨j, hj, h'.symm⟩
  choose σ hσ hσ' using h1
  refine ⟨Equiv.ofBijective σ ⟨fun i j hij => hp ?_, fun m => ?_⟩, funext hσ, hσ'⟩
  · exact (hσ' i).trans ((congrArg q hij).trans (hσ' j).symm)
  · obtain ⟨_, ⟨i, -, rfl⟩, hi⟩ := (h (C' m)).superset
      (mem_image_of_mem q (show C' m = C' m ∧ m ∉ (∅ : Set (Fin k')) from ⟨rfl, id⟩))
    exact ⟨i, hq ((hσ' i).symm.trans hi)⟩

/-- A map which matches the basepoints for some numbering carries those of every component onto
those of the same component. -/
theorem image_eq_of_equiv {X Y : Type*} {k k' : ℕ} {f : X → Y} {p : Fin k → X} {q : Fin k' → Y}
    {C : Fin k → Fin l} {C' : Fin k' → Fin l} {σ : Fin k ≃ Fin k'} (hC : C' ∘ σ = C)
    (h : ∀ i, f (p i) = q (σ i)) (c : Fin l) :
    f '' (p '' {i | C i = c}) = q '' {j | C' j = c ∧ j ∉ (∅ : Set (Fin k'))} := by
  subst hC
  ext x
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨σ i, ⟨hi, id⟩, (h i).symm⟩
  · rintro ⟨m, ⟨hm, -⟩, rfl⟩
    obtain ⟨i, rfl⟩ := σ.surjective m
    exact ⟨p i, ⟨i, hm, rfl⟩, h i⟩

/-- A map carries the basepoints when it matches them for some numbering. -/
theorem carriesBasepoints_iff {P Q : LinkDiagram l} {f : P.Surface → Q.Surface}
    (hf : InjOn f P.basepoints) :
    P.CarriesBasepoints Q f ∅ ↔ ∃ σ τ : Fin P.k ≃ Fin Q.k, Q.component ∘ σ = P.component ∧
      Q.component ∘ τ = P.component ∧
        (numbered P (Equiv.refl _) (Equiv.refl _)).Matches (numbered Q σ τ) f := by
  constructor
  · intro h
    obtain ⟨σ, h1, h2⟩ := exists_equiv_of_image (fun i j hij => P.w_injective
      (hf (Or.inl ⟨i, rfl⟩) (Or.inl ⟨j, rfl⟩) hij)) Q.w_injective fun c => (h c).1
    obtain ⟨τ, h3, h4⟩ := exists_equiv_of_image (fun i j hij => LinkDiagram.z_injective P
      (hf (Or.inr ⟨i, rfl⟩) (Or.inr ⟨j, rfl⟩) hij)) (LinkDiagram.z_injective Q) fun c => (h c).2
    exact ⟨σ, τ, h1, h3, fun i => ⟨h2 i, h4 i⟩⟩
  · rintro ⟨σ, τ, h1, h2, h⟩ c
    exact ⟨image_eq_of_equiv h1 (fun i => (h i).1) c, image_eq_of_equiv h2 (fun i => (h i).2) c⟩

/-- The basepoints do not depend on the numbers. -/
theorem basepoints_eq {k : ℕ} (Q : LinkDiagram l) (τ : Fin k ≃ Fin Q.k) :
    range Q.w ∪ range (Q.z ∘ τ) = Q.basepoints :=
  congrArg (range Q.w ∪ ·) (τ.surjective.range_comp Q.z)

/-- A stabilisation of link diagrams is one of the numbered diagrams, for some numbering of the
second. -/
theorem isStabilisation_iff {P Q : LinkDiagram l} :
    LinkDiagram.IsStabilisation P Q ↔ ∃ σ τ : Fin P.k ≃ Fin Q.k, Q.component ∘ σ = P.component ∧
      Q.component ∘ τ = P.component ∧
        (numbered P (Equiv.refl _) (Equiv.refl _)).IsStabilisation (numbered Q σ τ) := by
  have hset : (⋃ i, range (P.lower i)) ∪ (⋃ j, range (P.upper j)) ∪ P.basepoints =
      (⋃ i, range (P.lower i)) ∪ (⋃ j, range (P.upper j)) ∪ range P.w ∪ range P.z :=
    (union_assoc _ _ _).symm
  constructor
  · rintro ⟨p, a, b, c, f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have hf : InjOn f P.basepoints := f.injOn.mono fun x hx => by
      rw [h3]
      exact fun h => h1 (Or.inr (h ▸ hx))
    obtain ⟨σ, τ, e1, e2, hm⟩ := (carriesBasepoints_iff hf).1 h10
    exact ⟨σ, τ, e1, e2, p, a, b, c, f, hset ▸ h1, h2, h3, h4, h5, h6, h7, h8, h9, hm⟩
  · rintro ⟨σ, τ, e1, e2, p, a, b, c, f, h1, h2, h3, h4, h5, h6, h7, h8, h9, hm⟩
    have h1' : p ∉ (⋃ i, range (P.lower i)) ∪ (⋃ j, range (P.upper j)) ∪ P.basepoints := hset ▸ h1
    have hf : InjOn f P.basepoints := f.injOn.mono fun x hx => by
      rw [h3]
      exact fun h => h1' (Or.inr (h ▸ hx))
    exact ⟨p, a, b, c, f, h1', h2, h3, h4, h5, h6, h7, h8, h9,
      (carriesBasepoints_iff hf).2 ⟨σ, τ, e1, e2, hm⟩⟩

/-- **Moves.**  The moves of link diagrams are those of the numbered diagrams, for some numbering
of the second. -/
theorem isMove_iff {P Q : LinkDiagram l} :
    P.IsMove Q ↔ ∃ σ τ : Fin P.k ≃ Fin Q.k, Q.component ∘ σ = P.component ∧
      Q.component ∘ τ = P.component ∧
        (numbered P (Equiv.refl _) (Equiv.refl _)).IsMove (numbered Q σ τ) := by
  constructor
  · rintro (⟨e, hc, he⟩ | ⟨e, hc, h⟩ | h | h)
    · obtain ⟨σ, τ, e1, e2, hm⟩ := (carriesBasepoints_iff e.injective.injOn).1 hc
      exact ⟨σ, τ, e1, e2, Or.inl ⟨e, he, hm⟩⟩
    · obtain ⟨σ, τ, e1, e2, hm⟩ := (carriesBasepoints_iff e.injective.injOn).1 hc
      have hb := basepoints_eq Q τ
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hb] at h1 h2
        exact ⟨σ, τ, e1, e2, Or.inr (Or.inl ⟨e, hm, h1, h2⟩)⟩
      · rw [← hb] at h2
        exact ⟨σ, τ, e1, e2, Or.inr (Or.inr (Or.inl ⟨e, hm, Or.inl ⟨h1, h2⟩⟩))⟩
      · rw [← hb] at h2
        exact ⟨σ, τ, e1, e2, Or.inr (Or.inr (Or.inl ⟨e, hm, Or.inr ⟨h1, h2⟩⟩))⟩
    · obtain ⟨σ, τ, e1, e2, h⟩ := isStabilisation_iff.1 h
      exact ⟨σ, τ, e1, e2, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · obtain ⟨σ, τ, e1, e2, h⟩ := isStabilisation_iff.1 h
      refine ⟨σ.symm, τ.symm, ?_, ?_, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
      · rw [← e1, comp_assoc, σ.self_comp_symm, comp_id]
      · rw [← e2, comp_assoc, τ.self_comp_symm, comp_id]
      · have := reindex_isStabilisation h σ.symm τ.symm
        rwa [reindex_numbered, reindex_numbered, σ.symm_trans_self, τ.symm_trans_self] at this
  · rintro ⟨σ, τ, e1, e2, ⟨e, he, hm⟩ | ⟨e, hm, h1, h2⟩ | ⟨e, hm, h⟩ | h | h⟩
    · exact Or.inl ⟨e, (carriesBasepoints_iff e.injective.injOn).2 ⟨σ, τ, e1, e2, hm⟩, he⟩
    · have hb := basepoints_eq Q τ
      refine Or.inr (Or.inl ⟨e, (carriesBasepoints_iff e.injective.injOn).2 ⟨σ, τ, e1, e2, hm⟩,
        Or.inl ?_⟩)
      rw [← hb]
      exact ⟨h1, h2⟩
    · have hb := basepoints_eq Q τ
      refine Or.inr (Or.inl ⟨e, (carriesBasepoints_iff e.injective.injOn).2 ⟨σ, τ, e1, e2, hm⟩,
        Or.inr ?_⟩)
      rw [← hb]
      exact h
    · exact Or.inr (Or.inr (Or.inl (isStabilisation_iff.2 ⟨σ, τ, e1, e2, h⟩)))
    · refine Or.inr (Or.inr (Or.inr (isStabilisation_iff.2 ⟨σ.symm, τ.symm, ?_, ?_, ?_⟩)))
      · rw [← e1, comp_assoc, σ.self_comp_symm, comp_id]
      · rw [← e2, comp_assoc, τ.self_comp_symm, comp_id]
      · have := reindex_isStabilisation h σ.symm τ.symm
        rwa [reindex_numbered, reindex_numbered, σ.symm_trans_self, τ.symm_trans_self] at this

/-- **Free stabilisations.**  A free stabilisation of link diagrams is one of the numbered
diagrams, whose new pair has the last number. -/
theorem isFreeStabilisation_iff {P Q : LinkDiagram l} {i : Fin P.k} :
    P.IsFreeStabilisation Q i ↔ ∃ σ τ : Fin (P.k + 1) ≃ Fin Q.k,
      Q.component ∘ σ = Fin.snoc P.component (P.component i) ∧
      Q.component ∘ τ = Fin.snoc P.component (P.component i) ∧
        (numbered P (Equiv.refl _) (Equiv.refl _)).IsFreeStep i (numbered Q σ τ) :=
  ⟨exists_isFreeStep, fun ⟨_, _, hσ, hτ, h⟩ => isFreeStabilisation_of_isFreeStep hσ hτ h⟩

/-- A step between link diagrams is a step from any numbering of the first to some numbering of the
second. -/
theorem exists_isLinkStep {P Q : LinkDiagram l} (h : P.IsStep Q) {X : OnComponents l}
    (hX : IsNumbering X P) : ∃ Y, IsNumbering Y Q ∧ IsLinkStep X Y := by
  obtain ⟨k, P', comp⟩ := X
  obtain ⟨σ₀, τ₀, rfl, rfl, h3⟩ : ∃ σ τ : Fin k ≃ Fin P.k, P' = numbered P σ τ ∧
    comp = P.component ∘ σ ∧ comp = P.component ∘ τ := hX
  rcases h with h | ⟨i, h⟩
  · obtain ⟨σ, τ, e1, e2, h⟩ := isMove_iff.1 h
    refine ⟨⟨k, numbered Q (σ₀.trans σ) (τ₀.trans τ), P.component ∘ σ₀⟩,
      ⟨σ₀.trans σ, τ₀.trans τ, rfl, ?_, ?_⟩, .move (reindex_isMove h σ₀ τ₀)⟩
    · exact congrArg (· ∘ σ₀) e1.symm
    · exact h3.trans (congrArg (· ∘ τ₀) e2.symm)
  · obtain ⟨σ, τ, e1, e2, h⟩ := isFreeStabilisation_iff.1 h
    obtain ⟨ρ', hρ⟩ := exists_equiv_succ σ₀
    obtain ⟨θ', hθ⟩ := exists_equiv_succ τ₀
    refine ⟨⟨k + 1, numbered Q (ρ'.trans σ) (θ'.trans τ),
      Fin.snoc (P.component ∘ σ₀) ((P.component ∘ σ₀) (τ₀.symm i))⟩,
      ⟨ρ'.trans σ, θ'.trans τ, rfl, ?_, ?_⟩, .free (reindex_isFreeStep h σ₀ τ₀ hρ hθ)⟩
    · have hi : (P.component ∘ σ₀) (τ₀.symm i) = P.component i := by
        rw [h3, comp_apply, τ₀.apply_symm_apply]
      show (Fin.snoc (P.component ∘ σ₀) ((P.component ∘ σ₀) (τ₀.symm i)) : Fin (k + 1) → Fin l) =
        (Q.component ∘ σ) ∘ ρ'
      rw [e1, snoc_comp_equiv hρ, hi]
    · have hi : (P.component ∘ σ₀) (τ₀.symm i) = P.component i := by
        rw [h3, comp_apply, τ₀.apply_symm_apply]
      show (Fin.snoc (P.component ∘ σ₀) ((P.component ∘ σ₀) (τ₀.symm i)) : Fin (k + 1) → Fin l) =
        (Q.component ∘ τ) ∘ θ'
      rw [e2, snoc_comp_equiv hθ, hi, h3]

/-- A step between numberings of two link diagrams is a step between the diagrams. -/
theorem isStep_of_isLinkStep {P Q : LinkDiagram l} {X Y : OnComponents l} (hX : IsNumbering X P)
    (hY : IsNumbering Y Q) (h : IsLinkStep X Y) : P.IsStep Q := by
  rcases h with @⟨k, P', Q', comp, h⟩ | @⟨k, P', i, Q', comp, h⟩
  · obtain ⟨σ₀, τ₀, rfl, rfl, h3⟩ : ∃ σ τ : Fin k ≃ Fin P.k, P' = numbered P σ τ ∧
      comp = P.component ∘ σ ∧ comp = P.component ∘ τ := hX
    obtain ⟨σ, τ, rfl, e1, e2⟩ : ∃ σ τ : Fin k ≃ Fin Q.k, Q' = numbered Q σ τ ∧
      P.component ∘ σ₀ = Q.component ∘ σ ∧ P.component ∘ σ₀ = Q.component ∘ τ := hY
    have := reindex_isMove h σ₀.symm τ₀.symm
    rw [reindex_numbered, reindex_numbered, σ₀.symm_trans_self, τ₀.symm_trans_self] at this
    refine Or.inl (isMove_iff.2 ⟨_, _, ?_, ?_, this⟩)
    · show (Q.component ∘ σ) ∘ σ₀.symm = _
      rw [← e1, comp_assoc, σ₀.self_comp_symm, comp_id]
    · show (Q.component ∘ τ) ∘ τ₀.symm = _
      rw [← e2, h3, comp_assoc, τ₀.self_comp_symm, comp_id]
  · obtain ⟨σ₀, τ₀, rfl, rfl, h3⟩ : ∃ σ τ : Fin k ≃ Fin P.k, P' = numbered P σ τ ∧
      comp = P.component ∘ σ ∧ comp = P.component ∘ τ := hX
    obtain ⟨σ, τ, rfl, e1, e2⟩ : ∃ σ τ : Fin (k + 1) ≃ Fin Q.k, Q' = numbered Q σ τ ∧
      Fin.snoc (P.component ∘ σ₀) ((P.component ∘ σ₀) i) = Q.component ∘ σ ∧
      Fin.snoc (P.component ∘ σ₀) ((P.component ∘ σ₀) i) = Q.component ∘ τ := hY
    obtain ⟨ρ', hρ⟩ := exists_equiv_succ σ₀.symm
    obtain ⟨θ', hθ⟩ := exists_equiv_succ τ₀.symm
    have := reindex_isFreeStep h σ₀.symm τ₀.symm hρ hθ
    rw [reindex_numbered, reindex_numbered, σ₀.symm_trans_self, τ₀.symm_trans_self] at this
    have hi : (P.component ∘ σ₀) i = P.component (τ₀ i) := congrFun h3 i
    refine Or.inr ⟨τ₀ i, isFreeStabilisation_iff.2 ⟨_, _, ?_, ?_, this⟩⟩
    · show (Q.component ∘ σ) ∘ ρ' = _
      rw [← e1, snoc_comp_equiv hρ, comp_assoc, σ₀.self_comp_symm, comp_id, hi]
    · show (Q.component ∘ τ) ∘ θ' = _
      rw [← e2, snoc_comp_equiv hθ, hi, h3, comp_assoc, τ₀.self_comp_symm, comp_id]

/-- **Steps.**  The steps between link diagrams are the steps between their numberings. -/
theorem isStep_iff {P Q : LinkDiagram l} :
    P.IsStep Q ↔ ∃ X Y, IsNumbering X P ∧ IsNumbering Y Q ∧ IsLinkStep X Y := by
  refine ⟨fun h => ?_, fun ⟨X, Y, hX, hY, h⟩ => isStep_of_isLinkStep hX hY h⟩
  obtain ⟨Y, hY, h'⟩ := exists_isLinkStep h (isNumbering_refl P)
  exact ⟨_, Y, isNumbering_refl P, hY, h'⟩

/-- A chain of steps of link diagrams is one of the numbered diagrams. -/
theorem exists_leadsTo {P Q : LinkDiagram l} (h : P.LeadsTo Q) {X : OnComponents l}
    (hX : IsNumbering X P) : ∃ Y, IsNumbering Y Q ∧ Link.LeadsTo X Y := by
  induction h with
  | refl => exact ⟨X, hX, .refl⟩
  | tail _ hs ih =>
    obtain ⟨Y, hY, hXY⟩ := ih
    obtain ⟨Z, hZ, hYZ⟩ := exists_isLinkStep hs hY
    exact ⟨Z, hZ, hXY.tail hYZ⟩

end Links5
