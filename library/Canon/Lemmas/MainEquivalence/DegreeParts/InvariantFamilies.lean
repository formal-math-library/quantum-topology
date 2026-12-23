import Canon.Lemmas.MainEquivalence.DegreeParts.UniversalInvariants

/-!
# Families of universal invariant arrows

The target of a family of jointly universal invariant arrows is the sum of the invariants of the
targets of universal arrows.  Additive functors that carry universal arrows to universal arrows
carry this sum to the sum of the invariants of the new targets.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Adámek, Herrlich and Strecker, Abstract and Concrete Categories: The Joy of Cats,
Definition 8.30; Stacks Project, Lemma 12.3.7.

## Main results

* `IsUniversalInvariant.exists_isInvariantSum`: the target as a sum of invariants.
* `IsUniversalInvariant.exists_isInvariantSum_map`: additive functors.
-/

open CategoryTheory Limits

namespace SatakeTheory.MainEquivalence

/-- **Actions on the targets of universal arrows** agree under a functor that carries arrows to
arrows, respects the actions on them and keeps a universal arrow. -/
theorem ArrowAction.move_eq_map {A B A' B' H : Type*} [Category* A] [Category* B] [Category* A']
    [Category* B'] [Group H] {R : A ⥤ B} {R' : A' ⥤ B'} {c : B} {c' : B'} (a : ArrowAction R c H)
    (a' : ArrowAction R' c' H) {F : A ⥤ A'} (ρ : ∀ {X : A}, (c ⟶ R.obj X) → (c' ⟶ R'.obj (F.obj X)))
    (hρ : ∀ {X Y : A} (x : c ⟶ R.obj X) (φ : X ⟶ Y), ρ (x ≫ R.map φ) = ρ x ≫ R'.map (F.map φ))
    (hρ' : ∀ {X : A} (σ : H) (x : c ⟶ R.obj X), a'.act σ (ρ x) = ρ (a.act σ x)) {G : A}
    {u : c ⟶ R.obj G} (hu : R.IsUniversalArrowTo u) (hu' : R'.IsUniversalArrowTo (ρ u)) (σ : H) :
    a'.move hu' σ = F.map (a.move hu σ) := (hu' _).1 <| by
  simp only
  rw [a'.comp_move, hρ', ← a.comp_move hu, hρ]

variable {A I : Type*} [Category* A] {H : I → Type*} [∀ i, Group (H i)] {B : I → Type*}
  [∀ i, Category* (B i)] {f : ∀ i, A ⥤ B i} {c : ∀ i, B i} {a : ∀ i, ArrowAction (f i) (c i) (H i)}
  {G : I → A} {u : ∀ i, c i ⟶ (f i).obj (G i)} (hu : ∀ i, (f i).IsUniversalArrowTo (u i)) {N : A}
  {t : ∀ i, c i ⟶ (f i).obj N} (h : IsUniversalInvariant a t)

include hu h

/-- **The target of jointly universal invariant arrows** is the sum of the invariants of the targets
of universal arrows. -/
theorem IsUniversalInvariant.exists_isInvariantSum :
    ∃ ω : ∀ i, G i ⟶ N, IsInvariantSum (fun i => (a i).move (hu i)) ω ∧
      ∀ i, u i ≫ (f i).map (ω i) = t i := by
  choose ω hω using fun i => (hu i N).2 (t i)
  simp only at hω
  refine ⟨ω, ⟨fun i => ((a i).isInvariant_iff (hu i) _).1 (by rw [hω]; exact h.1 i),
    fun X x hx => ?_⟩, hω⟩
  obtain ⟨φ, hφ, hφ'⟩ := h.2 (fun i => u i ≫ (f i).map (x i)) fun i =>
    ((a i).isInvariant_iff (hu i) _).2 (hx i)
  have key (ψ : N ⟶ X) (i) : u i ≫ (f i).map (ω i ≫ ψ) = t i ≫ (f i).map ψ := by
    rw [← hω, Category.assoc, Functor.map_comp]
  exact ⟨φ, fun i => (hu i X).1 ((key φ i).trans (hφ i)), fun ψ hψ => hφ' ψ fun i =>
    (key ψ i).symm.trans (congrArg (u i ≫ (f i).map ·) (hψ i))⟩

/-- **Additive functors that keep universal arrows** carry the target of jointly universal invariant
arrows to a sum of invariants. -/
theorem IsUniversalInvariant.exists_isInvariantSum_map {A' : Type*} [Category* A'] [Preadditive A]
    [Preadditive A'] [∀ i, Finite (H i)] [IsIdempotentComplete A]
    [HasColimitsOfShape (Discrete I) A] (hA : ∀ n : ℕ, n ≠ 0 → ∀ X : A, IsIso (n • 𝟙 X))
    (F : A ⥤ A') [F.Additive] [PreservesColimitsOfShape (Discrete I) F] {B' : I → Type*}
    [∀ i, Category* (B' i)]
    {f' : ∀ i, A' ⥤ B' i} {c' : ∀ i, B' i} (a' : ∀ i, ArrowAction (f' i) (c' i) (H i))
    (ρ : ∀ i {X : A}, (c i ⟶ (f i).obj X) → (c' i ⟶ (f' i).obj (F.obj X)))
    (hρ : ∀ i {X Y : A} (x : c i ⟶ (f i).obj X) (φ : X ⟶ Y),
      ρ i (x ≫ (f i).map φ) = ρ i x ≫ (f' i).map (F.map φ))
    (hρ' : ∀ i {X : A} (σ : H i) (x : c i ⟶ (f i).obj X),
      (a' i).act σ (ρ i x) = ρ i ((a i).act σ x))
    (hu' : ∀ i, (f' i).IsUniversalArrowTo (ρ i (u i))) :
    ∃ ω : ∀ i, F.obj (G i) ⟶ F.obj N, IsInvariantSum (fun i => (a' i).move (hu' i)) ω ∧
      ∀ i, ρ i (u i) ≫ (f' i).map (ω i) = ρ i (t i) := by
  obtain ⟨ω, hω, hω'⟩ := h.exists_isInvariantSum hu
  refine ⟨fun i => F.map (ω i), ?_, fun i => by rw [← hρ, hω']⟩
  rw [show (fun i => (a' i).move (hu' i)) = fun i σ => F.map ((a i).move (hu i) σ) from
    funext fun i => funext ((a i).move_eq_map (a' i) (ρ i) (hρ i) (hρ' i) (hu i) (hu' i))]
  exact hω.map (fun i => (a i).move_mul (hu i)) hA F

end SatakeTheory.MainEquivalence
