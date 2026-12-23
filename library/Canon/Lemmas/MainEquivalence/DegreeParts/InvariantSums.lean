import Canon.Lemmas.MainEquivalence.DegreeParts.PieceSums

/-!
# Sums of invariants

Let finite groups act on objects `G i`.  The sum of their invariants is an object whose maps are the
families of invariant maps out of the `G i`.  Additive functors that keep sums keep it.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Stacks Project, Lemma 12.3.7.

## Main definitions

* `SatakeTheory.MainEquivalence.IsInvariantSum`: sums of invariants.

## Main results

* `SatakeTheory.MainEquivalence.IsInvariantSum.map`: additive functors.
* `SatakeTheory.MainEquivalence.exists_isInvariantSum`: universal arrows out of an object whose arrows
  are families of invariant arrows.
-/

open CategoryTheory Limits

namespace SatakeTheory.MainEquivalence

section Map

variable {A U I : Type*} [Category* A] [Category* U] {H : I → Type*} {G : I → A}
  {m : ∀ i, H i → (G i ⟶ G i)} {b : A} {ω : ∀ i, G i ⟶ b}

/-- An object is a **sum of invariants** of groups that act on objects `G i` when its maps are the
families of invariant maps from the `G i`. -/
def IsInvariantSum (m : ∀ i, H i → (G i ⟶ G i)) (ω : ∀ i, G i ⟶ b) : Prop :=
  (∀ i σ, m i σ ≫ ω i = ω i) ∧ ∀ ⦃X : A⦄ (x : ∀ i, G i ⟶ X), (∀ i σ, m i σ ≫ x i = x i) →
    ∃! φ : b ⟶ X, ∀ i, ω i ≫ φ = x i

/-- The action on arrows out of an object with an action. -/
def precompAction {H : Type*} [Group H] {G : A} (m : H → (G ⟶ G))
    (hm : ∀ σ τ, m (σ * τ) = m σ ≫ m τ) : ArrowAction (𝟭 A) G H where
  act σ _ x := m σ ≫ x
  act_comp σ _ _ x φ := (Category.assoc _ _ _).symm
  act_mul σ τ _ x := by rw [hm, Category.assoc]

/-- **Additive functors keep sums of invariants** of finite groups. -/
theorem IsInvariantSum.map [Preadditive A] [Preadditive U] [∀ i, Group (H i)] [∀ i, Finite (H i)]
    [IsIdempotentComplete A] [HasColimitsOfShape (Discrete I) A]
    (hm : ∀ i σ τ, m i (σ * τ) = m i σ ≫ m i τ) (hG : ∀ n : ℕ, n ≠ 0 → ∀ X : A, IsIso (n • 𝟙 X))
    (h : IsInvariantSum m ω) (F : A ⥤ U) [F.Additive] [PreservesColimitsOfShape (Discrete I) F] :
    IsInvariantSum (fun i σ => F.map (m i σ)) fun i => F.map (ω i) := by
  have := fun i => Fintype.ofFinite (H i)
  have hu (i) : (𝟭 A).IsUniversalArrowTo (𝟙 (G i)) := fun X =>
    ⟨fun φ ψ h => by simpa using h, fun φ => ⟨φ, by simp⟩⟩
  have hmove (i) (σ) : (precompAction (m i) (hm i)).move (hu i) σ = m i σ := by
    simpa [precompAction] using (precompAction (m i) (hm i)).comp_move (hu i) σ
  choose G' ι p hip hp hs using fun i =>
    (precompAction (m i) (hm i)).exists_invariants (hu i) (hG _ Fintype.card_ne_zero _)
  simp only [hmove] at hp hs
  have hF (i) : IsIso (Fintype.card (H i) • 𝟙 (F.obj (G i))) := by
    have := hG _ (Fintype.card_ne_zero (α := H i)) (G i)
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul]
    infer_instance
  have hFip (i) : F.map (ι i) ≫ F.map (p i) = 𝟙 _ := by
    rw [← Functor.map_comp, hip, CategoryTheory.Functor.map_id]
  have hFs (i) : Fintype.card (H i) • (F.map (p i) ≫ F.map (ι i)) = ∑ σ, F.map (m i σ) := by
    rw [← Functor.map_comp, ← Functor.map_nsmul, hs, Functor.map_sum]
  choose ω' hω' _ using fun i =>
    existsUnique_comp_eq (hip i) (hs i) (hG _ Fintype.card_ne_zero _) (ω i) (h.1 i)
  obtain ⟨γ, hγ, -⟩ := h.2 (fun i => p i ≫ Sigma.ι G' i) fun i σ => by
    rw [← Category.assoc, hp]
  have hγβ : γ ≫ Sigma.desc ω' = 𝟙 b := (h.2 ω h.1).unique (fun i => by
    rw [← Category.assoc, hγ, Category.assoc, Sigma.ι_desc]
    exact hω' i) fun i => Category.comp_id _
  have hc := isColimitOfHasCoproductOfPreservesColimit F G'
  refine ⟨fun i σ => by rw [← Functor.map_comp, h.1], fun Z y hy => ?_⟩
  choose y' hy' hy'' using fun i => existsUnique_comp_eq (hFip i) (hFs i) (hF i) (y i) (hy i)
  refine ⟨F.map γ ≫ Cofan.IsColimit.desc hc y', fun i => ?_, fun φ hφ => ?_⟩
  · have := Cofan.IsColimit.fac hc y' i
    rw [← Category.assoc, ← Functor.map_comp, hγ, Functor.map_comp, Category.assoc]
    exact (congrArg _ this).trans (hy' i)
  · have h₁ : F.map (Sigma.desc ω') ≫ φ = Cofan.IsColimit.desc hc y' :=
      Cofan.IsColimit.hom_ext hc _ _ fun i => by
        refine Eq.trans ?_ (Cofan.IsColimit.fac hc y' i).symm
        refine hy'' i _ ?_
        have h₂ : F.map (p i) ≫ F.map (Sigma.ι G' i) ≫ F.map (Sigma.desc ω') = F.map (ω i) := by
          rw [← Functor.map_comp, ← Functor.map_comp, Sigma.ι_desc]
          exact congrArg F.map (hω' i)
        refine Eq.trans ?_ ((congrArg (· ≫ φ) h₂).trans (hφ i))
        simp only [Category.assoc]
        rfl
    rw [← h₁, ← Category.assoc, ← Functor.map_comp, hγβ, CategoryTheory.Functor.map_id,
      Category.id_comp]

end Map

variable {A D I : Type*} [Category* A] [Category* D] {B C : I → Type*} [∀ i, Category* (B i)]
  [∀ i, Category* (C i)] {H : I → Type*} [∀ i, Group (H i)] {F : ∀ i, C i} {r : ∀ i, D ⥤ C i}
  (a : ∀ i, ArrowAction (r i) (F i) (H i)) {t : ∀ i, C i ⥤ B i} {R : ∀ i, A ⥤ B i} {p : D ⥤ A}
  {q : ∀ i, D ⥤ B i} (hq : ∀ i, p ⋙ R i = q i) (hq' : ∀ i, r i ⋙ t i = q i) {b : A}
  {w : ∀ i, (t i).obj (F i) ⟶ (R i).obj b}

/-- **Universal arrows out of an object with a universal family of invariant arrows**: the target is
the sum of the invariants of the targets of the members. -/
theorem exists_isInvariantSum [∀ i, (t i).Faithful]
    (h : ∀ N, ∃ e : (b ⟶ p.obj N) ≃ {x : ∀ i, F i ⟶ (r i).obj N // ∀ i, (a i).IsInvariant (x i)},
      ∀ φ i, w i ≫ restrictArrow (R i) (hq i) φ = restrictArrow (t i) (hq' i) ((e φ).1 i))
    {N : D} {η : b ⟶ p.obj N} (hη : p.IsUniversalArrowTo η) {G : I → D}
    {u : ∀ i, F i ⟶ (r i).obj (G i)} (hu : ∀ i, (r i).IsUniversalArrowTo (u i)) :
    ∃ ω : ∀ i, G i ⟶ N, IsInvariantSum (fun i => (a i).move (hu i)) ω ∧
      ∀ i, w i ≫ restrictArrow (R i) (hq i) η =
        restrictArrow (t i) (hq' i) (u i ≫ (r i).map (ω i)) := by
  choose e he using h
  choose ω hω using fun i => (hu i N).2 ((e N η).1 i)
  simp only at hω
  have key {X : D} (φ : N ⟶ X) (i) : (e X (η ≫ p.map φ)).1 i = u i ≫ (r i).map (ω i ≫ φ) := by
    refine (t i).map_injective ((cancel_mono (eqToHom (Functor.congr_obj (hq' i) X))).1 ?_)
    change restrictArrow (t i) (hq' i) _ = restrictArrow (t i) (hq' i) _
    rw [← he, restrictArrow_comp, ← Category.assoc, he, ← restrictArrow_comp, ← hω, Category.assoc,
      ← Functor.map_comp]
  refine ⟨ω, ⟨fun i => ((a i).isInvariant_iff (hu i) _).1 ?_, fun X x hx => ?_⟩, fun i => ?_⟩
  · rw [hω]
    exact (e N η).2 i
  · obtain ⟨φ, hφ⟩ := (hη X).2 ((e X).symm ⟨fun i => u i ≫ (r i).map (x i),
      fun i => ((a i).isInvariant_iff (hu i) _).2 (hx i)⟩)
    simp only at hφ
    have h' (i) : ω i ≫ φ = x i := (hu i X).1 (by
      simp only
      rw [← key, hφ, Equiv.apply_symm_apply])
    refine ⟨φ, h', fun ψ hψ => (hη X).1 ((e X).injective (Subtype.ext (funext fun i => ?_)))⟩
    rw [key, key, h', hψ]
  · rw [he, hω]

end SatakeTheory.MainEquivalence
