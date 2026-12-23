/-
A Heegaard diagram has one code, up to the names of the crossings.
-/
import Canon.Lemmas.Manifold3.CrossingSign
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# The code of a Heegaard diagram is unique up to relabelling

`Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε` records the crossings of a Heegaard diagram
by labels of a type `X`. The labels stand for the points in which a lower circle meets an upper
circle, so two codes of the same diagram differ only by a bijection of their labels: this
bijection carries the lists of one code to the lists of the other, and the signs agree.

## Main results

* `Manifold3.IsHeegaardCode.exists_equiv`: two codes of one Heegaard diagram are carried to each
  other by a bijection of the labels.
-/

open scoped Manifold ContDiff Real
open Set

namespace Manifold3

/-- Two codes of the same Heegaard diagram, on an oriented manifold modelled on a vector space,
differ by a relabelling of the crossings: there is a bijection `e` of the labels which carries the
list of every lower circle and of every upper circle of the first code to that of the second,
and a crossing has the same sign in both codes. -/
theorem IsHeegaardCode.exists_equiv {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {o : Manifold.Orientation 𝓘(ℝ, E) M} {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    {X Y : Type*} {lower upper : Fin g → List X} {ε : X → ℤˣ} {lower' upper' : Fin g → List Y}
    {ε' : Y → ℤˣ} (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    (h' : IsHeegaardCode o H₁ H₂ α β lower' upper' ε') :
    ∃ e : X ≃ Y, (∀ i, lower' i = (lower i).map e) ∧ (∀ j, upper' j = (upper j).map e) ∧
      ∀ x, ε' (e x) = ε x := by
  obtain ⟨hd, i, j, s, t, hst, hcr, hinj, hsurj, hlow, hup⟩ := h
  obtain ⟨-, i', j', s', t', hst', hcr', hinj', hsurj', hlow', hup'⟩ := h'
  have heq : ∀ x, α (i x) (Circle.exp (s x)) = β (j x) (Circle.exp (t x)) := fun x => (hcr x).eq
  have heq' : ∀ y, α (i' y) (Circle.exp (s' y)) = β (j' y) (Circle.exp (t' y)) :=
    fun y => (hcr' y).eq
  -- the bijection of the labels: a label goes to the label of the same point
  have hex : ∀ x, ∃ y, α (i' y) (Circle.exp (s' y)) = α (i x) (Circle.exp (s x)) := fun x =>
    hsurj' (i x) (j x) _ _ (heq x)
  choose f hf using hex
  have hfinj : Function.Injective f := fun x x' hxx' =>
    hinj x x' (by rw [← hf x, ← hf x', hxx'])
  have hfsurj : Function.Surjective f := fun y => by
    obtain ⟨x, hx⟩ := hsurj (i' y) (j' y) _ _ (heq' y)
    exact ⟨x, hinj' _ _ ((hf x).trans hx)⟩
  -- angles strictly between `0` and `2π` are determined by their points of the circle
  have hexp : ∀ {a b : ℝ}, a ∈ Ioo 0 (2 * π) → b ∈ Ioo 0 (2 * π) →
      Circle.exp a = Circle.exp b → a = b := fun {a b} ha hb hab =>
    Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by linarith) (Ioo_subset_Ico_self ha)
      (Ioo_subset_Ico_self hb) hab
  -- the bijection keeps the circles and the angles
  have hi : ∀ x, i' (f x) = i x := fun x => by
    by_contra hne
    exact Set.disjoint_left.1 (hd.lower_disjoint hne) (Set.mem_range_self (Circle.exp (s' (f x))))
      ⟨Circle.exp (s x), (hf x).symm⟩
  have hs : ∀ x, s' (f x) = s x := fun x => by
    have h1 := hf x
    rw [hi x] at h1
    exact hexp (hst' (f x)).1 (hst x).1 ((hd.lower_isEmbedding (i x)).injective h1)
  have hfβ : ∀ x, β (j' (f x)) (Circle.exp (t' (f x))) = β (j x) (Circle.exp (t x)) := fun x => by
    rw [← heq', ← heq, hf x]
  have hj : ∀ x, j' (f x) = j x := fun x => by
    by_contra hne
    exact Set.disjoint_left.1 (hd.upper_disjoint hne) (Set.mem_range_self (Circle.exp (t' (f x))))
      ⟨Circle.exp (t x), (hfβ x).symm⟩
  have ht : ∀ x, t' (f x) = t x := fun x => by
    have h1 := hfβ x
    rw [hj x] at h1
    exact hexp (hst' (f x)).2 (hst x).2 ((hd.upper_isEmbedding (j x)).injective h1)
  refine ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, fun i₀ => ?_, fun j₀ => ?_, fun x => ?_⟩
  · have : Std.Irrefl fun y y' : Y => s' y < s' y' := ⟨fun y => lt_irrefl _⟩
    refine List.Pairwise.eq_of_mem_iff (hlow' i₀).1 ?_ fun y => ?_
    · rw [List.pairwise_map]
      refine (hlow i₀).1.imp fun {x x'} hxx' => ?_
      change s' (f x) < s' (f x')
      rw [hs, hs]
      exact hxx'
    · rw [(hlow' i₀).2, List.mem_map]
      constructor
      · intro hy
        obtain ⟨x, rfl⟩ := hfsurj y
        exact ⟨x, ((hlow i₀).2 x).2 ((hi x).symm.trans hy), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact (hi x).trans (((hlow i₀).2 x).1 hx)
  · have : Std.Irrefl fun y y' : Y => t' y < t' y' := ⟨fun y => lt_irrefl _⟩
    refine List.Pairwise.eq_of_mem_iff (hup' j₀).1 ?_ fun y => ?_
    · rw [List.pairwise_map]
      refine (hup j₀).1.imp fun {x x'} hxx' => ?_
      change t' (f x) < t' (f x')
      rw [ht, ht]
      exact hxx'
    · rw [(hup' j₀).2, List.mem_map]
      constructor
      · intro hy
        obtain ⟨x, rfl⟩ := hfsurj y
        exact ⟨x, ((hup j₀).2 x).2 ((hj x).symm.trans hy), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact (hj x).trans (((hup j₀).2 x).1 hx)
  · have h1 := hcr' (f x)
    rw [hi, hj, hs, ht] at h1
    exact IsHeegaardCrossing.sign_eq h1 (hcr x)

end Manifold3
