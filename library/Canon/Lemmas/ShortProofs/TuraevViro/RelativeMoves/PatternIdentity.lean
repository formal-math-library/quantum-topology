/-
The identities of all patterns in a label model with the identities of the two moves.
-/
import Canon.Lemmas.StateSum.Graded.PatternFlip

/-!
# Patterns in a label model

In a label model with a symmetry, whose weights satisfy the identities of the two moves and
whose labels have a non-zero sum of squares, the two sides of every pattern have one sum when
every label is allowed on every edge.

## Main results

* `ShortProofs.TuraevViroRelative.isPatternIdentity_labelModel`: the identity of every pattern.
-/

universe u v w x

noncomputable section

namespace ShortProofs.TuraevViroRelative

open StateSum Finset

variable {k : Type u} [Field k] {J : Type v} [Fintype J] {I₀ : Type w} [Fintype I₀]
  {M : LabelModel.{u, v, w, x} k J I₀}

/-- **The identity of every pattern**, with all labels allowed on all edges and all states on
all triangles, an inner vertex dividing by the sum of the squares of the weights of the labels. -/
theorem isPatternIdentity_labelModel (D : M.SwapData) (hstar : ∀ j, D.star (D.star j) = j)
    (h23 : IsTwoThree M.d M.gp) (h14 : IsOneFour M.d M.gp M.gn) {c : k}
    (hdc : ∑ j, M.d j ^ 2 = c) (hc : c ≠ 0)
    {G : Type*} [Mul G] {P : Finset (Fin 5)} (hP : P.Nonempty) (hP' : Pᶜ.Nonempty) :
    IsPatternIdentity M.gp M.gn (fun _ : G => univ) (fun _ _ _ => univ) M.d c P := by
  classical
  subst hdc
  intro σ g ℓ s _ _
  have key : ∀ A : Finset (Fin 5), A.Nonempty → Aᶜ.Nonempty →
      sideSum M.gp M.gn (fun _ : G => univ) (fun _ _ _ => univ) M.d (∑ j, M.d j ^ 2) false g A ℓ s =
        sideSum M.gp M.gn (fun _ : G => univ) (fun _ _ _ => univ) M.d (∑ j, M.d j ^ 2) true g Aᶜ
          ℓ s := by
    intro A hA hA'
    -- the inner edges carry the weights of the labels, the others their given labels
    let de : ℕ → ℕ → J → k := fun a b j =>
      if h : a < 5 ∧ b < 5 then
        (fun x : Fin 5 × Fin 5 => if x ∈ sideEdges A ∨ x ∈ sideEdges Aᶜ then M.d j
          else if j = ℓ x then 1 else 0) (⟨a, h.1⟩, ⟨b, h.2⟩)
      else 0
    refine LabelModel.sideSum_eq_sideSum_compl D hstar hA hA' _ _ hc g ℓ s (de := de)
      (fun x _ j => ?_) fun u hu him => ?_
    · simp only [de, dif_pos (And.intro x.1.isLt x.2.isLt), Fin.eta, mem_univ, if_true]
    have hlt : ∀ i, u i < 5 := fun i => mem_range.1 (by
      rw [← vertexSet_union_compl, ← him]
      exact mem_image_of_mem u (mem_univ i))
    have hde : ∀ {a b : ℕ}, a < b → b < 5 →
        (vertexSet Aᶜ ⊆ {a, b} ∨ vertexSet A ⊆ {a, b}) → ∀ j, de a b j = M.d j := by
      intro a b hab hb hst j
      have hmap : ({a, b} : Finset ℕ) =
          ({⟨a, hab.trans hb⟩, ⟨b, hb⟩} : Finset (Fin 5)).map Fin.valEmbedding := by simp
      rw [hmap] at hst
      simp only [de, dif_pos (And.intro (hab.trans hb) hb)]
      refine if_pos (hst.imp (fun h => mem_filter.2 ⟨mem_univ _, hab, map_subset_map.1 h⟩)
        fun h => mem_filter.2 ⟨mem_univ _, hab, ?_⟩)
      rw [compl_compl]
      exact map_subset_map.1 h
    have hinner : ∀ i i' : Fin 5, i ≠ i' →
        (vertexSet Aᶜ ⊆ {u i, u i'} ∨ vertexSet A ⊆ {u i, u i'}) →
          symmEdgeWeights D.star de (u i) (u i') = M.d := by
      intro i i' hne hst
      funext j
      unfold symmEdgeWeights
      rcases (hu.ne hne).lt_or_gt with h | h
      · rw [if_pos h, hde h (hlt i') hst]
      · rw [if_neg (lt_asymm h), hde h (hlt i) (by rwa [pair_comm]), ← D.d_star,
          Equiv.apply_symm_apply]
    constructor
    · intro h13 e01 e02 e03 e04 e12 e14 e23 e24 e34 s012 s014 s023 s034 s124 s234
      intros
      beta_reduce
      rw [hinner 1 3 (by decide) (h13.imp (fun h => h.le) fun h => h.le)]
      exact h23 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · intro h1 e02 e03 e04 e23 e24 e34 s023 s024 s034 s234
      intros
      have hat : ∀ {X : Finset ℕ}, X = {u 1} → ∀ i i' : Fin 5, (i = 1 ∨ i' = 1) →
          X ⊆ {u i, u i'} := fun hX i i' hi => by
        rw [hX]
        rcases hi with rfl | rfl <;> simp
      have hw : ∀ i i' : Fin 5, i ≠ i' → (i = 1 ∨ i' = 1) →
          symmEdgeWeights D.star de (u i) (u i') = M.d := fun i i' hne hi =>
        hinner i i' hne (h1.imp (fun h => hat h i i' hi) fun h => hat h i i' hi)
      simp only [hw 0 1 (by decide) (Or.inr rfl), hw 1 2 (by decide) (Or.inl rfl),
        hw 1 3 (by decide) (Or.inl rfl), hw 1 4 (by decide) (Or.inl rfl)]
      exact h14 _ _ _ _ _ _ _ _ _ _
  cases σ
  · exact key P hP hP'
  · have h := key Pᶜ hP' (by rwa [compl_compl])
    rw [compl_compl] at h
    exact h.symm

end ShortProofs.TuraevViroRelative
