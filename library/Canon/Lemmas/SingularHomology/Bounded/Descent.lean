/-
Descent of bounded cocycles along a cover without four common points.
-/
import Canon.Lemmas.SingularHomology.Bounded.Cochain
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-!
# Descent of bounded cocycles along a cover

Let `U` be a family of sets such that no four of them meet, with sets `T₁ a ⊇ U a`, sets
`T₂ a b ⊇ U a ∩ U b` in `T₁ a ∩ T₁ b` and sets `T₃ a b c ⊇ U a ∩ U b ∩ U c` in the three sets
`T₂` of its indices, all with bounded primitives relative to `A`.  Then a bounded 3-cocycle that
vanishes on `A` is, on the simplices that lie in one member of `U`, the coboundary of a cochain
that vanishes on `A`.

Route: the zigzag of the double complex of the cover, each simplex labelled by the least member
containing it, so that the labels along a flag of faces decrease and no signs have to be chosen.

## Main results

* `SingularSubdivision.exists_cobdry_eq_of_isSmall`: the primitive on the small simplices.
-/

noncomputable section

open Set

namespace SingularSubdivision

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [LinearOrder ι] [Fintype ι]

open Classical in
/-- The least index of a member of the family containing a simplex, or a default. -/
def leastLabel [Inhabited ι] (U : ι → Set X) {n : ℕ} (σ : C(Splx n, X)) : ι :=
  if h : (Finset.univ.filter fun a => range σ ⊆ U a).Nonempty then
    (Finset.univ.filter fun a => range σ ⊆ U a).min' h
  else default

theorem leastLabel_spec [Inhabited ι] {U : ι → Set X} {n : ℕ} {σ : C(Splx n, X)} {a : ι}
    (h : range σ ⊆ U a) : range σ ⊆ U (leastLabel U σ) ∧ leastLabel U σ ≤ a := by
  classical
  have ha : a ∈ Finset.univ.filter fun a => range σ ⊆ U a := by simpa using h
  rw [leastLabel, dif_pos ⟨a, ha⟩]
  refine ⟨?_, Finset.min'_le _ _ ha⟩
  have h' := Finset.min'_mem (Finset.univ.filter fun a => range σ ⊆ U a) ⟨a, ha⟩
  exact (Finset.mem_filter.1 h').2

/-- A bounded cocycle is a coboundary on the simplices that are small for a cover without four
common points whose intersections lie in nested sets with bounded primitives. -/
theorem exists_cobdry_eq_of_isSmall {A : Set X} (U T₁ : ι → Set X) (T₂ : ι → ι → Set X)
    (T₃ : ι → ι → ι → Set X)
    (h₁ : ∀ a, HasBoundedPrimitives (T₁ a) A ∧ U a ⊆ T₁ a)
    (h₂ : ∀ a b, b < a → (U a ∩ U b).Nonempty →
      HasBoundedPrimitives (T₂ a b) A ∧ U a ∩ U b ⊆ T₂ a b ∧ T₂ a b ⊆ T₁ a ∩ T₁ b)
    (h₃ : ∀ a b c, b < a → c < b → (U a ∩ U b ∩ U c).Nonempty →
      HasBoundedPrimitives (T₃ a b c) A ∧ U a ∩ U b ∩ U c ⊆ T₃ a b c ∧
        T₃ a b c ⊆ T₂ a b ∩ T₂ a c ∩ T₂ b c)
    (h₄ : ∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅)
    (f : C(Splx 3, X) → ℝ) (hf : IsBoundedRel A f) (hcyc : ∀ σ, cobdry X 3 f σ = 0) :
    ∃ G : C(Splx 2, X) → ℝ, (∀ σ : C(Splx 2, X), range σ ⊆ A → G σ = 0) ∧
      ∀ σ : C(Splx 3, X), (∃ a, range σ ⊆ U a) → cobdry X 2 G σ = f σ := by
  classical
  by_cases hι : Nonempty ι
  swap
  · exact ⟨fun _ => 0, fun _ _ => rfl, fun σ ⟨a, _⟩ => (hι ⟨a⟩).elim⟩
  have : Inhabited ι := Classical.inhabited_of_nonempty hι
  -- the primitives on the members
  choose g hg hgf using fun a => (h₁ a).1 2 f hf fun σ _ => hcyc σ
  -- the primitives on the pairs
  have hpair : ∀ a b : ι, ∃ h : C(Splx 1, X) → ℝ, IsBoundedRel A h ∧ (a = b → ∀ e, h e = 0) ∧
      (b < a → (U a ∩ U b).Nonempty → ∀ τ : C(Splx 2, X), range τ ⊆ T₂ a b →
        cobdry X 1 h τ = g b τ - g a τ) := by
    intro a b
    by_cases hab : b < a ∧ (U a ∩ U b).Nonempty
    · obtain ⟨hT, -, hsub⟩ := h₂ a b hab.1 hab.2
      obtain ⟨h, hh, hhf⟩ := hT 1 _ ((hg b).sub (hg a)) fun σ hσ => by
        rw [cobdry_sub, hgf b σ (hσ.trans (hsub.trans inter_subset_right)),
          hgf a σ (hσ.trans (hsub.trans inter_subset_left)), sub_self]
      exact ⟨h, hh, fun he => absurd he hab.1.ne', fun _ _ => hhf⟩
    · exact ⟨fun _ => 0, .zero A, fun _ _ => rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hab⟩
  choose h hh hdiag hhf using hpair
  -- the primitives on the triples
  have htriple : ∀ a b c : ι, ∃ s : C(Splx 0, X) → ℝ, IsBoundedRel A s ∧
      (a = b ∨ b = c → ∀ v, s v = 0) ∧
      (b < a → c < b → (U a ∩ U b ∩ U c).Nonempty → ∀ e : C(Splx 1, X), range e ⊆ T₃ a b c →
        cobdry X 0 s e = h b c e - h a c e + h a b e) := by
    intro a b c
    by_cases habc : b < a ∧ c < b ∧ (U a ∩ U b ∩ U c).Nonempty
    · obtain ⟨hba, hcb, hne⟩ := habc
      obtain ⟨hT, -, hsub⟩ := h₃ a b c hba hcb hne
      obtain ⟨v, ⟨hva, hvb⟩, hvc⟩ := hne
      obtain ⟨s, hs, hsf⟩ := hT 0 _ (((hh b c).sub (hh a c)).add (hh a b)) fun σ hσ => by
        have hs' := hσ.trans hsub
        rw [cobdry_add, cobdry_sub,
          hhf b c hcb ⟨v, hvb, hvc⟩ σ (hs'.trans inter_subset_right),
          hhf a c (hcb.trans hba) ⟨v, hva, hvc⟩ σ
            (hs'.trans (inter_subset_left.trans inter_subset_right)),
          hhf a b hba ⟨v, hva, hvb⟩ σ (hs'.trans (inter_subset_left.trans inter_subset_left))]
        ring
      exact ⟨s, hs, fun he => (he.elim (fun e => absurd e hba.ne') fun e => absurd e hcb.ne'),
        fun _ _ _ => hsf⟩
    · exact ⟨fun _ => 0, .zero A, fun _ _ => rfl, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ habc⟩
  choose s hs hsdiag hsf using htriple
  let Ψ : ι → ι → C(Splx 0, X) → ℝ := fun b c v => s b c (leastLabel U v) v
  let Φ : ι → C(Splx 1, X) → ℝ := fun b e =>
    h b (leastLabel U e) e - cobdry X 0 (Ψ b (leastLabel U e)) e
  let G : C(Splx 2, X) → ℝ := fun τ =>
    g (leastLabel U τ) τ + cobdry X 1 (Φ (leastLabel U τ)) τ
  refine ⟨G, fun σ hσ => ?_, ?_⟩
  · have hΦ : ∀ b (e : C(Splx 1, X)), range e ⊆ A → Φ b e = 0 := fun b e he => by
      change _ - _ = _
      rw [(hh _ _).eq_zero e he, cobdry_eq_zero_of_forall (f := Ψ b (leastLabel U e)) fun i =>
        (hs _ _ _).eq_zero _ (range_comp_subset he _), sub_zero]
    change _ + _ = _
    rw [(hg _).eq_zero σ hσ,
      cobdry_eq_zero_of_forall (f := Φ (leastLabel U σ)) fun i =>
        hΦ _ _ (range_comp_subset hσ _),
      add_zero]
  rintro σ ⟨a₀, ha₀⟩
  obtain ⟨hσa, -⟩ := leastLabel_spec ha₀
  set a := leastLabel U σ
  -- the correction on each triangle of the simplex
  have key : ∀ i, G (σ.comp (face 2 i)) =
      g a (σ.comp (face 2 i)) + cobdry X 1 (Φ a) (σ.comp (face 2 i)) := by
    intro i
    set τ := σ.comp (face 2 i)
    have hτa : range τ ⊆ U a := range_comp_subset hσa _
    obtain ⟨hτb, hba⟩ := leastLabel_spec hτa
    change g (leastLabel U τ) τ + cobdry X 1 (Φ (leastLabel U τ)) τ = _
    set b := leastLabel U τ
    rcases hba.eq_or_lt with hba | hba
    · rw [hba]
    have hne : (U a ∩ U b).Nonempty :=
      ⟨τ (stdSimplex.vertex 0), hτa ⟨_, rfl⟩, hτb ⟨_, rfl⟩⟩
    have hτT : range τ ⊆ T₂ a b :=
      fun x hx => (h₂ a b hba hne).2.1 ⟨hτa hx, hτb hx⟩
    have hg' : g b τ = g a τ + cobdry X 1 (h a b) τ := by
      rw [hhf a b hba hne τ hτT]
      ring
    -- on an edge the corrections differ by a coboundary of one function
    have hedge : ∀ j, h a b (τ.comp (face 1 j)) + Φ b (τ.comp (face 1 j)) =
        Φ a (τ.comp (face 1 j)) + cobdry X 0 (Ψ a b) (τ.comp (face 1 j)) := by
      intro j
      set e := τ.comp (face 1 j)
      have hea : range e ⊆ U a := range_comp_subset hτa _
      have heb : range e ⊆ U b := range_comp_subset hτb _
      obtain ⟨hec, hcb⟩ := leastLabel_spec heb
      change h a b e + (h b _ e - cobdry X 0 (Ψ b _) e) =
        h a _ e - cobdry X 0 (Ψ a _) e + _
      set c := leastLabel U e
      rcases hcb.eq_or_lt with hcb | hcb
      · rw [hcb, hdiag b b rfl e,
          cobdry_eq_zero_of_forall (f := Ψ b b) fun k => hsdiag _ _ _ (Or.inl rfl) _]
        ring
      have hne₃ : (U a ∩ U b ∩ U c).Nonempty :=
        ⟨e (stdSimplex.vertex 0), ⟨hea ⟨_, rfl⟩, heb ⟨_, rfl⟩⟩, hec ⟨_, rfl⟩⟩
      have heT : range e ⊆ T₃ a b c := fun x hx =>
        (h₃ a b c hba hcb hne₃).2.1 ⟨⟨hea hx, heb hx⟩, hec hx⟩
      -- at a vertex the four functions satisfy the cocycle identity
      have hvertex : cobdry X 0 (fun v => s a b c v - Ψ b c v) e =
          cobdry X 0 (fun v => Ψ a b v - Ψ a c v) e := by
        refine cobdry_congr fun k => ?_
        set v := e.comp (face 0 k)
        have hvc : range v ⊆ U c := range_comp_subset hec _
        obtain ⟨hvd, hdc⟩ := leastLabel_spec hvc
        change s a b c v - s b c (leastLabel U v) v =
          s a b (leastLabel U v) v - s a c (leastLabel U v) v
        set d := leastLabel U v
        rcases hdc.eq_or_lt with hdc | hdc
        · rw [hdc, hsdiag b c c (Or.inr rfl), hsdiag a c c (Or.inr rfl)]
        refine absurd ?_ (not_nonempty_iff_eq_empty.2 (h₄ a b c d hba hcb hdc))
        refine ⟨v (stdSimplex.vertex 0), ⟨⟨?_, ?_⟩, hvc ⟨_, rfl⟩⟩, hvd ⟨_, rfl⟩⟩
        · exact hea (range_comp_subset le_rfl _ ⟨_, rfl⟩)
        · exact heb (range_comp_subset le_rfl _ ⟨_, rfl⟩)
      rw [cobdry_sub, cobdry_sub] at hvertex
      have hs' := hsf a b c hba hcb hne₃ e heT
      linear_combination hvertex - hs'
    rw [hg', add_assoc, ← cobdry_add,
      cobdry_congr (g := fun e => Φ a e + cobdry X 0 (Ψ a b) e) hedge, cobdry_add, cobdry_cobdry,
      add_zero]
  rw [cobdry_congr (g := fun τ => g a τ + cobdry X 1 (Φ a) τ) key, cobdry_add, cobdry_cobdry,
    add_zero]
  exact hgf a σ (hσa.trans (h₁ a).2)

end SingularSubdivision
