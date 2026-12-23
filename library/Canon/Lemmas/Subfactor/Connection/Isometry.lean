/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Basic

/-!
# The transfer matrix of a biunitary connection is unitary

For a `Subfactor.Connection` `γ` the transfer matrix of `n` cells, with entries `γ.amp ξ η e ê`,
is an isometry (`Subfactor.Connection.sum_conj_amp_mul_amp`, from the unitarity of the cells in
their columns) and a coisometry (`Subfactor.Connection.sum_amp_mul_conj_amp`, from the unitarity
in their rows), between the space of the pairs `(ξ, ê)` with `s ê` the end of `ξ` and the space
of the pairs `(e, η)` with `t e` the start of `η`.
-/

open scoped ComplexConjugate

namespace Subfactor

/-- Reordering a double sum of products of two linear combinations. -/
theorem sum_sum_mul_sum_mul_sum {α β ι κ R : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [Fintype κ] [CommSemiring R] (a : α → β → ι → R) (b : α → β → κ → R) (u : ι → R)
    (v : κ → R) :
    ∑ x, ∑ y, (∑ i, a x y i * u i) * (∑ j, b x y j * v j) =
      ∑ i, ∑ j, u i * v j * ∑ x, ∑ y, a x y i * b x y j := by
  calc ∑ x, ∑ y, (∑ i, a x y i * u i) * (∑ j, b x y j * v j)
      = ∑ x, ∑ y, ∑ i, ∑ j, (a x y i * u i) * (b x y j * v j) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_mul_sum _ _ _ _
    _ = ∑ x, ∑ i, ∑ y, ∑ j, (a x y i * u i) * (b x y j * v j) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ y, ∑ j, (a x y i * u i) * (b x y j * v j) := Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ j, ∑ y, (a x y i * u i) * (b x y j * v j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ x, ∑ y, (a x y i * u i) * (b x y j * v j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, u i * v j * ∑ x, ∑ y, a x y i * b x y j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring

/-- Reordering a double sum of products of two linear combinations whose coefficients depend on
the second summation variable. -/
theorem sum_sum_mul_sum_mul_sum' {α β ι κ R : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [Fintype κ] [CommSemiring R] (a : α → ι → R) (b : α → κ → R) (u : β → ι → R)
    (v : β → κ → R) :
    ∑ x, ∑ y, (∑ i, a x i * u y i) * (∑ j, b x j * v y j) =
      ∑ i, ∑ j, (∑ y, u y i * v y j) * ∑ x, a x i * b x j := by
  calc ∑ x, ∑ y, (∑ i, a x i * u y i) * (∑ j, b x j * v y j)
      = ∑ x, ∑ y, ∑ i, ∑ j, (a x i * u y i) * (b x j * v y j) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_mul_sum _ _ _ _
    _ = ∑ x, ∑ i, ∑ y, ∑ j, (a x i * u y i) * (b x j * v y j) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ y, ∑ j, (a x i * u y i) * (b x j * v y j) := Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ j, ∑ y, (a x i * u y i) * (b x j * v y j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ x, ∑ y, (a x i * u y i) * (b x j * v y j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, (∑ y, u y i * v y j) * ∑ x, a x i * b x j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_mul_sum, Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

namespace StringGraph.Path

variable {K : StringGraph}

/-- Paths of length `0` with the same end point are equal. -/
theorem eq_of_last_eq {p q : K.Path 0} (h : p.last = q.last) : p = q :=
  Path.ext fun i => by
    have hi : i = Fin.last 0 := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    rw [hi]
    exact h

end StringGraph.Path

namespace Connection

variable {K L : StringGraph} (γ : Connection K L)

/-- The transfer matrix is an isometry. -/
theorem sum_conj_amp_mul_amp {n : ℕ} (ξ ξ' : K.Path n) (ê ê' : γ.E) :
    ∑ e, ∑ η, conj (γ.amp ξ η e ê) * γ.amp ξ' η e ê' =
      if ξ = ξ' ∧ ê = ê' ∧ γ.s ê = ξ.last then 1 else 0 := by
  induction n generalizing ê ê' with
  | zero =>
    by_cases hc : ê = ê' ∧ γ.s ê = ξ.last ∧ γ.s ê = ξ'.last
    · obtain ⟨rfl, hs, hs'⟩ := hc
      have hξ : ξ = ξ' := StringGraph.Path.eq_of_last_eq (hs.symm.trans hs')
      subst hξ
      rw [if_pos ⟨rfl, rfl, hs⟩, Finset.sum_eq_single ê]
      · have hst : L.start (γ.t ê) := (γ.start_iff ê).mp (hs ▸ ξ.2.1)
        rw [StringGraph.Path.sum_zero, Finset.sum_eq_single (γ.t ê)]
        · rw [dif_pos hst, amp_zero, if_pos ⟨rfl, hs, rfl⟩, map_one, one_mul]
        · intro w _ hw
          by_cases hws : L.start w
          · rw [dif_pos hws, amp_zero, if_neg fun hh => hw hh.2.2.symm, map_zero, zero_mul]
          · rw [dif_neg hws]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro e _ he
        exact Finset.sum_eq_zero fun η _ => by
          rw [amp_zero, if_neg fun hh => he hh.1, map_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hneg : ¬ (ξ = ξ' ∧ ê = ê' ∧ γ.s ê = ξ.last) := fun hh =>
        hc ⟨hh.2.1, hh.2.2, hh.1 ▸ hh.2.2⟩
      rw [if_neg hneg]
      refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun η _ => ?_
      rw [amp_zero, amp_zero]
      by_cases h1 : e = ê ∧ γ.s e = ξ.last ∧ γ.t e = η.last
      · by_cases h2 : e = ê' ∧ γ.s e = ξ'.last ∧ γ.t e = η.last
        · exact absurd ⟨h1.1.symm.trans h2.1, h1.1 ▸ h1.2.1, h1.1 ▸ h2.2.1⟩ hc
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, map_zero, zero_mul]
  | succ n ih =>
    by_cases hc : γ.s ê = ξ.last ∧ γ.s ê' = ξ'.last ∧ γ.t ê = γ.t ê'
    swap
    · have hneg : ¬ (ξ = ξ' ∧ ê = ê' ∧ γ.s ê = ξ.last) := fun hh =>
        hc ⟨hh.2.2, by rw [← hh.2.1, ← hh.1]; exact hh.2.2, by rw [hh.2.1]⟩
      rw [if_neg hneg]
      refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun η _ => ?_
      by_cases h1 : γ.s ê = ξ.last
      · by_cases h2 : γ.s ê' = ξ'.last
        · have h3 : γ.t ê ≠ γ.t ê' := fun h => hc ⟨h1, h2, h⟩
          by_cases h4 : γ.t ê = η.last
          · rw [γ.amp_eq_zero_of_t_ne (fun h => h3 (h4.trans h.symm)) ξ' e, mul_zero]
          · rw [γ.amp_eq_zero_of_t_ne h4 ξ e, map_zero, zero_mul]
        · rw [γ.amp_eq_zero_of_s_ne h2 η e, mul_zero]
      · rw [γ.amp_eq_zero_of_s_ne h1 η e, map_zero, zero_mul]
    · obtain ⟨hs, hs', ht⟩ := hc
      have step1 : ∀ e, ∑ η : L.Path (n + 1), conj (γ.amp ξ η e ê) * γ.amp ξ' η e ê' =
          ∑ η₀ : L.Path n, (∑ f, conj (γ.amp ξ.init η₀ e f) * conj (γ.W f ê)) *
            (∑ f, γ.amp ξ'.init η₀ e f * γ.W f ê') := by
        intro e
        rw [StringGraph.sum_path_succ]
        refine Finset.sum_congr rfl fun η₀ _ => ?_
        rw [Finset.sum_eq_single (γ.t ê)]
        · by_cases hadj : L.adj η₀.last (γ.t ê)
          · rw [dif_pos hadj, amp_succ, amp_succ, StringGraph.Path.last_snoc,
              StringGraph.Path.init_snoc, if_pos ⟨hs, rfl⟩, if_pos ⟨hs', ht.symm⟩, map_sum]
            simp only [map_mul]
          · rw [dif_neg hadj]
            have h0 : ∑ f, conj (γ.amp ξ.init η₀ e f) * conj (γ.W f ê) = 0 :=
              Finset.sum_eq_zero fun f _ => by
                by_cases hf : γ.t f = η₀.last
                · rw [γ.W_eq_zero f ê fun h => hadj (hf ▸ h.2), map_zero, mul_zero]
                · rw [γ.amp_eq_zero_of_t_ne hf, map_zero, zero_mul]
            rw [h0, zero_mul]
        · intro w _ hw
          by_cases hadj : L.adj η₀.last w
          · rw [dif_pos hadj, amp_succ, StringGraph.Path.last_snoc,
              if_neg fun h => hw h.2.symm, map_zero, zero_mul]
          · rw [dif_neg hadj]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun e _ => step1 e,
        sum_sum_mul_sum_mul_sum (fun e η₀ f => conj (γ.amp ξ.init η₀ e f))
          (fun e η₀ f => γ.amp ξ'.init η₀ e f) (fun f => conj (γ.W f ê)) (fun f => γ.W f ê')]
      simp only [ih]
      by_cases hi : ξ.init = ξ'.init
      · have h1 : ∀ f f', conj (γ.W f ê) * γ.W f' ê' *
            (if ξ.init = ξ'.init ∧ f = f' ∧ γ.s f = ξ.init.last then (1 : ℂ) else 0) =
            if f = f' then (if γ.s f = ξ.init.last then conj (γ.W f ê) * γ.W f ê' else 0)
              else 0 := by
          intro f f'
          by_cases hff : f = f'
          · subst hff
            by_cases hsf : γ.s f = ξ.init.last
            · rw [if_pos ⟨hi, rfl, hsf⟩, if_pos rfl, if_pos hsf, mul_one]
            · rw [if_neg fun hh => hsf hh.2.2, if_pos rfl, if_neg hsf, mul_zero]
          · rw [if_neg fun hh => hff hh.2.1, if_neg hff, mul_zero]
        simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [γ.unitary_right ê ê' ξ.init.last ht (hs ▸ ξ.adj_init_last)
          (hs' ▸ hi ▸ ξ'.adj_init_last)]
        by_cases hee : ê = ê'
        · subst hee
          rw [if_pos rfl, if_pos ⟨StringGraph.Path.eq_iff_init_last.mpr ⟨hi,
            (hs.symm.trans hs')⟩, rfl, hs⟩]
        · rw [if_neg hee, if_neg fun hh => hee hh.2.1]
      · rw [if_neg fun hh => hi (by rw [hh.1])]
        exact Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun f' _ => by
          rw [if_neg fun hh => hi hh.1, mul_zero]

/-- The transfer matrix is a coisometry. -/
theorem sum_amp_mul_conj_amp {n : ℕ} (η η' : L.Path n) (e e' : γ.E) :
    ∑ ξ, ∑ ê, γ.amp ξ η e ê * conj (γ.amp ξ η' e' ê) =
      if η = η' ∧ e = e' ∧ γ.t e = η.1 0 then 1 else 0 := by
  induction n with
  | zero =>
    by_cases hc : e = e' ∧ γ.t e = η.last ∧ γ.t e = η'.last
    · obtain ⟨rfl, ht, ht'⟩ := hc
      have hη : η = η' := StringGraph.Path.eq_of_last_eq (ht.symm.trans ht')
      subst hη
      have hpos : η = η ∧ e = e ∧ γ.t e = η.1 0 := ⟨rfl, rfl, ht⟩
      have hst : K.start (γ.s e) := (γ.start_iff e).mpr (ht ▸ η.2.1)
      rw [if_pos hpos, StringGraph.Path.sum_zero, Finset.sum_eq_single (γ.s e)]
      · rw [dif_pos hst, Finset.sum_eq_single e]
        · rw [amp_zero, if_pos ⟨rfl, rfl, ht⟩, map_one, one_mul]
        · intro ê _ hê
          have h1 : ¬ (e = ê ∧ γ.s e = (StringGraph.Path.ofVertex (γ.s e) hst).last ∧
              γ.t e = η.last) := fun hh => hê hh.1.symm
          rw [amp_zero, if_neg h1, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro w _ hw
        by_cases hws : K.start w
        · rw [dif_pos hws]
          exact Finset.sum_eq_zero fun ê _ => by
            have h1 : ¬ (e = ê ∧ γ.s e = (StringGraph.Path.ofVertex w hws).last ∧
                γ.t e = η.last) := fun hh => hw hh.2.1.symm
            rw [amp_zero, if_neg h1, zero_mul]
        · rw [dif_neg hws]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hneg : ¬ (η = η' ∧ e = e' ∧ γ.t e = η.1 0) := fun hh =>
        hc ⟨hh.2.1, hh.2.2, hh.1 ▸ hh.2.2⟩
      rw [if_neg hneg]
      refine Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun ê _ => ?_
      rw [amp_zero, amp_zero]
      by_cases h1 : e = ê ∧ γ.s e = ξ.last ∧ γ.t e = η.last
      · by_cases h2 : e' = ê ∧ γ.s e' = ξ.last ∧ γ.t e' = η'.last
        · exact absurd ⟨h1.1.trans h2.1.symm, h1.2.2,
            by rw [h1.1.trans h2.1.symm]; exact h2.2.2⟩ hc
        · rw [if_neg h2, map_zero, mul_zero]
      · rw [if_neg h1, zero_mul]
  | succ n ih =>
    by_cases hl : η.last = η'.last
    swap
    · have hneg : ¬ (η = η' ∧ e = e' ∧ γ.t e = η.1 0) := fun hh => hl (by rw [hh.1])
      rw [if_neg hneg]
      refine Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun ê _ => ?_
      by_cases h4 : γ.t ê = η.last
      · rw [γ.amp_eq_zero_of_t_ne (fun h => hl (h4.symm.trans h)) ξ e', map_zero, mul_zero]
      · rw [γ.amp_eq_zero_of_t_ne h4 ξ e, zero_mul]
    · have step1 : ∑ ξ : K.Path (n + 1), ∑ ê, γ.amp ξ η e ê * conj (γ.amp ξ η' e' ê) =
          ∑ ξ₀ : K.Path n, ∑ ê, (∑ f, γ.amp ξ₀ η.init e f *
              (if γ.t ê = η.last then γ.W f ê else 0)) *
            (∑ f, conj (γ.amp ξ₀ η'.init e' f) * conj (γ.W f ê)) := by
        rw [StringGraph.sum_path_succ]
        refine Finset.sum_congr rfl fun ξ₀ _ => ?_
        have h1 : ∀ w, (if h : K.adj ξ₀.last w then
              ∑ ê, γ.amp (ξ₀.snoc w h) η e ê * conj (γ.amp (ξ₀.snoc w h) η' e' ê) else 0) =
            ∑ ê, if γ.s ê = w then (∑ f, γ.amp ξ₀ η.init e f *
                (if γ.t ê = η.last then γ.W f ê else 0)) *
              (∑ f, conj (γ.amp ξ₀ η'.init e' f) * conj (γ.W f ê)) else 0 := by
          intro w
          by_cases hadj : K.adj ξ₀.last w
          · rw [dif_pos hadj]
            refine Finset.sum_congr rfl fun ê _ => ?_
            rw [amp_succ, amp_succ, StringGraph.Path.last_snoc, StringGraph.Path.init_snoc]
            by_cases hsw : γ.s ê = w
            · by_cases hte : γ.t ê = η.last
              · rw [if_pos ⟨hsw, hte⟩, if_pos ⟨hsw, hl ▸ hte⟩, if_pos hsw, map_sum]
                simp only [map_mul, if_pos hte]
              · have h2 : ¬ (γ.s ê = w ∧ γ.t ê = η.last) := fun hh => hte hh.2
                rw [if_neg h2, zero_mul, if_pos hsw]
                simp only [if_neg hte, mul_zero, Finset.sum_const_zero, zero_mul]
            · have h2 : ¬ (γ.s ê = w ∧ γ.t ê = η.last) := fun hh => hsw hh.1
              rw [if_neg h2, zero_mul, if_neg hsw]
          · rw [dif_neg hadj]
            symm
            refine Finset.sum_eq_zero fun ê _ => ?_
            by_cases hsw : γ.s ê = w
            · rw [if_pos hsw]
              have h0 : ∑ f, γ.amp ξ₀ η.init e f * (if γ.t ê = η.last then γ.W f ê else 0) = 0 :=
                Finset.sum_eq_zero fun f _ => by
                  by_cases hf : γ.s f = ξ₀.last
                  · rw [γ.W_eq_zero f ê fun h => hadj (hsw ▸ hf ▸ h.1), ite_self, mul_zero]
                  · rw [γ.amp_eq_zero_of_s_ne hf, zero_mul]
              rw [h0, zero_mul]
            · rw [if_neg hsw]
        rw [Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ê _ => ?_
        rw [Finset.sum_ite_eq]
        exact if_pos (Finset.mem_univ _)
      rw [step1, sum_sum_mul_sum_mul_sum' (fun ξ₀ f => γ.amp ξ₀ η.init e f)
        (fun ξ₀ f => conj (γ.amp ξ₀ η'.init e' f))
        (fun ê f => if γ.t ê = η.last then γ.W f ê else 0) (fun ê f => conj (γ.W f ê))]
      have h2 : ∀ f f', (∑ ê, (if γ.t ê = η.last then γ.W f ê else 0) * conj (γ.W f' ê)) *
          ∑ ξ₀, γ.amp ξ₀ η.init e f * conj (γ.amp ξ₀ η'.init e' f') =
          if f = f' then ∑ ξ₀, γ.amp ξ₀ η.init e f * conj (γ.amp ξ₀ η'.init e' f) else 0 := by
        intro f f'
        by_cases hgood : γ.t f = η.init.last ∧ γ.t f' = η'.init.last ∧ γ.s f = γ.s f'
        · obtain ⟨htf, htf', hsf⟩ := hgood
          have hu := γ.unitary_left f f' η.last hsf (htf ▸ η.adj_init_last)
            (htf' ▸ hl ▸ η'.adj_init_last)
          have hu' : ∑ ê, (if γ.t ê = η.last then γ.W f ê else 0) * conj (γ.W f' ê) =
              if f = f' then 1 else 0 := by
            rw [← hu]
            exact Finset.sum_congr rfl fun ê _ => by
              by_cases hte : γ.t ê = η.last
              · rw [if_pos hte, if_pos hte]
              · rw [if_neg hte, if_neg hte, zero_mul]
          rw [hu']
          by_cases hff : f = f'
          · subst hff
            rw [if_pos rfl, if_pos rfl, one_mul]
          · rw [if_neg hff, if_neg hff, zero_mul]
        · have h0 : ∑ ξ₀, γ.amp ξ₀ η.init e f * conj (γ.amp ξ₀ η'.init e' f') = 0 :=
            Finset.sum_eq_zero fun ξ₀ _ => by
              by_cases h3 : γ.t f = η.init.last
              · by_cases h4 : γ.t f' = η'.init.last
                · have h5 : γ.s f ≠ γ.s f' := fun h => hgood ⟨h3, h4, h⟩
                  by_cases h6 : γ.s f = ξ₀.last
                  · rw [γ.amp_eq_zero_of_s_ne (fun h => h5 (h6.trans h.symm)) η'.init e',
                      map_zero, mul_zero]
                  · rw [γ.amp_eq_zero_of_s_ne h6 η.init e, zero_mul]
                · rw [γ.amp_eq_zero_of_t_ne h4 ξ₀ e', map_zero, mul_zero]
              · rw [γ.amp_eq_zero_of_t_ne h3 ξ₀ e, zero_mul]
          rw [h0, mul_zero]
          by_cases hff : f = f'
          · subst hff
            rw [if_pos rfl, h0]
          · rw [if_neg hff]
      simp only [h2, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_comm, ih η.init η'.init]
      by_cases hi : η.init = η'.init ∧ e = e' ∧ γ.t e = η.init.1 0
      · rw [if_pos hi, if_pos ⟨StringGraph.Path.eq_iff_init_last.mpr ⟨hi.1, hl⟩, hi.2.1, hi.2.2⟩]
      · have hneg : ¬ (η = η' ∧ e = e' ∧ γ.t e = η.1 0) := fun hh =>
          hi ⟨by rw [hh.1], hh.2.1, hh.2.2⟩
        rw [if_neg hi, if_neg hneg]

end Connection

end Subfactor
