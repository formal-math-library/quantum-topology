import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagFaces

/-!
# Facets of flags with a common rest

A face of a facet of a flag is a face of the flag. So a cocycle that vanishes on facets with the
same rest is read on a flag at its prefix in the core.

## Main results

* `Canon.EndingFlag.mem_image_seq_of_incidence`
* `Canon.EndingFlag.facet_value_eq_of_prefix`
-/

noncomputable section

open Finset

namespace Canon.EndingFlag

variable {V ι : Type*} [DecidableEq V] {lt : ι → ι → Prop} {q : ι → Prop} {m : ℕ}

/-- A face of a facet is a face of the flag. -/
theorem mem_image_seq_of_incidence [DecidableEq ι] {r s : EndingFlag lt q m}
    (h : incidence r s ≠ 0) {x : ι} (hx : x ∈ univ.image (r.seq rfl)) :
    x ∈ univ.image (s.seq rfl) := by
  obtain ⟨j, hj⟩ := exists_of_incidence rfl (deg_of_incidence h) h
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  refine mem_image.2 ⟨Fin.cast (by rw [deg_of_incidence h]) (j.succAbove i), mem_univ _, ?_⟩
  rw [hj]
  rfl

variable {face : ι → Finset V} {C : Finset V}

/-- A cocycle that vanishes on facets with the same rest takes on a facet `(f, x)` of `(f, b, t)`
the value at `(B, x)` and `(B, b, t)`, for a face `B` of the core between `f` and `b`. -/
theorem facet_value_eq_of_prefix [IsTrans ι lt] (hm : 3 ≤ m)
    {p : ι → Prop} {A : Type*} [AddCommGroup A]
    {χ : EndingFlag lt q m → EndingFlag lt q m → A}
    (hχ : ∀ r u u' s, ¬p r.first → incidence r u ≠ 0 → incidence u s ≠ 0 → incidence r u' ≠ 0 →
      incidence u' s ≠ 0 → χ r u + χ u s = χ r u' + χ u' s)
    (hsame : ∀ r s, incidence r s ≠ 0 → (∀ i, p (s.seq rfl i) → ∃ j, r.seq rfl j = s.seq rfl i) →
      χ r s = 0)
    (hinc : ∀ (r s : EndingFlag lt q m) (k : ℕ) (hr : r.deg = k) (hs : s.deg = k + 1)
      (j : Fin (k + 2)), r.seq hr = s.seq hs ∘ j.succAbove → incidence r s ≠ 0)
    {f B x b t : ι} (hfB : lt f B) (hBb : lt B b) (hbt : lt b t) (hx : x = b ∨ x = t)
    (hf : ¬p f) (hB : ¬p B) {r s r' s' : EndingFlag lt q m}
    (hr : ∃ h : r.deg = 1, r.seq h = ![f, x]) (hs : ∃ h : s.deg = 2, s.seq h = ![f, b, t])
    (hr' : ∃ h : r'.deg = 1, r'.seq h = ![B, x])
    (hs' : ∃ h : s'.deg = 2, s'.seq h = ![B, b, t]) :
    χ r s = χ r' s' := by
  obtain ⟨hr1, hr⟩ := hr
  obtain ⟨hs2, hs⟩ := hs
  obtain ⟨hr1', hr'⟩ := hr'
  obtain ⟨hs2', hs'⟩ := hs'
  have hqx : q x := by
    have := r.mem_last
    rwa [← r.seq_last hr1, hr] at this
  have hqt : q t := by
    have := s.mem_last
    rwa [← s.seq_last hs2, hs] at this
  have hBx : lt B x := hx.elim (fun e => e ▸ hBb) fun e => e ▸ _root_.trans hBb hbt
  obtain ⟨R, hR, hRs⟩ := exists_seq_eq (lt := lt) (q := q) (m := m) (k := 2) (by omega)
    (f := ![f, B, x]) (fun i => by fin_cases i <;> assumption) hqx
  obtain ⟨S, hS, hSs⟩ := exists_seq_eq (lt := lt) (q := q) (m := m) (k := 3) hm
    (f := ![f, B, b, t]) (fun i => by fin_cases i <;> assumption) hqt
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, ![f, B, x] = ![f, B, b, t] ∘ j.succAbove := by
    rcases hx with rfl | rfl
    · exact ⟨3, by funext k; fin_cases k <;> rfl⟩
    · exact ⟨2, by funext k; fin_cases k <;> rfl⟩
  have hRS : incidence R S ≠ 0 := hinc R S 2 hR hS j (by rw [hRs, hSs, hj])
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, ∀ a, ![a, x] = ![a, b, t] ∘ i.succAbove := by
    rcases hx with rfl | rfl
    · exact ⟨2, fun a => by funext k; fin_cases k <;> rfl⟩
    · exact ⟨1, fun a => by funext k; fin_cases k <;> rfl⟩
  have hrs : incidence r s ≠ 0 := hinc r s 1 hr1 hs2 i (by rw [hr, hs, hi])
  have hrs' : incidence r' s' ≠ 0 := hinc r' s' 1 hr1' hs2' i (by rw [hr', hs', hi])
  have hsS : incidence s S ≠ 0 := hinc s S 2 hs2 hS 1 (by
    rw [hs, hSs]; funext k; fin_cases k <;> rfl)
  have hsS' : incidence s' S ≠ 0 := hinc s' S 2 hs2' hS 0 (by
    rw [hs', hSs]; funext k; fin_cases k <;> rfl)
  have hrR : incidence r R ≠ 0 := hinc r R 1 hr1 hR 1 (by
    rw [hr, hRs]; funext k; fin_cases k <;> rfl)
  have hrR' : incidence r' R ≠ 0 := hinc r' R 1 hr1' hR 0 (by
    rw [hr', hRs]; funext k; fin_cases k <;> rfl)
  have zero : ∀ {n l : ℕ} (u v : EndingFlag lt q m) (hu : u.deg = n) (hv : v.deg = l),
      incidence u v ≠ 0 → (∀ k, p (v.seq hv k) → ∃ k', u.seq hu k' = v.seq hv k) → χ u v = 0 := by
    intro n l u v hu hv h h'
    subst hu hv
    exact hsame u v h h'
  have h₁ : χ s S = 0 := zero s S hs2 hS hsS fun k hk => by
    rw [hSs] at hk ⊢; rw [hs]
    fin_cases k
    exacts [⟨0, rfl⟩, absurd hk hB, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have h₂ : χ s' S = 0 := zero s' S hs2' hS hsS' fun k hk => by
    rw [hSs] at hk ⊢; rw [hs']
    fin_cases k
    exacts [absurd hk hf, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have h₃ : χ r R = 0 := zero r R hr1 hR hrR fun k hk => by
    rw [hRs] at hk ⊢; rw [hr]
    fin_cases k
    exacts [⟨0, rfl⟩, absurd hk hB, ⟨1, rfl⟩]
  have h₄ : χ r' R = 0 := zero r' R hr1' hR hrR' fun k hk => by
    rw [hRs] at hk ⊢; rw [hr']
    fin_cases k
    exacts [absurd hk hf, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have e₁ := hχ r s R S (by rwa [← r.seq_zero hr1, hr]) hrs hsS hrR hRS
  have e₂ := hχ r' s' R S (by rwa [← r'.seq_zero hr1', hr']) hrs' hsS' hrR' hRS
  rw [h₁, h₃, add_zero, zero_add] at e₁
  rw [h₂, h₄, add_zero, zero_add] at e₂
  rw [e₁, e₂]

end Canon.EndingFlag
