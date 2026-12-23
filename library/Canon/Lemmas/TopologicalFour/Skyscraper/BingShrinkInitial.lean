/-
Thin solid tori are interlaced finitely often.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.BingShrinkSlab

/-!
# Thin solid tori are interlaced finitely often

After a map of a solid torus is squeezed towards the core circle, it is interlaced finitely often
for any two disjoint closed sets.

Route: a fine division of the core circle, the runs of equal labels merged.
-/

noncomputable section

open Set Function

namespace TopologicalFour.Skyscraper

variable {D X : Type*} {A B : Set X}

/-- Cuts of a segment, each piece of which misses one of two sets, merged into alternating
pieces. -/
private lemma exists_alternating (f : ℝ → X) (a : ℕ → ℝ) (ha : ∀ i, a i < a (i + 1))
    (N : ℕ) (hN : 1 ≤ N)
    (h : ∀ i < N, (∀ t ∈ Icc (a i) (a (i + 1)), f t ∉ A) ∨
      ∀ t ∈ Icc (a i) (a (i + 1)), f t ∉ B) :
    ∃ (k : ℕ) (o : ℕ) (e : ℕ → ℝ), 1 ≤ k ∧ (∀ j < k, e j < e (j + 1)) ∧ e 0 = a 0 ∧ e k = a N ∧
      ∀ j < k, ∀ t ∈ Icc (e j) (e (j + 1)),
        (Even (j + o) → f t ∉ A) ∧ (Odd (j + o) → f t ∉ B) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rcases h 0 one_pos with h | h
    · refine ⟨1, 0, a, le_rfl, fun j _ => ha j, rfl, rfl, fun j hj t ht => ?_⟩
      obtain rfl : j = 0 := by omega
      exact ⟨fun _ => h t ht, fun ho => by simp at ho⟩
    · refine ⟨1, 1, a, le_rfl, fun j _ => ha j, rfl, rfl, fun j hj t ht => ?_⟩
      obtain rfl : j = 0 := by omega
      exact ⟨fun he => by simp at he, fun _ => h t ht⟩
  | succ N hN ih =>
    obtain ⟨k, o, e, hk, he, he0, hek, hs⟩ := ih fun i hi => h i (by omega)
    have hlast := h N (by omega)
    by_cases hsame : (Even (k - 1 + o) → ∀ t ∈ Icc (a N) (a (N + 1)), f t ∉ A) ∧
        (Odd (k - 1 + o) → ∀ t ∈ Icc (a N) (a (N + 1)), f t ∉ B)
    · refine ⟨k, o, Function.update e k (a (N + 1)), hk, fun j hj => ?_, ?_, by simp, ?_⟩
      · rw [Function.update_of_ne (by omega : j ≠ k)]
        rcases eq_or_ne (j + 1) k with h1 | h1
        · rw [h1, Function.update_self]
          have := he j hj
          rw [h1, hek] at this
          linarith [ha N]
        · rw [Function.update_of_ne h1]; exact he j hj
      · rw [Function.update_of_ne (by omega : 0 ≠ k), he0]
      · intro j hj t ht
        rw [Function.update_of_ne (by omega : j ≠ k)] at ht
        rcases eq_or_ne (j + 1) k with h1 | h1
        · rw [h1, Function.update_self] at ht
          obtain rfl : j = k - 1 := by omega
          rcases le_total t (a N) with h2 | h2
          · refine hs (k - 1) hj t ⟨ht.1, ?_⟩
            rw [h1, hek]; exact h2
          · exact ⟨fun hev => hsame.1 hev t ⟨h2, ht.2⟩, fun hod => hsame.2 hod t ⟨h2, ht.2⟩⟩
        · rw [Function.update_of_ne h1] at ht
          exact hs j hj t ht
    · refine ⟨k + 1, o, Function.update e (k + 1) (a (N + 1)), by omega, fun j hj => ?_, ?_,
        by simp, ?_⟩
      · rw [Function.update_of_ne (by omega : j ≠ k + 1)]
        rcases eq_or_ne j k with rfl | h1
        · rw [Function.update_self, hek]; exact ha N
        · rw [Function.update_of_ne (by omega : j + 1 ≠ k + 1)]; exact he j (by omega)
      · rw [Function.update_of_ne (by omega : 0 ≠ k + 1), he0]
      · intro j hj t ht
        rw [Function.update_of_ne (by omega : j ≠ k + 1)] at ht
        rcases eq_or_ne j k with rfl | h1
        · rw [Function.update_self, hek] at ht
          rcases Nat.even_or_odd (j - 1 + o) with hp | hp
          · refine ⟨fun hev => absurd hev (Nat.not_even_iff_odd.2 ?_), fun _ => ?_⟩
            · rw [show j + o = j - 1 + o + 1 by omega]; exact hp.add_one
            · rcases hlast with hl | hl
              · exact absurd ⟨fun _ => hl, fun ho => absurd hp (Nat.not_even_iff_odd.2 ho)⟩ hsame
              · exact hl t ht
          · refine ⟨fun _ => ?_, fun hod => absurd hod (Nat.not_odd_iff_even.2 ?_)⟩
            · rcases hlast with hl | hl
              · exact hl t ht
              · exact absurd ⟨fun he' => absurd hp (Nat.not_odd_iff_even.2 he'), fun _ => hl⟩ hsame
            · rw [show j + o = j - 1 + o + 1 by omega]; exact hp.add_one
        · rw [Function.update_of_ne (by omega : j + 1 ≠ k + 1)] at ht
          exact hs j (by omega) t ht

variable [TopologicalSpace D] [TopologicalSpace X]

/-- On the core circle any map is interlaced finitely often. -/
theorem exists_interlaced_core (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    {G : AddCircle (1 : ℝ) × D → X} (hG : Continuous G) (o : D) :
    ∃ n : ℕ, Interlaced A B G {o} n := by
  let f : ℝ → X := fun t => G ((t : AddCircle (1 : ℝ)), o)
  have hf : Continuous f := hG.comp ((AddCircle.continuous_mk' 1).prodMk continuous_const)
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ b : Bool, f ⁻¹' (if b then Aᶜ else Bᶜ) := fun t _ => by
    by_cases ht : f t ∈ A
    · exact mem_iUnion.2 ⟨false, fun hb => Set.disjoint_left.1 hAB ht hb⟩
    · exact mem_iUnion.2 ⟨true, ht⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun b => by cases b <;> [exact hB.isOpen_compl.preimage hf; exact hA.isOpen_compl.preimage hf])
    hcov
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  obtain ⟨k, o', e, hk, he, he0, hek, hs⟩ := exists_alternating (A := A) (B := B) f
    (fun i => (i : ℝ) / (N + 1)) (fun i => by push_cast; gcongr; linarith) (N + 1) (by omega)
    (fun i hi => by
      obtain ⟨b, hb⟩ := hball ((i : ℝ) / (N + 1)) ⟨by positivity, by
        rw [div_le_one hN0]; exact_mod_cast hi.le⟩
      have hin : Icc ((i : ℝ) / (N + 1)) (((i + 1 : ℕ) : ℝ) / (N + 1)) ⊆
          Metric.ball ((i : ℝ) / (N + 1)) δ := by
        intro t ht
        have h1 : ((i + 1 : ℕ) : ℝ) / (N + 1) = (i : ℝ) / (N + 1) + 1 / (N + 1) := by
          push_cast; ring
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
        linarith [ht.2]
      cases b
      · exact Or.inr fun t ht => hb (hin ht)
      · exact Or.inl fun t ht => hb (hin ht))
  simp only [Nat.cast_zero, zero_div] at he0
  rw [Nat.cast_add, Nat.cast_one, div_self hN0.ne'] at hek
  refine ⟨k + 1, ?_⟩
  have hGs : ∀ j < k, ∀ t ∈ Icc (e j) (e (j + 1)), ∀ x ∈ ({o} : Set D),
      (Even (j + o') → G ((t : AddCircle (1 : ℝ)), x) ∉ A) ∧
        (Odd (j + o') → G ((t : AddCircle (1 : ℝ)), x) ∉ B) := by
    intro j hj t ht x hx
    obtain rfl : x = o := hx
    exact hs j hj t ht
  -- make the number of slabs even, and start at an even one
  by_cases hk1 : k = 1
  · subst hk1
    refine Or.inl ?_
    have hθ : ∀ θ : AddCircle (1 : ℝ), ∃ t ∈ Icc (e 0) (e (0 + 1)),
        (t : AddCircle (1 : ℝ)) = θ := fun θ => by
      refine ⟨AddCircle.equivIco 1 0 θ, ?_, AddCircle.coe_equivIco⟩
      have := (AddCircle.equivIco (1 : ℝ) 0 θ).2
      rw [he0, zero_add, hek]
      exact ⟨this.1, by linarith [this.2]⟩
    rcases Nat.even_or_odd (0 + o') with hp | hp
    · left; intro θ x hx; obtain ⟨t, ht, rfl⟩ := hθ θ; exact (hGs 0 one_pos t ht x hx).1 hp
    · right; intro θ x hx; obtain ⟨t, ht, rfl⟩ := hθ θ; exact (hGs 0 one_pos t ht x hx).2 hp
  obtain ⟨m, e', he', he1, hm1, hmk, hs'⟩ : ∃ (m : ℕ) (e' : ℕ → ℝ),
      (∀ j < 2 * m, e' j < e' (j + 1)) ∧ e' (2 * m) = e' 0 + 1 ∧ 1 ≤ m ∧ 2 * m ≤ k ∧
        (∀ j < 2 * m, ∀ t ∈ Icc (e' j) (e' (j + 1)), ∀ x ∈ ({o} : Set D),
          (Even (j + o') → G ((t : AddCircle (1 : ℝ)), x) ∉ A) ∧
            (Odd (j + o') → G ((t : AddCircle (1 : ℝ)), x) ∉ B)) := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m, e, fun j hj => he j (by omega), by rw [← two_mul] at hm; rw [← hm, hek, he0,
        zero_add], by omega, by omega, fun j hj => hGs j (by omega)⟩
    · have hm0 : 1 ≤ m := by omega
      refine ⟨m, Function.update e 0 (e (2 * m) - 1), fun j hj => ?_, ?_,
        hm0, by omega, fun j hj t ht x hx => ?_⟩
      · rw [Function.update_of_ne (by omega : j + 1 ≠ 0)]
        rcases eq_or_ne j 0 with rfl | h1
        · rw [Function.update_self]
          have h1 := he (2 * m) (by omega)
          rw [← hm, hek] at h1
          linarith [he 0 (by omega)]
        · rw [Function.update_of_ne h1]; exact he j (by omega)
      · rw [Function.update_self, Function.update_of_ne (by omega)]; ring
      · rw [Function.update_of_ne (by omega : j + 1 ≠ 0)] at ht
        rcases eq_or_ne j 0 with rfl | h1
        · rw [Function.update_self] at ht
          rcases le_total t 0 with h2 | h2
          · have hlast := hGs (2 * m) (by omega) (t + 1) ⟨by linarith [ht.1], by
              rw [← hm, hek]; linarith⟩ x hx
            rw [show ((t + 1 : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) by simp] at hlast
            simpa [parity_simps, Nat.not_even_iff_odd] using
              And.intro (fun h => hlast.1 ((even_two_mul m).add h))
                (fun h => hlast.2 ((even_two_mul m).add_odd h))
          · exact hGs 0 (by omega) t ⟨by rw [he0]; exact h2, ht.2⟩ x hx
        · rw [Function.update_of_ne h1] at ht
          exact hGs j (by omega) t ht x hx
  rcases Nat.even_or_odd o' with hp | hp
  · obtain ⟨c, hc, -⟩ := exists_slabCut hm1 e' he' he1 (S := {o}) (A := A) (B := B) (G := G)
      fun r hr t ht x hx => ⟨fun h => (hs' r hr t ht x hx).1 (h.add hp),
        fun h => (hs' r hr t ht x hx).2 (h.add_even hp)⟩
    exact Or.inr ⟨m, hm1, by omega, c, hc⟩
  · obtain ⟨c, hc, -⟩ := exists_slabCut hm1 e' he' he1 (S := {o}) (A := B) (B := A) (G := G)
      fun r hr t ht x hx => ⟨fun h => (hs' r hr t ht x hx).2 (h.add_odd hp),
        fun h => (hs' r hr t ht x hx).1 (h.add_odd hp)⟩
    exact Interlaced.symm (Or.inr ⟨m, hm1, by omega, c, hc⟩)

/-- A map interlaced on the core circle is interlaced as often on a squeezed torus. -/
theorem Interlaced.exists_squeeze (hA : IsClosed A) (hB : IsClosed B)
    {G : AddCircle (1 : ℝ) × D → X} (hG : Continuous G) {o : D} {K F : Set D}
    (hsq : ∀ U : Set D, IsOpen U → o ∈ U →
      ∃ s : D ≃ₜ D, (∀ x ∈ F, s x = x) ∧ MapsTo s K U) {n : ℕ}
    (h : Interlaced A B G {o} n) :
    ∃ T : AddCircle (1 : ℝ) × D ≃ₜ AddCircle (1 : ℝ) × D,
      (∀ θ, ∀ x ∈ F, T (θ, x) = (θ, x)) ∧ Interlaced A B (G ∘ T) K n := by
  have hopen : ∀ (E : Set X) (S : Set ℝ), IsClosed E → IsCompact S →
      IsOpen {x : D | ∀ t ∈ S, G ((t : AddCircle (1 : ℝ)), x) ∉ E} := by
    intro E S hE hS
    have : CompactSpace S := isCompact_iff_compactSpace.1 hS
    have hc : IsClosed {p : S × D | G (((p.1 : ℝ) : AddCircle (1 : ℝ)), p.2) ∈ E} :=
      hE.preimage (hG.comp (((AddCircle.continuous_mk' 1).comp
        (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
    convert (isClosedMap_snd_of_compactSpace _ hc).isOpen_compl using 1
    ext x
    simp
  have hall : ∀ θ : AddCircle (1 : ℝ), ∃ t ∈ Icc (0 : ℝ) 1, (t : AddCircle (1 : ℝ)) = θ :=
    fun θ => by
      refine ⟨AddCircle.equivIco 1 0 θ, ?_, AddCircle.coe_equivIco⟩
      have := (AddCircle.equivIco (1 : ℝ) 0 θ).2
      exact ⟨this.1, by linarith [this.2]⟩
  rcases h with hav | ⟨m, hm, hmn, c, hc⟩
  · obtain ⟨E, hEc, hE, hd⟩ : ∃ E, IsClosed E ∧ (∀ θ, G (θ, o) ∉ E) ∧ (E = A ∨ E = B) := by
      rcases hav with h | h
      · exact ⟨A, hA, fun θ => h θ o rfl, Or.inl rfl⟩
      · exact ⟨B, hB, fun θ => h θ o rfl, Or.inr rfl⟩
    obtain ⟨s, hsF, hsK⟩ := hsq _ (hopen E _ hEc isCompact_Icc)
      fun t _ => hE (t : AddCircle (1 : ℝ))
    refine ⟨(Homeomorph.refl _).prodCongr s, fun θ x hx => Prod.ext rfl (hsF x hx), Or.inl ?_⟩
    have hno : ∀ θ, ∀ x ∈ K, G (θ, s x) ∉ E := fun θ x hx => by
      obtain ⟨t, ht, rfl⟩ := hall θ
      exact hsK hx t ht
    rcases hd with rfl | rfl
    · exact Or.inl hno
    · exact Or.inr hno
  let E : ℤ → Set X := fun j => if Even j then A else B
  let U : Set D := ⋂ r : Fin (2 * m),
    {x : D | ∀ t ∈ Icc (c (r : ℕ)) (c ((r : ℕ) + 1)), G ((t : AddCircle (1 : ℝ)), x) ∉ E (r : ℕ)}
  have hU : IsOpen U := isOpen_iInter_of_finite fun r =>
    hopen _ _ (by simp only [E]; split_ifs <;> assumption) isCompact_Icc
  have hoU : o ∈ U := mem_iInter.2 fun r t ht => by
    simp only [E]
    split_ifs with hp
    · exact (hc.2.2 _ t ht o rfl).1 hp
    · exact (hc.2.2 _ t ht o rfl).2 (Int.not_even_iff_odd.1 hp)
  obtain ⟨s, hsF, hsK⟩ := hsq U hU hoU
  refine ⟨(Homeomorph.refl _).prodCongr s, fun θ x hx => Prod.ext rfl (hsF x hx),
    Or.inr ⟨m, hm, hmn, c, hc.1, hc.2.1, fun j t ht x hx => ?_⟩⟩
  have hM : (0 : ℤ) < 2 * m := by omega
  have h0 := Int.emod_nonneg j hM.ne'
  have h1 := Int.emod_lt_of_pos j hM
  obtain ⟨r, hr⟩ : ∃ r : Fin (2 * m), ((r : ℕ) : ℤ) = j % (2 * m) :=
    ⟨⟨(j % (2 * (m : ℤ))).toNat, by omega⟩, Int.toNat_of_nonneg h0⟩
  have hj : ((r : ℕ) : ℤ) + 2 * m * (j / (2 * m)) = j := by rw [hr, Int.emod_add_mul_ediv]
  have hpar : Even j ↔ Even ((r : ℕ) : ℤ) := by
    conv_lhs => rw [← hj]
    simp [parity_simps]
  have e1 : c j = c (r : ℕ) + (j / (2 * m) : ℤ) := by conv_lhs => rw [← hj]; exact hc.add_mul _ _
  have e2 : c (j + 1) = c ((r : ℕ) + 1) + (j / (2 * m) : ℤ) := by
    conv_lhs => rw [← hj, add_right_comm]; exact hc.add_mul _ _
  have hmem : t - (j / (2 * (m : ℤ)) : ℤ) ∈ Icc (c (r : ℕ)) (c ((r : ℕ) + 1)) := by
    rw [e1, e2] at ht
    constructor <;> linarith [ht.1, ht.2]
  have := mem_iInter.1 (hsK hx) r _ hmem
  rw [show ((t - (j / (2 * (m : ℤ)) : ℤ) : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) by
    simp] at this
  simp only [E] at this
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rwa [if_pos (hpar.1 he)] at this
  · rwa [if_neg fun he => Int.not_even_iff_odd.2 ho (hpar.2 he)] at this

end TopologicalFour.Skyscraper

end
