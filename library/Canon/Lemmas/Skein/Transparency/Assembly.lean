/-
The sign of a move of a band through threaded bands: induction over the times of the hits.
-/
import Canon.Lemmas.Skein.Transparency.Separation

/-!
# A move of a band, hit by hit

Suppose that each move with exactly one hit multiplies the threading along the germs by `σ`.  A
move with `k` hits then multiplies it by `σ ^ k`: separate the times of the hits, and cut the time
interval between the first hit and the others.

## Main results

* `Skein.IsBandMove.germThread_eq_pow_smul`: the threadings along the germs at the two ends differ by `σ ^ k`.
* `Skein.IsBandMove.threadFamily_eq_pow_smul`: so do the threadings, if both ends are band families.
-/

open Set Function Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R] {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {i₀ : Fin n} {Q : Fin n → Prop}
  {o : Manifold.Orientation I M} {A : Rˣ} {P : Fin n → R[X]} {σ : R}

/-- A move with hits at pairwise distinct times multiplies the threading along the germs by `σ` once for
each hit, if every move with one hit multiplies it by `σ`. -/
theorem IsBandMove.germThread_eq_pow_smul_of_injOn
    (hone : ∀ F S, IsBandMove I b i₀ F Q S → S.card = 1 →
      germThread o A P (update b i₀ (F 0)) = σ • germThread o A P (update b i₀ (F 1))) :
    ∀ (k : ℕ) {F : ℝ → ℝ × ℝ → M} {S : Finset (ℝ × ℝ)}, IsBandMove I b i₀ F Q S → S.card = k →
      InjOn Prod.fst (S : Set (ℝ × ℝ)) →
      germThread o A P (update b i₀ (F 0)) = σ ^ k • germThread o A P (update b i₀ (F 1)) := by
  intro k
  induction k with
  | zero =>
    intro F S h hk _
    rw [pow_zero, one_smul]
    exact h.germThread_eq_of_card_eq_zero hk o A P
  | succ k ih =>
    intro F S h hk hinj
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa using hone F S h hk
    -- the first hit and a time after it, before all others
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨p, hp, hmin⟩ := S.exists_min_image Prod.fst hne
    have hrest : (S.erase p).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hp]; omega)
    obtain ⟨q, hq, hqmin⟩ := (S.erase p).exists_min_image Prod.fst hrest
    have hqS : q ∈ S := Finset.mem_of_mem_erase hq
    have hlt : p.1 < q.1 := (hmin q hqS).lt_of_ne fun e =>
      Finset.ne_of_mem_erase hq (hinj hqS hp e.symm)
    set m := (p.1 + q.1) / 2 with hm
    have hp01 := h.fst_mem_Ioo hp
    have hq01 := h.fst_mem_Ioo hqS
    have hm0 : 0 < m := by rw [hm]; linarith [hp01.1, hq01.1]
    have hm1 : m < 1 := by rw [hm]; linarith [hp01.2, hq01.2]
    have hafter : ∀ x ∈ S, x ≠ p → m < x.1 := fun x hx hne' => by
      have := hqmin x (Finset.mem_erase.2 ⟨hne', hx⟩)
      rw [hm]
      linarith
    have hpm : p.1 < m := by rw [hm]; linarith
    have hnm : ∀ x ∈ S, x.1 ≠ m := fun x hx => by
      by_cases hxp : x = p
      · rw [hxp]
        exact hpm.ne
      · exact (hafter x hx hxp).ne'
    have hn0 : ∀ x ∈ S, x.1 ≠ 0 := fun x hx => (h.fst_mem_Ioo hx).1.ne'
    have hn1 : ∀ x ∈ S, x.1 ≠ 1 := fun x hx => (h.fst_mem_Ioo hx).2.ne
    have first : (S.filter fun x => x.1 ∈ Icc 0 m) = {p} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun hx => by_contra fun hxp => ?_, ?_⟩
      · linarith [hafter x hx.1 hxp, hx.2.2]
      · rintro rfl
        exact ⟨hp, hp01.1.le, hpm.le⟩
    have later : (S.filter fun x => x.1 ∈ Icc m 1) = S.erase p := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun hx => ⟨?_, hx.1⟩, fun hx => ⟨hx.2, (hafter x hx.2 hx.1).le,
        (h.fst_mem_Ioo hx.2).2.le⟩⟩
      rintro rfl
      linarith [hx.2.1]
    have h1 := hone _ _ (h.restrict hm0 le_rfl hm1.le hn0 hnm) (by
      rw [first]
      simp)
    have hrestrict := h.restrict hm1 hm0.le le_rfl hnm hn1
    have hmap : Injective fun x : ℝ × ℝ => ((x.1 - m) / (1 - m), x.2) := fun x y e => by
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (by
        have := congrArg (fun r => r * (1 - m)) e.1
        simp only [div_mul_cancel₀ _ (sub_pos.2 hm1).ne'] at this
        linarith) e.2
    have h2 := ih hrestrict (by
        rw [later, Finset.card_image_of_injective _ hmap, Finset.card_erase_of_mem hp, hk]
        rfl) (by
        rw [later, Finset.coe_image]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
        have e' : x.1 = y.1 := by
          have := congrArg (fun r => r * (1 - m)) e
          simp only [div_mul_cancel₀ _ (sub_pos.2 hm1).ne'] at this
          linarith
        rw [hinj (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) e'])
    simp only [mul_zero, mul_one, add_zero, sub_zero, zero_add, add_sub_cancel] at h1 h2
    rw [h1, h2, smul_smul, pow_succ']

/-- **A move through bands, hit by hit.**  If every move with exactly one hit multiplies the thin
threading by `σ`, a move with `k` hits multiplies it by `σ ^ k`. -/
theorem IsBandMove.germThread_eq_pow_smul {F : ℝ → ℝ × ℝ → M} {S : Finset (ℝ × ℝ)}
    (hone : ∀ F S, IsBandMove I b i₀ F Q S → S.card = 1 →
      germThread o A P (update b i₀ (F 0)) = σ • germThread o A P (update b i₀ (F 1)))
    (h : IsBandMove I b i₀ F Q S) :
    germThread o A P (update b i₀ (F 0)) =
      σ ^ S.card • germThread o A P (update b i₀ (F 1)) := by
  obtain ⟨F', S', h', e0, e1, hcard, hinj⟩ := h.exists_separated
  have := germThread_eq_pow_smul_of_injOn hone S'.card h' rfl hinj
  rwa [e0, e1, hcard] at this

/-- If every move with exactly one hit multiplies the threading along the germs by `σ`, and both ends of a
move with `k` hits are band families, their threadings differ by the factor `σ ^ k`. -/
theorem IsBandMove.threadFamily_eq_pow_smul {F : ℝ → ℝ × ℝ → M} {S : Finset (ℝ × ℝ)}
    (hone : ∀ F S, IsBandMove I b i₀ F Q S → S.card = 1 →
      germThread o A P (update b i₀ (F 0)) = σ • germThread o A P (update b i₀ (F 1)))
    (h : IsBandMove I b i₀ F Q S) (h0 : IsBandFamily I (update b i₀ (F 0)))
    (h1 : IsBandFamily I (update b i₀ (F 1))) :
    threadFamily o A P (update b i₀ (F 0)) = σ ^ S.card • threadFamily o A P (update b i₀ (F 1)) :=
  by
  rw [← h0.germThread_eq o A P, ← h1.germThread_eq o A P]
  exact IsBandMove.germThread_eq_pow_smul hone h

end Skein
