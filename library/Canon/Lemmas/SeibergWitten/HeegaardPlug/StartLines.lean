/-
Still lines become the lines of a slide.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleFall
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideStart

/-!
# The lines at the beginning of a slide

A still field is carried to the beginning of a slide. Then its lines become lines that slide. Where
the slide passes another still field, they are the lines of that one.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.LeadsToSlide.apply_mem_stillLines`
-/

open Complex HeegaardFloer Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {j : Fin g ⊕ Fin g} {E : Slide} {Θ Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o}
  {x x' : Fin g ⊕ Fin g → ℝ} {G G' : ExactField o} {y : SymmetricProductSpace S g} {s : ℝ}

/-- **The still lines are carried to the lines of a slide**: if the slide passes at the place `s` a
still field with the same lines, up to periods of the curve `j`, these are its lines there. -/
theorem AlignedField.LeadsToSlide.apply_mem_stillLines
    (hΨ : N.LeadsToSlide j E (x j) G (K 0) Ψ) (h : N.IsSlide j E Θ K)
    (hs : N.IsStillAt j E K y x' G' s) (hx : ∀ i ≠ j, x i = x' i)
    (hxj : ∃ k : ℤ, x j - x' j = k * w) (hμ : 0 < μ) (hδ : 0 < δ) (hB : H.radius d + 1 ≤ B)
    (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) {z : M} (hz : z ∈ N.stillLines y x) :
    Θ s (Ψ 1 z) ∈ N.stillLines y x' := by
  have hd : 2 < d := by linarith [h.isFlat.one_le, h.isFlat.lt, h.isFlat.le_sub]
  have hBd : H.radius d < B := by linarith
  by_cases h1 : ∃ t ∈ Ioo 0 d, N.neck j ((neckCurve d (x j) t : ℝ), t) = z
  · obtain ⟨t, ht, rfl⟩ := h1
    obtain ⟨κ, hκ, m, -, l, -, h2⟩ := hΨ.exists_neck_eq
    have h3 : Ψ 1 (N.neck j ((neckCurve d (x j) t : ℝ), t)) = N.neck j (0 + E.curve (0, t), t) := by
      rw [h2 _ t ht (by simpa using hκ.le)]
      exact congrArg (N.neck j) (Prod.ext (Complex.ext (by simp) (by simp)) rfl)
    rw [h3, h.apply_neck s ht, hs.neck_eq t ht]
    exact neck_mem_stillLines hμ hBd ht
  obtain ⟨C, hCB, -, hC, hΨC⟩ := hΨ.exists_isCompact
  have h2 (p) (hp : p ∈ ball 0 B) (hpz : N.handle j p = z) :
      H.radius (d - 1) < √(p 0 ^ 2 + p 1 ^ 2) ∨ p 2 = 0 ∧ ‖p‖ < H.radius 1 := by
    refine (lt_or_ge _ _).imp_right fun h3 => ?_
    obtain ⟨r, hr, rfl⟩ | ⟨t, ht, rfl⟩ := eq_of_mem_stillLines hμ hδ ((H.strictMono_radius
      (by linarith)).trans hBd) hε hF hline hp (by linarith : d - 1 < d) h3 (hpz ▸ hz)
    · refine ⟨by simp [spacePoint], lt_of_pow_lt_pow_left₀ 2 (H.radius_pos one_pos.le).le ?_⟩
      have h4 := H.strictMono_radius one_pos
      rw [norm_spacePoint_sq, norm_real, Real.norm_of_nonneg hr.1]
      nlinarith [hr.1, hr.2]
    · exact (h1 ⟨t, ⟨ht.1, by linarith [ht.2]⟩, hpz⟩).elim
  have h3 : Θ s (Ψ 1 z) = z := by
    rw [hΨC z, (h.eq_of_notMem z _).1]
    · rintro ⟨p, hp, hpz⟩
      obtain h3 | h3 := h2 p (h.isFlat.part_subset hB hp) hpz
      · exact (hp.1.2.trans (H.strictMono_radius.monotone h.isFlat.le_sub)).not_gt h3
      · have h4 : √(p 0 ^ 2 + p 1 ^ 2) ≤ ‖p‖ := Real.sqrt_le_iff.2 ⟨norm_nonneg p, by
          simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, sq_nonneg]⟩
        exact ((H.strictMono_radius.monotone h.isFlat.one_le).trans (hp.1.1.trans h4)).not_gt h3.2
    · rintro ⟨p, hp, hpz⟩
      obtain h3 | h3 := h2 p (hCB hp) hpz
      · exact (hC p hp).1.not_gt h3
      · exact ((hC p hp).2 h3.1).not_gt h3.2
  rw [h3]
  rcases hz with (hz | ⟨i, t, ht, hi⟩) | hz
  · exact .inl (.inl hz)
  · refine .inl (.inr ⟨i, t, ht, ?_⟩)
    obtain rfl | hij := eq_or_ne i j
    · have h4 : N.delay i - μ * ((N.delay i - t) / μ) = t := by
        rw [mul_div_cancel₀ _ hμ.ne', sub_sub_cancel]
      have h5 : 0 < (N.delay i - t) / μ := div_pos (sub_pos.2 ht.2) hμ
      dsimp only at hi ⊢
      rw [curve_guide_const N hμ hd] at hi ⊢
      rcases lt_or_ge ((N.delay i - t) / μ) d with h6 | h6
      · refine (h1 ⟨_, ⟨h5, h6⟩, ?_⟩).elim
        have h7 := N.line_eq_handle i (neckCurve d (x i) ((N.delay i - t) / μ) : ℝ) _ h5
          (by simpa using pow_pos (H.stretch_pos _) 2) (mem_ball_zero_iff.2
            ((H.norm_neckPoint_ofReal _ h5.le).trans_lt ((H.strictMono_radius h6).trans hBd)))
        rw [h4] at h7
        exact h7.symm.trans (by simpa using hi)
      · have h7 (v : ℝ) : neckCurve d v ((N.delay i - t) / μ) = v := by
          rw [neckCurve, Real.smoothTransition.one_of_one_le, one_mul]
          rw [one_le_div (by linarith)]
          linarith
        have hdom (v : ℝ) : ((v : ℂ), t) ∈ lineDomain δ μ (-δ) (N.delay i) :=
          ⟨⟨by linarith [ht.1], ht.2⟩, by simpa using mul_pos hδ (Real.exp_pos _)⟩
        obtain ⟨k, hk⟩ := hxj
        rw [h7] at hi ⊢
        refine (((N.isLineStrip i).eq_iff _ _ (hdom _) (hdom _)).2 ⟨k, ?_⟩).trans hi
        simp [eq_add_of_sub_eq hk, add_comm]
    · simpa only [hx i hij] using hi
  · exact .inr hz

end SeibergWitten.HeegaardPlug
