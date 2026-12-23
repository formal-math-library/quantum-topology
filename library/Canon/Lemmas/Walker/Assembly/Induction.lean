/-
A quantity of Heegaard splittings that obeys the triangle relation is determined by its values on
homology spheres.
-/
import Canon.Lemmas.Walker.Assembly.WithSlopes
import Canon.Lemmas.Walker.SlopeInduction

/-!
# Induction over the slopes of a Heegaard splitting

The words of a first handlebody are fixed, and the second handlebody has a slope on every handle.
Two quantities are compared: `V`, which is computed from the words, and `L`, which belongs to the
manifolds with these words.  Both satisfy the triangle relation for the slopes `a`, `b` and `a + b`
of one handle.  If they agree when the determinant is one, they agree whenever it is positive.

## Main result

* `ComparisonTheorems.Walker.WordPair.eq_det_mul_of_triangle`
-/

open Function Matrix
open Casson.IsCassonOrientation

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- Signs of the slopes change the determinant of their matrix by a sign. -/
theorem det_slopeMatrix_smul (α β : Matrix (Fin g) (Fin g) ℤ) (σ : Fin g → ℤˣ)
    (s : Fin g → ℤ × ℤ) : (slopeMatrix α β fun i => (σ i : ℤ) • s i).det =
      (∏ i, σ i : ℤˣ) * (slopeMatrix α β s).det := by
  have : (slopeMatrix α β fun i => (σ i : ℤ) • s i) =
      slopeMatrix α β s * Matrix.diagonal fun i => (σ i : ℤ) := by
    ext i k
    simp [slopeMatrix, Matrix.mul_diagonal]
    ring
  rw [this, det_mul, det_diagonal, mul_comm]
  simp

/-- Signs of the slopes and a new slope in one place. -/
theorem smul_update_eq (σ : Fin g → ℤˣ) (s : Fin g → ℤ × ℤ) (j : Fin g) (y : ℤ × ℤ) :
    (fun i => (σ i : ℤ) • update s j y i) =
      update (fun i => (σ i : ℤ) • s i) j ((σ j : ℤ) • y) := by
  ext i <;> rcases eq_or_ne i j with rfl | h <;> simp [*]

/-- A primitive slope in one place. -/
theorem isCoprime_update {s : Fin g → ℤ × ℤ} (hs : ∀ i, IsCoprime (s i).1 (s i).2) (j : Fin g)
    {c : ℤ × ℤ} (hc : IsCoprime c.1 c.2) (i : Fin g) :
    IsCoprime (update s j c i).1 (update s j c i).2 := by
  rcases eq_or_ne i j with rfl | h
  · simpa using hc
  · simpa [h] using hs i

/-- The determinant of the words with given slopes is that of the matrix of the slopes, up to a sign
that depends on the genus only. -/
theorem WordPair.exists_det_withSlopes (U : WordPair g) : ∃ ε : ℤˣ, ∀ s hs,
    (U.withSlopes s hs).det =
      ε * (slopeMatrix (classMatrix (evenTerms U.u)) (classMatrix (oddTerms U.u)) s).det := by
  obtain ⟨ε, hε⟩ := exists_det_homologyMatrix_slopeWord g
  exact ⟨ε, fun s hs => hε U.u s hs⟩

variable {V : WordPair g → ℝ → Prop} {L : WordPair g → ℚ → Prop} {U : WordPair g}

/-- **Induction over the slopes.**  The relation `V W w` says that `w` is the value of the words
`W`, and `L W v` says that `v` is the invariant of a manifold with these words.  The value is unique
and satisfies the triangle relation, and so does the invariant, times the determinant, for suitable
manifolds with the words of the other two corners.  If `w = v` when the determinant is `1`, then
`w` is the determinant times `v` for all slopes with a positive determinant. -/
theorem WordPair.eq_det_mul_of_triangle
    (huniq : ∀ {W : WordPair g} {w w' : ℝ}, 0 < W.det → V W w → V W w' → w = w')
    (hV : ∀ (s : Fin g → ℤ × ℤ) (j : Fin g) (a b : ℤ × ℤ) ha hb hc, a.1 * b.2 - a.2 * b.1 = 1 →
      0 < (U.withSlopes (update s j a) ha).det → 0 < (U.withSlopes (update s j b) hb).det →
      ∃ wa wb wc, V (U.withSlopes (update s j a) ha) wa ∧ V (U.withSlopes (update s j b) hb) wb ∧
        V (U.withSlopes (update s j (a + b)) hc) wc ∧
        wc = wa + wb + ((U.withSlopes (update s j a) ha).det -
          (U.withSlopes (update s j b) hb).det) / 6)
    (hL : ∀ (s : Fin g → ℤ × ℤ) (j : Fin g) (a b : ℤ × ℤ) ha hb hc, a.1 * b.2 - a.2 * b.1 = 1 →
      0 < (U.withSlopes (update s j a) ha).det → 0 < (U.withSlopes (update s j b) hb).det →
      ∀ v, L (U.withSlopes (update s j (a + b)) hc) v →
      ∃ v' u u', L (U.withSlopes (update s j a) ha) v' ∧ L (U.withSlopes (update s j b) hb) u ∧
        L (U.withSlopes (update s j b) hb) u' ∧
        2 * (U.withSlopes (update s j (a + b)) hc).det * v =
          2 * (U.withSlopes (update s j a) ha).det * v' +
            (U.withSlopes (update s j b) hb).det * u + (U.withSlopes (update s j b) hb).det * u' +
            ((U.withSlopes (update s j a) ha).det - (U.withSlopes (update s j b) hb).det) / 3)
    (hL' : ∀ (s : Fin g → ℤ × ℤ) (j : Fin g) (a b : ℤ × ℤ) ha hb hc, a.1 * b.2 - a.2 * b.1 = 1 →
      0 < (U.withSlopes (update s j a) ha).det → 0 < (U.withSlopes (update s j b) hb).det →
      ∀ v', L (U.withSlopes (update s j a) ha) v' →
      ∃ v u u', L (U.withSlopes (update s j (a + b)) hc) v ∧
        L (U.withSlopes (update s j b) hb) u ∧ L (U.withSlopes (update s j b) hb) u' ∧
        2 * (U.withSlopes (update s j (a + b)) hc).det * v =
          2 * (U.withSlopes (update s j a) ha).det * v' +
            (U.withSlopes (update s j b) hb).det * u + (U.withSlopes (update s j b) hb).det * u' +
            ((U.withSlopes (update s j a) ha).det - (U.withSlopes (update s j b) hb).det) / 3)
    (hone : ∀ {W : WordPair g} {w : ℝ} {v : ℚ}, W.det = 1 → V W w → L W v → w = v)
    (s : Fin g → ℤ × ℤ) (hs : ∀ i, IsCoprime (s i).1 (s i).2) (hpos : 0 < (U.withSlopes s hs).det)
    {w : ℝ} {v : ℚ} (hw : V (U.withSlopes s hs) w) (hv : L (U.withSlopes s hs) v) :
    w = (U.withSlopes s hs).det * v := by
  let D : (Fin g → ℤ × ℤ) → ℤ := fun s =>
    (slopeMatrix (classMatrix (evenTerms U.u)) (classMatrix (oddTerms U.u)) s).det
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ∀ s hs, (U.withSlopes s hs).det = ε * D s := U.exists_det_withSlopes
  have hσ : ∀ (σ : Fin g → ℤˣ) s, D (fun i => (σ i : ℤ) • s i) = (∏ i, σ i : ℤˣ) * D s :=
    fun σ s => det_slopeMatrix_smul _ _ σ s
  have hadd : ∀ (s : Fin g → ℤ × ℤ) (j : Fin g) (a b : ℤ × ℤ),
      D (update s j (a + b)) = D (update s j a) + D (update s j b) := fun s j a b => by
    simpa using det_slopeMatrix_update (α := classMatrix (evenTerms U.u))
      (β := classMatrix (oddTerms U.u)) (s := s) j 1 1 a b
  let P : (Fin g → ℤ × ℤ) → Prop := fun s => ∀ hs, 0 < (U.withSlopes s hs).det →
    ∀ w v, V (U.withSlopes s hs) w → L (U.withSlopes s hs) v → w = (U.withSlopes s hs).det * v
  -- two corners of a triangle give the third
  have h3 : ∀ (s : Fin g → ℤ × ℤ) (j : Fin g) (a b : ℤ × ℤ), (∀ i, IsCoprime (s i).1 (s i).2) →
      a.1 * b.2 - a.2 * b.1 = 1 → 0 < ε * D (update s j a) → 0 < ε * D (update s j b) →
      P (update s j b) → (P (update s j a) ↔ P (update s j (a + b))) := by
    intro s j a b hs hab pa pb gb
    have ha := isCoprime_update hs j (c := a) ⟨b.2, -b.1, by linear_combination hab⟩
    have hb := isCoprime_update hs j (c := b) ⟨-a.2, a.1, by linear_combination hab⟩
    have hc := isCoprime_update hs j (c := a + b) ⟨b.2, -b.1, by
      simp only [Prod.fst_add, Prod.snd_add]; linear_combination hab⟩
    have pc : 0 < (U.withSlopes _ hc).det := by
      rw [hε, hadd, mul_add]
      exact add_pos pa pb
    rw [← hε _ ha] at pa
    rw [← hε _ hb] at pb
    obtain ⟨wa, wb, wc, va, vb, vc, e⟩ := hV s j a b ha hb hc hab pa pb
    constructor
    · intro ga _ _ w v hw hv
      obtain ⟨v', u, u', l, l', l'', e'⟩ := hL s j a b ha hb hc hab pa pb v hv
      have h1 := ga ha pa wa v' va l
      have h2 := gb hb pb wb u vb l'
      have h3 := gb hb pb wb u' vb l''
      have e'' := congrArg (fun q : ℚ => (q : ℝ)) e'
      push_cast at e''
      rw [huniq pc hw vc]
      linarith
    · intro gc _ _ w v hw hv
      obtain ⟨v', u, u', l, l', l'', e'⟩ := hL' s j a b ha hb hc hab pa pb v hv
      have h1 := gc hc pc wc v' vc l
      have h2 := gb hb pb wb u vb l'
      have h3 := gb hb pb wb u' vb l''
      have e'' := congrArg (fun q : ℚ => (q : ℝ)) e'
      push_cast at e''
      rw [huniq pa hw va]
      linarith
  -- the same for any signs of the slopes
  have h3' : ∀ (s : Fin g → ℤ × ℤ) j (a b : ℤ × ℤ), (∀ k, IsCoprime (s k).1 (s k).2) →
      a.1 * b.2 - a.2 * b.1 = 1 → 0 < D (update s j a) → 0 < D (update s j b) →
      (∀ σ : Fin g → ℤˣ, P fun i => (σ i : ℤ) • update s j b i) → ∀ σ : Fin g → ℤˣ,
        (P fun i => (σ i : ℤ) • update s j a i) ↔
          P fun i => (σ i : ℤ) • update s j (a + b) i := by
    intro s j a b hs hab pa pb gb σ
    rcases Int.units_eq_one_or (ε * ∏ i, σ i) with h1 | h1
    · have e : ∀ x, (ε : ℤ) * D (update (fun i => (σ i : ℤ) • s i) j ((σ j : ℤ) • x)) =
          D (update s j x) := fun x => by
        rw [← smul_update_eq, hσ, ← mul_assoc, ← Units.val_mul, h1, Units.val_one, one_mul]
      have hb := gb σ
      rw [smul_update_eq] at hb ⊢
      rw [smul_update_eq, smul_add]
      refine h3 _ j _ _ (fun i => ?_) ?_ (by rw [e]; exact pa) (by rw [e]; exact pb) hb
      · rcases Int.units_eq_one_or (σ i) with h | h
        · simpa [h] using hs i
        · simpa [h] using (hs i).neg_neg
      · rcases Int.units_eq_one_or (σ j) with h | h <;> simpa [h] using hab
    · have e : ∀ x, 0 < D (update s j x) →
          P fun i => (σ i : ℤ) • update s j x i := fun x hx ht hpos => by
        rw [hε, hσ, ← mul_assoc, ← Units.val_mul, h1] at hpos
        simp at hpos
        omega
      exact iff_of_true (e a pa) (e _ (by rw [hadd]; omega))
  have hu : commutatorWord U.u = 1 := by
    have := U.hu
    rw [boundaryWord, ← Casson.map_commutatorWord] at this
    simpa using this
  have h0 : D s ≠ 0 := fun h0 => by
    rw [hε, h0, mul_zero] at hpos
    exact hpos.false
  have := forall_of_triangle (classMatrix_mul_transpose_comm hu) (exists_classMatrix_mulVec U.su)
    (P := fun s => ∀ σ : Fin g → ℤˣ, P fun i => (σ i : ℤ) • s i) ?_ ?_ ?_ ?_ s hs h0 1
  · simp only [Pi.one_apply, Units.val_one, one_smul] at this
    exact this hs hpos w v hw hv
  · intro s j hs hP σ
    have e : (fun i => (σ i : ℤ) • update s j (-s j) i) =
        fun i => ((update σ j (-σ j) i : ℤˣ) : ℤ) • s i := by
      ext i <;> rcases eq_or_ne i j with rfl | h <;> simp [*]
    rw [e]
    exact hP _
  · exact fun s j a b hs hab pa pb ga gb σ => (h3' s j a b hs hab pa pb gb σ).1 (ga σ)
  · exact fun s j a b hs hab pa pb gb gc σ => (h3' s j a b hs hab pa pb gb σ).2 (gc σ)
  · intro s hs hs' σ ht hpos w v hw hv
    have h1 : (U.withSlopes _ ht).det = 1 := by
      refine (Int.isUnit_iff.1 ?_).resolve_right (by omega)
      rw [hε, hσ]
      exact ε.isUnit.mul ((Units.isUnit _).mul hs')
    rw [hone h1 hw hv, h1]
    simp

end ComparisonTheorems.Walker
