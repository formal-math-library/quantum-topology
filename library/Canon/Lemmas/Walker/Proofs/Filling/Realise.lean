/-
The triangle relation of Walker's invariant for Heegaard splittings with given slopes.
-/
import Canon.Lemmas.Walker.Proofs.Filling.TwistLine
import Canon.Lemmas.Walker.Proofs.Filling.TwistSign

/-!
# The triangle relation of Walker's invariant

Let the slopes `a`, `b` and `a + b` on one handle of a Heegaard splitting, `⟨a, b⟩ = 1`, give
rational homology spheres.  Then Walker's invariants of some manifolds with these slopes satisfy a
linear relation.  It is the difference of the relations of two lines of twists, from the slope
`a + b` along `a` and from the slope `a` along `a + b`, with the common corner `a + (a + b)`.

## Main results

* `ComparisonTheorems.Walker.exists_isRealised_of_add`: from the slope `a + b` to `a` and `b`;
* `ComparisonTheorems.Walker.exists_isRealised_add`: from the slope `a` to `a + b` and `b`.
-/

open Function Topology Manifold3 Casson Set
open Casson.IsWalkerInvariant (bracket)
open Casson.IsCassonOrientation FiniteTypeFoundations.Regluing
open scoped Manifold

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {lam : ∀ M : BordismB.ClosedOrientedManifold 3,
  IsRationalHomologySphere (𝓡 3) M.carrier → ℚ}

/-- **The line of twists** from the slope `c` along the slope `x` on the handle `j`. -/
theorem exists_isRealised_line (h : IsWalkerInvariant lam) (U : WordPair g)
    {s : Fin g → ℤ × ℤ} {j : Fin g} {c x : ℤ × ℤ} (hx : IsUnit (bracket c x))
    {hc : ∀ i, IsCoprime (update s j c i).1 (update s j c i).2} {v : ℚ}
    (hv : (U.withSlopes (update s j c) hc).IsRealised lam v) :
    ∃ L : ℤ → ℚ, L 0 = v ∧
      (∀ (k : ℤ) (σ : ℤˣ) (t : ℤ × ℤ), (σ : ℤ) • t = c + k • x →
        ∀ ht : ∀ i, IsCoprime (update s j t i).1 (update s j t i).2,
          0 < (U.withSlopes (update s j t) ht).det →
            (U.withSlopes (update s j t) ht).IsRealised lam (L k)) ∧
      ∀ k p q : ℤ, p = slopeDet U.u (update s j (c + k • x)) → q = slopeDet U.u (update s j x) →
        p ≠ 0 → q ≠ 0 → p + q ≠ 0 → p - q ≠ 0 →
          (p + q) * L (k + 1) + (p - q) * L (k - 1) - 2 * p * L k =
            bracket c x * (p.sign * (|p + q| - |p - q|) / 4 - q / 3) := by
  obtain ⟨M, hM, H₁, H₂, hs, hw, rfl⟩ := hv
  obtain ⟨b, hb, D, hD, hT⟩ := exists_band_twistModel hs hw j (d := x) (by rwa [update_self])
  obtain ⟨η, hη⟩ := hx
  simp only [update_self, update_idem, ← hη] at hT ⊢
  exact exists_line_of_band hs hb hT h hM D hD hη.symm fun i hi => by simpa [hi] using hc i

/-- The signs in the two second differences of a triangle. -/
theorem sign_mul_abs_sub_abs {ε : ℤˣ} {m n : ℤ} (hm : 0 < ε * m) (hn : 0 < ε * n) :
    m ≠ 0 ∧ n ≠ 0 ∧ m + n ≠ 0 ∧ m + (m + n) ≠ 0 ∧
      (m + n).sign * (|m + n + m| - |m + n - m|) = 2 * m ∧
      m.sign * (|m + (m + n)| - |m - (m + n)|) = 2 * m := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, one_mul] at hm hn
    refine ⟨hm.ne', hn.ne', by omega, by omega, ?_, ?_⟩
    · rw [Int.sign_eq_one_of_pos (by omega), abs_of_pos (by omega), abs_of_pos (by omega)]; ring
    · rw [Int.sign_eq_one_of_pos hm, abs_of_pos (by omega), abs_of_neg (by omega)]; ring
  · simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, Left.neg_pos_iff] at hm hn
    refine ⟨hm.ne, hn.ne, by omega, by omega, ?_, ?_⟩
    · rw [Int.sign_eq_neg_one_of_neg (by omega), abs_of_neg (by omega), abs_of_neg (by omega)]
      ring
    · rw [Int.sign_eq_neg_one_of_neg hm, abs_of_neg (by omega), abs_of_pos (by omega)]; ring

section Triangle

variable (h : IsWalkerInvariant lam) (U : WordPair g) {s : Fin g → ℤ × ℤ} {j : Fin g}
  {a b : ℤ × ℤ} (ha : ∀ i, IsCoprime (update s j a i).1 (update s j a i).2)
  (hb : ∀ i, IsCoprime (update s j b i).1 (update s j b i).2)
  (hc : ∀ i, IsCoprime (update s j (a + b) i).1 (update s j (a + b) i).2)
  (hab : a.1 * b.2 - a.2 * b.1 = 1)
  (pa : 0 < (U.withSlopes _ ha).det) (pb : 0 < (U.withSlopes _ hb).det)

include ha hab in
/-- The slope `a + (a + b)` is primitive. -/
theorem isCoprime_update_add_add (i : Fin g) :
    IsCoprime (update s j (a + (a + b)) i).1 (update s j (a + (a + b)) i).2 := by
  rcases eq_or_ne i j with rfl | hi
  · simp only [update_self, Prod.fst_add, Prod.snd_add]
    exact ⟨b.2 + a.2, -(a.1 + b.1), by linear_combination hab⟩
  · simpa [hi] using ha i

include h hab pa pb

/-- **From the sum of two slopes to the slopes.** -/
theorem exists_isRealised_of_add {c : ℚ} (wc : (U.withSlopes _ hc).IsRealised lam c) :
    ∃ a' b' b'' : ℚ, (U.withSlopes _ ha).IsRealised lam a' ∧ (U.withSlopes _ hb).IsRealised lam b' ∧
      (U.withSlopes _ hb).IsRealised lam b'' ∧
      2 * (U.withSlopes _ hc).det * c = 2 * (U.withSlopes _ ha).det * a' +
        (U.withSlopes _ hb).det * b' + (U.withSlopes _ hb).det * b'' +
        ((U.withSlopes _ ha).det - (U.withSlopes _ hb).det) / 3 := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ∀ t ht, (U.withSlopes t ht).det = ε * slopeDet U.u t :=
    U.exists_det_withSlopes
  have e1 : bracket (a + b) a = -1 := by
    simp only [bracket, Prod.fst_add, Prod.snd_add]; linear_combination -hab
  have e2 : bracket (a + (a + b)) (a + b) = 1 := by
    simp only [bracket, Prod.fst_add, Prod.snd_add]; linear_combination hab
  rw [hε] at pa pb
  set m := slopeDet U.u (update s j a) with hm
  set n := slopeDet U.u (update s j b) with hn
  have hc' : slopeDet U.u (update s j (a + b)) = m + n := by
    simpa using slopeDet_update_add U.u s j 1 a b
  have hd' : slopeDet U.u (update s j (a + (a + b))) = m + (m + n) := by
    rw [← hc']; simpa using slopeDet_update_add U.u s j 1 a (a + b)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sign_mul_abs_sub_abs pa pb
  obtain ⟨L, hL0, hL, hLe⟩ := exists_isRealised_line h U (x := a)
    (by rw [e1]; exact isUnit_one.neg) wc
  have rb := hL (-1) 1 b (by simp) hb (by rwa [hε])
  have rd := hL 1 1 (a + (a + b)) (by simp [add_comm]) (isCoprime_update_add_add ha hab)
    (by rw [hε, hd']; nlinarith)
  obtain ⟨L', hL0', hL', hLe'⟩ := exists_isRealised_line h U (x := a + b)
    (by rw [e2]; exact isUnit_one) rd
  have hda : a + (a + b) + (-1 : ℤ) • (a + b) = a := by simp only [neg_smul, one_smul]; abel
  refine ⟨_, _, _, hL' (-1) 1 a (by rw [hda]; simp) ha (by rwa [hε]), rb,
    hL' (-2) (-1) b (by ext <;> simp <;> ring) hb (by rwa [hε]), ?_⟩
  have f1 := hLe 0 (m + n) m (by simp [hc']) hm h3 h1 (by omega) (by omega)
  have f2 := hLe' (-1) m (m + n) (by rw [hda]) hc'.symm h1 h3 h4 (by omega)
  have h5' := congrArg (fun z : ℤ => (z : ℚ)) h5
  have h6' := congrArg (fun z : ℤ => (z : ℚ)) h6
  rw [e1] at f1
  rw [e2] at f2
  norm_num [hL0, hL0'] at f1 f2 h5' h6'
  simp only [hε, hc', ← hm, ← hn]
  push_cast
  linear_combination (ε : ℚ) * (f2 - f1 + h5' / 4 + h6' / 4)

/-- **From one slope to its sum with another.** -/
theorem exists_isRealised_add {a' : ℚ} (wa : (U.withSlopes _ ha).IsRealised lam a') :
    ∃ c b' b'' : ℚ, (U.withSlopes _ hc).IsRealised lam c ∧ (U.withSlopes _ hb).IsRealised lam b' ∧
      (U.withSlopes _ hb).IsRealised lam b'' ∧
      2 * (U.withSlopes _ hc).det * c = 2 * (U.withSlopes _ ha).det * a' +
        (U.withSlopes _ hb).det * b' + (U.withSlopes _ hb).det * b'' +
        ((U.withSlopes _ ha).det - (U.withSlopes _ hb).det) / 3 := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ∀ t ht, (U.withSlopes t ht).det = ε * slopeDet U.u t :=
    U.exists_det_withSlopes
  have e1 : bracket a (a + b) = 1 := by
    simp only [bracket, Prod.fst_add, Prod.snd_add]; linear_combination hab
  have e2 : bracket (a + (a + b)) a = -1 := by
    simp only [bracket, Prod.fst_add, Prod.snd_add]; linear_combination -hab
  rw [hε] at pa pb
  set m := slopeDet U.u (update s j a) with hm
  set n := slopeDet U.u (update s j b) with hn
  have hc' : slopeDet U.u (update s j (a + b)) = m + n := by
    simpa using slopeDet_update_add U.u s j 1 a b
  have hd' : slopeDet U.u (update s j (a + (a + b))) = m + (m + n) := by
    rw [← hc']; simpa using slopeDet_update_add U.u s j 1 a (a + b)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sign_mul_abs_sub_abs pa pb
  obtain ⟨L, hL0, hL, hLe⟩ := exists_isRealised_line h U (x := a + b)
    (by rw [e1]; exact isUnit_one) wa
  have rb := hL (-1) (-1) b (by simp) hb (by rwa [hε])
  have rd := hL 1 1 (a + (a + b)) (by simp) (isCoprime_update_add_add ha hab)
    (by rw [hε, hd']; nlinarith)
  obtain ⟨L', hL0', hL', hLe'⟩ := exists_isRealised_line h U (x := a)
    (by rw [e2]; exact isUnit_one.neg) rd
  have hdc : a + (a + b) + (-1 : ℤ) • a = a + b := by simp only [neg_smul, one_smul]; abel
  refine ⟨_, _, _, hL' (-1) 1 (a + b) (by rw [hdc]; simp) hc (by rw [hε, hc']; nlinarith), rb,
    hL' (-2) 1 b (by ext <;> simp <;> ring) hb (by rwa [hε]), ?_⟩
  have f1 := hLe 0 m (m + n) (by simp [hm]) hc'.symm h1 h3 h4 (by omega)
  have f2 := hLe' (-1) (m + n) m (by rw [hdc, hc']) hm h3 h1 (by omega) (by omega)
  have h5' := congrArg (fun z : ℤ => (z : ℚ)) h5
  have h6' := congrArg (fun z : ℤ => (z : ℚ)) h6
  rw [e1] at f1
  rw [e2] at f2
  norm_num [hL0, hL0'] at f1 f2 h5' h6'
  simp only [hε, hc', ← hm, ← hn]
  push_cast
  linear_combination (ε : ℚ) * (f1 - f2 + h5' / 4 + h6' / 4)

end Triangle

end ComparisonTheorems.Walker
