import Canon.Lemmas.LinearAlgebraicGroup.Basic
import Canon.Lemmas.TQFT.Reconstruction.CountableZero

/-!
# Countable Zariski closed sets of matrices

A Zariski closed set of invertible complex matrices that is countable is finite.  Otherwise the
equations of the set, together with one inequality for each of its points, would have a common
solution, as any finitely many of them have one.

## Main results

* `RefinedNotions.finite_of_isClosed_zariski_of_countable`: countable closed sets are finite.
-/

open MvPolynomial Matrix Topology

namespace RefinedNotions

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The coordinates of an invertible matrix: its entries and the inverse of its determinant. -/
noncomputable def matrixCoordinates (g : GL n ℂ) : (n × n) ⊕ Unit → ℂ :=
  Sum.elim (fun p => (g : Matrix n n ℂ) p.1 p.2) fun _ => ((g : Matrix n n ℂ).det)⁻¹

/-- A regular function is a polynomial in the coordinates. -/
theorem exists_eval_matrixCoordinates {f : GL n ℂ → ℂ}
    (hf : f ∈ LinearAlgebraicGroup.regularFunctions n ℂ) :
    ∃ P : MvPolynomial ((n × n) ⊕ Unit) ℂ, ∀ g, f g = eval (matrixCoordinates g) P := by
  refine Algebra.adjoin_induction (p := fun f _ => ∃ P : MvPolynomial ((n × n) ⊕ Unit) ℂ,
    ∀ g, f g = eval (matrixCoordinates g) P) ?_ ?_ ?_ ?_ hf
  · rintro f (⟨p, rfl⟩ | rfl)
    · exact ⟨X (.inl p), fun g => by simp [matrixCoordinates]⟩
    · exact ⟨X (.inr ()), fun g => by simp [matrixCoordinates]⟩
  · exact fun c => ⟨C c, fun g => by simp⟩
  · rintro f f' - - ⟨P, hP⟩ ⟨P', hP'⟩
    exact ⟨P + P', fun g => by simp [hP, hP']⟩
  · rintro f f' - - ⟨P, hP⟩ ⟨P', hP'⟩
    exact ⟨P * P', fun g => by simp [hP, hP']⟩

/-- Two different matrices differ in a linear form. -/
theorem exists_sum_mul_sub_eq_one {g h : GL n ℂ} (hgh : g ≠ h) : ∃ t : n × n → ℂ,
    ∑ p, t p * ((g : Matrix n n ℂ) p.1 p.2 - (h : Matrix n n ℂ) p.1 p.2) = 1 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, (g : Matrix n n ℂ) i j ≠ (h : Matrix n n ℂ) i j := by
    by_contra! hall
    exact hgh (Units.ext (Matrix.ext hall))
  refine ⟨Pi.single (i, j) ((g : Matrix n n ℂ) i j - (h : Matrix n n ℂ) i j)⁻¹, ?_⟩
  rw [Finset.sum_eq_single (i, j) (fun p _ hp => by rw [Pi.single_eq_of_ne hp, zero_mul])
    (by simp), Pi.single_eq_same, inv_mul_cancel₀ (sub_ne_zero.2 hij)]

/-- **A countable Zariski closed set of invertible matrices is finite.** -/
theorem finite_of_isClosed_zariski_of_countable {Z : Set (GL n ℂ)}
    (hZ : IsClosed[LinearAlgebraicGroup.zariskiTopology n ℂ] Z) (hc : Z.Countable) : Z.Finite := by
  by_contra hi
  obtain ⟨S, hS⟩ := (AlgebraicSet.isClosed_iff _ _).1 hZ
  have : Countable Z := hc
  let σ := ((n × n) ⊕ Unit) ⊕ (Z × (n × n))
  choose P hP using fun f : LinearAlgebraicGroup.regularFunctions n ℂ =>
    exists_eval_matrixCoordinates f.2
  -- the equations of the set, that of the inverse of the determinant, and the inequalities
  let E : S ⊕ Unit ⊕ Z → MvPolynomial σ ℂ := Sum.elim (fun f => rename Sum.inl (P f)) <|
    Sum.elim (fun _ => X (.inl (.inr ())) *
      (Matrix.of fun i j => (X (.inl (.inl (i, j))) : MvPolynomial σ ℂ)).det - 1)
      fun z => ∑ p : n × n, X (.inr (z, p)) * (X (.inl (.inl p)) - C ((z.1 : Matrix n n ℂ) p.1 p.2))
        - 1
  have hE : Ideal.span (Set.range E) ≠ ⊤ := by
    intro h
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((Ideal.eq_top_iff_one _).1 h)
    have hf : ((fun z : Z => (.inr (.inr z) : S ⊕ Unit ⊕ Z)) ⁻¹' c.support).Finite :=
      c.support.finite_toSet.preimage (Sum.inr_injective.comp Sum.inr_injective).injOn
    obtain ⟨g, hg, hgc⟩ := Set.Infinite.exists_notMem_finite hi (hf.image Subtype.val)
    have ht (z : Z) : ∃ t : n × n → ℂ, .inr (.inr z) ∈ c.support →
        ∑ p, t p * ((g : Matrix n n ℂ) p.1 p.2 - (z.1 : Matrix n n ℂ) p.1 p.2) = 1 := by
      by_cases hz : .inr (.inr z) ∈ c.support
      · exact (exists_sum_mul_sub_eq_one fun h => hgc ⟨z, hz, h.symm⟩).imp fun _ h _ => h
      · exact ⟨0, fun h => absurd h hz⟩
    choose t ht using ht
    let y : σ → ℂ := Sum.elim (matrixCoordinates g) fun q => t q.1 q.2
    have hy : ∀ e ∈ c.support, eval y (E e) = 0 := by
      rintro (f | u | z) he
      · rw [hS] at hg
        have := hg f f.2
        rw [hP] at this
        simpa [E, eval_rename, y, Function.comp_def] using this
      · have hd : (eval y).mapMatrix (Matrix.of fun i j =>
            (X (.inl (.inl (i, j))) : MvPolynomial σ ℂ)) = (g : Matrix n n ℂ) := by
          ext i j
          simp [y, matrixCoordinates]
        have h0 : (g : Matrix n n ℂ).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
        simp only [E, Sum.elim_inr, Sum.elim_inl, map_sub, map_mul, eval_X, map_one, RingHom.map_det,
          hd]
        exact sub_eq_zero.2 (inv_mul_cancel₀ h0)
      · have := ht z he
        simp [E, y, matrixCoordinates, this]
    have h1 := congrArg (eval y) hc
    rw [Finsupp.sum, map_sum, Finset.sum_eq_zero fun e he => by
      rw [smul_eq_mul, map_mul, hy e he, mul_zero], map_one] at h1
    exact zero_ne_one h1
  obtain ⟨x, hx⟩ := TensorReconstruction.exists_eval_eq_zero_complex hE
  have hx' : ∀ e, eval x (E e) = 0 := fun e => hx _ (Ideal.subset_span ⟨e, rfl⟩)
  have hdet : x (.inl (.inr ())) * (Matrix.of fun i j => x (.inl (.inl (i, j)))).det = 1 := by
    have := hx' (.inr (.inl ()))
    simp only [E, Sum.elim_inr, Sum.elim_inl, map_sub, map_mul, eval_X, map_one, sub_eq_zero] at this
    rw [← this, RingHom.map_det]
    congr 2
    ext i j
    simp
  let g : GL n ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j => x (.inl (.inl (i, j)))) (right_ne_zero_of_mul_eq_one hdet)
  have hgx : matrixCoordinates g = x ∘ Sum.inl := by
    ext (p | p)
    · rfl
    · exact (eq_inv_of_mul_eq_one_left hdet).symm
  have hg : g ∈ Z := by
    rw [hS]
    intro f hf
    have := hx' (.inl ⟨f, hf⟩)
    rw [hP f, hgx]
    simpa [E, eval_rename] using this
  have := hx' (.inr (.inr ⟨g, hg⟩))
  have h0 : ∀ p : n × n, x (.inl (.inl p)) = (g : Matrix n n ℂ) p.1 p.2 := fun _ => rfl
  simp [E, h0] at this

end RefinedNotions
