import Canon.Lemmas.Subfactor.JonesTowerBasis
import Canon.Lemmas.Subfactor.TowerLimit
import Canon.Lemmas.Subfactor.MarkovConstant

/-!
# Bases of a level of a Jones tower over the level below

Let von Neumann algebras `L 0 ⊆ L 1 ⊆ …` on one Hilbert space, with projections `e k` and a
functional `tr`, satisfy the laws of the iterated basic construction. A finite family `b` in
`L (k + 1)` satisfies `∑ i, b i * e (k + 1) * star (b i) = 1` exactly when it expands every
element of `L (k + 1)` as `x = ∑ i, b i * F (star (b i) * x)`, where `F` is the conditional
expectation of `L (k + 1)` onto `L k` that preserves `tr`; when `L (k + 1)` is a factor and
`tr` restricts to its trace, `F` may be any conditional expectation that preserves a trace of
`L (k + 1)`.
-/

namespace Subfactor

namespace IsAlgebraicJonesTower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {L : ℕ → VonNeumannAlgebra H} {e : ℕ → H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
  {F : (H →L[ℂ] H) → (H →L[ℂ] H)} {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}

/-- A finite family in `L (k + 1)` expands every element of `L (k + 1)` with respect to the
conditional expectation onto `L k` that preserves the trace of the tower exactly when
`∑ i, b i * e (k + 1) * star (b i) = 1`. -/
theorem isQuasiBasis_iff_sum_mul_e_mul_star
    (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr) (k : ℕ)
    (hF : IsConditionalExpectation (L k) (L (k + 1)) (fun x => tr x) F) :
    IsQuasiBasis (L (k + 1)) F b ↔
      (∀ i, b i ∈ L (k + 1)) ∧ ∑ i, b i * e (k + 1) * star (b i) = 1 := by
  have hFE := hF.isExpectation
  have hFmem : ∀ x ∈ (L (k + 1)).toStarSubalgebra, F x ∈ (L k).toStarSubalgebra :=
    fun x hx => hFE.map_mem hx
  have hFtr : ∀ x ∈ (L (k + 1)).toStarSubalgebra, ∀ z ∈ (L k).toStarSubalgebra,
      tr (F x * z) = tr (x * z) :=
    fun x hx z hz => tr_map_mul_of_isConditionalExpectation hF hx hz
  constructor
  · intro hq
    exact ⟨hq.1, h.sum_mul_e_mul_star_eq_one k hq.1 hFmem hFtr hq.2⟩
  · rintro ⟨hb, hsum⟩
    refine ⟨hb, fun x hx => ?_⟩
    have hsx : star x ∈ L (k + 1) := star_mem hx
    have h1 := h.sum_map_mul_mul_eq k (x := b) (y := fun i => star (b i)) hb
      (fun i => star_mem (hb i)) hFmem hFtr hsum (w := star x) hsx
    have h2 := congrArg star h1
    rw [star_star, star_sum] at h2
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
    rw [star_mul, star_star, ← hFE.map_star (mul_mem hsx (hb i)), star_mul, star_star]

/-- When the level `L (k + 1)` is a factor on which `tr` is a trace, a finite family in it
expands every element with respect to a conditional expectation onto `L k` that preserves a
trace of `L (k + 1)` exactly when `∑ i, b i * e (k + 1) * star (b i) = 1`. -/
theorem isQuasiBasis_iff_sum_mul_e_mul_star_of_isTrace
    (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr) (k : ℕ)
    (hfac : (L (k + 1)).IsFactorB) (htr : (L (k + 1)).IsTrace (fun x => tr x))
    {τ : (H →L[ℂ] H) → ℂ} (hτ : (L (k + 1)).IsTrace τ)
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsConditionalExpectation (L k) (L (k + 1)) τ E) :
    IsQuasiBasis (L (k + 1)) E b ↔
      (∀ i, b i ∈ L (k + 1)) ∧ ∑ i, b i * e (k + 1) * star (b i) = 1 := by
  obtain ⟨F, hF, -⟩ := h.exists_isConditionalExpectation k
  have hττ : ∀ x ∈ L (k + 1), τ x = tr x := fun x hx =>
    VonNeumannAlgebra.IsTrace.eq_of_isFactor hfac htr hτ hx
  have hF' : IsConditionalExpectation (L k) (L (k + 1)) τ F :=
    ⟨hE.isFaithfulTracialState, hF.isExpectation, fun x hx => by
      rw [hττ _ (hF.isExpectation.map_mem' hx), hττ x hx]
      exact hF.map_eq hx⟩
  rw [← h.isQuasiBasis_iff_sum_mul_e_mul_star k hF]
  exact ⟨fun hq => hq.congr fun x hx => hE.eq_of_mem hF' hx,
    fun hq => hq.congr fun x hx => (hE.eq_of_mem hF' hx).symm⟩

end IsAlgebraicJonesTower

end Subfactor
