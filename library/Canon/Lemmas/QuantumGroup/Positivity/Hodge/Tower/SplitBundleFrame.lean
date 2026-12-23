/-
The frame of a direct sum of lines.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Global
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.Frame

/-!
# Direct sums of lines

Families of lines in spaces `ℂ^(n k)` over a chart atlas give a sub bundle of the trivial bundle
with fibre the direct sum of these spaces: a frame with one vector for every summand, different
summands orthogonal.  The lines of its projective bundle form the split bundle.

* `HodgeRiemann.ChartAtlas.LineFamily.summand`: a line as a line in the direct sum.
* `HodgeRiemann.ChartAtlas.LineFamily.splitFrame`: the frame of the direct sum.
-/

open scoped ContDiff ComplexConjugate

noncomputable section

namespace HodgeRiemann.ChartAtlas.LineFamily

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {κ : Type} [Fintype κ]
  [DecidableEq κ] {n : κ → Type} [∀ k, Fintype (n k)] (L : ∀ k, X.LineFamily (n k))

/-- The vector of the summand `k` in the direct sum. -/
def summandVec (σ : ι) (z : Fin d → ℂ) (k : κ) (p : Σ k, n k) : ℂ :=
  if p.1 = k then (L p.1).vec σ z p.2 else 0

omit [Fintype κ] in
theorem summandVec_self (σ : ι) (z : Fin d → ℂ) (k : κ) (i : n k) :
    summandVec L σ z k ⟨k, i⟩ = (L k).vec σ z i :=
  if_pos rfl

/-- A family of lines as a family in the direct sum. -/
def summand (k : κ) : X.LineFamily (Σ k, n k) where
  vec σ z := summandVec L σ z k
  contDiff_vec σ := contDiff_pi.2 fun p => by
    by_cases h : p.1 = k
    · simpa only [summandVec, h, if_true] using contDiff_pi.1 ((L p.1).contDiff_vec σ) p.2
    · simpa only [summandVec, h, if_false] using contDiff_const
  ne_zero σ z h := (L k).ne_zero σ z <| funext fun i => by
    simpa [summandVec_self] using congrFun h ⟨k, i⟩
  compatible σ τ z hz := by
    obtain ⟨c, hc⟩ := (L k).compatible σ τ z hz
    refine ⟨c, funext fun p => ?_⟩
    simp only [summandVec, Pi.smul_apply]
    split_ifs with h
    · subst h
      exact congrFun hc p.2
    · rw [smul_zero]

/-- A summand has the norm of its line. -/
theorem sumNormSq_summand (σ : ι) (z : Fin d → ℂ) (k : κ) :
    sumNormSq ((summand L k).vec σ z) = sumNormSq ((L k).vec σ z) := by
  rw [sumNormSq, Fintype.sum_sigma, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · simp [summand, summandVec, sumNormSq]
  · intro b _ hb
    simp [summand, summandVec, hb]

/-- A summand has the form of its line. -/
theorem curvature_summand (k : κ) : (summand L k).curvature = (L k).curvature := by
  funext σ z
  simp only [curvature, fsForm, sumNormSq_summand]

/-- Different summands are orthogonal. -/
theorem hermitianPair_summand (σ : ι) (z : Fin d → ℂ) {k l : κ} (hkl : k ≠ l) :
    hermitianPair ((summand L k).vec σ z) ((summand L l).vec σ z) = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [summand, summandVec]
  rcases eq_or_ne p.1 k with h | h
  · rw [if_neg (h.trans_ne hkl), mul_zero]
  · rw [if_neg h, map_zero, zero_mul]

omit [Fintype κ] in
theorem linearIndependent_summandVec (σ : ι) (z : Fin d → ℂ) :
    LinearIndependent ℂ (summandVec L σ z) := by
  refine linearIndependent_iff'.2 fun s c hc k hk => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((L k).ne_zero σ z)
  have h := congrFun hc ⟨k, i⟩
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem k hk fun b _ hb => by
    rw [Pi.smul_apply, summandVec, if_neg hb.symm, smul_zero]] at h
  rw [Pi.smul_apply, summandVec_self, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_right hi

/-- The frame of the direct sum. -/
def splitFrame {r : ℕ} {n : Fin (r + 1) → Type} [∀ k, Fintype (n k)]
    (L : ∀ k, X.LineFamily (n k)) : ProjectiveFrame X (Σ k, n k) r where
  vec σ z k := (summand L k).vec σ z
  contDiff_vec σ k := (summand L k).contDiff_vec σ
  independent σ z := linearIndependent_summandVec L σ z
  mem_span σ τ z hz k := by
    obtain ⟨c, hc⟩ := (summand L k).compatible τ σ _ (X.mapsTo σ τ hz)
    rw [X.inverse σ τ z hz] at hc
    show (summand L k).vec σ z ∈ _
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end HodgeRiemann.ChartAtlas.LineFamily
