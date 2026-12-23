/-
Parallel strands in a tube of a knot together with the meridian of the tube.
-/
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.GreatCircleLinking
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.ParallelExistence
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist

/-!
# Strands and a meridian

The link used to compute infections: coherently directed strands in a tube of a knot of the
3-sphere and, as last component, the meridian of the tube, which bounds a disc that they cross.

## Main results

* `TopologicalFour.exists_strandsMeridian`: this link exists for every twist of the strands.
* `TopologicalFour.sphereLinkingNumber_twoStrands`: two strands with the twist `f` in a zero-framed
  tube link `f` times.
-/

noncomputable section

namespace TopologicalFour

open scoped Manifold ContDiff
open Metric (sphere)
open Knot Knot.Tube

/-- For every tube of a knot of the 3-sphere, every `k` and every integer `f` there is the link of
the `k` curves of the parallel pattern with twist `f` in the tube and, last, its meridian. -/
theorem exists_strandsMeridian {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Tube K) (k : ℕ) (f : ℤ) :
    ∃ D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1),
      (∀ i t, D i.castSucc t = T 0 (parallelPattern k f i t)) ∧
        ∀ t, D (Fin.last k) t = T.meridian 0 0 t := by
  obtain ⟨S, hS⟩ := (T.twist fun _ => f).exists_constLink _ (parallelRadius_injective k)
  have hval : ∀ i t, S i t = T 0 (parallelPattern k f i t) := fun i t => by
    rw [hS, Tube.apply_parallelPattern]
  have hne : ∀ i s t, S i s ≠ T.meridian 0 0 t := fun i s t h => by
    rw [hval] at h
    have h1 := congrArg norm (T.disc_eq_of_apply_eq h)
    have h2 := norm_parallelPattern_lt_one k f i s
    simp [parallelPattern, Complex.norm_exp] at h1 h2
    linarith
  refine ⟨{
    isManifold := S.isManifold
    t2Space := S.t2Space
    toFun := Fin.lastCases (T.meridian 0 0) fun i => S i
    contMDiff' := Fin.lastCases (by simpa using (T.meridian 0).contMDiff 0)
      fun i => by simpa using S.contMDiff i
    periodic' := Fin.lastCases (by simpa using (T.meridian 0).periodic 0)
      fun i => by simpa using S.periodic i
    mfderiv_ne_zero' := Fin.lastCases
      (fun t => by
        rw [Fin.lastCases_last]
        exact (T.meridian 0).mfderiv_ne_zero 0 t)
      fun i t => by
        rw [Fin.lastCases_castSucc]
        exact S.mfderiv_ne_zero i t
    injective' := ?_ }, fun i t => ?_, fun t => ?_⟩
  · intro a b s t h
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last] at h
        exact ⟨rfl, ((T.meridian 0).injective h).2⟩
      | cast b =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h.symm (hne b t s)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h (hne a s t)
      | cast b =>
        simp only [Fin.lastCases_castSucc] at h
        exact ⟨congrArg Fin.castSucc (S.injective h).1, (S.injective h).2⟩
  · change (Fin.lastCases (T.meridian 0 0) (fun i => S i) i.castSucc : ℝ → _) t = _
    rw [Fin.lastCases_castSucc, hval]
  · change (Fin.lastCases (T.meridian 0 0) (fun i => S i) (Fin.last k) : ℝ → _) t = _
    rw [Fin.lastCases_last]

/-- Two strands of the parallel pattern with twist `f` in a zero-framed tube that preserves the
orientation of the 3-sphere have linking number `f`. -/
theorem sphereLinkingNumber_twoStrands
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
    (hz : T.IsZeroFramed) (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (f : ℤ)
    {D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hD : ∀ i t, D i t = T 0 (parallelPattern 2 f i t)) : D.sphereLinkingNumber 0 1 = f := by
  set T' := T.twist fun _ => f with hT'
  let c : ℝ → ℂ := fun u => ((Real.exp (-(Real.log 2) * Real.smoothTransition u) : ℝ) : ℂ)
  have hc : ∀ u, c u ≠ 0 := fun u => Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hF : Link.IsSmoothFamily fun u : ℝ => T'.corePairAt 0 (c u) (hc u) := by
    intro j
    refine ((T'.contMDiff 0).comp ((Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Link.contMDiff_prod_iff_contDiff.2 (contDiff_const.mul ?_)))).congr fun p => rfl
    exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)))
  have h0 : T'.corePairAt 0 (c 0) (hc 0) = T'.corePair 0 := Link.ext fun j t => by
    fin_cases j <;> simp [Tube.corePairAt, Tube.corePair, c, Real.smoothTransition.zero]
  have h1 : T'.corePairAt 0 (c 1) (hc 1) = D := Link.ext fun j t => by
    rw [hD, Tube.apply_parallelPattern, ← hT']
    show T' 0 (t, ((j : ℕ) : ℂ) * c 1) = _
    simp [c, Real.smoothTransition.one, Real.exp_neg, Complex.exp_log, div_eq_mul_inv]
  have h := Link.isotopic_of_isSmoothFamily hF 0 1
  simp only [h0, h1] at h
  rw [← h.sphereLinkingNumber_eq, hT',
    Tube.sphereLinkingNumber_corePair_twist_of_isZeroFramed hz ho]

end TopologicalFour

end
