/-
The defect of a decorated tetrahedron is constant along paths.
-/
import Canon.Lemmas.Ptolemy.CocycleVanishing
import Canon.Lemmas.Ptolemy.Hexagon.FaceIntegral
import Canon.Lemmas.Ptolemy.Hexagon.Pairings
import Canon.Lemmas.Ptolemy.Hexagon.TetrahedronPrism

/-!
# Constancy of the defect along paths

Along a smooth path of representatives and logarithms the cocycle of the filling changes by the
cubic integral of the prism over the path, up to boundary terms. The pairings along the edges
cancel, the contracted logarithms give the change of the phases and the ends of the edges give,
by the hexagon identity, the change of the regulator.

Route: the source compares closed forms on the space of decorated tetrahedra; here the two sides
are differentiated along paths.

## Main results

* `Ptolemy.chainDefect_eq_of_path`, `Ptolemy.isPathConstant_chainDefect`.
-/

noncomputable section

open Matrix SingularSubdivision CubeTriangulation Finset
open scoped ContDiff Matrix.Norms.L2Operator Real

namespace Ptolemy

variable {n : ℕ}

/-- The formula for the cocycle is additive. -/
lemma chainCocycle_sum_eq {ι : Type*} [Fintype ι] (c : ι → ℤ)
    (z : ι → SChain (SpecialLinearGroup (Fin n) ℂ) 3) (I : ι → ℂ)
    (h : ∀ i, Gauge.chainCocycle n (z i) =
      ((-(1 / 2) * I i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) +
        chainBoundaryTerm n (sbdry _ 2 (z i))) :
    Gauge.chainCocycle n (∑ i, c i • z i) =
      ((-(1 / 2) * ∑ i, c i • I i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) +
        chainBoundaryTerm n (sbdry _ 2 (∑ i, c i • z i)) := by
  rw [mul_sum, ← QuotientAddGroup.mk'_apply, map_sum, map_sum, map_sum, map_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul (Gauge.chainCocycle n), h, zsmul_add, mul_smul_comm, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk_zsmul, map_zsmul (sbdry _ 2), map_zsmul (chainBoundaryTerm n)]

/-- The cocycle on the prism over a path of faces. -/
theorem chainCocycle_facePrism (g : Family n 1) (L : ℝ → FaceIndex n → ℂ)
    (hL : ContDiff ℝ ∞ L) :
    Gauge.chainCocycle n (facePrism g L hL) =
      ((-(1 / 2) * facePrismIntegral g L hL : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) +
        chainBoundaryTerm n (sbdry _ 2 (facePrism g L hL)) := by
  rw [facePrism, facePrismIntegral, map_add (Gauge.chainCocycle n),
    chainCocycle_sum_eq _ _ _ (fun e => chainCocycle_cubeChain_eq (prismCube g L hL e)),
    chainCocycle_sum_eq _ _ _ (fun j => chainCocycle_halfCubeChain_eq (prismCap g j)),
    map_add (sbdry _ 2), map_add (chainBoundaryTerm n), mul_add, QuotientAddGroup.mk_add]
  abel

variable {A : ℝ → Fin 4 → SpecialLinearGroup (Fin n) ℂ} {L : ℝ → Index n → ℂ}
  (hA : ∀ i r c, ContDiff ℝ ∞ fun u => (A u i : Matrix (Fin n) (Fin n) ℂ) r c)
  (hlog : ∀ u,
    IsCosetLog (fun i => (A u i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) (L u))
  (hLc : ∀ p, ContDiff ℝ ∞ fun u => L u p)

/-- The cubic integral over the prism over a path of tetrahedra. -/
def tetrahedronIntegral : ℂ :=
  ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • facePrismIntegral (translationFamily hA hlog a)
      (fun u => faceLogs (L u) a) (contDiff_faceLogs hLc a) -
    ∑ v : Fin 4, (-1 : ℤ) ^ (v : ℕ) • ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s,
      Cubic.density (Gauge.traceCLM n) (vertexPrism hA hlog v).val (vertexPrism hA hlog v).inv
        (Cubic.coordVec 0) (Cubic.coordVec 1) (Cubic.coordVec 2) ![u, s, t]

/-- The cocycle on the prism over a path of tetrahedra. -/
theorem chainCocycle_tetrahedronPrism :
    Gauge.chainCocycle n (tetrahedronPrism hA hlog hLc) =
      ((-(1 / 2) * tetrahedronIntegral hA hlog hLc : ℂ) :
          ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) +
        chainBoundaryTerm n (sbdry _ 2 (tetrahedronPrism hA hlog hLc)) := by
  rw [tetrahedronPrism, tetrahedronIntegral, map_sub (Gauge.chainCocycle n),
    chainCocycle_sum_eq _ _ _ (fun a => chainCocycle_facePrism (translationFamily hA hlog a)
      (fun u => faceLogs (L u) a) (contDiff_faceLogs hLc a)),
    chainCocycle_sum_eq _ _ _ (fun v => chainCocycle_halfCubeChain_eq (vertexPrism hA hlog v)),
    map_sub (sbdry _ 2), map_sub (chainBoundaryTerm n), mul_sub, QuotientAddGroup.mk_sub]
  abel

include hA hlog hLc

omit hA hlog in
/-- The forms at the ends of the edges integrate to the pairing of the flattenings. -/
theorem sum_integral_faceForms :
    ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        (-2 * Jet.faceForm (fun p q r => ![(s : ℂ) *
              deriv (fun w => faceLog (faceLogs (L w) a) ![p, q, r]) u,
            faceLog (faceLogs (L u) a) ![p, q, r]]) n +
          Jet.sideForm (fun p q r => ![(s : ℂ) *
              deriv (fun w => faceLog (faceLogs (L w) a) ![p, q, r]) u,
            faceLog (faceLogs (L u) a) ![p, q, r]]) n) =
      ∫ u in (0 : ℝ)..1, ∑ α : SubsimplexIndex n,
        (flatFst (L u) α * flatSnd (fun p => deriv (fun w => L w p) u) α -
          flatSnd (L u) α * flatFst (fun p => deriv (fun w => L w p) u) α) := by
  set L' : ℝ → Index n → ℂ := fun u p => deriv (fun w => L w p) u
  have hd : ∀ u p, HasDerivAt (fun v => L v p) (L' u p) u := fun u p =>
    (((hLc p).differentiable (by simp)) u).hasDerivAt
  have hc : ∀ t, Continuous fun u => indexLog (L' u) t := fun t => by
    have e : (fun u => indexLog (L' u) t) = deriv fun v => indexLog (L v) t :=
      funext fun u => ((hasDerivAt_indexLog (hd u) t).deriv).symm
    rw [e]
    exact (contDiff_indexLog t hLc).continuous_deriv (by simp)
  have hform : ∀ (a : Fin 4) (u s : ℝ),
      (-2 * Jet.faceForm (fun p q r => ![(s : ℂ) *
              deriv (fun w => faceLog (faceLogs (L w) a) ![p, q, r]) u,
            faceLog (faceLogs (L u) a) ![p, q, r]]) n +
          Jet.sideForm (fun p q r => ![(s : ℂ) *
              deriv (fun w => faceLog (faceLogs (L w) a) ![p, q, r]) u,
            faceLog (faceLogs (L u) a) ![p, q, r]]) n) =
        (s : ℂ) * (-2 * Jet.faceForm (fun p q r =>
            ![indexLog (L' u) (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r]),
              indexLog (L u) (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r])]) n +
          Jet.sideForm (fun p q r =>
            ![indexLog (L' u) (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r]),
              indexLog (L u) (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r])]) n) := by
    intro a u s
    have e : ∀ p q r, p + q + r = n →
        (![(s : ℂ) * deriv (fun w => faceLog (faceLogs (L w) a) ![p, q, r]) u,
            faceLog (faceLogs (L u) a) ![p, q, r]] : Fin 2 → ℂ) =
          ![(s : ℂ) * indexLog (L' u) (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r]),
            indexLog (L u) (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r])] := by
      intro p q r h
      have ht : ∑ i, ![p, q, r] i = n := by simp [Fin.sum_univ_three, h]
      simp only [faceLog_faceLogs _ _ ht, (hasDerivAt_indexLog (hd u) _).deriv]
    rw [Jet.faceForm_congr _ e, Jet.sideForm_congr _ e]
    simp only [Jet.faceForm, Jet.smallTriangle, Jet.sideForm, Jet.wedge, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_add, mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · congr 1
      · congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
  have hhalf : ∀ c : ℂ, ∫ s in (0 : ℝ)..1, (s : ℂ) * c = c / 2 := fun c => by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, integral_id]
    push_cast
    ring
  simp only [hform, hhalf]
  have hi : ∀ a : Fin 4, IntervalIntegrable (fun u =>
      (-2 * Jet.faceForm (fun p q r =>
          ![indexLog (L' u) (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r]),
            indexLog (L u) (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r])]) n +
        Jet.sideForm (fun p q r =>
          ![indexLog (L' u) (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r]),
            indexLog (L u) (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r])]) n) / 2)
      MeasureTheory.volume 0 1 := fun a => by
    refine Continuous.intervalIntegrable ?_ _ _
    have hc₀ : ∀ t, Continuous fun u => indexLog (L u) t := fun t =>
      (contDiff_indexLog t hLc).continuous
    simp only [Jet.faceForm, Jet.smallTriangle, Jet.sideForm, Jet.wedge, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    fun_prop
  simp only [zsmul_eq_mul, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun a _ => (hi a).const_mul _]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have h := sum_faceForms (L u) (L' u) 1
  simp only [one_mul, mul_one, zsmul_eq_mul] at h
  simp only [mul_div_assoc', ← Finset.sum_div]
  rw [h]
  ring

/-- The cubic integral of the prism. -/
theorem tetrahedronIntegral_eq :
    tetrahedronIntegral hA hlog hLc =
      -(∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) •
          (facePhase (faceLogs (L 1) a) - facePhase (faceLogs (L 0) a))) -
        ∫ u in (0 : ℝ)..1, ∑ α : SubsimplexIndex n,
          (flatFst (L u) α * flatSnd (fun p => deriv (fun w => L w p) u) α -
            flatSnd (L u) α * flatFst (fun p => deriv (fun w => L w p) u) α) := by
  have hv : ∀ v : Fin 4, (∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s,
      Cubic.density (Gauge.traceCLM n) (vertexPrism hA hlog v).val (vertexPrism hA hlog v).inv
        (Cubic.coordVec 0) (Cubic.coordVec 1) (Cubic.coordVec 2) ![u, s, t]) =
      shortPairing A v (v.succAbove 1) (v.succAbove 2) -
        shortPairing A v (v.succAbove 0) (v.succAbove 2) +
          shortPairing A v (v.succAbove 0) (v.succAbove 1) := fun v =>
    integral_density_triangleMat
      (P := fun u => (cornerFrame (A u) v (v.succAbove 0) : Matrix (Fin n) (Fin n) ℂ))
      (Q := fun u => (cornerFrame (A u) v (v.succAbove 1) : Matrix (Fin n) (Fin n) ℂ))
      (R := fun u => (cornerFrame (A u) v (v.succAbove 2) : Matrix (Fin n) (Fin n) ℂ))
      (fun i j => (LinearMap.toContinuousLinearMap
        (Matrix.entryLinearMap ℝ ℂ i j)).contDiff.comp
          (contDiff_coe_cornerFrame hA hlog (Fin.ne_succAbove v 0)))
      (fun u => Matrix.SpecialLinearGroup.det_coe _) (fun u => sameCoset_cornerFrame _ _ _ _)
      (fun u => sameCoset_cornerFrame _ _ _ _) (vertexPrism hA hlog v).isInversePair (coe_vertexPrism hA hlog v)
  have hg : ∀ (a : Fin 4) (r : ℝ), (translationFamily hA hlog a).val ![r] =
      (faceTranslation (A r) a : Matrix (Fin n) (Fin n) ℂ) := fun a r => rfl
  simp only [tetrahedronIntegral, facePrismIntegral_eq, hg, hv, smul_sub, sum_sub_distrib]
  rw [← sum_edgePairing hlog, sum_integral_faceForms hLc]
  simp only [edgePairing, sum_sub_distrib]
  abel

/-- **The defect is constant along a path.** -/
theorem chainDefect_eq_of_path : chainDefect (A 0) (L 0) = chainDefect (A 1) (L 1) := by
  have hz : Gauge.chainCocycle n (filling (A 1) (L 1)) - Gauge.chainCocycle n (filling (A 0) (L 0)) =
      Gauge.chainCocycle n (tetrahedronPrism hA hlog hLc) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    refine Gauge.chainCocycle_eq_zero_of_cycle ?_
    rw [map_sub, map_sub, sbdry_filling (hlog 1), sbdry_filling (hlog 0),
      sbdry_tetrahedronPrism hA hlog hLc, sub_self]
  rw [chainCocycle_tetrahedronPrism, sbdry_tetrahedronPrism, map_sub, chainBoundaryTerm_sphere,
    chainBoundaryTerm_sphere, tetrahedronIntegral_eq hA hlog hLc] at hz
  have hR := logRegulator_sub_logRegulator hlog (L' := fun u p => deriv (fun w => L w p) u)
    (fun p u => (((hLc p).differentiable (by simp)) u).hasDerivAt)
    fun p => (hLc p).continuous_deriv (by simp)
  symm
  rw [← sub_eq_zero]
  simp only [chainDefect, faceCorrection, zsmul_add, sum_add_distrib]
  simp only [← Finset.sum_div, intervalIntegral.integral_div] at hR
  have e : ∀ (z₁ z₀ d₁ d₀ p₁ p₀ r₁ r₀ : ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)),
      z₁ - (d₁ + p₁) - r₁ - (z₀ - (d₀ + p₀) - r₀) = z₁ - z₀ - (d₁ - d₀) - (p₁ - p₀) - (r₁ - r₀) :=
    fun _ _ _ _ _ _ _ _ => by abel
  have hp : ∀ c : ℝ, ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • ((facePhase (faceLogs (L c) a) / 2 : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) =
      (((∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • facePhase (faceLogs (L c) a)) / 2 : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) := fun c => by
    rw [Finset.sum_div, ← QuotientAddGroup.mk'_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_zsmul, smul_div_assoc]
  rw [e, hz, hR, add_sub_cancel_right, hp, hp, ← QuotientAddGroup.mk_sub,
    ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_zero]
  congr 1
  simp only [smul_sub, sum_sub_distrib]
  ring

omit hA hlog hLc in
/-- **The defect of four cosets and logarithms of their coordinates is constant along paths.** -/
theorem isPathConstant_chainDefect :
    IsPathConstant (n := n) fun q ℓ => chainDefect (fun i => (q i).out) ℓ := by
  intro g L hg hL hlog
  have h : ∀ u, chainDefect (fun i => ((g u i : SpecialLinearGroup (Fin n) ℂ ⧸
      unipotentSubgroup n)).out) (L u) = chainDefect (g u) (L u) := fun u =>
    chainDefect_congr (hlog u) fun i => QuotientGroup.out_eq' _
  simp only [h]
  exact chainDefect_eq_of_path hg hlog hL

end Ptolemy

end
