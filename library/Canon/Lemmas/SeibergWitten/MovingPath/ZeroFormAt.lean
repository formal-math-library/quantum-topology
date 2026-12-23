/-
The two-form of the zeros of a solution at a point.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.SectionChange
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxDeriv
import Canon.Lemmas.SeibergWitten.LargeField.BoxFunction
import Canon.Lemmas.SeibergWitten.MovingPath.FieldCoordinate
import Canon.Lemmas.SeibergWitten.MovingPath.PathCurrent
import Canon.Lemmas.SeibergWitten.MovingPath.UnitSection
import Canon.Lemmas.SeibergWitten.MovingPath.VacuumCurvature

/-!
# The two-form of the zeros at a point

The closed two-form of the zeros of a solution is defined in coordinates. At a point it is an
algebraic expression in the covariant derivatives of the part of the spinor along the vacuum and the
curvature, up to a term that only depends on the field.

## Main result

* `SeibergWitten.MovingPath.exists_ofForm_eq`
-/

open Complex EmbeddedContact Filter Manifold FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

/-- The tangent vectors of the time and of the frame in coordinates. -/
theorem exists_boxComponent_eq {Φ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ}
    (h : Function.Surjective (boxDeriv Φ p)) : ∃ x : Option (Fin 3) → ℂ × ℂ,
      boxDeriv Φ p (x none) = (1, 0) ∧ (∀ k, boxDeriv Φ p (x (some k)) = (0, e k (Φ p).2)) ∧
        ∀ i j, boxComponent he Φ p i (x j) = if i = j then 1 else 0 := by
  obtain ⟨a, ha⟩ := h (1, 0)
  choose b hb using fun k : Fin 3 => h (0, e k (Φ p).2)
  refine ⟨fun i => i.elim a b, ha, hb, fun i j => ?_⟩
  have h1 (w : ℝ × EuclideanSpace ℝ (Fin 3)) (x : ℂ × ℂ) (hx : boxDeriv Φ p x = w) :
      boxComponent he Φ p none x = w.1 ∧ ∀ k, boxComponent he Φ p (some k) x =
        (he.toBasisAt (mem_univ (Φ p).2)).equivFun w.2 k := by
    subst hx
    exact ⟨rfl, fun k => rfl⟩
  rcases j with _ | j
  · obtain ⟨h2, h3⟩ := h1 _ _ ha
    rcases i with _ | i
    · simpa using h2
    · exact (h3 i).trans (congrFun (map_zero (he.toBasisAt (mem_univ (Φ p).2)).equivFun) i)
  · obtain ⟨h2, h3⟩ := h1 _ _ (hb j)
    rcases i with _ | i
    · simpa using h2
    · refine (h3 i).trans ?_
      have h4 := (he.toBasisAt (mem_univ (Φ p).2)).equivFun_self j i
      rw [he.toBasisAt_coe] at h4
      refine h4.trans ?_
      simp [eq_comm]

include hdir hn in
/-- **The two-form of the zeros at a point** in terms of the covariant derivatives `a` of the part
of the spinor along the vacuum and the curvature `R`. -/
theorem exists_ofForm_eq [CompactSpace Y] [T2Space Y] : ∃ C, 0 ≤ C ∧ ∀ l v z τ t y,
    IsSmoothFunctionFamily l → IsSmoothFunctionFamily v → MonopoleFloer.IsSmoothFamily z →
    (∀ᶠ p in 𝓝 (t, y), v p.1 p.2 ⬝ᵥ v p.1 p.2 = 1) → 0 < l t y →
    IsZeroForm he u (fun t y => l t y • v t y) z τ →
    ∃ (q : ℍ[ℝ]) (c : ℂ) (a : Option (Fin 3) → ℂ) (R : Option (Fin 3) → Option (Fin 3) → ℝ),
      ‖q‖ = 1 ∧ imQ (v t y) * q = q * imQ (direction he u y) ∧
      c = spinorInner (direction he u y) ((z t).2 y) q / √(l t y) ∧
      (∀ i, a i = spinorInner (direction he u y)
        (covariantPath he u (fun t => (z t).1) i (alphaField he u v z) t y) q / √(l t y) -
          (pathDeriv e i l t y / (2 * l t y) : ℝ) * c) ∧
      (∀ i j, |R i j - pathCurvature he u (fun t => (z t).1) i j t y / 2| ≤
        C * (1 + derivSize e 1 v t y ^ 2)) ∧
      ∀ k, 2 * Real.pi * (PathForm.ofForm e τ).1 t y k =
          16 * deriv Real.smoothTransition (8 * ‖c‖ ^ 2 - 5) *
              (conj (a none) * a (some k)).im -
            (1 - Real.smoothTransition (8 * ‖c‖ ^ 2 - 5)) * R none (some k) ∧
        2 * Real.pi * (PathForm.ofForm e τ).2 t y k =
          16 * deriv Real.smoothTransition (8 * ‖c‖ ^ 2 - 5) *
              (conj (a (some (k + 1))) * a (some (k + 2))).im -
            (1 - Real.smoothTransition (8 * ‖c‖ ^ 2 - 5)) * R (some (k + 1)) (some (k + 2)) := by
  obtain ⟨C, hC, h1⟩ := exists_abs_connectionCurvature_sub_le (he := he) hdir hn
  refine ⟨C, hC, fun l v z τ t y hl hv hz hv1 hl0 hτ => ?_⟩
  obtain ⟨Φ, U, hU, hΦ, p, hp, hΦp, hs⟩ := exists_surjective_boxDeriv (t, y)
  obtain ⟨x, hx1, hx2, hx⟩ := exists_boxComponent_eq (he := he) hs
  have hc := (hΦ.contMDiffAt (hU.mem_nhds hp)).continuousAt
  rw [ContinuousAt, hΦp] at hc
  -- a smaller set with a unit section
  have h2 : ∀ᶠ r : ℝ × Y in 𝓝 (t, y), ‖imQ (v r.1 r.2) - imQ (v t y)‖ +
      ‖imQ (direction he u r.2) - imQ (direction he u y)‖ < 1 := by
    have h3 : Continuous fun r : ℝ × Y => ‖imQ (v r.1 r.2) - imQ (v t y)‖ +
        ‖imQ (direction he u r.2) - imQ (direction he u y)‖ :=
      (((imQCLM.continuous.comp hv.continuous).sub continuous_const).norm).add
        (((imQCLM.continuous.comp (hdir.continuous.comp continuous_snd)).sub
          continuous_const).norm)
    exact h3.continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 ((hU.eventually_mem hp).and (hc.eventually
    (hv1.and ((hl.continuous.continuousAt.eventually (lt_mem_nhds hl0)).and h2))))
  have hΦW := hΦ.mono fun r hr => (hW r hr).1
  obtain ⟨q, hq, hq1⟩ := exists_unit_section hdir hn hv hΦW (fun r hr => (hW r hr).2.1) hpW
    fun r hr => by
      rw [hΦp]
      exact (hW r hr).2.2.2.le
  have hlW (r) (hr : r ∈ W) : 0 < l (Φ r).1 (Φ r).2 := (hW r hr).2.2.1
  have h3 (r) (hr : r ∈ W) : √((l (Φ r).1 (Φ r).2 • v (Φ r).1 (Φ r).2) ⬝ᵥ
      (l (Φ r).1 (Φ r).2 • v (Φ r).1 (Φ r).2)) = l (Φ r).1 (Φ r).2 := by
    rw [smul_dotProduct, dotProduct_smul, (hW r hr).2.1, smul_eq_mul, smul_eq_mul, mul_one,
      Real.sqrt_mul_self (hlW r hr).le]
  have h4 := hτ Φ q W hWo hΦW hq (fun r hr => ⟨fun (h0 : l (Φ r).1 (Φ r).2 • _ = 0) => ?_,
    (hq1 r hr).1, ?_⟩) p hpW
  rotate_left
  · have h5 := h3 r hr
    rw [h0, zero_dotProduct, Real.sqrt_zero] at h5
    exact (hlW r hr).ne h5
  · rw [h3 r hr, ← (hq1 r hr).2, ← imQCLM_apply, map_smul, smul_mul_assoc, imQCLM_apply]
  set A := lineConnection he u (fun t => (z t).1) Φ q
  set w := fieldCoordinate he u l z Φ q
  have h5 : boxForm Φ τ p = windingForm w A p := by
    refine h4.trans (windingForm_congr ?_ .rfl)
    filter_upwards [hWo.mem_nhds hpW] with r hr
    rw [fieldCoordinate, h3 r hr]
    rfl
  have h10 (a b : ℂ × ℂ) : boxForm Φ τ p ![a, b] = τ (t, y) ![boxDeriv Φ p a, boxDeriv Φ p b] := by
    rw [← hΦp]
    refine congrArg (τ (Φ p)) (funext fun i => ?_)
    fin_cases i <;> rfl
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have h6 := two_pi_mul_windingForm hWo (contDiffOn_fieldCoordinate hdir hΦW hq hl hlW hz)
    (contDiffOn_lineConnection hdir hWo hΦW hq ha) hpW
  have h7 (i : Option (Fin 3)) : boxQuaternion he Φ p (x i) = pathUnit i := by
    simp only [boxQuaternion, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, hx, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h8 (i j : Option (Fin 3)) := h1 (fun t => (z t).1) v W Φ q ha hv hWo hΦW hq
    (fun r hr => ⟨(hq1 r hr).1, (hW r hr).2.1, (hq1 r hr).2⟩) p hpW (x i) (x j)
  have h9 (i : Option (Fin 3)) := covariantDeriv_fieldCoordinate hn hdir hΦW hq hl hlW hz hWo hv
    (fun r hr => (hW r hr).2.1) hq1 hpW (x i)
  refine ⟨q p, w p, fun i => covariantDeriv A w p (x i),
    fun i j => connectionCurvature A p (x i) (x j), (hq1 p hpW).1, ?_, ?_, fun i => ?_,
    fun i j => ?_, fun k => ⟨?_, ?_⟩⟩
  · have := (hq1 p hpW).2
    rwa [hΦp] at this
  · simp only [w, fieldCoordinate, hΦp]
  · change covariantDeriv A w p (x i) = _
    rw [h9]
    simp only [hx, ite_smul, one_smul, zero_smul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hΦp]
    rfl
  · have k1 := h8 i j
    rw [h7, h7, norm_pathUnit, norm_pathUnit, mul_one, mul_one, hΦp] at k1
    have k2 := sum_mul_pathCurvature (he := he) (u := u) (a := fun t => (z t).1) t y (pathUnit i)
      (pathUnit j)
    simp only [mul_assoc, ← Finset.mul_sum] at k2
    simp only [inner_pathUnit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at k2
    rw [k2, div_div]
    norm_num
    exact k1
  · rw [← h6, ← h5, h10, hx1, hx2, hΦp]
    rfl
  · rw [← h6, ← h5, h10, hx2, hx2, hΦp]
    rfl

end SeibergWitten.MovingPath
