import Canon.Lemmas.Kirby.HopfTubeWinding
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Manifold3.SurgeryMapScale

/-!
# Surgery maps and tubes inside a tube

A tube whose solid tori are those of a given tube, cut down to discs by the radial diffeomorphisms
of `ℂ` onto discs, has the same surgery maps.

## Main results

* `Manifold3.IsSurgeryMap.of_univBall`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q : Fin n → ℤ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I' ∞ M] {oM : Manifold.Orientation I' M} {g : Y → M}

/-- The radial diffeomorphism of the plane onto a disc has positive Jacobian determinant. -/
theorem det_fderiv_univBall_pos {r : ℝ} (hr : 0 < r) (w : ℂ) :
    0 < (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : ℂ) r) w).det := by
  set f : ℂ → ℝ := fun w => (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : ℂ) r) w).det
  have hc : Continuous f := ContinuousLinearMap.continuous_det.comp
    ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).continuous_fderiv (by norm_num))
  have hne : ∀ w, f w ≠ 0 := fun w h => by
    have h1 := LinearMap.bot_lt_ker_of_det_eq_zero h
    rw [LinearMap.ker_eq_bot.2 (ThinTube.injective_fderiv_univBall hr w)] at h1
    exact lt_irrefl _ h1
  have h0 : 0 < f 0 := by
    have h : fderiv ℝ (OpenPartialHomeomorph.univBall (0 : ℂ) r) 0 = r • .id ℝ ℂ :=
      (Knot.hasFDerivAt_univBall_zero hr).fderiv
    show 0 < LinearMap.det _
    rw [h, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
      LinearMap.det_id]
    positivity
  by_contra h
  obtain ⟨z, hz⟩ := intermediate_value_univ w 0 hc ⟨not_lt.1 h, h0.le⟩
  exact hne z hz

/-- The radial diffeomorphisms of the discs preserve orientation. -/
theorem preservesAt_univBall {r : ℝ} (hr : 0 < r) (z : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (fun x : ℝ × ℂ => (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) r x.2)) z := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h : HasFDerivAt (fun x : ℝ × ℂ => (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) r x.2))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap
        (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : ℂ) r) z.2)) z := by
    have h2 : HasFDerivAt (OpenPartialHomeomorph.univBall (0 : ℂ) r)
        (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : ℂ) r) z.2) z.2 :=
      ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable (by norm_num)
        z.2).hasFDerivAt
    exact (hasFDerivAt_id z.1).prodMap z h2
  rw [h.fderiv]
  show 0 < LinearMap.det _
  rw [ContinuousLinearMap.coe_prodMap, ContinuousLinearMap.coe_id, LinearMap.det_prodMap,
    LinearMap.det_id, one_mul]
  exact det_fderiv_univBall_pos hr z.2

/-- **A surgery map serves the tubes inside the tube.**  If the solid tori of `T'` are those of
`T` composed with the radial diffeomorphisms of `ℂ` onto discs, a surgery map along `T` is one
along `T'` with the same coefficients. -/
theorem IsSurgeryMap.of_univBall (hg : IsSurgeryMap oY T p q oM g) {T' : Knot.Tube L}
    {R : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    (hT' : ∀ i x, T' i x = T i (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) (R i) x.2)) :
    IsSurgeryMap oY T' p q oM g := by
  obtain ⟨hT2, hTo, h, r, s, he, hgs, hU, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := hg
  set D : Fin n → ℝ × ℂ → ℝ × ℂ := fun i x =>
    (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) (R i) x.2)
  have hD : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (D i) := fun i =>
    (contDiff_fst.prodMk
      (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)).contMDiff
  refine ⟨hT2, fun i z => ?_, fun i => h i ∘ D i, r, s, he, hgs, hU,
    fun i => (hhs i).comp (hD i), fun i z => (hho i (D i z)).comp (preservesAt_univBall (hR i) z)
      ((hhs i _).mdifferentiableAt (by simp)) ((hD i).mdifferentiableAt (by simp)),
    ?_, hdet, fun i y t u θ hy => ?_, fun i j t t' w w' e => ?_, fun i t => ?_⟩
  · rw [show (T' i : ℝ × ℂ → Y) = T i ∘ D i from funext (hT' i)]
    exact (hTo i (D i z)).comp (preservesAt_univBall (hR i) z)
      ((T.contMDiff_self i).mdifferentiableAt (by simp)) ((hD i).mdifferentiableAt (by simp))
  · refine eq_univ_of_forall fun x => ?_
    rcases (hcov ▸ mem_univ x : x ∈ _) with hx | hx
    · exact Or.inl hx
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hx
      rcases eq_or_ne w 0 with rfl | hw
      · exact Or.inr (mem_iUnion.2 ⟨i, (t, 0), by simp [D]⟩)
      · left
        have e : Complex.exp ((Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I) = w := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw)]
          exact Complex.norm_mul_exp_arg_mul_I w
        refine ⟨⟨T i ((q i : ℝ) * Complex.arg w + (s i : ℝ) * t,
          Complex.exp ((Real.log ‖w‖ : ℂ) +
            (((p i : ℝ) * Complex.arg w + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)),
          T.mem_complement i _ (Complex.exp_ne_zero _)⟩, ?_⟩
        refine (hglue i _ t (Real.log ‖w‖) (Complex.arg w) rfl).trans ?_
        rw [e]
  · have key : ∀ a : ℝ, OpenPartialHomeomorph.univBall (0 : ℂ) (R i)
        (Complex.exp ((u : ℂ) + (a : ℂ) * Complex.I)) =
        Complex.exp (((u + Real.log (R i * (√(1 + Real.exp u ^ 2))⁻¹) : ℝ) : ℂ) +
          (a : ℂ) * Complex.I) := fun a => by
      have hn : ‖Complex.exp ((u : ℂ) + (a : ℂ) * Complex.I)‖ = Real.exp u := by
        simp [Complex.norm_exp]
      have hpos : 0 < R i * (√(1 + Real.exp u ^ 2))⁻¹ := mul_pos (hR i) (by positivity)
      rw [Kirby.univBall_zero_apply (hR i), hn, Complex.exp_add, Complex.exp_add,
        Complex.ofReal_add, Complex.exp_add, ← Complex.ofReal_exp (Real.log _),
        Real.exp_log hpos]
      ring
    simp only [Function.comp, D]
    rw [key]
    exact hglue i y t _ θ (hy.trans (by rw [hT', key]))
  · obtain ⟨hij, hw, hk⟩ := hinj i j t t' _ _ e
    subst hij
    exact ⟨rfl, (OpenPartialHomeomorph.univBall (0 : ℂ) (R i)).injOn (by simp) (by simp) hw, hk⟩
  · simpa [D] using hcore i t

end Manifold3

end
