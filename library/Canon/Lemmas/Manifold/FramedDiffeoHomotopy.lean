import Canon.Manifold.FramedMappingClassGroup

/-!
# Framed diffeomorphisms and homotopies of framings

A framed diffeomorphism is a diffeomorphism with a homotopy of framings, from the framing that it
pulls back to the given one. The library records the homotopy by its matrices in the given frame.

## Main results

* `Manifold.exists_framedDiffeo_iff_homotopy`
-/

open scoped Manifold ContDiff

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I x}

/-- **Framed diffeomorphisms.** A diffeomorphism `h` and a family of frames `Γ t x` are a framed
diffeomorphism exactly when `Γ` is a homotopy of framings from the framing that `h` pulls back from
`F` to the framing `F`. -/
theorem exists_framedDiffeo_iff_homotopy (hF : IsTangentFraming F) (h : M ≃ₘ⟮I, I⟯ M)
    (Γ : unitInterval → (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I x) :
    (∃ f : FramedDiffeo hF, ⇑f.toHomeomorph = h ∧
      ∀ t x v, F x ((f.homotopy (t, x)).val v) = Γ t x v) ↔
    Continuous (fun q : unitInterval × M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.2.1, Γ q.1 q.2.1 q.2.2⟩ : TangentBundle I M)) ∧
    (∀ x v, mfderiv I I h x (Γ 0 x v) = F (h x) v) ∧ Γ 1 = F := by
  constructor
  · rintro ⟨f, hf, hΓ⟩
    refine ⟨?_, fun x v => ?_, funext fun x => LinearEquiv.ext fun v => ?_⟩
    · simp_rw [← hΓ]
      have hv : Continuous fun q : unitInterval × M × EuclideanSpace ℝ (Fin n) =>
          (f.homotopy (q.1, q.2.1)).val q.2.2 :=
        (Units.continuous_val.comp (f.homotopy.continuous.comp (by fun_prop))).clm_apply
          (by fun_prop)
      exact hF.1.comp ((continuous_fst.comp continuous_snd).prodMk hv)
    · rw [← hΓ, ← hf, f.homotopy_zero]
    · rw [← hΓ, f.homotopy_one]
      rfl
  · rintro ⟨hc, h0, h1⟩
    let a (q : unitInterval × M) : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ :=
      ((Γ q.1 q.2).trans (F q.2).symm).toContinuousLinearEquiv.toUnit
    have ha (q v) : F q.2 ((a q).val v) = Γ q.1 q.2 v := (F q.2).apply_symm_apply _
    have hac : Continuous a := by
      refine Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2
        (continuous_clm_apply.2 fun v => ?_)
      exact (continuous_snd.comp hF.2).comp
        (hc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
    exact ⟨{
      toHomeomorph := h.toHomeomorph
      homotopy := ⟨a, hac⟩
      smooth := h.contMDiff
      smooth_symm := h.symm.contMDiff
      homotopy_zero := fun x v => (congrArg (mfderiv I I h x) (ha (0, x) v)).trans (h0 x v)
      homotopy_one := fun x => Units.ext (ContinuousLinearMap.ext fun v => (F x).injective
        ((ha (1, x) v).trans (by rw [h1]; rfl))) }, rfl, fun t x v => ha (t, x) v⟩

end Manifold
