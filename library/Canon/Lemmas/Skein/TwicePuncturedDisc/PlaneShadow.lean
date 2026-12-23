/-
Regular shadows in the thickened twice-punctured disc, read in the plane.
-/
import Canon.Lemmas.Skein.Punctured.StackCores
import Canon.Skein.TwicePuncturedDisc.Orientation

/-!
# Regular shadows in the thickened twice-punctured disc

The interior of the twice-punctured disc is an open subset of the plane, so that the velocities of
the shadows of a core system of the thickened disc can be read in the plane.

## Main results

* `Skein.TwicePuncturedDisc.isRegularOver_of_hasDerivAt`: a criterion for regular shadows.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.TwicePuncturedDisc

open Fibred

/-- The velocity in the plane of a shadow is the image, under a linear map which depends on the
point only, of its velocity in the base chart of a fibre chart. -/
theorem exists_hasDerivAt_eq {e : OpenPartialHomeomorph (Opens.interior twicePuncturedDisc)
      (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → Opens.interior twicePuncturedDisc × ℝ}
    (h : IsFibreChart (thickenedOrientation orientation) Prod.fst e ψ)
    {x : Opens.interior twicePuncturedDisc} (hx : x ∈ e.source) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ σ : ℝ → Opens.interior twicePuncturedDisc × ℝ,
        ContMDiff 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ σ → ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
          (σ t).1 = x → HasDerivAt (fun t => ((σ t).1 : EuclideanSpace ℝ (Fin 2))) v t →
            v = L (deriv (fun t => e (σ t).1) t) := by
  have hW : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ e.symm :=
    h.contMDiff_symm contMDiff_fst
  have hg : ContDiff ℝ ∞ fun q => ((e.symm q : Opens.interior twicePuncturedDisc) :
      EuclideanSpace ℝ (Fin 2)) :=
    contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp hW)
  refine ⟨fderiv ℝ (fun q => ((e.symm q : Opens.interior twicePuncturedDisc) :
    EuclideanSpace ℝ (Fin 2))) (e x), fun σ hσ t v hσx hv => ?_⟩
  have hint : ∀ t, ((𝓡 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint (σ t) := fun _ =>
    BoundarylessManifold.isInteriorPoint
  have hev : ∀ᶠ t' in 𝓝 t, (σ t').1 ∈ e.source :=
    (continuous_fst.comp hσ.continuous).continuousAt.eventually
      (e.open_source.mem_nhds (show (σ t).1 ∈ e.source from hσx ▸ hx))
  obtain ⟨hΓ, -⟩ := h.deriv_chart_shadow hσ.contMDiffAt (h.mem_range (σ t) (hint t) (hσx ▸ hx))
  have hd : DifferentiableAt ℝ (fun t => e (σ t).1) t := by
    refine (Reidemeister.shadowL.differentiableAt.comp t
      (hΓ.differentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with t' ht'
    exact h.chart_proj_fibreInv (h.mem_range (σ t') (hint t') ht')
  have hL := ((hg.differentiable (by simp) (e x)).hasFDerivAt).comp_hasDerivAt_of_eq t
    hd.hasDerivAt (by rw [hσx])
  refine hv.unique (hL.congr_of_eventuallyEq ?_)
  filter_upwards [hev] with t' ht'
  exact congrArg Subtype.val (e.left_inv ht').symm

/-- **Regular shadows, read in the plane.**  The shadows of a core system of the thickened
twice-punctured disc are regular if their velocities in the plane do not vanish and are linearly
independent at double points, and if there are no triple points. -/
theorem isRegularOver_of_hasDerivAt {n : ℕ} {c : Fin n → ℝ → Opens.interior twicePuncturedDisc × ℝ}
    (hc : IsCoreSystem ((𝓡 2).prod 𝓘(ℝ, ℝ)) c) {v : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ i t, HasDerivAt (fun t => ((c i t).1 : EuclideanSpace ℝ (Fin 2))) (v i t) t)
    (h1 : ∀ i t, v i t ≠ 0)
    (h2 : ∀ i j t t', (c i t).1 = (c j t').1 → ¬ (i = j ∧ ∃ k : ℤ, t' = t + k) →
      LinearIndependent ℝ ![v i t, v j t'])
    (h3 : ∀ i j k t t' t'', (c i t).1 = (c j t').1 → (c j t').1 = (c k t'').1 →
      (i = j ∧ ∃ m : ℤ, t' = t + m) ∨ (j = k ∧ ∃ m : ℤ, t'' = t' + m) ∨
        (i = k ∧ ∃ m : ℤ, t'' = t + m)) :
    IsRegularOver (thickenedOrientation orientation) Prod.fst c univ := by
  refine ⟨fun e ψ h i t _ ht h0 => ?_, fun e ψ h i j t t' _ ht hij hne => ?_,
    fun i j k t t' t'' _ hij hjk => h3 i j k t t' t'' hij hjk⟩
  · obtain ⟨L, hL⟩ := exists_hasDerivAt_eq h ht
    exact h1 i t ((hL _ (hc.1 i) t _ rfl (hv i t)).trans ((congrArg L h0).trans (map_zero L)))
  · obtain ⟨L, hL⟩ := exists_hasDerivAt_eq h ht
    have hi := hL _ (hc.1 i) t _ rfl (hv i t)
    have hj := hL _ (hc.1 j) t' _ hij.symm (hv j t')
    refine LinearIndependent.of_comp L.toLinearMap ?_
    convert h2 i j t t' hij hne using 1
    ext k : 1
    fin_cases k
    exacts [hi.symm, hj.symm]

end Skein.TwicePuncturedDisc
