/-
The section through a horizontal family of forms with values in the vacua.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Horizontal
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Pointed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Section
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal

/-!
# Horizontal families are sections along their path

Let evaluation identify the covariantly constant sections with the vacua at each curve of a smooth
path which has a motion and a normalised connection at each time.  Then each horizontal family of
vacua along the path is the values of one section: in a basis of the sections its coefficients are
constant.

## Main results

* `FarTopology.ConformalBlocks.exists_section_eq_of_isHorizontal`.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB CFT

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {l : S.points → Weight N K} {m : ℕ}

/-- A space of sections into which evaluation embeds is finite-dimensional. -/
theorem finite_flatSections_of_injective (c : PointedCurve S m)
    (hinj : Function.Injective (sectionForm hN l c)) :
    FiniteDimensional ℂ (flatSections hN l) :=
  have := finiteDimensional_vacua hN c l
  Module.Finite.of_injective ((sectionForm hN l c).codRestrict (vacua hN c l)
    fun Φ => Φ.2.1 m c) fun _ _ h => hinj (congrArg Subtype.val h)

/-- **A horizontal family of vacua is a section along its path.** -/
theorem exists_section_eq_of_isHorizontal {c : ℝ → PointedCurve S m}
    (hc : PointedCurve.IsSmoothPath c)
    (hex : ∀ t, ∃ V ℓ σ, PointedCurve.IsMotion c t V ℓ ∧ IsNormalisedConnectionAt (c t) σ)
    (hinj : ∀ t, Function.Injective (sectionForm hN l (c t)))
    (hsurj : ∀ t, ∀ φ ∈ vacua hN (c t) l, ∃ Φ : flatSections hN l, Φ.1 m (c t) = φ)
    {F : ℝ → Module.Dual ℂ (StateSpace hN l m)} (hFv : ∀ t, F t ∈ vacua hN (c t) l)
    (hF : IsHorizontal hN c l F) : ∃ Φ : flatSections hN l, ∀ t, Φ.1 m (c t) = F t := by
  choose V ℓ σ hV hσ using hex
  have := finite_flatSections_of_injective (c 0) (hinj 0)
  let b := Module.finBasis ℂ (flatSections hN l)
  obtain ⟨a, ha⟩ := exists_eq_sum_of_parallel (Φ := fun i t => sectionForm hN l (c t) (b i))
    (D := fun t => connectionOperator hN l (ℓ t) (σ t)) isOpen_univ
    (fun t _ => b.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 (hinj t)))
    (fun t _ i u => hasDerivAt_of_mem_flatSections S.isIntegralLagrangian (b i).2 hc (hV t) (hσ t) u)
    (fun t _ => by
      obtain ⟨Φ, hΦ⟩ := hsurj t (F t) (hFv t)
      rw [← hΦ, ← sectionForm_apply, ← b.sum_repr Φ, map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    isPreconnected_univ fun t _ u =>
      (isHorizontal_iff hc S.isIntegralLagrangian).1 hF t (V t) (ℓ t) (σ t) (hV t) (hσ t) u
  exact ⟨∑ i, a i • b i, fun t => by
    rw [← sectionForm_apply, map_sum, ha t trivial]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _⟩

end FarTopology.ConformalBlocks
