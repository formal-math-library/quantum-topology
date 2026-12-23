/-
The relations between stated webs are consistent.
-/
import Canon.Lemmas.Skein.SLnCounit.HalfPlaneEvaluation

/-!
# The relations between stated webs are consistent

For every `n ≥ 2` and at every parameter, stated webs over the half-plane have values that do not
change under isotopy, satisfy all the relations and are `1` at the empty web.  So the constants of
the relations fit together for every `n`.

## Main results

* `Skein.SLnCounit.exists_value_of_relators`: the values.
* `Skein.SLnCounit.eq_zero_of_mem_span_relators`: no multiple of the empty web but zero follows
  from the relations and isotopies.
-/

open scoped Manifold

noncomputable section

universe u

namespace Skein.SLnCounit

open FramedWeb

variable {R : Type u} [CommRing R] {n : ℕ}

/-- **The relations are consistent**, for every `n ≥ 2` and at every parameter: stated webs over
the half-plane have values that agree on isotopic webs, vanish on all the relators inside a ball, at
`q^(1/n) = v²`, and at a wall, at `q^(1/(2n)) = v`, and are `1` at the empty web. -/
theorem exists_value_of_relators (hn : 2 ≤ n) (v : Rˣ) :
    ∃ f : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n → R,
      f ∅ = 1 ∧ (∀ W W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n, W.Isotopic W' → f W = f W') ∧
      (∀ c ∈ interiorRelators n halfPlaneOrientation (v ^ 2),
        Finsupp.linearCombination R f c = 0) ∧
      ∀ c ∈ wallRelators n halfPlaneOrientation v, Finsupp.linearCombination R f c = 0 := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨webVal v, webVal_empty v, fun _ _ h => webVal_eq_of_isotopic v hn h,
    fun _ h => sum_webVal_eq_zero_of_mem_interiorRelators v hn h,
    fun _ h => sum_webVal_eq_zero_of_mem_wallRelators v hn h⟩

/-- A multiple of the empty web that follows from the relations and isotopies, over the half-plane
and for `n ≥ 2`, is zero. -/
theorem eq_zero_of_mem_span_relators (hn : 2 ≤ n) (v : Rˣ) {r : R}
    (h : Finsupp.single (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) r ∈ Submodule.span R
      (interiorRelators n halfPlaneOrientation (v ^ 2) ∪ wallRelators n halfPlaneOrientation v ∪
        {x | ∃ W W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n, W.Isotopic W' ∧
          x = Finsupp.single W 1 - Finsupp.single W' 1})) : r = 0 := by
  obtain ⟨f, h1, hiso, hint, hwall⟩ := exists_value_of_relators hn v
  have hk : Finsupp.single ∅ r ∈ LinearMap.ker (Finsupp.linearCombination R f) := by
    refine Submodule.span_le.2 (fun c hc => ?_) h
    rcases hc with (hc | hc) | ⟨W, W', hW, rfl⟩
    · exact hint c hc
    · exact hwall c hc
    · simp [hiso W W' hW]
  simpa [h1] using hk

end Skein.SLnCounit

end
