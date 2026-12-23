/-
A pants decomposition of the torus.
-/
import Canon.Surface.PantsDecomposition
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Jordan.TorusCoordinates

/-!
# The meridian of the torus as a pants decomposition

An essential simple closed curve of the torus which misses the meridian `Circle × {1}` is
ambient isotopic to it, so the meridian alone is a maximal system of such curves.

## Main results

* `Surface.isPantsDecomposition_finset_meridian`: the finite set of the meridian alone is a
  pants decomposition of the torus.
-/

open Set

noncomputable section

namespace Surface

open CurveSystem

open Classical in
/-- The finite set of the meridian alone is a pants decomposition of the torus. -/
theorem isPantsDecomposition_finset_meridian :
    IsPantsDecomposition (({{x : Circle × Circle | x.2 = 1}} : Finset (Set (Circle × Circle))) :
      Set (Set (Circle × Circle))) := by
  rw [Finset.coe_singleton]
  refine ⟨⟨1, isOfType_torus⟩, ⟨?_, Set.pairwise_singleton _ _⟩, fun Q hQ hPQ c hc => ?_⟩
  · rintro c rfl
    exact ⟨isSimpleClosedCurve_torus_snd_eq 1, not_isContractibleCurve_torus_snd_eq 1⟩
  · by_contra hne
    have h := hQ.2 hc (hPQ rfl) hne
    obtain ⟨γ, hγ, rfl⟩ := (hQ.1 c hc).1
    have hdisj : ∀ ζ, (γ ζ).2 ≠ 1 := fun ζ hζ => h.1.le_bot ⟨Set.mem_range_self ζ, hζ⟩
    have hess : ¬ (⟨γ, hγ.continuous⟩ : C(Circle, Circle × Circle)).Nullhomotopic := fun hn =>
      (hQ.1 _ hc).2 ⟨⟨γ, hγ.continuous⟩, hγ, rfl, hn⟩
    obtain ⟨H, hcont, h0, h1⟩ := Jordan.exists_isotopy_of_disjoint_meridian
      hγ.continuous hγ.injective 1 hdisj hess
    exact h.2 ⟨H, hcont, h0, h1⟩

end Surface
