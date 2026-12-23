/-
The link swept by a loop of configurations is a closure of its holonomy.
-/
import Canon.Lemmas.Braid.ConfLoop.HolonomyClose

/-!
# The link swept by a loop of configurations

A loop of configurations of points of the half-plane, drawn around the vertical axis, sweeps a
link.  The link is a closure of the holonomy of the loop.

## Main results

* `Links5.isClosure_of_holonomy`: the link is a closure of every conjugate of the holonomy.
-/

open Braid Braid.ClosedBraid
open scoped Manifold

namespace Links5

/-- **The link swept by a loop of configurations** is a closure of every braid that is conjugate
to the holonomy of the loop. -/
theorem isClosure_of_holonomy {N k : ℕ} {ρ : Equiv.Perm (Fin (N + 1))}
    {r z : Fin (N + 1) → ℝ → ℝ} (hc : IsConfLoop ρ r z) {g β : BraidGroup (N + 1)}
    (hg : Holonomy r z 0 (2 * Real.pi) g) (hconj : IsConj g β) {f : Fin k → Fin (N + 1)}
    (hf : ∀ a, ∃! c, ρ.SameCycle (f c) a)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : ∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod ρ (f c) * t),
      z (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t)) :
    IsClosure β L := by
  obtain ⟨e, w, hπw, hhom⟩ := exists_confHomotopic_strandPos hc
  obtain ⟨R, Z, hR, hZ, hI, hR0, hZ0, hR1, hZ1⟩ := id hhom
  -- the holonomy of the loop is conjugate to the braid of the word
  have hg' : IsConj g (BraidGroup.mk (N + 1) (FreeGroup.mk w)) :=
    Holonomy.isConj_of_family (π := strandPerm w) (fun a => (hR a).continuous)
      (fun a => (hZ a).continuous) (fun u hu θ _ a b hab => (hI u hu).ne_or_ne θ hab)
      (fun u hu a => by simpa using (hI u hu).shift_r a 0)
      (fun u hu a => by simpa using (hI u hu).shift_z a 0)
      (by rw [hR0, hZ0]; exact hg.relabel e.symm)
      (by rw [hR1, hZ1]; exact (readsOn_strandPos w).holonomy)
  obtain ⟨c, hcw⟩ := isConj_iff.1 (hg'.symm.trans hconj)
  have hf' : ∀ a, ∃! c, (strandPerm w).SameCycle (e (f c)) a := fun a => by
    obtain ⟨c, h1, h2⟩ := hf (e.symm a)
    have h := fun c => sameCycle_conj_iff e ρ (f c) a
    rw [hπw] at h
    exact ⟨c, (h c).2 h1, fun c' hc' => h2 c' ((h c').1 hc')⟩
  have hper : ∀ c, Function.minimalPeriod (strandPerm w) (e (f c)) =
      Function.minimalPeriod ρ (f c) := fun c => by
    rw [← hπw]
    exact minimalPeriod_conj e ρ (f c)
  have hiso : L.IsotopicB (closedBraid w (fun c => e (f c)) hf') :=
    isotopic_of_confHomotopic hhom (fun c => e (f c)) hf' L _
      (fun c t => by rw [hper, hL]; simp) (closedBraid_apply w _ hf')
  rw [← hcw]
  exact IsClosure.conj ⟨w, _, rfl, isClosedBraid_closedBraid w _ hf', hiso.symm⟩ c

end Links5
