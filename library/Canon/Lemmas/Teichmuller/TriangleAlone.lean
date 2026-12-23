/-
The ideal triangle alone, and the exchange of two points.
-/
import Canon.Lemmas.Surface.IdealRealization.SimplyConnected
import Canon.Lemmas.Teichmuller.StandardFace

/-!
# The ideal triangle alone

A surface made of one ideal triangle with free sides is simply connected.  The file also holds
two facts about the bijection that exchanges two points of a space and fixes the others: it
breaks the continuity of an injective map on a connected space, and it keeps a parametrisation
of the standard ideal triangle one.  They give maps and projections that are not continuous, on
which the definition of the shear parameters is tested.

## Main statements

* `Teichmuller.simplyConnectedSpace_of_side_eq_triangle`: one triangle with free sides is simply
  connected.
* `Teichmuller.not_continuous_comp_swap`: a continuous injective map on a connected space,
  composed with the exchange of two points, is not continuous.
* `Teichmuller.IsStandardFace.comp_swap`: a parametrisation of the standard ideal triangle
  composed with the exchange of two points is one.
-/

open UpperHalfPlane Topology Filter Surface

namespace Teichmuller

/-- A surface made of one ideal triangle with free sides is simply connected. -/
theorem simplyConnectedSpace_of_side_eq_triangle {S : Type*} [TopologicalSpace S]
    (T : IdealTriangulation S Unit (Fin 3)) (hT : T.side = fun _ k => k) :
    SimplyConnectedSpace S := by
  have : SimplyConnectedSpace (IdealRealization T.side) :=
    IdealRealization.simplyConnectedSpace_of_rank T.side_le_two (fun _ => 0)
      (fun f g k l hne hs => by
        rw [hT] at hs
        exact absurd (Prod.ext (Subsingleton.elim f g) hs : (f, k) = (g, l)) hne)
      (fun _ _ _ _ _ _ _ _ _ h0 => by simp at h0)
      (fun f hf => absurd rfl hf) fun _ _ _ _ => rfl
  exact T.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

/-- On a connected space whose points are closed, a continuous injective map to a Hausdorff
space stops being continuous when it is composed with the bijection that exchanges two different
points: the two maps agree away from the two points, which is a dense set, and they differ at
the two points. -/
theorem not_continuous_comp_swap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [ConnectedSpace X] [T2Space Y] [DecidableEq X] {c : X → Y} (hc : Continuous c)
    (hinj : Function.Injective c) {p q : X} (hpq : p ≠ q) :
    ¬ Continuous (c ∘ Equiv.swap p q) := by
  intro h
  have : Nontrivial X := ⟨p, q, hpq⟩
  have hd : Dense (Set.univ \ ({p, q} : Set X)) := dense_univ.sdiff_finite (Set.toFinite _)
  have e : c ∘ Equiv.swap p q = c := by
    refine Continuous.ext_on hd h hc fun y hy => ?_
    have h1 : y ≠ p := fun e => hy.2 (by simp [e])
    have h2 : y ≠ q := fun e => hy.2 (by simp [e])
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have := congrFun e p
  simp only [Function.comp_apply, Equiv.swap_apply_left] at this
  exact hpq (hinj this).symm

/-- A parametrisation of the standard ideal triangle stays one, with the same corners, when it
is composed with the bijection that exchanges two points of the ideal triangle: near a missing
vertex nothing is changed. -/
theorem IsStandardFace.comp_swap [DecidableEq idealTriangle] {c : idealTriangle → ℍ} {k : Fin 3}
    (h : IsStandardFace c k) (p q : idealTriangle) : IsStandardFace (c ∘ Equiv.swap p q) k := by
  have hev : ∀ j : Fin 3, ∀ᶠ y in cornerFilter j, Equiv.swap p q y = y := by
    intro j
    have hp : (p : Fin 3 → ℝ) ≠ Pi.single j 1 := fun e => p.2.2 j (by rw [e]; simp)
    have hq : (q : Fin 3 → ℝ) ≠ Pi.single j 1 := fun e => q.2.2 j (by rw [e]; simp)
    have h1 : ∀ᶠ v in 𝓝 (Pi.single j (1 : ℝ) : Fin 3 → ℝ), v ≠ (p : Fin 3 → ℝ) ∧ v ≠ q :=
      (isOpen_ne.eventually_mem hp.symm).and (isOpen_ne.eventually_mem hq.symm)
    filter_upwards [preimage_mem_comap h1] with y hy
    exact Equiv.swap_apply_of_ne_of_ne (fun e => hy.1 (by rw [e])) (fun e => hy.2 (by rw [e]))
  refine ⟨h.1.comp (Equiv.injective _), ?_, ?_, ?_, ?_⟩
  · rw [(Equiv.surjective _).range_comp]
    exact h.2.1
  · exact h.2.2.1.congr' ((hev k).mono fun y hy => by simp [hy])
  · exact h.2.2.2.1.congr' ((hev (k + 1)).mono fun y hy => by simp [hy])
  · exact h.2.2.2.2.congr' ((hev (k + 2)).mono fun y hy => by simp [hy])

end Teichmuller
