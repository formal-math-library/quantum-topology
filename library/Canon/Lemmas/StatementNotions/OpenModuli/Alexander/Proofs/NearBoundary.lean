/-
Diffeomorphisms of a surface which are the identity near the boundary, and moves.
-/
import Canon.Lemmas.StableMappingClass.Gluing.Straighten
import Canon.Lemmas.StableMappingClass.Holed.Filling
import Canon.Lemmas.StatementNotions.OpenModuli.IsotopyGroup

/-!
# Isotopies near the boundary

For a diffeomorphism of a compact connected surface which is the identity near the boundary, the
mapping class relative to the boundary is trivial if and only if it is joined to the identity by
diffeomorphisms that fix a neighbourhood of the boundary.

## Main results

* `StatementNotions.OpenModuli.mem_nearFixing`.
* `StatementNotions.OpenModuli.classHom_eq_one_of_mem`,
  `StatementNotions.OpenModuli.exists_mem_isotopyGroup`.
-/

open Set Function Topology Filter
open StableMappingClass StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- A diffeomorphism which is the identity near the boundary preserves every orientation. -/
theorem mem_nearFixing [PreconnectedSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hb : ((𝓡∂ 2).boundary S).Nonempty) (k : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
    (hk : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ᶠ x in 𝓝 b, k x = x) : k.toHomeomorph ∈ nearFixing o := by
  obtain ⟨b, hb⟩ := hb
  have hat : o.PreservesAt o k b :=
    (Manifold.Orientation.Preserves.id o b).congr_of_eventuallyEq
      (EventuallyEq.symm (f := k) (g := id) (hk b hb))
  refine ⟨⟨⟨⟨k.contMDiff, k.symm.contMDiff, fun x => ?_⟩, fun b hb => (hk b hb).self_of_nhds⟩,
    ?_⟩, hk⟩
  · exact Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
      isPreconnected_univ (k.contMDiff.of_le (by simp)).contMDiffOn
      (fun y _ => (k.mfderivToContinuousLinearEquiv (by simp) y).bijective) (mem_univ b) hat
      (mem_univ x)
  · exact image_empty _

variable [CompactSpace S] [T2Space S]

omit [CompactSpace S] [T2Space S] in
/-- The end of a family of diffeomorphisms which fix a neighbourhood of the boundary has the trivial
mapping class. -/
theorem classHom_eq_one_of_mem [PreconnectedSpace S] {o : Manifold.Orientation (𝓡∂ 2) S}
    (hb : ((𝓡∂ 2).boundary S).Nonempty) {k : nearFixing o} {W : Set S} (hW : IsOpen W)
    (hbW : (𝓡∂ 2).boundary S ⊆ W) (h : (k : S ≃ₜ S).toEquiv ∈ isotopyGroup (𝓡∂ 2) W) :
    DiscFilling.classHom o k = 1 := by
  obtain ⟨F, hF0, hF1, hFW⟩ := h
  refine (QuotientGroup.eq_one_iff _).2 (Surface.SmoothIsotopicThrough.symm
    ⟨fun t => (member F t).toHomeomorph,
      fun t => nearFixing_le (mem_nearFixing o hb _ fun b hb => ?_), F.contMDiff_toFun,
      Homeomorph.ext hF0, Homeomorph.ext hF1⟩)
  filter_upwards [hW.mem_nhds (hbW hb)] with x hx
  exact hFW t x hx

/-- A diffeomorphism with trivial mapping class which is the identity near the boundary is joined to
the identity by diffeomorphisms that fix a neighbourhood of the boundary. -/
theorem exists_mem_isotopyGroup {o : Manifold.Orientation (𝓡∂ 2) S} {k : nearFixing o}
    (h : DiscFilling.classHom o k = 1) :
    ∃ W : Set S, IsOpen W ∧ (𝓡∂ 2).boundary S ⊆ W ∧
      (k : S ≃ₜ S).toEquiv ∈ isotopyGroup (𝓡∂ 2) W := by
  obtain ⟨K, hKs, hKb, hK0, hK1⟩ := exists_nearFixing_isotopy (f := 1) (k := k)
    (Surface.SmoothIsotopicThrough.symm ((QuotientGroup.eq_one_iff _).1 h))
  -- one neighbourhood for all times between `0` and `1`
  set N : Set (ℝ × S) := interior {w | (K w.1 : S ≃ₜ S) w.2 = w.2}
  obtain ⟨u, W, -, hW, hu, hbW, huW⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (isCompact_iff_compactSpace.2 Manifold.compactSpace_boundary : IsCompact ((𝓡∂ 2).boundary S))
    (isOpen_interior : IsOpen N) fun w hw => mem_interior_iff_mem_nhds.2 (hKb w.2 hw.2 w.1)
  obtain ⟨F, hF⟩ := exists_move_of_bijective (I := 𝓡∂ 2)
    (k := fun w : ℝ × S => (K (Real.smoothTransition w.1) : S ≃ₜ S) w.2)
    (hKs.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    isCompact_univ (fun _ x hx => (hx (mem_univ x)).elim)
    (fun t => (K (Real.smoothTransition t) : S ≃ₜ S).bijective)
    fun t x => (bijective_mfderiv_of_preserves (K (Real.smoothTransition t)).2.1.1.1.2.2 x).1
  refine ⟨W, hW, hbW, F, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩ <;> rw [hF]
  · simp [hK0]
  · simp [hK1]
  · have h1 : (Real.smoothTransition t, x) ∈ N :=
      huW ⟨hu ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩, hx⟩
    have h2 := interior_subset h1
    exact h2

end StatementNotions.OpenModuli
