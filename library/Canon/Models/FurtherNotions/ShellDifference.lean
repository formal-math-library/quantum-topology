/-
Two systems of orientations of the crossed diagram of the shell with non-trivial difference.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Difference.Point
import Canon.Models.FurtherNotions.ShellGroups

/-!
# A non-trivial difference on the shell

On the crossed diagram of the shell the system with group `ℤ ⊕ ℤ` and that with group `ℤ/2` have a
difference, the parity of the turns along the trajectories through a bigon.  It is `-1` on some map.

## Main results

* `FurtherNotions.ShellGroups.exists_difference`: the two systems.
-/

open scoped Manifold ContDiff
open Set Sutured Sutured.Shell FloerAnalysis
open FloerTheory.SuturedShellCount FloerTheory.SuturedShellSigns
open FurtherNotions.SuturedPaths FurtherNotions.SuturedTransfer
open SurfaceFloerData (IsDifference)

noncomputable section

namespace FurtherNotions.ShellGroups

/-- **Two systems with non-trivial difference** and the homology of one path at generic paths, which
is `ℤ ⊕ ℤ` for the first and `ℤ/2` for the second. -/
theorem exists_difference :
    ∃ (T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)) (J : T.Path)
      (or or' : T.Orientations)
      (δ : sutures.Spinc → C(OnePoint ((𝓡∂ 3).interior Shell), Circle) →* ℤˣ),
      IsDifference or or' δ ∧ (∃ s θ, δ s θ = -1) ∧
      T.HoldsForGenericPath (HasHomologyOf or J) ∧ T.HoldsForGenericPath (HasHomologyOf or' J) ∧
      Nonempty (T.homology J or univ ≃+ ℤ × ℤ) ∧ Nonempty (T.homology J or' univ ≃+ ZMod 2) := by
  obtain ⟨T, J, hgen, hgroup⟩ := exists_groups_twist
  obtain ⟨o₀⟩ := T.nonempty_orientations
  have : PreconnectedSpace crossed.Surface := Subtype.preconnectedSpace
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected
  have : T2Space crossed.SymProduct := inferInstanceAs (T2Space (SymmetricProductSpace Equator 1))
  obtain ⟨f, hf⟩ := exists_pointSign (D := crossed) (p := centre false)
    (shape_mem_offCurves false (by simp))
  have hd := isDifference_pointTwist (shape_mem_offCurves false (by simp))
    (mem_outerRegions_iff.2 abs_cosArg_outerPoint_lt) o₀ hf
  have key : ∀ or or' : T.Orientations, IsDifference or or' (fun _ => f) →
      Nonempty (T.homology J or univ ≃+ ℤ × ℤ) → Nonempty (T.homology J or' univ ≃+ ZMod 2) →
      ∃ (s : sutures.Spinc) (θ : C(OnePoint ((𝓡∂ 3).interior Shell), Circle)), f θ = -1 :=
    fun or or' h ⟨e⟩ ⟨e'⟩ => by
      obtain ⟨s, -⟩ := crossed.existsUnique_isGeneratorSpinc startGenerator
      refine ⟨s, by_contra fun hno => ?_⟩
      have hone : (fun _ => f : sutures.Spinc → _) = 1 := funext fun _ => MonoidHom.ext fun θ =>
        (Int.units_eq_one_or (f θ)).resolve_right fun hθ => hno ⟨θ, hθ⟩
      obtain ⟨a⟩ := (isDifference_one_iff.1 (hone ▸ h)).nonempty_homology_equiv J univ
      have : Finite (ℤ × ℤ) := Finite.of_injective _ ((e.symm.trans a).trans e').injective
      exact not_finite (ℤ × ℤ)
  rcases hgroup o₀ with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact ⟨T, J, _, _, _, hd, key _ _ hd h h', hgen _, hgen _, h, h'⟩
  · exact ⟨T, J, _, _, _, isDifference_symm hd, key _ _ (isDifference_symm hd) h h', hgen _, hgen _,
      h, h'⟩

end FurtherNotions.ShellGroups

end
