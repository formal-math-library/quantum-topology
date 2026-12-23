/-
The action of the mapping class group of any closed surface through the handle twists.
-/
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Lyubashenko.Proofs.MappingClass.ModelAction
import Canon.Lyubashenko.Proofs.MappingClass.ReversedOrientation
import Canon.Surface.Wajnryb.Proofs.Transport
import Canon.Surface.Wajnryb.Proofs.Twists.Generation

/-!
# The action on any surface

A diffeomorphism onto the standard surface that reverses the orientation takes right-handed
twists to left-handed ones, and carries the action of the standard surface back.

## Main results

* `Lyubashenko.MappingClass.exists_surfaceAction`
-/

open Set Function Topology
open Canon Canon.StandardSurface Canon.HandlebodyProfile
open scoped Manifold ContDiff MatrixGroups

noncomputable section

universe v

namespace Lyubashenko.MappingClass

/-- **The action on any surface.** Twists along handles with the relations of a closed surface are
the images of right-handed twists about curves `a j`, `b j` that cross once and are otherwise
disjoint, under a homomorphism of the mapping class group; in genus one this group is
`SL(2, ℤ)`. -/
theorem exists_surfaceAction {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg : Surface.ClosedOriented S g) (hg : 1 ≤ g) {Q : Type v} [Group Q] {T : HandleData Q}
    (h : T.IsClosedHandleTwists g) :
    ∃ (ρ : Surface.Mod Sg.orientation (∅ : Set S) →* Q) (a b : Fin g → Set S),
      (∀ j, Surface.CrossOnce (a j) (b j)) ∧
      (∀ j j', j ≠ j' →
        Disjoint (a j) (a j') ∧ Disjoint (a j) (b j') ∧ Disjoint (b j) (b j')) ∧
      (∀ j : Fin g, (∃ t, Surface.IsDehnTwist Sg.orientation ∅ (a j) t) ∧
        ∀ t, Surface.IsDehnTwist Sg.orientation ∅ (a j) t → ρ t = T.d (j + 1)) ∧
      (∀ j : Fin g, (∃ t, Surface.IsDehnTwist Sg.orientation ∅ (b j) t) ∧
        ∀ t, Surface.IsDehnTwist Sg.orientation ∅ (b j) t → ρ t = T.b (j + 1)) ∧
      (g = 1 → ∃ ψ : SL(2, ℤ) ≃* Surface.Mod Sg.orientation (∅ : Set S),
        ρ (ψ ModularGroup.T) = T.d 1 ∧
          ρ (ψ ModularGroup.S) = (T.d 1 * T.b 1 * T.d 1)⁻¹) := by
  let Sr : Surface.ClosedOriented S g := ⟨-Sg.orientation, Sg.isOfType⟩
  obtain ⟨D, hD⟩ := Sr.exists_diffeomorph_preserves (closedOriented g)
  have hh : Sr.orientation.HomeomorphPreserves (closedOriented g).orientation D.toHomeomorph :=
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => D.mdifferentiable (by simp) x) fun x _ => hD x
  let E : Surface.Mod Sg.orientation (∅ : Set S) ≃*
      Surface.HomeoMod (leftOrientation g) (∅ : Set (HandlebodyProfile.Surface g)) :=
    (negModEquiv Sg.orientation).trans
      ((MulEquiv.ofBijective (Surface.toHomeoMod Sr.orientation)
        (Sr.bijective_toHomeoMod hg)).trans (Surface.homeoModEquiv hh))
  have hleft : ∀ {c : Set S} {t}, Surface.IsDehnTwist Sg.orientation ∅ c t →
      Surface.IsLeftDehnTwist (leftOrientation g) (D '' c) (E t) := fun {c t} ht => by
    have h1 := (isDehnTwist_negModEquiv Sg.orientation ht).isLeftDehnTwist
    rw [inv_inv] at h1
    exact Surface.IsLeftDehnTwist.transport (Sg := Sr) (Sg' := closedOriented g) hh h1
  have hex : ∀ {c}, (∃ τ, Surface.IsDehnTwist (leftOrientation g) ∅ c τ) →
      ∃ t, Surface.IsDehnTwist Sg.orientation ∅ (D.symm '' c) t := fun {c} ⟨τ, hτ⟩ => by
    refine exists_isDehnTwist_of_neg _ ?_
    obtain ⟨-, f', -, -, hf'⟩ := Surface.exists_isDehnTwist_image D.symm
      (Surface.preserves_diffeomorph_symm D hD) hτ
    exact ⟨_, hf'⟩
  obtain ⟨f, hf⟩ := exists_modelAction h hg
  have himage : ∀ X : Set (HandlebodyProfile.Surface g), D '' (D.symm '' X) = X := fun X => by
    simp [image_image]
  refine ⟨f.comp E.toMonoidHom, fun j => D.symm '' sideCurve g (j + 1),
    fun j => D.symm '' gapOval g (j + 1), fun j => ?_, fun j j' hj => ?_, fun j => ?_, fun j => ?_,
    fun hg1 => ?_⟩
  · exact (Surface.crossOnce_image_homeomorph D.symm.toHomeomorph).2
      (crossOnce_sideCurve (by omega) (by omega))
  · have hne : (j : ℕ) + 1 ≠ (j' : ℕ) + 1 := fun e => hj (Fin.ext (by omega))
    exact ⟨(disjoint_image_iff D.symm.injective).2
        (disjoint_sideCurve (by omega) (by omega) (by omega) (by omega) hne),
      (disjoint_image_iff D.symm.injective).2
        (disjoint_sideCurve_gapOval (by omega) (by omega) (by omega) (by omega) hne),
      (disjoint_image_iff D.symm.injective).2 (disjoint_gapOval (by omega) (by omega) hne)⟩
  · refine ⟨hex (exists_isDehnTwist_sideCurve (by omega) (by omega)), fun t ht => ?_⟩
    have h1 := hleft ht
    rw [himage] at h1
    exact (hf _ (by omega) (by omega)).1 _ h1
  · refine ⟨hex (exists_isDehnTwist_gapOval (by omega) (by omega)), fun t ht => ?_⟩
    have h1 := hleft ht
    rw [himage] at h1
    exact (hf _ (by omega) (by omega)).2 _ h1
  · subst hg1
    obtain ⟨ψ, u, w, hu, hw, hT, hS⟩ := exists_torusEquiv
    refine ⟨ψ.trans E.symm, ?_, ?_⟩
    · show f (E (E.symm (ψ ModularGroup.T))) = _
      rw [E.apply_symm_apply, hT]
      exact (hf 1 le_rfl le_rfl).1 u hu
    · show f (E (E.symm (ψ ModularGroup.S))) = _
      rw [E.apply_symm_apply, hS, map_inv, map_mul, map_mul, (hf 1 le_rfl le_rfl).1 u hu,
        (hf 1 le_rfl le_rfl).2 w hw]

end Lyubashenko.MappingClass
