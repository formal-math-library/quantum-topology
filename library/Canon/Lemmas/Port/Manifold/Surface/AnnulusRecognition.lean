import Canon.Lemmas.Port.Manifold.FibredClass.SurfaceTypes
import Canon.Lemmas.Port.Manifold.Surface.BorderedEuler
import Canon.Lemmas.Port.Manifold.Surface.CappedAnnulus
import Canon.Lemmas.Port.Manifold.Surface.CappedDisc
import Canon.Lemmas.Port.Manifold.Surface.SphereClassification
import Canon.Lemmas.Port.Notions.Manifold.Surface
import Mathlib.Analysis.Complex.Basic

/-!
# Recognition of the annulus

A surface of type `(0, 2)` is an annulus: capped it is closed of Euler characteristic two, hence a
sphere. By the classification of groups, a compact orientable surface with boundary and non-trivial
abelian fundamental group is of this type.

## Main results

* `Port.IsSurfaceOfType.nonempty_homeomorph_annulus`
* `Port.IsOrientableManifold.nonempty_homeomorph_annulus_of_commute`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Port

/-- A surface of type `(0, 2)` is an annulus. -/
theorem IsSurfaceOfType.nonempty_homeomorph_annulus {S : Type} [TopologicalSpace S]
    (h : IsSurfaceOfType 0 2 S) : Nonempty (Circle × I ≃ₜ S) := by
  classical
  have := h.compactSpace
  have := h.connectedSpace
  have := h.orientable.1.t2Space
  obtain ⟨κ, _, ⟨B⟩⟩ := h.orientable.1.nonempty_circleBoundary
  obtain ⟨q⟩ := B.nonempty_connectedComponents_equiv
  obtain ⟨τ⟩ := h.boundaryComponents
  let e : Fin 2 ≃ κ := τ.symm.trans q
  have : Nonempty κ := ⟨e 0⟩
  have : ConnectedSpace B.cappedSet := B.connectedSpace_cappedSet
  have : CompactSpace B.cappedSet := isCompact_iff_compactSpace.1 B.isCompact_cappedSet
  have hC := B.isOrientableManifold_cappedSet h.orientable
  have hintC := B.manifoldInterior_cappedSet h.orientable.1
  have := hC.1.t2Space
  have := hC.1.secondCountable
  obtain ⟨g', hχ, hπ⟩ := hC.exists_surfaceGroup hintC
  have hg : g' = 0 := by
    obtain ⟨c⟩ := B.nonempty_homotopyEquiv_puncturedSet
    have hcap := B.hasEulerChar_cappedSet
      ((h.hasEulerChar Nat.two_pos).of_homotopyEquiv c)
    have hn := hcap.unique hχ
    rw [← Fintype.card_congr e, Fintype.card_fin] at hn
    simp only [surfaceEulerChar] at hn
    omega
  subst hg
  obtain ⟨x⟩ := (inferInstance : Nonempty B.cappedSet)
  obtain ⟨d⟩ := hπ x
  have : Subsingleton (PresentedGroup {SurfaceWord.orientableWord 0}) :=
    ⟨fun a b => by
      induction a using QuotientGroup.induction_on with | _ a =>
      induction b using QuotientGroup.induction_on with | _ b =>
      exact congrArg _ (Subsingleton.elim a b)⟩
  have hπ' : Subsingleton (FundamentalGroup B.cappedSet x) := d.toEquiv.subsingleton
  have : SimplyConnectedSpace B.cappedSet := by
    have : LocallyPathConnectedSpace B.cappedSet := hC.1.locallyPathConnectedSpace
    have hp : PathConnectedSpace B.cappedSet :=
      pathConnectedSpace_iff_connectedSpace.2 inferInstance
    refine simply_connected_iff_loops_nullhomotopic.2 ⟨hp, fun y γ => ?_⟩
    have : Subsingleton (FundamentalGroup B.cappedSet y) :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (hp.somePath x y)).toEquiv.symm.subsingleton
    exact Path.Homotopic.Quotient.eq.1
      (Subsingleton.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))
  obtain ⟨φ⟩ := nonempty_homeomorph_sphere_of_simplyConnected hintC
  refine B.nonempty_homeomorph_annulus h.orientable.1 φ
    (e.injective.ne (show (0 : Fin 2) ≠ 1 by decide)) fun k => ?_
  obtain ⟨l, rfl⟩ := e.surjective k
  fin_cases l <;> simp

/-- A compact connected orientable surface with boundary whose fundamental group is non-trivial
and abelian is an annulus. -/
theorem IsOrientableManifold.nonempty_homeomorph_annulus_of_commute {S : Type}
    [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S] (h : IsOrientableManifold 2 S)
    (hb : (manifoldBoundary 2 S).Nonempty) {x : S} [Nontrivial (FundamentalGroup S x)]
    (hcomm : ∀ a b : FundamentalGroup S x, a * b = b * a) : Nonempty (Circle × I ≃ₜ S) := by
  obtain ⟨g, b, hT, -, hfree⟩ := h.exists_isSurfaceOfType x
  have hb0 : 0 < b := by
    obtain ⟨q⟩ := hT.boundaryComponents
    obtain ⟨y, hy⟩ := hb
    exact Fin.pos_iff_nonempty.2 ⟨q (ConnectedComponents.mk ⟨y, hy⟩)⟩
  obtain ⟨d⟩ := hfree hb0
  have hone : 2 * g + b - 1 = 1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h0 | h1
    · have : IsEmpty (Fin (2 * g + b - 1)) := by
        rw [show 2 * g + b - 1 = 0 by omega]; infer_instance
      exact not_subsingleton (FundamentalGroup S x) d.toEquiv.subsingleton
    · have hc : FreeGroup.of (⟨0, by omega⟩ : Fin (2 * g + b - 1)) * FreeGroup.of ⟨1, by omega⟩ =
          FreeGroup.of ⟨1, by omega⟩ * FreeGroup.of ⟨0, by omega⟩ := by
        refine d.symm.injective ?_
        rw [map_mul, map_mul, hcomm]
      have h3 := congrArg (FreeGroup.lift fun i : Fin (2 * g + b - 1) =>
        if i.val = 0 then Equiv.swap (0 : Fin 3) 1 else Equiv.swap 1 2) hc
      simp only [map_mul, FreeGroup.lift_apply_of, if_pos, one_ne_zero, if_false] at h3
      exact absurd (congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h3) (by decide)
  obtain ⟨rfl, rfl⟩ : g = 0 ∧ b = 2 := by omega
  exact hT.nonempty_homeomorph_annulus

end Port

end
