/-
The fundamental group of a hyperbolic manifold as its group of isometries.
-/
import Canon.Hyperbolic.StructureHolonomy
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.MeasureTheory.DisjointTranslates
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Equivariant
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Unfolding
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# From a complete structure to a lifted group with a fundamental set

A holonomy representation of a complete structure is an isomorphism of the fundamental group onto
the group of the structure, its inverse gives a lift of that group to matrices, and the group has
a measurable fundamental set.  A subspace into which the space deforms carries all its loops.

## Main results

* `SpineCalculus.InfinitesimalRigidity.exists_isUnfolding`
* `SpineCalculus.InfinitesimalRigidity.exists_holonomyEquiv`
* `SpineCalculus.InfinitesimalRigidity.surjective_map_of_deformation`
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval MatrixGroups

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic

variable {X : Type*} [TopologicalSpace X]

/-- The group of a complete structure has a measurable fundamental set. -/
theorem exists_isUnfolding (S : CompleteStructure X) : ∃ F, IsUnfolding S.Γ F := by
  have : ContinuousConstSMul S.Γ UpperHalfSpace := ⟨fun γ => γ.1.continuous⟩
  obtain ⟨F, hF, hF'⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem
    (G := S.Γ) (E := UpperHalfSpace) fun e => by
      obtain ⟨U, hU, heU, hinj⟩ := S.proj_isCoveringMap.isLocalHomeomorph.isLocallyInjective e
      refine ⟨U, hU.mem_nhds heU, ?_⟩
      rintro g ⟨_, ⟨p, hp, rfl⟩, hgp⟩
      exact Subtype.ext (S.free g g.2 p (hinj hgp hp (S.proj_apply_of_mem g.2 p)))
  exact ⟨F, S.properlyDiscontinuous, hF, hF'⟩

/-- A holonomy representation is an isomorphism onto the group of the structure. -/
theorem exists_holonomyEquiv (S : CompleteStructure X) {x : X}
    {r : FundamentalGroup X x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hr : S.IsHolonomy r) :
    ∃ e : FundamentalGroup X x ≃* S.Γ,
      ∀ g, (e g : UpperHalfSpace ≃ᵢ UpperHalfSpace) = pslIsometry (r g) := by
  obtain ⟨q₀, hq₀, hloop⟩ := hr
  let f : FundamentalGroup X x →* S.Γ := (pslIsometry.comp r).codRestrict S.Γ fun g => by
    induction g using Quotient.inductionOn with
    | h γ => exact (hloop γ).1
  refine ⟨MulEquiv.ofBijective f ⟨?_, ?_⟩, fun g => rfl⟩
  · refine (injective_iff_map_eq_one f).2 fun g hg => ?_
    induction g using Quotient.inductionOn with
    | h γ =>
      have hg' : pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = 1 :=
        congrArg Subtype.val hg
      set L := S.proj_isCoveringMap.liftPath γ.toContinuousMap q₀ (γ.source.trans hq₀.symm)
      have hL : ∀ t, S.proj (L t) = γ t :=
        congrFun (S.proj_isCoveringMap.liftPath_lifts γ.toContinuousMap q₀ _)
      have hL1 : L 1 = q₀ := by
        have := (hloop γ).2 L (S.proj_isCoveringMap.liftPath_zero _ _ _) hL
        rw [hg', inv_one] at this
        exact this
      let P : Path q₀ q₀ := ⟨L, S.proj_isCoveringMap.liftPath_zero _ _ _, hL1⟩
      have hP : ((P.map S.proj_continuous).cast hq₀.symm hq₀.symm) = γ := Path.ext (funext hL)
      refine Quotient.sound ?_
      rw [← hP]
      obtain ⟨H⟩ := (SimplyConnectedSpace.paths_homotopic P (Path.refl q₀)).map
        ⟨S.proj, S.proj_continuous⟩
      exact ⟨{ toFun := H
               map_zero_left := H.map_zero_left
               map_one_left := fun t => (H.map_one_left t).trans hq₀
               prop' := H.prop' }⟩
  · rintro ⟨g, hg⟩
    obtain ⟨P⟩ := PathConnectedSpace.joined q₀ (g⁻¹ q₀)
    have hend : S.proj (g⁻¹ q₀) = x := (S.proj_apply_of_mem (inv_mem hg) q₀).trans hq₀
    let γ : Path x x := (P.map S.proj_continuous).cast hq₀.symm hend.symm
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ), Subtype.ext ?_⟩
    show pslIsometry (r _) = g
    obtain ⟨hmem, h1⟩ := hloop γ
    have h2 := h1 P.toContinuousMap P.source fun t => rfl
    rw [show P.toContinuousMap 1 = g⁻¹ q₀ from P.target] at h2
    have h3 :
        pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) * g⁻¹ = 1 :=
      S.free _ (mul_mem hmem (inv_mem hg)) q₀ (by
        rw [IsometryEquiv.mul_apply, h2, IsometryEquiv.apply_inv_self])
    exact mul_inv_eq_one.1 h3

/-- If a space deforms into a subspace, keeping the points of the subspace there, the loops of
the subspace give all loops of the space. -/
theorem surjective_map_of_deformation {U : Set X} (H : C(I × X, X)) (h0 : ∀ z, H (0, z) = z)
    (hmem : ∀ s z, (s = 1 ∨ z ∈ U) → H (s, z) ∈ U) (a : U) :
    Function.Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) a) := by
  let rU : C(X, U) := ⟨fun z => ⟨H (1, z), hmem 1 z (Or.inl rfl)⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let track : Path a (rU a) :=
    { toFun := fun s => ⟨H (s, a), hmem s a (Or.inr a.2)⟩
      continuous_toFun := (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
      source' := Subtype.ext (h0 a)
      target' := rfl }
  suffices key : ∀ γ : Path (a : X) a, ∃ g, FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) a g =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) by
    intro g
    induction g using Quotient.inductionOn with
    | h γ => exact key γ
  intro γ
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((track.trans (γ.map rU.continuous)).trans track.symm)), ?_⟩
  set f : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  set F : ContinuousMap.Homotopy (ContinuousMap.id X) (f.comp rU) :=
    ⟨H, h0, fun z => rfl⟩
  have h := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F γ)
  have e1 : γ.map (map_continuous (ContinuousMap.id X)) = γ := Path.ext rfl
  have e2 : F.evalAt (a : X) = track.map f.continuous := Path.ext rfl
  have e3 : γ.map (map_continuous (f.comp rU)) = (γ.map rU.continuous).map f.continuous :=
    Path.ext rfl
  rw [e1, e2, e3] at h
  show Path.Homotopic.Quotient.mk (((track.trans (γ.map rU.continuous)).trans track.symm).map
    f.continuous) = Path.Homotopic.Quotient.mk γ
  have h' : (Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk
      (track.map f.continuous)) = (Path.Homotopic.Quotient.mk (track.map f.continuous)).trans
        (Path.Homotopic.Quotient.mk ((γ.map rU.continuous).map f.continuous)) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    exact h
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, ← h',
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

end SpineCalculus.InfinitesimalRigidity

end
