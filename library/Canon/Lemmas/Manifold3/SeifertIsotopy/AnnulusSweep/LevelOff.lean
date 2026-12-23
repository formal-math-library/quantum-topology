/-
The group of a level off a primitive curve fills the group below.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Cabling
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.ComplementFills
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.PrimitiveCurve
import Canon.Lemmas.SkeinStructure.StateSurface.PushedLoops

/-!
# The level off a primitive curve

An embedded circle of a level of genus two that is a member of a basis below does not separate
the level, and every loop below is homotopic there to one of the level off the circle.

## Main results

* `Manifold3.SeifertIsotopy.surjective_map_off_of_isPrimitivePowerIn`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology FundamentalGroup

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M]

/-- **The level off a primitive curve carries the group below.** -/
theorem surjective_map_off_of_isPrimitivePowerIn {h : M → ℝ} {t : ℝ} (hG : GenusTwoSides h t)
    (c : C(Circle, {x | h x = t})) (hc : Injective c)
    (hp : IsPrimitivePowerIn {x | h x ≤ t} (fun ζ => c ζ) 1) :
    IsPathConnected (range c)ᶜ ∧ ∀ y : ↥(range c)ᶜ, Surjective (FundamentalGroup.map
      ((ContinuousMap.inclusion fun x (hx : h x = t) => hx.le :
          C({x | h x = t}, {x | h x ≤ t})).comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range c)ᶜ, {x | h x = t}))) y) := by
  obtain ⟨σ, hσ, eT, heT⟩ := hp
  let ι : C({x | h x = t}, {x | h x ≤ t}) :=
    ContinuousMap.inclusion fun x (hx : h x = t) => hx.le
  obtain rfl : σ = ι.comp c := ContinuousMap.ext fun z => Subtype.ext (hσ z)
  let φ : FundamentalGroup {x | h x = t} (c 1) →* FreeGroup (Fin 2) :=
    eT.toMonoidHom.comp (FundamentalGroup.map ι (c 1))
  have hφ : φ (circleClass c) = .of 0 ^ (1 : ℤ) := by
    rw [← heT]
    exact congrArg eT (map_comp_apply ι c 1 (circleClass (ContinuousMap.id Circle))).symm
  obtain ⟨hpc, b, hb, hb0, hpar⟩ :=
    exists_collar_of_power hG.isOfType c hc φ (representsLoop_circleClass c) one_ne_zero hφ
  obtain rfl : c = ⟨fun z => b (z, 0), hb.continuous.comp (by fun_prop)⟩ :=
    ContinuousMap.ext fun z => (hb0 z).symm
  refine ⟨hpc, fun y => ?_⟩
  obtain ⟨S, _, _, _, _, _, _, _, -, -, ⟨e⟩⟩ := exists_smooth_genus_two hG.isOfType
  have : T2Space {x | h x = t} := e.symm.t2Space
  let p : C(Circle, {x | h x ≤ t}) :=
    ι.comp ⟨fun z => b (z, 1), hb.continuous.comp (by fun_prop)⟩
  obtain ⟨q, hq⟩ := (representsLoop_circleClass
    (ι.comp ⟨fun z => b (z, 0), hb.continuous.comp (by fun_prop)⟩)).of_homotopic (γ' := p)
    ⟨{ toFun := fun x => ι (b (x.2, (x.1 : ℝ)))
       continuous_toFun := ι.continuous.comp (hb.continuous.comp (by fun_prop))
       map_zero_left := fun z => by simp
       map_one_left := fun z => by simp [p] }⟩
  have hx : b (1, 1) ∈ (range fun z => b (z, 0))ᶜ := fun ⟨z, hz⟩ =>
    zero_ne_one (congrArg Prod.snd (hb.injective hz))
  have := surjective_map_compl_core hb hpc hpar ι (hG.surjective_lo _)
    ((fundamentalGroupMulEquivOfPath q).symm.trans eT) (by
      rw [zpow_one] at heT
      rw [MulEquiv.trans_apply, ← heT]
      refine congrArg eT ((MulEquiv.symm_apply_eq _).2 ?_)
      exact hq.symm) hx
  have hP : JoinedIn (range fun z => b (z, 0))ᶜ (b (1, 1)) y.1 := hpc.joinedIn _ hx _ y.2
  exact SkeinStructure.surjective_map_of_path _ hP.joined_subtype.somePath this

end Manifold3.SeifertIsotopy

end
