/-
Homeomorphisms carried along a chart from ones fixed outside a compact convex set.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Homeomorphisms supported in a chart

A map of a normed space which rests outside a compact set of the target of a chart and keeps that
set acts on the space of the chart by the identity outside the chart. For a convex set the
segments give a homotopy of this action to the identity.

* `OpenPartialHomeomorph.exists_homeomorph_homotopic_id`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace OpenPartialHomeomorph

variable {M E : Type*} [TopologicalSpace M] [T2Space M]

section

variable [TopologicalSpace E] (ψ : OpenPartialHomeomorph M E) {C : Set E}

open Classical in
/-- A family of maps that rest off a compact set of the target acts continuously on the space. -/
theorem continuous_extend_id {T : Type*} [TopologicalSpace T] (hC : IsCompact C)
    (hCt : C ⊆ ψ.target) {G : T → E → E} (hG : Continuous fun z : T × E => G z.1 z.2)
    (hout : ∀ t, ∀ p ∉ C, G t p = p) (hin : ∀ t, ∀ p ∈ C, G t p ∈ C) :
    Continuous fun z : T × M => if z.2 ∈ ψ.source then ψ.symm (G z.1 (ψ z.2)) else z.2 := by
  have hmaps : ∀ t, ∀ p ∈ ψ.target, G t p ∈ ψ.target := fun t p hp => by
    by_cases h : p ∈ C
    exacts [hCt (hin t p h), (hout t p h).symm ▸ hp]
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
  by_cases hx : x ∈ ψ.source
  · have hev : ∀ᶠ z : T × M in 𝓝 (t, x), z.2 ∈ ψ.source :=
      continuous_snd.continuousAt.eventually (ψ.open_source.eventually_mem hx)
    refine ContinuousAt.congr (f := fun z : T × M => ψ.symm (G z.1 (ψ z.2))) ?_
      (hev.mono fun z hz => by simp [hz])
    have h2 : ContinuousAt (fun z : T × M => (z.1, ψ z.2)) (t, x) :=
      continuousAt_fst.prodMk ((ψ.continuousAt hx).comp continuousAt_snd)
    have h3 : ContinuousAt (fun z : T × M => G z.1 (ψ z.2)) (t, x) :=
      ContinuousAt.comp (g := fun z : T × E => G z.1 z.2) hG.continuousAt h2
    exact ContinuousAt.comp (g := ψ.symm)
      (ψ.continuousAt_symm (hmaps t _ (ψ.map_source hx))) h3
  · have hK : IsClosed (ψ.symm '' C) :=
      (hC.image_of_continuousOn (ψ.continuousOn_symm.mono hCt)).isClosed
    have hxK : x ∉ ψ.symm '' C := fun ⟨p, hp, e⟩ => hx (e ▸ ψ.map_target (hCt hp))
    refine ContinuousAt.congr (f := Prod.snd) continuousAt_snd
      ((continuous_snd.continuousAt.eventually
        (hK.isOpen_compl.eventually_mem (mem_compl hxK))).mono fun z hz => ?_)
    show z.2 = if z.2 ∈ ψ.source then ψ.symm (G z.1 (ψ z.2)) else z.2
    split_ifs with h
    · rw [hout _ _ fun hp => hz ⟨ψ z.2, hp, ψ.left_inv h⟩, ψ.left_inv h]
    · rfl

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E] (ψ : OpenPartialHomeomorph M E) {C : Set E}

/-- A homeomorphism of the model space that rests off a compact convex set of the target gives one
of the space, equal to it in the chart, the identity outside and homotopic to the identity. -/
theorem exists_homeomorph_homotopic_id (hC : IsCompact C) (hconv : Convex ℝ C)
    (hCt : C ⊆ ψ.target) (H : E ≃ₜ E) (hH : ∀ p ∉ C, H p = p) :
    ∃ φ : M ≃ₜ M, (⟨φ, φ.continuous⟩ : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      (∀ x ∈ ψ.source, φ x ∈ ψ.source ∧ ψ (φ x) = H (ψ x)) ∧ ∀ x ∉ ψ.source, φ x = x := by
  classical
  have hH' : ∀ p ∉ C, H.symm p = p := fun p hp => by
    conv_lhs => rw [← hH p hp, H.symm_apply_apply]
  have keep : ∀ G : E ≃ₜ E, (∀ p ∉ C, G p = p) → ∀ p ∈ C, G p ∈ C := fun G hG p hp => by
    by_contra h
    exact h (by rwa [G.injective (hG _ h)])
  let act : (E → E) → M → M := fun G x => if x ∈ ψ.source then ψ.symm (G (ψ x)) else x
  have hmaps : ∀ G : E ≃ₜ E, (∀ p ∉ C, G p = p) → ∀ p ∈ ψ.target, G p ∈ ψ.target :=
    fun G hG p hp => by
      by_cases h : p ∈ C
      exacts [hCt (keep G hG p h), (hG p h).symm ▸ hp]
  have hcont : ∀ G : E ≃ₜ E, (∀ p ∉ C, G p = p) → Continuous (act G) := fun G hG =>
    (ψ.continuous_extend_id (T := Unit) hC hCt (G := fun _ => G) (G.continuous.comp continuous_snd)
      (fun _ => hG) fun _ => keep G hG).comp (continuous_const (y := ()).prodMk continuous_id)
  have hinv : ∀ G G' : E ≃ₜ E, (∀ p ∉ C, G p = p) → (∀ p, G' (G p) = p) →
      ∀ x, act G' (act G x) = x := fun G G' hG hGG x => by
    by_cases hx : x ∈ ψ.source
    · have ht := hmaps G hG _ (ψ.map_source hx)
      simp [act, hx, ψ.map_target ht, ψ.right_inv ht, hGG, ψ.left_inv hx]
    · simp [act, hx]
  let φ : M ≃ₜ M :=
    { toFun := act H
      invFun := act H.symm
      left_inv := hinv H H.symm hH H.symm_apply_apply
      right_inv := hinv H.symm H hH' H.apply_symm_apply
      continuous_toFun := hcont H hH
      continuous_invFun := hcont H.symm hH' }
  refine ⟨φ, ContinuousMap.Homotopic.symm ⟨?_⟩, fun x hx => ?_, fun x hx => if_neg hx⟩
  · let G : I → E → E := fun s p => p + (s : ℝ) • (H p - p)
    exact
      { toFun := fun z => if z.2 ∈ ψ.source then ψ.symm (G z.1 (ψ z.2)) else z.2
        continuous_toFun := ψ.continuous_extend_id hC hCt
          (by
            have hHc := H.continuous
            simp only [G]
            fun_prop)
          (fun s p hp => by simp [G, hH p hp])
          fun s p hp => hconv.add_smul_sub_mem hp (keep H hH p hp) s.2
        map_zero_left := fun x => by
          by_cases hx : x ∈ ψ.source <;> simp [G, hx, ψ.left_inv]
        map_one_left := fun x => by
          by_cases hx : x ∈ ψ.source <;> simp [G, φ, act, hx] }
  · have ht := hmaps H hH _ (ψ.map_source hx)
    simp [φ, act, hx, ψ.map_target ht, ψ.right_inv ht]

end OpenPartialHomeomorph
