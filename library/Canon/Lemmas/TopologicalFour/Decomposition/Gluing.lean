import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

/-!
# Gluing homeomorphisms along closed sets

* `TopologicalFour.exists_homeomorph_glue`: homeomorphisms of the two pieces of closed covers
  that agree on the common part and respect it give a homeomorphism of the spaces;
* `TopologicalFour.exists_homeomorph_extend_id`: a homeomorphism of a closed set that fixes its
  frontier extends by the identity.
-/

open Set Function

namespace TopologicalFour

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

open Classical in
/-- Continuous maps on two closed pieces that agree on the common part glue. -/
theorem exists_continuous_glue {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) (f : A → Y) (g : B → Y) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x (ha : x ∈ A) (hb : x ∈ B), f ⟨x, ha⟩ = g ⟨x, hb⟩) :
    ∃ F : X → Y, Continuous F ∧ (∀ x : A, F x = f x) ∧ ∀ x : B, F x = g x := by
  have hmem : ∀ x, x ∉ A → x ∈ B := fun x hx =>
    (hAB.symm ▸ mem_univ x : x ∈ A ∪ B).resolve_left hx
  refine ⟨fun x => if hx : x ∈ A then f ⟨x, hx⟩ else g ⟨x, hmem x hx⟩, ?_,
    fun x => by simp [x.2], fun x => ?_⟩
  · refine continuousOn_univ.1 (hAB ▸ ContinuousOn.union_of_isClosed ?_ ?_ hA hB)
    · exact continuousOn_iff_continuous_domRestrict.2 (hf.congr fun x => by simp [x.2])
    · refine continuousOn_iff_continuous_domRestrict.2 (hg.congr fun x => ?_)
      by_cases hx : (x : X) ∈ A <;> simp [hx, hfg]
  · by_cases hx : (x : X) ∈ A <;> simp [hx, hfg]

/-- Homeomorphisms of the two closed pieces of a space onto the two closed pieces of another,
agreeing on the common part and carrying it onto the common part, glue to a homeomorphism. -/
theorem exists_homeomorph_glue {A B : Set X} {C D : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (hC : IsClosed C) (hD : IsClosed D) (hAB : A ∪ B = univ) (hCD : C ∪ D = univ)
    (h : A ≃ₜ C) (k : B ≃ₜ D) (hagree : ∀ x (ha : x ∈ A) (hb : x ∈ B),
      (h ⟨x, ha⟩ : Y) = k ⟨x, hb⟩)
    (hcommon : ∀ y (hc : y ∈ C), y ∈ D → (h.symm ⟨y, hc⟩ : X) ∈ B) :
    ∃ H : X ≃ₜ Y, (∀ x : A, H x = h x) ∧ ∀ x : B, H x = k x := by
  classical
  have hagree' : ∀ y (hc : y ∈ C) (hd : y ∈ D),
      (h.symm ⟨y, hc⟩ : X) = k.symm ⟨y, hd⟩ := by
    intro y hc hd
    set x := h.symm ⟨y, hc⟩ with hx
    have hkx : k ⟨x, hcommon y hc hd⟩ = ⟨y, hd⟩ := by
      refine Subtype.ext ?_
      rw [← hagree _ x.2, Subtype.coe_eta, hx, h.apply_symm_apply]
    rw [← hkx, k.symm_apply_apply]
  obtain ⟨F, hF, hFA, hFB⟩ := exists_continuous_glue hA hB hAB (fun x => (h x : Y)) (fun x => (k x : Y))
    (continuous_subtype_val.comp h.continuous) (continuous_subtype_val.comp k.continuous) hagree
  obtain ⟨G, hG, hGC, hGD⟩ := exists_continuous_glue hC hD hCD (fun y => (h.symm y : X)) (fun y => (k.symm y : X))
    (continuous_subtype_val.comp h.symm.continuous)
    (continuous_subtype_val.comp k.symm.continuous) hagree'
  refine ⟨{ toFun := F, invFun := G, continuous_toFun := hF, continuous_invFun := hG,
            left_inv := fun x => ?_, right_inv := fun y => ?_ }, hFA, hFB⟩
  · rcases (hAB.symm ▸ mem_univ x : x ∈ A ∪ B) with hx | hx
    · rw [hFA ⟨x, hx⟩, hGC, h.symm_apply_apply]
    · rw [hFB ⟨x, hx⟩, hGD, k.symm_apply_apply]
  · rcases (hCD.symm ▸ mem_univ y : y ∈ C ∪ D) with hy | hy
    · rw [hGC ⟨y, hy⟩, hFA, h.apply_symm_apply]
    · rw [hGD ⟨y, hy⟩, hFB, k.apply_symm_apply]

/-- A homeomorphism of a closed set that fixes the frontier extends by the identity. -/
theorem exists_homeomorph_extend_id {A : Set X} (hA : IsClosed A) (h : A ≃ₜ A)
    (hfix : ∀ x : A, (x : X) ∈ frontier A → h x = x) :
    ∃ H : X ≃ₜ X, (∀ x : A, H x = h x) ∧ ∀ x, x ∉ A → H x = x := by
  have hfr : ∀ x ∈ A, x ∈ closure Aᶜ → x ∈ frontier A := fun x ha hb => by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure ha, hb⟩
  obtain ⟨H, hHA, hHB⟩ := exists_homeomorph_glue hA isClosed_closure hA isClosed_closure
    (C := A) (D := closure Aᶜ) (eq_univ_of_subset (union_subset_union_right _ subset_closure)
      (union_compl_self A)) (eq_univ_of_subset (union_subset_union_right _ subset_closure)
      (union_compl_self A)) h (Homeomorph.refl _)
    (fun x ha hb => congrArg Subtype.val (hfix ⟨x, ha⟩ (hfr x ha hb)))
    (fun y hc hd => by
      have : h.symm ⟨y, hc⟩ = ⟨y, hc⟩ := h.symm_apply_eq.2 (hfix ⟨y, hc⟩ (hfr y hc hd)).symm
      rwa [this])
  exact ⟨H, hHA, fun x hx => hHB ⟨x, subset_closure hx⟩⟩

end TopologicalFour
