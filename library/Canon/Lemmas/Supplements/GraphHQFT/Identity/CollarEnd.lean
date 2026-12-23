/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.CollarEmbedding
import Canon.Lemmas.HQFT.SeamCollar
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Collar.Box

/-!
# Surfaces as ends of a manifold

A closed surface is carried onto a part of the boundary of a 3-manifold, as an incoming or an
outgoing surface.  The heights in `[0, 1]` of a collar are then an embedded cylinder.

## Main definitions

* `FurtherTheorems.GraphHQFT.IsEnd`: a surface is an end of a manifold.

## Main results

* `FurtherTheorems.GraphHQFT.IsEnd.exists_cylinder_map`: the cylinder in a collar.
-/

open Set Function Manifold HQFT RibbonGraphB
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

theorem inward_inward (e : Bool) (t : ℝ) : inward e (inward e t) = t := by
  cases e <;> simp [inward]

theorem inward_mem {e : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : inward e t ∈ Icc (0 : ℝ) 1 := by
  cases e
  exacts [ht, ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩]

theorem inward_level (e e' : Bool) : inward e (level e') = level (e ^^ e') := by
  cases e <;> cases e' <;> simp [inward, level]

theorem contDiff_inward (e : Bool) : ContDiff ℝ ∞ (inward e) := by
  cases e
  exacts [contDiff_id, contDiff_const.sub contDiff_id]

theorem hasDerivAt_inward (e : Bool) (t : ℝ) : HasDerivAt (inward e) (cond e (-1) 1) t := by
  cases e
  exacts [hasDerivAt_id t, (hasDerivAt_id t).const_sub 1]

variable {W : HQFT.Cobordism.{0} 2} {L L' : PointedClosedManifold.{0} 2} {o : Bool} {i : L.M → W.W}

/-- By the map `i` the closed surface `L` is an **end** of the manifold `W`, incoming (`false`) or
outgoing (`true`). -/
structure IsEnd (W : HQFT.Cobordism.{0} 2) (L : PointedClosedManifold.{0} 2) (o : Bool)
    (i : L.M → W.W) : Prop where
  contMDiff : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ i
  injective : Injective i
  mem_boundary : ∀ m, i m ∈ (𝓡∂ (2 + 1)).boundary W.W
  sign_pos : ∀ m, 0 < cond o 1 (-1) *
    ((((W.orientation.sign (i m) * L.orientation.sign m : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) i m))

theorem isEnd_incl₀ : IsEnd W W.base₀ false W.incl₀ where
  contMDiff := W.contMDiff₀
  injective := W.isClosedEmbedding₀.injective
  mem_boundary m := W.range_union ▸ .inl ⟨m, rfl⟩
  sign_pos m := by simpa only [cond_false, neg_one_mul, Left.neg_pos_iff] using W.orientation₀ m

theorem isEnd_incl₁ : IsEnd W W.base₁ true W.incl₁ where
  contMDiff := W.contMDiff₁
  injective := W.isClosedEmbedding₁.injective
  mem_boundary m := W.range_union ▸ .inr ⟨m, rfl⟩
  sign_pos m := by simpa only [cond_true, one_mul] using W.orientation₁ m

namespace IsEnd

variable (h : IsEnd W L o i)

include h

theorem injective_mfderiv (m : L.M) : Injective (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) i m) :=
  Bordism.HQFTBridge.injective_of_boundaryOrientationDet_ne_zero _ fun h₀ =>
    (h.sign_pos m).ne' (by rw [h₀, mul_zero, mul_zero])

/-- An end with other coordinates on the surface. -/
theorem comp (f : L'.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ L.M) (hf : L'.orientation.IsPreserving L.orientation f) :
    IsEnd W L' o (i ∘ f) where
  contMDiff := h.contMDiff.comp f.contMDiff
  injective := h.injective.comp f.injective
  mem_boundary m := h.mem_boundary (f m)
  sign_pos m := by
    obtain ⟨a, ha, e⟩ := ShortProofs.SurgeryHQFT.sign_mul_boundaryOrientationDet_comp h.contMDiff
      h.mem_boundary f hf m
    refine lt_of_lt_of_eq (mul_pos ha (h.sign_pos (f m))) ?_
    rw [mul_left_comm]
    exact congrArg (_ * ·) e.symm

/-- An end in a diffeomorphic manifold. -/
theorem map {V : HQFT.Cobordism.{0} 2} (Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.W)
    (hΦ : W.orientation.IsPreserving V.orientation Φ) : IsEnd V L o (Φ ∘ i) := by
  have hb : ∀ m, Φ (i m) ∈ (𝓡∂ (2 + 1)).boundary V.W := fun m =>
    (IsLocalDiffeomorphAt.isBoundaryPoint_iff (by simp) (Φ.isLocalDiffeomorph (i m))).1
      (h.mem_boundary m)
  refine ⟨Φ.contMDiff.comp h.contMDiff, Φ.injective.comp h.injective, hb, fun m => ?_⟩
  have hd := h.sign_pos m
  have hi := (h.contMDiff m).mdifferentiableAt (by simp)
  have hc := mfderiv_comp m (Φ.mdifferentiable (by simp) _) hi
  have h₀ := Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary
    ((Φ.mdifferentiable (by simp) _).comp m hi) (hb m)
  rw [hc] at h₀
  have hp := mfderiv_single_zero_pos Φ (hb m)
    (A := mfderiv (𝓡 2) (𝓡∂ (2 + 1)) i m) (fun h => by simp [h] at hd) h₀
  have key : ∀ (s t u : ℤˣ) {a b c d e : ℝ}, a * b = c * d →
      (((s * t : ℤˣ) : ℤ) : ℝ) * c * (e * ((((s * u : ℤˣ) : ℤ) : ℝ) * d)) =
        a * (e * ((((t * u : ℤˣ) : ℤ) : ℝ) * b)) := by
    intro s t u a b c d e h
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp <;> linear_combination (-e * t * u) * h
  exact (mul_pos_iff_of_pos_left hp).1 (lt_of_lt_of_eq (mul_pos (hΦ (i m)) hd) (key _ _ _
    ((congrArg (_ * boundaryOrientationDet ·) hc).trans (boundaryOrientationDet_comp_left _ h₀))))

end IsEnd

variable {X : Type v'} [TopologicalSpace X] {x : X} {L : XManifold.{0} X x 2} {i : L.M → W.W}

/-- **The cylinder in a collar**: the part of a collar with heights in `[0, 1]`, which runs into the
manifold from an incoming surface and towards an outgoing one. -/
theorem IsEnd.exists_cylinder_map (h : IsEnd W L.toPointedClosedManifold o i)
    {c : EuclideanHalfSpace 1 × L.M → W.W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hci : Injective c)
    (hc₀ : ∀ m, c (halfLineMk 0, m) = i m) :
    ∃ j : L.cylinderCobordism.W → W.W, ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j ∧ Injective j ∧
      L.cylinderCobordism.orientation.IsPreserving W.orientation j ∧
      ∀ t m, j (L.slice t m) = c (halfLineMk (inward o t), m) := by
  obtain ⟨j, hj, hji, -, hjp, hjs⟩ := L.exists_cylinder_map_of_collar hc hci
    (e := inward o) (b := ⟨level o, by cases o <;> norm_num [level]⟩) (contDiff_inward o)
    (inward_inward o) (fun t => (inward_mem t.2).1) W.orientation
    (by cases o <;> simp [inward, level]) hc₀ h.mem_boundary fun m => by
      have hm := h.sign_pos m
      cases o
      · rw [cond_false, neg_one_mul, Left.neg_pos_iff] at hm
        exact mul_pos_of_neg_of_neg (L.cylinderCobordism.orientation₀ m) hm
      · rw [cond_true, one_mul] at hm
        exact mul_pos (L.cylinderCobordism.orientation₁ m) hm
  exact ⟨j, hj, hji, hjp, hjs⟩

end FurtherTheorems.GraphHQFT

end
