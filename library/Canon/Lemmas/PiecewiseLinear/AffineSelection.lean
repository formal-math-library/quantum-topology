/-
Maps that take at every point the value of one of finitely many affine maps.
-/
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.NAry

/-!
# Selections among finitely many affine maps

A continuous map of a polyhedron is piecewise linear exactly when it takes, at every point, the
value of one of finitely many affine maps.  This file studies the second condition on its own, on
an arbitrary subset `s` of a real vector space, and shows that it is kept by the operations from
which piecewise linear maps are built: sums, multiples, maxima, minima, absolute values, pairs and
composition with an affine map.

* `PiecewiseLinear.IsAffineSelectionOn f s`: on `s` the map `f` is a selection among finitely many
  affine maps.
-/

namespace PiecewiseLinear

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- On the set `s` the map `f` is a selection among finitely many affine maps: there is a finite
set `A` of affine maps such that at every point of `s` the value of `f` is the value of some member
of `A`. -/
def IsAffineSelectionOn (f : E → F) (s : Set E) : Prop :=
  ∃ A : Finset (E →ᵃ[ℝ] F), ∀ p ∈ s, ∃ a ∈ A, f p = a p

/-- An affine map is a selection among affine maps. -/
theorem isAffineSelectionOn_affine (a : E →ᵃ[ℝ] F) (s : Set E) : IsAffineSelectionOn a s :=
  ⟨{a}, fun _ _ => ⟨a, Finset.mem_singleton_self a, rfl⟩⟩

/-- A constant map is a selection among affine maps. -/
theorem isAffineSelectionOn_const (c : F) (s : Set E) :
    IsAffineSelectionOn (fun _ : E => c) s :=
  isAffineSelectionOn_affine (AffineMap.const ℝ E c) s

/-- A selection among affine maps on a set is one on every subset. -/
theorem IsAffineSelectionOn.mono {f : E → F} {s s' : Set E} (h : IsAffineSelectionOn f s)
    (hs : s' ⊆ s) : IsAffineSelectionOn f s' := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun p hp => hA p (hs hp)⟩

/-- A map that agrees on `s` with a selection among affine maps is one. -/
theorem IsAffineSelectionOn.congr {f g : E → F} {s : Set E} (h : IsAffineSelectionOn f s)
    (hfg : ∀ p ∈ s, g p = f p) : IsAffineSelectionOn g s := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, fun p hp => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA p hp
  exact ⟨a, ha, (hfg p hp).trans hfa⟩

/-- The sum of two selections among affine maps is one. -/
theorem IsAffineSelectionOn.add {f g : E → F} {s : Set E} (hf : IsAffineSelectionOn f s)
    (hg : IsAffineSelectionOn g s) : IsAffineSelectionOn (fun p => f p + g p) s := by
  classical
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨Finset.image₂ (fun a b => a + b) A B, fun p hp => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA p hp
  obtain ⟨b, hb, hgb⟩ := hB p hp
  exact ⟨a + b, Finset.mem_image₂_of_mem ha hb, by simp [hfa, hgb]⟩

/-- A selection among affine maps followed by an affine map is one. -/
theorem IsAffineSelectionOn.affine_comp {f : E → F} {s : Set E} (hf : IsAffineSelectionOn f s)
    (b : F →ᵃ[ℝ] G) : IsAffineSelectionOn (fun p => b (f p)) s := by
  classical
  obtain ⟨A, hA⟩ := hf
  refine ⟨A.image fun a => b.comp a, fun p hp => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA p hp
  exact ⟨b.comp a, Finset.mem_image_of_mem _ ha, by simp [hfa]⟩

/-- The pair of two selections among affine maps is one. -/
theorem IsAffineSelectionOn.prodMk {f : E → F} {g : E → G} {s : Set E}
    (hf : IsAffineSelectionOn f s) (hg : IsAffineSelectionOn g s) :
    IsAffineSelectionOn (fun p => (f p, g p)) s := by
  classical
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨Finset.image₂ (fun a b => a.prod b) A B, fun p hp => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA p hp
  obtain ⟨b, hb, hgb⟩ := hB p hp
  exact ⟨a.prod b, Finset.mem_image₂_of_mem ha hb, by simp [hfa, hgb]⟩

/-- The opposite of a selection among affine maps is one. -/
theorem IsAffineSelectionOn.neg {f : E → F} {s : Set E} (hf : IsAffineSelectionOn f s) :
    IsAffineSelectionOn (fun p => -f p) s := by
  have h := hf.affine_comp ((-LinearMap.id : F →ₗ[ℝ] F).toAffineMap)
  exact h.congr fun p _ => by simp

/-- The difference of two selections among affine maps is one. -/
theorem IsAffineSelectionOn.sub {f g : E → F} {s : Set E} (hf : IsAffineSelectionOn f s)
    (hg : IsAffineSelectionOn g s) : IsAffineSelectionOn (fun p => f p - g p) s :=
  (hf.add hg.neg).congr fun p _ => sub_eq_add_neg (f p) (g p)

/-- A constant multiple of a selection among affine maps is one. -/
theorem IsAffineSelectionOn.const_smul {f : E → F} {s : Set E} (hf : IsAffineSelectionOn f s)
    (c : ℝ) : IsAffineSelectionOn (fun p => c • f p) s := by
  have h := hf.affine_comp ((c • LinearMap.id : F →ₗ[ℝ] F).toAffineMap)
  exact h.congr fun p _ => by simp

/-- A real selection among affine maps times a fixed vector is a selection among affine maps. -/
theorem IsAffineSelectionOn.smul_const {f : E → ℝ} {s : Set E} (hf : IsAffineSelectionOn f s)
    (v : F) : IsAffineSelectionOn (fun p => f p • v) s := by
  have h := hf.affine_comp ((LinearMap.toSpanSingleton ℝ F v).toAffineMap)
  exact h.congr fun p _ => by simp

/-- The maximum of two real selections among affine maps is one. -/
theorem IsAffineSelectionOn.max {f g : E → ℝ} {s : Set E} (hf : IsAffineSelectionOn f s)
    (hg : IsAffineSelectionOn g s) : IsAffineSelectionOn (fun p => max (f p) (g p)) s := by
  classical
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨A ∪ B, fun p hp => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA p hp
  obtain ⟨b, hb, hgb⟩ := hB p hp
  rcases max_choice (f p) (g p) with h | h
  · exact ⟨a, Finset.mem_union_left B ha, h.trans hfa⟩
  · exact ⟨b, Finset.mem_union_right A hb, h.trans hgb⟩

/-- The minimum of two real selections among affine maps is one. -/
theorem IsAffineSelectionOn.min {f g : E → ℝ} {s : Set E} (hf : IsAffineSelectionOn f s)
    (hg : IsAffineSelectionOn g s) : IsAffineSelectionOn (fun p => min (f p) (g p)) s := by
  classical
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨A ∪ B, fun p hp => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA p hp
  obtain ⟨b, hb, hgb⟩ := hB p hp
  rcases min_choice (f p) (g p) with h | h
  · exact ⟨a, Finset.mem_union_left B ha, h.trans hfa⟩
  · exact ⟨b, Finset.mem_union_right A hb, h.trans hgb⟩

/-- The absolute value of a real selection among affine maps is one. -/
theorem IsAffineSelectionOn.abs {f : E → ℝ} {s : Set E} (hf : IsAffineSelectionOn f s) :
    IsAffineSelectionOn (fun p => |f p|) s :=
  (hf.max hf.neg).congr fun _ _ => rfl

end PiecewiseLinear
