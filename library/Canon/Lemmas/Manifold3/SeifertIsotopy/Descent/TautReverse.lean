/-
The taut circle run backwards.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwoLevels

/-!
# The circle run backwards

A taut circle run backwards is taut, with the same chords across the strips, and a return of it
is one of the other direction, with the opposite rise.

## Main definitions

* `Manifold3.SeifertIsotopy.reverseCircle`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.crossingEnds_reverseCircle`
* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.reverseCircle`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.reverseCircle`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}

/-- The circle run backwards. -/
def reverseCircle (γ : C(ℝ, L)) : C(ℝ, L) :=
  γ.comp ⟨fun t => -t, continuous_neg⟩

@[simp]
theorem reverseCircle_apply (γ : C(ℝ, L)) (t : ℝ) : reverseCircle γ t = γ (-t) :=
  rfl

@[simp]
theorem reverseCircle_reverseCircle (γ : C(ℝ, L)) : reverseCircle (reverseCircle γ) = γ := by
  ext t
  simp

theorem range_reverseCircle (γ : C(ℝ, L)) : range (reverseCircle γ) = range γ :=
  (Equiv.neg ℝ).surjective.range_comp γ

namespace LevelFrame

variable {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {k : ℤ} {u w a b : ℝ} {c : ℝ → ℂ}

theorem IsPassage.reverseCircle (h : F.IsPassage γ k u w c) :
    F.IsPassage (reverseCircle γ) k (-w) (-u) fun t => c (-t) := by
  have hmem : ∀ t ∈ Ioo (-w) (-u), -t ∈ Ioo u w := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact ⟨neg_lt_neg h.lt, h.continuousOn.comp continuous_neg.continuousOn fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    fun t ht => h.re_mem _ (hmem t ht), fun t ht => by simpa using h.lift (-t) (hmem t ht),
    by simpa using h.right_mem, by simpa using h.left_mem⟩

/-- The chords across the strips are the same. -/
theorem crossingEnds_reverseCircle (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) (k : ℤ) :
    F.crossingEnds (reverseCircle γ) k = F.crossingEnds γ k := by
  have key : ∀ γ : C(ℝ, L), F.crossingEnds γ k ⊆
      F.crossingEnds (Manifold3.SeifertIsotopy.reverseCircle γ) k :=
    fun γ p ⟨u, w, c, h, hends⟩ =>
      ⟨-w, -u, fun t => c (-t), h.reverseCircle, by simpa [and_comm, or_comm] using hends⟩
  exact Subset.antisymm (fun p hp => by simpa using key _ hp) (key γ)

/-- A return run backwards is one of the reversed circle. -/
theorem IsReturn.reverseCircle (h : F.IsReturn (fun t => (γ t : M)) a b c) :
    F.IsReturn (fun t => (reverseCircle γ t : M)) (-b) (-a) fun t => c (-t) where
  lt := neg_lt_neg h.lt
  continuousOn := h.continuousOn.comp continuous_neg.continuousOn fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  mem_start := by simpa using mem_spots_of_class h.mem_start h.class_eq
  class_eq := by simpa using h.class_eq.symm
  lift t ht := by simpa using h.lift (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- A piece of the circle is one of the reversed circle. -/
theorem IsPiece.reverseCircle {i : Fin 3}
    (h : F.IsPiece (fun t => (reverseCircle γ t : M)) i a b) :
    F.IsPiece (fun t => (γ t : M)) i (-b) (-a) := by
  obtain ⟨hlt, hc, hm, hs, he, hno⟩ := h
  have hsub : ∀ t ∈ Icc (-b) (-a), -t ∈ Icc a b := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨neg_lt_neg hlt, (continuous_subtype_val.comp γ.continuous).continuousOn,
    fun t ht => by simpa using hm (hsub t ht), by simpa using he, by simpa using hs,
    fun t ht => by simpa using hno (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

/-- **A taut circle run backwards is taut.** -/
theorem IsTautCircle.reverseCircle (hT : F.IsTautCircle γ) :
    F.IsTautCircle (Manifold3.SeifertIsotopy.reverseCircle γ) := by
  obtain ⟨hγ, hcr, htri, ⟨p, hp⟩, hnull, hess⟩ := hT
  have hr := range_reverseCircle γ
  refine ⟨⟨hγ.planeCharts, hγ.isClosed_disc, fun t => ?_, fun x hx y hy e => ?_,
    by rw [hr]; exact hγ.finite, fun t ht => by rw [hr]; exact hγ.cross (-t) ht⟩,
    fun t ht => by rw [hr]; exact hcr (-t) ht, fun t => htri (-t), ⟨-p, by simpa using hp⟩,
    fun k u w c h e => ?_, fun i hi G h1 h2 h3 h4 h5 x y hP hlen θ hθ hθG e => ?_⟩
  · simp only [reverseCircle_apply, neg_add]
    exact hγ.periodic.sub_eq (-t)
  · exact neg_inj.1 (hγ.eq_of_abs_lt e
      (abs_lt.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩))
  · have h' := h.reverseCircle
    rw [reverseCircle_reverseCircle] at h'
    exact hnull _ _ _ _ h' (by simpa using e.symm)
  · refine hess i hi G h1 h2 h3 h4 h5 (-y) (-x) hP.reverseCircle (by linarith) (fun t => θ (-t))
      (hθ.comp continuous_neg.continuousOn fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t ht => by simpa using hθG (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (by simpa using e.symm)

end LevelFrame

end Manifold3.SeifertIsotopy
