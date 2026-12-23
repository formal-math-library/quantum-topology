/-
Straight simplices of a space that develops to hyperbolic space.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.Cells

/-!
# Straight simplices of a developed space

Let a space have a developing map to hyperbolic space that carries a ball about each point
isometrically onto a ball.  Points at small distance from each other are then the vertices of a
simplex that develops to the straight simplex on their images.  It has the simplices on fewer of
the points as its faces, and the group that acts on the space permutes these simplices.

## Main definitions

* `RefinedNotions.developedSimplex`: the simplex with given vertices.

## Main results

* `RefinedNotions.IsDevelopedSpace.apply_developedSimplex`: it develops to a straight simplex.
* `RefinedNotions.IsDevelopedSpace.developedSimplex_comp_face`: its faces.
-/

noncomputable section

open Set Metric
open Hyperbolic Hyperbolic.UpperHalfSpace SingularSubdivision Manifold3.Straighten
open scoped MatrixGroups

namespace RefinedNotions

variable {Γ E : Type*} [Group Γ] [MetricSpace E] [MulAction Γ E]
  {f : E → Hyperbolic.UpperHalfSpace} {δ : E → ℝ} {R : ℝ} {n : ℕ}

open Classical in
/-- The simplex with given vertices that the map `f` develops to the straight simplex on their
images, at no greater distance from the first vertex. -/
def developedSimplex (f : E → Hyperbolic.UpperHalfSpace) (u : Fin (n + 1) → E) : C(Splx n, E) :=
  if hs : ∃ s : C(Splx n, E), ∀ t, f (s t) = straightSimplex (f ∘ u) t ∧
    dist (s t) (u 0) = dist (straightSimplex (f ∘ u) t) (f (u 0)) then hs.choose
  else ContinuousMap.const _ (u 0)

namespace IsDevelopedSpace

variable (h : IsDevelopedSpace Γ (fun p => toOther (f p)) δ)
include h

/-- The map is injective near each point. -/
theorem eq_of_apply_eq {p q e : E} (hp : dist p e < δ e) (hq : dist q e < δ e)
    (hpq : f p = f q) : p = q := by
  have h1 := h.dist_map e p hp q hq
  rw [hpq, dist_self] at h1
  exact dist_eq_zero.1 h1.symm

/-- The map is isometric near each point. -/
theorem dist_apply {p q e : E} (hp : dist p e < δ e) (hq : dist q e < δ e) :
    dist (f p) (f q) = dist p q :=
  (toOther.dist_eq _ _).symm.trans (h.dist_map e p hp q hq)

/-- The map is onto a ball near each point. -/
theorem exists_apply_eq {e : E} {s : ℝ} (hs : s ≤ δ e) {q : Hyperbolic.UpperHalfSpace}
    (hq : dist q (f e) < s) : ∃ p, dist p e < s ∧ f p = q := by
  obtain ⟨p, hp, hpq⟩ := (h.image_ball e).symm.subset ((toOther.dist_eq q (f e)).trans_lt
    (hq.trans_le hs))
  have hpq' := toOther.injective hpq
  refine ⟨p, ?_, hpq'⟩
  rwa [← h.dist_apply hp (by rw [dist_self]; exact h.pos e), hpq']

/-- Points at small distance from each other are the vertices of a simplex that develops to a
straight one. -/
theorem apply_developedSimplex {u : Fin (n + 1) → E} (hu : ∀ i j, dist (u i) (u j) ≤ R)
    (hδ : ∀ i, 2 * R < δ (u i)) (t : Splx n) :
    f (developedSimplex f u t) = straightSimplex (f ∘ u) t ∧
      ∀ i, dist (developedSimplex f u t) (u i) ≤ R := by
  have hR : 0 ≤ R := dist_nonneg.trans (hu 0 0)
  have hR' : ∀ i, R < δ (u i) := fun i => by linarith [hδ i]
  have hf : ∀ i j, dist (f (u i)) (f (u j)) ≤ R := fun i j =>
    (h.dist_apply (e := u j) ((hu i j).trans_lt (hR' j))
      (by rw [dist_self]; exact h.pos _)).trans_le (hu i j)
  have hball : ∀ i t, dist (straightSimplex (f ∘ u) t) (f (u i)) ≤ R := fun i t =>
    isStraightConvex_closedBall (f (u i)) R _ (fun j => hf j i) t
  have hs : ∃ s : C(Splx n, E), ∀ t, f (s t) = straightSimplex (f ∘ u) t ∧
      dist (s t) (u 0) = dist (straightSimplex (f ∘ u) t) (f (u 0)) := by
    choose s hs hfs using fun t => h.exists_apply_eq le_rfl ((hball 0 t).trans_lt (hR' 0))
    refine ⟨⟨s, Metric.continuous_iff'.2 fun t ε hε => ?_⟩, fun t => ⟨hfs t, ?_⟩⟩
    · filter_upwards [Metric.continuous_iff'.1 (straightSimplex (f ∘ u)).continuous t ε hε]
        with t' ht'
      rwa [← hfs, ← hfs, h.dist_apply (hs t') (hs t)] at ht'
    · rw [← hfs]
      exact (h.dist_apply (hs t) (by rw [dist_self]; exact h.pos _)).symm
  have e : developedSimplex f u = hs.choose := dif_pos hs
  obtain ⟨h1, h2⟩ := hs.choose_spec t
  rw [← e] at h1 h2
  refine ⟨h1, fun i => ?_⟩
  have h3 : dist (developedSimplex f u t) (u 0) ≤ R := h2.trans_le (hball 0 t)
  have h4 : dist (developedSimplex f u t) (u i) < δ (u i) := by
    linarith [dist_triangle (developedSimplex f u t) (u 0) (u i), hu 0 i, hδ i]
  rw [← h.dist_apply h4 (by rw [dist_self]; exact h.pos _), h1]
  exact hball i t

/-- A point near the vertices with the right image is on the simplex. -/
theorem eq_developedSimplex {u : Fin (n + 1) → E} (hu : ∀ i j, dist (u i) (u j) ≤ R)
    (hδ : ∀ i, 2 * R < δ (u i)) {t : Splx n} {p : E} (hp : f p = straightSimplex (f ∘ u) t) {i}
    (hpi : dist p (u i) ≤ R) : p = developedSimplex f u t := by
  obtain ⟨h1, h2⟩ := h.apply_developedSimplex hu hδ t
  have hR : 0 ≤ R := dist_nonneg.trans (hu 0 0)
  exact h.eq_of_apply_eq (e := u i) (by linarith [hδ i]) (by linarith [hδ i, h2 i])
    (hp.trans h1.symm)

/-- The faces of the simplex. -/
theorem developedSimplex_comp_face {u : Fin (n + 2) → E} (hu : ∀ i j, dist (u i) (u j) ≤ R)
    (hδ : ∀ i, 2 * R < δ (u i)) (i : Fin (n + 2)) :
    (developedSimplex f u).comp (face n i) = developedSimplex f (u ∘ i.succAbove) := by
  ext t
  obtain ⟨h1, h2⟩ := h.apply_developedSimplex hu hδ (face n i t)
  exact h.eq_developedSimplex (i := 0) (fun _ _ => hu _ _) (fun _ => hδ _)
    (h1.trans (straightPoint_map i.succAbove _ t)) (h2 _)

/-- The vertices of the simplex. -/
theorem developedSimplex_vertex {u : Fin (n + 1) → E} (hu : ∀ i j, dist (u i) (u j) ≤ R)
    (hδ : ∀ i, 2 * R < δ (u i)) (i : Fin (n + 1)) :
    developedSimplex f u (stdSimplex.vertex i) = u i :=
  (h.eq_developedSimplex hu hδ (i := i) (straightPoint_vertex (f ∘ u) i).symm
    (by rw [dist_self]; exact dist_nonneg.trans (hu 0 0))).symm

/-- The group permutes the simplices. -/
theorem developedSimplex_smul {u : Fin (n + 1) → E} (hu : ∀ i j, dist (u i) (u j) ≤ R)
    (hδ : ∀ i, 2 * R < δ (u i)) (γ : Γ) (t : Splx n) :
    developedSimplex f (γ • u) t = γ • developedSimplex f u t := by
  obtain ⟨A, hA⟩ := h.exists_holonomy γ
  obtain ⟨h1, h2⟩ := h.apply_developedSimplex hu hδ t
  have hA' : ∀ p, f (γ • p) = moebius A (f p) := fun p => toOther.injective (by
    rw [hA, ← isometryGroupEquiv_apply, isometryGroupEquiv_moebius]
    rfl)
  refine (h.eq_developedSimplex (R := R) (i := 0) (fun i j => ?_) (fun i => ?_) ?_ ?_).symm
  · exact (h.dist_smul γ _ _).trans_le (hu i j)
  · exact (hδ i).trans_eq (h.smul_eq γ _).symm
  · rw [hA', h1]
    exact ((straightPoint_isometryEquiv _ _ _).symm.trans
      (congrArg (straightPoint · t) (funext fun i => (hA' (u i)).symm)))
  · exact (h.dist_smul γ _ _).trans_le (h2 0)

end IsDevelopedSpace

end RefinedNotions
