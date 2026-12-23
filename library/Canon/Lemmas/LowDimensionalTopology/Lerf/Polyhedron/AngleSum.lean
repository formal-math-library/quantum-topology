/-
The area of finitely many triangles in terms of the angle sums at the vertex orbits.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.DefectArea
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Angle sums at vertex orbits

A group acts on labelled points of hyperbolic 3-space, preserving distances, and on a family of
triples of labels. The triangles of one representative of each orbit of triples have total area
at most a multiple of `π` times their number minus the sum, over one representative of each orbit
of labels, of the angles of all triangles there.

## Main definitions

* `LowDimensionalTopology.Polyhedron.triangleSet`: the triangle of a triple of labels.
* `LowDimensionalTopology.Polyhedron.cornerAngle`: its angle at a label.

## Main results

* `LowDimensionalTopology.Polyhedron.hausdorffMeasure_triangleSet_le`: the area of one triangle.
* `LowDimensionalTopology.Polyhedron.hausdorffMeasure_biUnion_triangleSet_le`: regrouped by vertex orbits.
-/

open MeasureTheory Hyperbolic Real Set
open scoped ENNReal

noncomputable section

namespace LowDimensionalTopology.Polyhedron

variable {α : Type*} [DecidableEq α]

/-- The triangle of a triple of labels of points. -/
def triangleSet (v : α → UpperHalfSpace) (t : Finset α) : Set UpperHalfSpace :=
  klein ⁻¹' convexHull ℝ (klein '' (v '' t))

/-- The angle at `x` of the triangle of a triple of labels, by the law of cosines; the sum runs
over both orders of the two other labels. -/
def cornerAngle (v : α → UpperHalfSpace) (x : α) (t : Finset α) : ℝ :=
  (∑ b ∈ t.erase x, ∑ c ∈ (t.erase x).erase b,
    arccos ((cosh (dist (v x) (v b)) * cosh (dist (v x) (v c)) - cosh (dist (v b) (v c))) /
      (sinh (dist (v x) (v b)) * sinh (dist (v x) (v c))))) / 2

theorem cornerAngle_triple (v : α → UpperHalfSpace) {x b c : α} (hxb : x ≠ b) (hxc : x ≠ c)
    (hbc : b ≠ c) :
    cornerAngle v x {x, b, c} =
      arccos ((cosh (dist (v x) (v b)) * cosh (dist (v x) (v c)) - cosh (dist (v b) (v c))) /
        (sinh (dist (v x) (v b)) * sinh (dist (v x) (v c)))) := by
  have h1 : ({x, b, c} : Finset α).erase x = {b, c} :=
    Finset.erase_insert (by simp [hxb, hxc])
  have h2 : ({b, c} : Finset α).erase b = {c} := Finset.erase_insert (by simp [hbc])
  have h3 : ({b, c} : Finset α).erase c = {b} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (by simp [hbc.symm])
  rw [cornerAngle, h1, Finset.sum_pair hbc, h2, h3, Finset.sum_singleton, Finset.sum_singleton,
    dist_comm (v c) (v b), mul_comm (cosh (dist (v x) (v c))), mul_comm (sinh (dist (v x) (v c)))]
  ring

/-- A triangle with distinct vertices has area at most `448` times `π` minus its angle sum. -/
theorem hausdorffMeasure_triangleSet_le {v : α → UpperHalfSpace} {t : Finset α} (ht : t.card = 3)
    (hinj : InjOn v t) :
    μH[2] (triangleSet v t) ≤
        ENNReal.ofReal (448 * (π - ∑ x ∈ t, cornerAngle v x t)) ∧
      0 ≤ π - ∑ x ∈ t, cornerAngle v x t := by
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 ht
  have hne : ∀ {a b : α}, a ∈ ({p, q, r} : Finset α) → b ∈ ({p, q, r} : Finset α) → a ≠ b →
      0 < dist (v a) (v b) := fun ha hb hab => dist_pos.2 fun h => hab (hinj ha hb h)
  have hcosh : ∀ {d : ℝ}, 0 < d → 1 < cosh d := fun hd => one_lt_cosh.2 hd.ne'
  have hsinh : ∀ {d : ℝ}, 0 < d → √(cosh d ^ 2 - 1) = sinh d := fun {d} hd => by
    rw [cosh_sq, add_sub_cancel_right, sqrt_sq (sinh_nonneg_iff.2 hd.le)]
  have hq' : 0 < dist (v q) (v r) := hne (by simp) (by simp) hqr
  have hr' : 0 < dist (v p) (v r) := hne (by simp) (by simp) hpr
  have hp' : 0 < dist (v p) (v q) := hne (by simp) (by simp) hpq
  have hsum : π - ∑ x ∈ ({p, q, r} : Finset α), cornerAngle v x {p, q, r} =
      HyperbolicTriangle.triangleDefect (v p) (v q) (v r) := by
    rw [HyperbolicTriangle.triangleDefect,
      ← HyperbolicTriangle.pi_sub_angle_sum (hcosh hq') (hcosh hr') (hcosh hp')
        (HyperbolicTriangle.gram_dist_nonneg _ _ _),
      Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr, cornerAngle_triple v hpq hpr hqr,
      show ({p, q, r} : Finset α) = {q, r, p} by ext; simp; tauto,
      cornerAngle_triple v hqr hpq.symm hpr.symm,
      show ({q, r, p} : Finset α) = {r, p, q} by ext; simp; tauto,
      cornerAngle_triple v hpr.symm hqr.symm hpq, HyperbolicTriangle.angle,
      HyperbolicTriangle.angle, HyperbolicTriangle.angle, hsinh hq', hsinh hr', hsinh hp',
      dist_comm (v q) (v p), dist_comm (v r) (v p), dist_comm (v r) (v q)]
    ring_nf
  refine ⟨?_, hsum ▸ HyperbolicTriangle.triangleDefect_nonneg _ _ _⟩
  rw [hsum]
  refine (measure_mono ?_).trans (HyperbolicTriangle.hausdorffMeasure_triangle_le _ _ _)
  simp [triangleSet, HyperbolicTriangle.triangle_eq_preimage_klein, Set.image_insert_eq]

variable {G : Type*} [Group G] [MulAction G α] {v : α → UpperHalfSpace}

theorem cornerAngle_smul (hv : ∀ (g : G) (a b : α), dist (v (g • a)) (v (g • b)) = dist (v a) (v b))
    (g : G) (x : α) (t : Finset α) :
    cornerAngle v (g • x) (t.image (g • ·)) = cornerAngle v x t := by
  have hi : Function.Injective (g • · : α → α) := MulAction.injective g
  simp [cornerAngle, ← Finset.image_erase hi, Finset.sum_image hi.injOn, hv]

/-- **Angle sums at vertex orbits.** The representative triangles have area at most `448` times
`π` times their number minus the angle sums at the representative labels. -/
theorem hausdorffMeasure_biUnion_triangleSet_le {T : Set (Finset α)} {R : Finset (Finset α)}
    {Q : Finset α} (star : α → Finset (Finset α))
    (hv : ∀ (g : G) (a b : α), dist (v (g • a)) (v (g • b)) = dist (v a) (v b))
    (hcard : ∀ t ∈ T, t.card = 3) (hinj : ∀ t ∈ T, InjOn v t)
    (hsmul : ∀ (g : G), ∀ t ∈ T, t.image (g • ·) ∈ T) (hRT : ∀ t ∈ R, t ∈ T)
    (hR : ∀ t ∈ T, ∃! g : G, t.image (g • ·) ∈ R)
    (hQ : ∀ t ∈ T, ∀ x ∈ t, ∃! g : G, g • x ∈ Q)
    (hstar : ∀ x ∈ Q, ∀ t, t ∈ star x ↔ t ∈ T ∧ x ∈ t) :
    μH[2] (⋃ t ∈ R, triangleSet v t) ≤
        ENNReal.ofReal (448 * (π * R.card - ∑ x ∈ Q, ∑ t ∈ star x, cornerAngle v x t)) ∧
      0 ≤ π * R.card - ∑ x ∈ Q, ∑ t ∈ star x, cornerAngle v x t := by
  choose γ hγ hγ' using hR
  choose δ hδ hδ' using hQ
  have hcomp : ∀ (g h : G) (t : Finset α),
      (t.image (g • ·)).image (h • ·) = t.image ((h * g) • ·) := fun g h t => by
    rw [Finset.image_image]
    exact Finset.image_congr fun a _ => by simp [mul_smul]
  have hone : ∀ (g : G) (t : Finset α), g = 1 → t.image (g • ·) = t := fun g t h => by
    simp [h]
  have key : ∑ t ∈ R, ∑ x ∈ t, cornerAngle v x t =
      ∑ x ∈ Q, ∑ t ∈ star x, cornerAngle v x t := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun p hp => ⟨δ p.1 (hRT _ (Finset.mem_sigma.1 hp).1) p.2 (Finset.mem_sigma.1 hp).2 • p.2,
        p.1.image (δ p.1 (hRT _ (Finset.mem_sigma.1 hp).1) p.2 (Finset.mem_sigma.1 hp).2 • ·)⟩)
      (fun p hp => ⟨p.2.image (γ p.2 ((hstar _ (Finset.mem_sigma.1 hp).1 _).1
          (Finset.mem_sigma.1 hp).2).1 • ·),
        γ p.2 ((hstar _ (Finset.mem_sigma.1 hp).1 _).1 (Finset.mem_sigma.1 hp).2).1 • p.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨t, x⟩ hp
      obtain ⟨ht, hx⟩ := Finset.mem_sigma.1 hp
      exact Finset.mem_sigma.2 ⟨hδ t (hRT t ht) x hx, (hstar _ (hδ t (hRT t ht) x hx) _).2
        ⟨hsmul _ t (hRT t ht), Finset.mem_image_of_mem _ hx⟩⟩
    · rintro ⟨x, t⟩ hp
      obtain ⟨hx, ht⟩ := Finset.mem_sigma.1 hp
      obtain ⟨ht, hxt⟩ := (hstar x hx t).1 ht
      exact Finset.mem_sigma.2 ⟨hγ t ht, Finset.mem_image_of_mem _ hxt⟩
    · rintro ⟨t, x⟩ hp
      obtain ⟨ht, hx⟩ := Finset.mem_sigma.1 hp
      set g := δ t (hRT t ht) x hx
      have e := hγ' (t.image (g • ·)) (hsmul g t (hRT t ht)) g⁻¹
        (show (t.image (g • ·)).image (g⁻¹ • ·) ∈ R by
          rw [hcomp, hone _ _ (inv_mul_cancel g)]; exact ht)
      ext : 1
      · simp only [g] at e ⊢
        rw [← e, hcomp, hone _ _ (inv_mul_cancel _)]
      · refine heq_of_eq ?_
        simp only [g] at e ⊢
        rw [← e, inv_smul_smul]
    · rintro ⟨x, t⟩ hp
      obtain ⟨hx, ht⟩ := Finset.mem_sigma.1 hp
      obtain ⟨ht, hxt⟩ := (hstar x hx t).1 ht
      set g := γ t ht
      have e := hδ' (t.image (g • ·)) (hsmul g t ht) (g • x) (Finset.mem_image_of_mem _ hxt) g⁻¹
        (show g⁻¹ • g • x ∈ Q by rw [inv_smul_smul]; exact hx)
      ext : 1
      · simp only [g] at e ⊢
        rw [← e, inv_smul_smul]
      · refine heq_of_eq ?_
        simp only [g] at e ⊢
        rw [← e, hcomp, hone _ _ (inv_mul_cancel _)]
    · rintro ⟨t, x⟩ hp
      exact (cornerAngle_smul hv _ _ _).symm
  have hone' : ∀ t ∈ R, μH[2] (triangleSet v t) ≤
      ENNReal.ofReal (448 * (π - ∑ x ∈ t, cornerAngle v x t)) ∧
        0 ≤ π - ∑ x ∈ t, cornerAngle v x t :=
    fun t ht => hausdorffMeasure_triangleSet_le (hcard t (hRT t ht)) (hinj t (hRT t ht))
  have hsum : ∑ t ∈ R, (π - ∑ x ∈ t, cornerAngle v x t) =
      π * R.card - ∑ x ∈ Q, ∑ t ∈ star x, cornerAngle v x t := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, key, mul_comm]
  refine ⟨(measure_biUnion_finset_le R _).trans
    ((Finset.sum_le_sum fun t ht => (hone' t ht).1).trans ?_),
    hsum ▸ Finset.sum_nonneg fun t ht => (hone' t ht).2⟩
  rw [← ENNReal.ofReal_sum_of_nonneg fun t ht => mul_nonneg (by norm_num) (hone' t ht).2,
    ← Finset.mul_sum, hsum]

end LowDimensionalTopology.Polyhedron
