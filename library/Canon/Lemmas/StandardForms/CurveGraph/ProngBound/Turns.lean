/-
The turns from one prong to the next around singular points.
-/
import Canon.Lemmas.StandardForms.CurveGraph.Prongs
import Canon.Lemmas.Surface.FlatCover.Breaks
import Canon.Lemmas.Surface.FlatCover.Entire
import Canon.Lemmas.Surface.FlatCover.Star

/-!
# Turning around singular points

For representatives of the orbits of prongs, the prong after one at a singular point is a translate
of a representative.  This gives a permutation of the representatives, which fixes those at cusps
and has no orbit of fewer than three representatives at singular points.

* `StandardForms.CurveGraph.Turns`, `exists_turns`.
* `StandardForms.CurveGraph.exists_shift`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}

/-- **A translate of a star.** A deck transformation which carries the edge of one quarter to that
of another carries the special point and all edges along. -/
theorem exists_shift {γ : G} {q q' : D.Special} {k k' : ℤ}
    (h : ∀ t ∈ Ioo 0 D.radius, γ • D.quarter q k t = D.quarter q' k' t) :
    D.point q' = (D.point q).map (γ • ·) ∧
      ∀ m : ℤ, ∀ t ∈ Ioo 0 D.radius, γ • D.quarter q (k + m) t = D.quarter q' (k' + m) t := by
  obtain ⟨q'', s, -, hp, hs⟩ := D.smul_quarter γ q
  obtain ⟨rfl, hd⟩ := D.eq_of_prong_eq (q := q') (q' := q'') (k := k') (k' := k + s) (by
    filter_upwards [Ioo_mem_nhdsGT D.radius_pos] with t ht
    rw [← h t ht, hs k t (ofReal_mem_quarterDisc ht)])
  refine ⟨hp, fun m t ht => ?_⟩
  rw [hs _ t (ofReal_mem_quarterDisc ht),
    quarter_eq_of_dvd q' (k := k' + m) (k' := k + m + s)
      (by rwa [show k + m + s - (k' + m) = k + s - k' by ring])]

/-- A choice of special point, edge and following prong for each representative of a prong. -/
structure Turns (D : FlatCover G X) {κ : Type*} (p : κ → ℝ → X) where
  /-- The special point of a prong. -/
  star : κ → D.Special
  /-- The half disc after a prong. -/
  edge : κ → ℤ
  /-- The representative of the following prong. -/
  next : κ → κ
  /-- The translation carrying it to the following prong. -/
  turn : κ → G
  prong_eq : ∀ a, ∀ t ∈ Ioo 0 D.radius, p a t = D.quarter (star a) (2 * edge a) t
  next_eq : ∀ a, D.point (star a) ≠ none → ∀ t ∈ Ioo 0 D.radius,
    turn a • p (next a) t = D.quarter (star a) (2 * edge a + 2) t
  bijective : Function.Bijective next
  point_next : ∀ a, D.point (star (next a)) = none ↔ D.point (star a) = none
  next_ne : ∀ a, D.point (star a) ≠ none → next a ≠ a ∧ next (next a) ≠ a

variable [T2Space X]

/-- **Turns exist.** -/
theorem exists_turns (hns : D.NoSaddle) {κ : Type*} [Finite κ] {p : κ → ℝ → X}
    (hp : IsProngBasis D p) : Nonempty (Turns D p) := by
  classical
  choose q j hqj using fun a => hprong_eqOn_quarter hns (hp.1 a)
  have hnext : ∀ a, ∃ b, ∃ γ : G, ∀ t ∈ Ioo 0 D.radius,
      γ • p b t = D.quarter (q a) (2 * j a + 2) t := by
    intro a
    obtain ⟨π, hπ, hπq⟩ := exists_prong hns (q a) (j a + 1)
    obtain ⟨b, γ, hγ⟩ := hp.2.1 π ⟨hπ, q a, j a + 1,
      mem_of_superset (Ioo_mem_nhdsGT D.radius_pos) hπq⟩
    exact ⟨b, γ, fun t ht => by
      rw [← show π t = γ • p b t from hγ ht.1, hπq t ht]
      ring_nf⟩
  choose nx τ hnx using hnext
  set next : κ → κ := fun a => if D.point (q a) = none then a else nx a
  have hint : ∀ a, D.point (q a) ≠ none → next a = nx a := fun a h => if_neg h
  have hshift : ∀ a, D.point (q a) = (D.point (q (nx a))).map (τ a • ·) ∧ ∀ m : ℤ,
      ∀ t ∈ Ioo 0 D.radius, τ a • D.quarter (q (nx a)) (2 * j (nx a) + m) t =
        D.quarter (q a) (2 * j a + 2 + m) t := fun a =>
    exists_shift fun t ht => by rw [← hqj _ t ht, hnx a t ht]
  have hpt : ∀ a, D.point (q (next a)) = none ↔ D.point (q a) = none := by
    intro a
    by_cases h : D.point (q a) = none
    · simp [next, h]
    · rw [hint a h, (hshift a).1, Option.map_eq_none_iff]
  have hinj : Function.Injective next := by
    intro a b e
    by_cases ha : D.point (q a) = none
    · have hb : D.point (q b) = none := (hpt b).1 (e ▸ (hpt a).2 ha)
      simpa [next, ha, hb] using e
    have hb : D.point (q b) ≠ none := fun h => ha ((hpt a).1 (e.symm ▸ (hpt b).2 h))
    rw [hint a ha, hint b hb] at e
    -- the translation between the following prongs carries `p a` to `p b`
    obtain ⟨-, hm⟩ := exists_shift (γ := τ b * (τ a)⁻¹) (q := q a) (q' := q b)
      (k := 2 * j a + 2) (k' := 2 * j b + 2) fun t ht => by
      rw [← hnx a t ht, ← hnx b t ht, mul_smul, inv_smul_smul, e]
    have ht : D.radius / 2 ∈ Ioo 0 D.radius :=
      ⟨half_pos D.radius_pos, half_lt_self D.radius_pos⟩
    refine hp.2.2 a b (τ b * (τ a)⁻¹) _ ht.1 ?_
    have := hm (-2) _ ht
    simp only [add_neg_cancel_right] at this
    rw [hqj a _ ht, hqj b _ ht, this]
  have hbij : Function.Bijective next := ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  -- no translate of a prong is one of its next two
  have hfix : ∀ (a : κ) (γ : G) (n : ℤ), D.point (q a) ≠ none → n ≠ 0 → |n| < 6 →
      ¬ ∀ t ∈ Ioo 0 D.radius, γ • p a t = D.quarter (q a) (2 * j a + n) t := by
    intro a γ n ha hn0 hn h
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 ha
    obtain ⟨hp', -⟩ := exists_shift (γ := γ) (q := q a) (q' := q a) (k := 2 * j a)
      (k' := 2 * j a + n) fun t ht => by rw [← hqj a t ht, h t ht]
    obtain rfl : γ = 1 := eq_one_of_smul_eq D (x := x) (by
      rw [hx] at hp'
      simpa using hp'.symm)
    obtain ⟨-, hd⟩ := D.eq_of_prong_eq (q := q a) (q' := q a) (k := 2 * j a)
      (k' := 2 * j a + n) (by
      filter_upwards [Ioo_mem_nhdsGT D.radius_pos] with t ht
      rw [← h t ht, ← hqj a t ht, one_smul])
    exact not_period_dvd hx hn0 hn (by simpa using hd)
  refine ⟨⟨q, j, next, τ, hqj, fun a ha t ht => by rw [hint a ha]; exact hnx a t ht,
    hbij, hpt, fun a ha => ?_⟩⟩
  have hb : D.point (q (next a)) ≠ none := mt (hpt a).1 ha
  refine ⟨fun e => hfix a (τ a) 2 ha (by norm_num) (by norm_num) ?_, fun e => ?_⟩
  · rw [hint a ha] at e
    intro t ht
    rw [← hnx a t ht, e]
  · rw [hint _ hb, hint a ha] at e
    refine hfix a (τ a * τ (nx a)) 4 ha (by norm_num) (by norm_num) fun t ht => ?_
    have h2 := hnx (nx a) t ht
    rw [e] at h2
    rw [mul_smul, h2, (hshift a).2 2 t ht]
    ring_nf

end StandardForms.CurveGraph
