/-
The sides of the zones at the corners.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.BoundaryParts
import Canon.Lemmas.NormalSurfaces.BallCells.CornerBall
import Canon.Lemmas.NormalSurfaces.BallCells.DiscMaps
import Canon.Lemmas.NormalSurfaces.Shrink.CornerGaps

/-!
# The sides of the zones at the corners

In a state that leaves corner zones the part of the other side at an uncoloured corner is made of
three regions, one in each face at the corner.  Along the edges a map stretches the sides of the
standard ball at the corner to the gaps, the same way on glued faces, and it extends over one face.

## Main definitions

* `NormalSurfaces.State.zoneShrink`: the map along the edges.

## Main results

* `NormalSurfaces.State.HasCornerZones.boundaryPart_corner`: the part is the three regions.
* `NormalSurfaces.State.HasCornerZones.exists_zoneFaceMap`: the map of one face.
* `NormalSurfaces.State.permPoint_zoneShrink`: the stretching agrees on glued faces.

This file contains lemmas and auxiliary definitions only.
-/

open Set Topology NormalSurface BallCut

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- A relabelling moves a corner to a corner. -/
theorem Point.map_corner (σ : Equiv.Perm (Fin 4)) (a : Fin 4) :
    (Point.corner N a).map σ = Point.corner N (σ a) := by
  refine Subtype.ext (funext fun c => ?_)
  obtain ⟨d, rfl⟩ := σ.surjective c
  rw [Point.map_apply]
  simp [Point.corner, Pi.single_apply]

/-- A point of the sides of a face that is off the opposite face of a corner lies on an edge at
that corner. -/
theorem exists_edge_of_mem_faceBoundary {a c : Fin 4} {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ faceBoundary c) (ha : (x : Fin 4 → ℝ) a ≠ 0) :
    c ≠ a ∧ ∃ b, b ≠ a ∧ b ≠ c ∧ ∀ e, e ≠ a → e ≠ b → (x : Fin 4 → ℝ) e = 0 := by
  obtain ⟨hc, d, hdc, hd⟩ := hx
  have hca : c ≠ a := fun e => ha (e ▸ hc)
  have hda : d ≠ a := fun e => ha (e ▸ hd)
  obtain ⟨b, hb⟩ := (by decide : ∀ a c d : Fin 4, ∃ b, c ≠ a → d ≠ a → d ≠ c →
    b ≠ a ∧ b ≠ c ∧ ∀ e, e = a ∨ e = b ∨ e = c ∨ e = d) a c d
  obtain ⟨hba, hbc, hall⟩ := hb hca hda hdc
  refine ⟨hca, b, hba, hbc, fun e he he' => ?_⟩
  rcases hall e with rfl | rfl | rfl | rfl
  exacts [absurd rfl he, absurd rfl he', hc, hd]

/-- On an edge two coordinates sum to one. -/
theorem coord_add_eq_one {a b : Fin 4} (hab : a ≠ b) {x : stdSimplex ℝ (Fin 4)}
    (h0 : ∀ e, e ≠ a → e ≠ b → (x : Fin 4 → ℝ) e = 0) :
    (x : Fin 4 → ℝ) a + (x : Fin 4 → ℝ) b = 1 := by
  have h : ∑ e, (x : Fin 4 → ℝ) e = 1 := x.2.2
  rwa [← Finset.sum_subset (Finset.subset_univ {a, b}) (fun e _ he => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    exact h0 e he.1 he.2), Finset.sum_pair hab] at h

namespace State

variable (Q : State g N)

/-- The share of an edge covered by the gap at its first end. -/
noncomputable def zoneReach (t : τ) (a b : Fin 4) : ℝ :=
  min 1 (((Q.gapEnd t a b : ℝ) + 1 / 2) / ((N : ℝ) + 1))

/-- A share is not negative. -/
theorem zoneReach_nonneg (t : τ) (a b : Fin 4) : 0 ≤ Q.zoneReach t a b :=
  le_min zero_le_one (by positivity)

/-- The new coordinates away from the corner. -/
noncomputable def zoneCoord (t : τ) (a : Fin 4) (y : stdSimplex ℝ (Fin 4)) (c : Fin 4) : ℝ :=
  if c = a then 0
  else 4 * Q.zoneReach t a c * (y : Fin 4 → ℝ) c / max 1 (4 * (1 - (y : Fin 4 → ℝ) a))

/-- The map that stretches each side at the corner `a` to the gap there. -/
noncomputable def zoneShrink (t : τ) (a : Fin 4) (y : stdSimplex ℝ (Fin 4)) :
    stdSimplex ℝ (Fin 4) :=
  ⟨fun c => Q.zoneCoord t a y c + if c = a then 1 - ∑ d, Q.zoneCoord t a y d else 0, by
    set m := max 1 (4 * (1 - (y : Fin 4 → ℝ) a))
    have hm : 0 < m := lt_max_of_lt_left one_pos
    have h0 : ∀ c, 0 ≤ Q.zoneCoord t a y c := fun c => by
      have hy : 0 ≤ (y : Fin 4 → ℝ) c := y.2.1 c
      have := Q.zoneReach_nonneg t a c
      dsimp only [zoneCoord]
      split_ifs <;> positivity
    have hle : ∀ c, Q.zoneCoord t a y c ≤ (if c = a then 0 else 4 * (y : Fin 4 → ℝ) c) / m :=
      fun c => by
      have hy : 0 ≤ (y : Fin 4 → ℝ) c := y.2.1 c
      dsimp only [zoneCoord]
      split_ifs
      · simp
      · refine div_le_div_of_nonneg_right ?_ hm.le
        nlinarith [Q.zoneReach_nonneg t a c, show Q.zoneReach t a c ≤ 1 from min_le_left _ _]
    have hsum : ∑ c, Q.zoneCoord t a y c ≤ 1 := by
      refine (Finset.sum_le_sum fun c _ => hle c).trans ?_
      rw [← Finset.sum_div, div_le_one hm]
      have h1 : ∑ c, (y : Fin 4 → ℝ) c = 1 := y.2.2
      refine le_trans (le_of_eq ?_) (le_max_right 1 (4 * (1 - (y : Fin 4 → ℝ) a)))
      rw [Finset.sum_congr rfl fun c _ => show (if c = a then 0 else 4 * (y : Fin 4 → ℝ) c) =
          4 * (y : Fin 4 → ℝ) c - if c = a then 4 * (y : Fin 4 → ℝ) c else 0 by split_ifs <;> ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum, h1, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ _)]
      ring
    refine ⟨fun c => ?_, ?_⟩
    · have := h0 c
      dsimp only
      split_ifs <;> linarith
    · simp [Finset.sum_add_distrib]⟩

/-- The stretching is continuous. -/
theorem continuous_zoneShrink (t : τ) (a : Fin 4) : Continuous (Q.zoneShrink t a) := by
  have hy : ∀ c, Continuous fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) c := fun c =>
    (continuous_apply c).comp continuous_subtype_val
  have hw : ∀ c, Continuous fun y => Q.zoneCoord t a y c := fun c => by
    by_cases h : c = a
    · simp only [zoneCoord, if_pos h]
      exact continuous_const
    · simp only [zoneCoord, if_neg h]
      exact (continuous_const.mul (hy c)).div
        (continuous_const.max (continuous_const.mul (continuous_const.sub (hy a))))
        fun y => (lt_max_of_lt_left one_pos).ne'
  refine (continuous_pi fun c => (hw c).add ?_).subtype_mk _
  split_ifs
  · exact continuous_const.sub (continuous_finsetSum _ fun d _ => hw d)
  · exact continuous_const

variable {Q} {t : τ} {a b c : Fin 4} (hz : Q.HasCornerZones)
  (ha : Point.corner N a ∉ Q.pts t)

/-- **The stretching along an edge at the corner.** -/
theorem zoneShrink_edge (hab : a ≠ b) {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ cornerBody a)
    (h0 : ∀ e, e ≠ a → e ≠ b → (y : Fin 4 → ℝ) e = 0) :
    (∀ e, e ≠ a → e ≠ b → (Q.zoneShrink t a y : Fin 4 → ℝ) e = 0) ∧
      (Q.zoneShrink t a y : Fin 4 → ℝ) b = 4 * Q.zoneReach t a b * (y : Fin 4 → ℝ) b ∧
      (Q.zoneShrink t a y : Fin 4 → ℝ) a = 1 - 4 * Q.zoneReach t a b * (y : Fin 4 → ℝ) b := by
  have hya : (3 : ℝ) / 4 ≤ (y : Fin 4 → ℝ) a := hy
  have hm : max 1 (4 * (1 - (y : Fin 4 → ℝ) a)) = 1 := max_eq_left (by linarith)
  have hw : ∀ e, Q.zoneCoord t a y e =
      if e = b then 4 * Q.zoneReach t a b * (y : Fin 4 → ℝ) b else 0 := fun e => by
    dsimp only [zoneCoord]
    rw [hm, div_one]
    split_ifs with h h' h'
    · exact absurd (h.symm.trans h') hab
    · rfl
    · rw [h']
    · rw [h0 e h h', mul_zero]
  have hsum : ∑ e, Q.zoneCoord t a y e = 4 * Q.zoneReach t a b * (y : Fin 4 → ℝ) b := by
    simp only [hw, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨fun e he he' => ?_, ?_, ?_⟩ <;>
    show Q.zoneCoord t a y _ + (if _ = a then 1 - ∑ d, Q.zoneCoord t a y d else 0) = _ <;>
    rw [hsum, hw]
  · rw [if_neg he', if_neg he, add_zero]
  · rw [if_pos rfl, if_neg hab.symm, add_zero]
  · rw [if_neg hab, if_pos rfl, zero_add]

section
include hz ha

/-- The share is the gap up to half a step beyond its last point, less than the edge. -/
theorem HasCornerZones.zoneReach_spec (hab : a ≠ b) :
    Q.zoneReach t a b = ((Q.gapEnd t a b : ℝ) + 1 / 2) / ((N : ℝ) + 1) ∧
      0 < Q.zoneReach t a b ∧ Q.zoneReach t a b < 1 := by
  have h : (Q.gapEnd t a b : ℝ) + 1 ≤ (N : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_of_lt (hz.gapEnd_lt hab ha)
  have hlt : ((Q.gapEnd t a b : ℝ) + 1 / 2) / ((N : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have e : Q.zoneReach t a b = ((Q.gapEnd t a b : ℝ) + 1 / 2) / ((N : ℝ) + 1) :=
    min_eq_right hlt.le
  exact ⟨e, e ▸ by positivity, e ▸ hlt⟩

/-- The stretched point in steps of the edge. -/
theorem HasCornerZones.steps_zoneShrink (hab : a ≠ b) {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ cornerBody a) (h0 : ∀ e, e ≠ a → e ≠ b → (y : Fin 4 → ℝ) e = 0) :
    ((N : ℝ) + 1) * (Q.zoneShrink t a y : Fin 4 → ℝ) b =
        4 * (y : Fin 4 → ℝ) b * ((Q.gapEnd t a b : ℝ) + 1 / 2) ∧
      0 ≤ (y : Fin 4 → ℝ) b ∧ 4 * (y : Fin 4 → ℝ) b ≤ 1 := by
  have hya : (3 : ℝ) / 4 ≤ (y : Fin 4 → ℝ) a := hy
  refine ⟨?_, y.2.1 b, by linarith [coord_add_eq_one hab h0]⟩
  rw [(zoneShrink_edge hab hy h0).2.1, (hz.zoneReach_spec ha hab).1]
  field_simp

/-- On the sides at the corner the stretching keeps the faces. -/
theorem HasCornerZones.zoneShrink_eq_zero_iff {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ cornerBody a ∩ faceBoundary c) (d : Fin 4) :
    (Q.zoneShrink t a y : Fin 4 → ℝ) d = 0 ↔ (y : Fin 4 → ℝ) d = 0 := by
  have hya : (3 : ℝ) / 4 ≤ (y : Fin 4 → ℝ) a := hy.1
  obtain ⟨-, b, hba, -, h0⟩ := exists_edge_of_mem_faceBoundary (a := a) hy.2 (by linarith)
  obtain ⟨hoff, hb, hA⟩ := zoneShrink_edge (Q := Q) (t := t) hba.symm hy.1 h0
  obtain ⟨-, hr, hr'⟩ := hz.zoneReach_spec ha hba.symm
  by_cases hda : d = a
  · subst hda
    obtain ⟨-, h1, h2⟩ := hz.steps_zoneShrink ha hba.symm hy.1 h0
    refine ⟨fun e => ?_, fun e => by linarith⟩
    rw [hA] at e
    nlinarith
  by_cases hdb : d = b
  · subst hdb
    rw [hb]
    simp [hr.ne']
  simp [hoff d hda hdb, h0 d hda hdb]

/-- The stretching is one to one on the sides of a face at the corner. -/
theorem HasCornerZones.injOn_zoneShrink :
    InjOn (Q.zoneShrink t a) (cornerBody a ∩ faceBoundary c) := by
  intro y hy y' hy' e
  have hya : (3 : ℝ) / 4 ≤ (y : Fin 4 → ℝ) a := hy.1
  obtain ⟨-, b, hba, -, h0⟩ := exists_edge_of_mem_faceBoundary (a := a) hy.2 (by linarith)
  have h0' : ∀ d, d ≠ a → d ≠ b → (y' : Fin 4 → ℝ) d = 0 := fun d hd hd' =>
    (hz.zoneShrink_eq_zero_iff ha hy' d).1
      (e ▸ (hz.zoneShrink_eq_zero_iff ha hy d).2 (h0 d hd hd'))
  have hb : (y : Fin 4 → ℝ) b = (y' : Fin 4 → ℝ) b := by
    have hz1 := (zoneShrink_edge (Q := Q) (t := t) hba.symm hy.1 h0).2.1
    rw [e, (zoneShrink_edge (Q := Q) (t := t) hba.symm hy'.1 h0').2.1] at hz1
    exact (mul_left_cancel₀
      (mul_ne_zero four_ne_zero (hz.zoneReach_spec ha hba.symm).2.1.ne') hz1).symm
  refine DFunLike.ext _ _ fun d => ?_
  show (y : Fin 4 → ℝ) d = (y' : Fin 4 → ℝ) d
  by_cases hda : d = a
  · subst hda
    linarith [coord_add_eq_one hba.symm h0, coord_add_eq_one hba.symm h0']
  by_cases hdb : d = b
  · subst hdb; exact hb
  rw [h0 d hda hdb, h0' d hda hdb]

/-- The stretched sides are in the gaps. -/
private theorem HasCornerZones.mapsTo_zoneShrink (hca : c ≠ a) :
    MapsTo (Q.zoneShrink t a) (cornerBody a ∩ faceBoundary c)
      (faceSet c ∩ ⋃ q ∈ {q | Q.dual.rel (t, c) (Point.corner N a) q}, q.arc) := by
  have hn : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  intro y hy
  have hya : (3 : ℝ) / 4 ≤ (y : Fin 4 → ℝ) a := hy.1
  obtain ⟨-, b, hba, hbc, h0⟩ := exists_edge_of_mem_faceBoundary (a := a) hy.2 (by linarith)
  have hc0 : (Q.zoneShrink t a y : Fin 4 → ℝ) c = 0 :=
    (hz.zoneShrink_eq_zero_iff ha hy c).2 hy.2.1
  obtain ⟨hu, hy0, hy1⟩ := hz.steps_zoneShrink ha hba.symm hy.1 h0
  set u := ((N : ℝ) + 1) * (Q.zoneShrink t a y : Fin 4 → ℝ) b
  set G := Q.gapEnd t a b
  have hu0 : 0 ≤ u := hu ▸ by positivity
  have hu1 : u ≤ (G : ℝ) + 1 / 2 := by rw [hu]; nlinarith
  obtain ⟨m, hm, hm1, hm2⟩ : ∃ m : ℕ, m ≤ G ∧ u - 1 / 2 ≤ m ∧ (m : ℝ) ≤ u + 1 / 2 := by
    by_cases h : ⌊u + 1 / 2⌋₊ ≤ G
    · exact ⟨_, h, by linarith [Nat.lt_floor_add_one (u + 1 / 2)],
        Nat.floor_le (by linarith)⟩
    · exact ⟨G, le_rfl, by linarith, le_trans (by exact_mod_cast (Nat.le_of_lt (not_le.1 h)))
        (Nat.floor_le (by linarith))⟩
  obtain ⟨p, hp, hpb⟩ := Point.exists_of_weight (N := N) hba.symm
    (hm.trans (hz.gapEnd_lt hba.symm ha).le)
  refine ⟨hc0, mem_biUnion (show p ∈ {q | Q.dual.rel (t, c) (Point.corner N a) q} from
    dual_rel_corner_of_le hba.symm hca hbc.symm hp fun q hq hle =>
      notMem_of_le_gapEnd hba.symm ha hq (hle.trans (hpb.trans_le hm))) ⟨⟨a, b, ?_⟩, fun e => ?_⟩⟩
  · exact (zoneShrink_edge hba.symm hy.1 h0).1
  by_cases hea : e = a
  · subst hea
    have hpa : (p.1 e : ℝ) + (m : ℝ) = (N : ℝ) + 1 := by
      exact_mod_cast hpb ▸ Point.weight_add hba.symm hp
    have hza := coord_add_eq_one hba.symm (zoneShrink_edge (Q := Q) (t := t) hba.symm hy.1 h0).1
    have hza' : ((N : ℝ) + 1) * (Q.zoneShrink t e y : Fin 4 → ℝ) e = (N : ℝ) + 1 - u := by
      rw [show (Q.zoneShrink t e y : Fin 4 → ℝ) e =
        1 - (Q.zoneShrink t e y : Fin 4 → ℝ) b by linarith]
      ring
    rw [hza', abs_le]
    constructor <;> linarith
  by_cases heb : e = b
  · subst heb
    rw [hpb, abs_le]
    constructor <;> linarith
  rw [(zoneShrink_edge hba.symm hy.1 h0).1 e hea heb, hp e hea heb]
  simp

/-- The gaps are covered by the stretched sides. -/
private theorem HasCornerZones.surjOn_zoneShrink (hca : c ≠ a) :
    SurjOn (Q.zoneShrink t a) (cornerBody a ∩ faceBoundary c)
      (faceSet c ∩ ⋃ q ∈ {q | Q.dual.rel (t, c) (Point.corner N a) q}, q.arc) := by
  have hn : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rintro x ⟨hxc, hx⟩
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
  obtain ⟨hpc, hgap⟩ := (hz.dual_rel_corner_iff ha hca).1 hp
  have hxa : (x : Fin 4 → ℝ) a ≠ 0 := fun h => hgap.1.ne' (Point.onFace_of_mem_arc hxp h)
  obtain ⟨-, b, hba, hbc, h0⟩ :=
    exists_edge_of_mem_faceBoundary (p.faceSet_inter_arc_subset ⟨hxc, hxp⟩) hxa
  have hp0 : ∀ e, e ≠ a → e ≠ b → p.1 e = 0 := fun e he he' =>
    Point.onFace_of_mem_arc hxp (h0 e he he')
  have hle : (p.1 b : ℝ) ≤ Q.gapEnd t a b := by exact_mod_cast hgap.le_gapEnd hba.symm hp0
  obtain ⟨hr, hr0, -⟩ := hz.zoneReach_spec ha hba.symm
  have hxb : 0 ≤ (x : Fin 4 → ℝ) b := x.2.1 b
  have hxl : (x : Fin 4 → ℝ) b ≤ Q.zoneReach t a b := by
    rw [hr, le_div_iff₀ hn]
    linarith [(abs_le.1 (hxp.2 b)).2]
  set s := (x : Fin 4 → ℝ) b / (4 * Q.zoneReach t a b)
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  let y : stdSimplex ℝ (Fin 4) := ⟨fun e => if e = a then 1 - s else if e = b then s else 0,
    fun e => by dsimp only; split_ifs <;> linarith, by
      rw [← Finset.sum_subset (Finset.subset_univ {a, b}) (fun e _ he => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
        rw [if_neg he.1, if_neg he.2]), Finset.sum_pair hba.symm]
      simp [hba]⟩
  have hyK : y ∈ cornerBody a := by
    show (3 : ℝ) / 4 ≤ if a = a then 1 - s else _
    rw [if_pos rfl]
    linarith
  have hy0 : ∀ e, e ≠ a → e ≠ b → (y : Fin 4 → ℝ) e = 0 := fun e he he' => by
    show (if e = a then 1 - s else if e = b then s else 0) = 0
    rw [if_neg he, if_neg he']
  obtain ⟨d, hdc, hda, hdb⟩ := (by decide : ∀ a b c : Fin 4, b ≠ a → b ≠ c → c ≠ a →
    ∃ d, d ≠ c ∧ d ≠ a ∧ d ≠ b) a b c hba hbc hca
  refine ⟨y, ⟨hyK, hy0 c hca hbc.symm, d, hdc, hy0 d hda hdb⟩,
    DFunLike.ext _ _ fun e => ?_⟩
  obtain ⟨e1, e2, e3⟩ := zoneShrink_edge (Q := Q) (t := t) hba.symm hyK hy0
  have hyb : 4 * Q.zoneReach t a b * (y : Fin 4 → ℝ) b = (x : Fin 4 → ℝ) b := by
    show 4 * Q.zoneReach t a b * (if b = a then 1 - s else if b = b then s else 0) = _
    rw [if_neg hba, if_pos rfl, mul_div_cancel₀ _ (by positivity)]
  show (Q.zoneShrink t a y : Fin 4 → ℝ) e = (x : Fin 4 → ℝ) e
  by_cases hea : e = a
  · subst hea
    rw [e3, hyb]
    linarith [coord_add_eq_one hba.symm h0]
  by_cases heb : e = b
  · subst heb
    rw [e2, hyb]
  rw [e1 e hea heb, h0 e hea heb]

/-- **The sides at the corner are stretched onto the gaps.** -/
theorem HasCornerZones.image_zoneShrink (hca : c ≠ a) :
    Q.zoneShrink t a '' (cornerBody a ∩ faceBoundary c) =
      Q.dual.faceRegion (t, c) (Point.corner N a) ∩ faceBoundary c := by
  rw [Q.dual.faceRegion_inter_faceBoundary (t, c) (Point.corner N a)]
  exact ((hz.mapsTo_zoneShrink ha hca).image_subset).antisymm (hz.surjOn_zoneShrink ha hca)

/-- The stretched sides meet the coloured side where they reach the floor. -/
theorem HasCornerZones.zoneShrink_mem_faceSides_iff {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ cornerBody a ∩ faceBoundary c) :
    Q.zoneShrink t a y ∈ Q.faceSides t true ↔ y ∈ cornerFloor a := by
  have hya : (3 : ℝ) / 4 ≤ (y : Fin 4 → ℝ) a := hy.1
  obtain ⟨hca, b, hba, hbc, h0⟩ := exists_edge_of_mem_faceBoundary (a := a) hy.2 (by linarith)
  have hc0 : (Q.zoneShrink t a y : Fin 4 → ℝ) c = 0 :=
    (hz.zoneShrink_eq_zero_iff ha hy c).2 hy.2.1
  obtain ⟨hu, hy0, hy1⟩ := hz.steps_zoneShrink ha hba.symm hy.1 h0
  obtain ⟨hoff, -, hA⟩ := zoneShrink_edge (Q := Q) (t := t) hba.symm hy.1 h0
  have hsum := coord_add_eq_one hba.symm h0
  obtain ⟨d, hdc, hda, hdb⟩ := (by decide : ∀ a b c : Fin 4, b ≠ a → b ≠ c → c ≠ a →
    ∃ d, d ≠ c ∧ d ≠ a ∧ d ≠ b) a b c hba hbc hca
  constructor
  · intro h
    obtain ⟨r, hr⟩ := mem_iUnion.1 ((Q.faceSides_inter_faceSet t true c).subset ⟨h, hc0⟩)
    obtain ⟨-, hr'⟩ := (Q.faceRegion_inter_faceBoundary (t, c) r).subset
      ⟨hr, hc0, d, hdc, hoff d hda hdb⟩
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hr'
    have hq0 : ∀ e, e ≠ a → e ≠ b → q.1 e = 0 := fun e he he' =>
      Point.onFace_of_mem_arc hxq (hoff e he he')
    have hlt : (Q.gapEnd t a b : ℝ) + 1 ≤ q.1 b := by
      exact_mod_cast Nat.succ_le_of_lt (not_le.1 fun hle =>
        notMem_of_le_gapEnd hba.symm ha hq0 hle (Q.rel_mem' hq).2.2.2)
    have h1 := (abs_le.1 (hxq.2 b)).1
    rw [hu] at h1
    have hG : (0 : ℝ) ≤ Q.gapEnd t a b := Nat.cast_nonneg _
    show (y : Fin 4 → ℝ) a = 3 / 4
    by_contra hne
    have : 4 * (y : Fin 4 → ℝ) b < 1 := by
      have := lt_of_le_of_ne hya (Ne.symm hne)
      linarith
    nlinarith
  · intro h
    have h' : (y : Fin 4 → ℝ) a = 3 / 4 := h
    have hyb : 4 * (y : Fin 4 → ℝ) b = 1 := by linarith
    rw [hyb, one_mul] at hu
    obtain ⟨q, hq0, hqb, hq⟩ := exists_mem_after_gap hba.symm ha (hz.gapEnd_lt hba.symm ha)
    refine mem_iUnion₂.2 ⟨c, q, ?_⟩
    refine faceSet_inter_arc_subset_faceRegion (Q := Q) (f := (t, c)) (hq0 c hca hbc.symm) hq
      ⟨hc0, ⟨a, b, hoff⟩, fun e => ?_⟩
    have hqb' : (q.1 b : ℝ) = (Q.gapEnd t a b : ℝ) + 1 := by exact_mod_cast hqb
    by_cases hea : e = a
    · subst hea
      have hqa : (q.1 e : ℝ) + q.1 b = (N : ℝ) + 1 := by
        exact_mod_cast Point.weight_add hba.symm hq0
      have hza := coord_add_eq_one hba.symm hoff
      rw [show ((N : ℝ) + 1) * (Q.zoneShrink t e y : Fin 4 → ℝ) e =
          (N : ℝ) + 1 - ((N : ℝ) + 1) * (Q.zoneShrink t e y : Fin 4 → ℝ) b by
        rw [show (Q.zoneShrink t e y : Fin 4 → ℝ) e =
          1 - (Q.zoneShrink t e y : Fin 4 → ℝ) b by linarith]
        ring, hu, abs_le]
      constructor <;> linarith
    by_cases heb : e = b
    · subst heb
      rw [hu, hqb', abs_le]
      constructor <;> linarith
    rw [hoff e hea heb, hq0 e hea heb]
    simp

/-- **The map of one face.** -/
theorem HasCornerZones.exists_zoneFaceMap (hca : c ≠ a) :
    ∃ Φ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4),
      ContinuousOn Φ (cornerBody a ∩ faceSet c) ∧
      BijOn Φ (cornerBody a ∩ faceSet c) (Q.dual.faceRegion (t, c) (Point.corner N a)) ∧
      EqOn Φ (Q.zoneShrink t a) (cornerBody a ∩ faceBoundary c) ∧
      ∀ y ∈ cornerBody a ∩ faceSet c, Φ y ∈ Q.faceSides t true ↔ y ∈ cornerFloor a := by
  set R := Q.dual.faceRegion (t, c) (Point.corner N a)
  have hR := isBallPair_faceRegion (Q := Q.dual) (f := (t, c)) (p := Point.corner N a)
    (Q.dual.rel_refl _ _ (by simp [Point.OnFace, Point.corner, hca]) ha)
  have hRc : R ⊆ faceSet c := Q.dual.faceRegion_subset (t, c) _
  have hrim : R ∩ ((R ∩ faceBoundary c) ∪ ⋃ r, R ∩ Q.dual.dual.faceRegion (t, c) r) =
      (R ∩ faceBoundary c) ∪ (R ∩ Q.faceSides t true) := by
    have h := Q.faceSides_inter_faceSet t true c
    simp only [cond_true] at h
    rw [inter_union_distrib_left, ← inter_iUnion, dual_dual, ← h]
    ext x
    simp only [mem_inter_iff, mem_union]
    exact ⟨by tauto, fun h => h.imp (fun h => ⟨h.1, h⟩) fun h => ⟨h.1, h.1, h.2, hRc h.1⟩⟩
  obtain ⟨f, hf, hrange⟩ := exists_arc_cornerSides hca
  have hE : cornerBody a ∩ faceBoundary c ⊆ cornerBody a ∩ faceSet c :=
    fun y hy => ⟨hy.1, hy.2.1⟩
  obtain ⟨Φ, hc, hb, he, hC⟩ := exists_extend_disc_of_arc (isBallPair_cornerBody_inter_faceSet hca)
    hR hf (hrange.subset.trans fun y hy => ⟨hE hy, .inl hy⟩) (φ := Q.zoneShrink t a)
    (Q.continuous_zoneShrink t a).continuousOn (hrange ▸ hz.injOn_zoneShrink ha) (by
      rw [hrange, hz.image_zoneShrink ha hca, hrim]
      exact subset_union_left)
  rw [hrange] at he
  rw [hrim] at hC
  refine ⟨Φ, hc, hb, he, fun y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨y', ⟨hy', hy''⟩, e⟩ := hC.superset (.inr ⟨hb.mapsTo hy, h⟩)
    obtain rfl := hb.injOn hy' hy e
    rcases hy'' with hy'' | hy''
    · exact (hz.zoneShrink_mem_faceSides_iff ha hy'').1 (he hy'' ▸ h)
    · exact hy''.1
  · rcases hC.subset (mem_image_of_mem Φ (show y ∈ cornerBody a ∩ faceSet c ∩
      (cornerBody a ∩ faceBoundary c ∪ cornerFloor a ∩ faceSet c) from ⟨hy, .inr ⟨h, hy.2⟩⟩))
      with h' | h'
    · obtain ⟨y', hy', e⟩ := (hz.image_zoneShrink ha hca).superset h'
      obtain rfl := hb.injOn (hE hy') hy ((he hy').trans e)
      exact he hy' ▸ (hz.zoneShrink_mem_faceSides_iff ha hy').2 h
    · exact h'.2

/-- **The part of the other side at an uncoloured corner is its three regions.** -/
theorem HasCornerZones.boundaryPart_corner :
    Q.dual.boundaryPart t (Point.corner N a) =
      ⋃ c ∈ {c | c ≠ a}, Q.dual.faceRegion (t, c) (Point.corner N a) := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun c _ x hx => mem_biUnion
    (show Point.corner N a ∈ {q | Q.dual.Conn t (Point.corner N a) q} from Q.dual.conn_refl ha)
    (mem_iUnion.2 ⟨c, hx⟩))
  refine iUnion₂_subset fun q hq => iUnion_subset fun c x hx => ?_
  have hgap := (hz.dual_conn_corner_iff ha).1 hq
  have hqc : q.OnFace c := (Q.dual.rel_mem' (rel_self_of_mem_faceRegion hx)).1
  have hca : c ≠ a := fun e => hgap.1.ne' (e ▸ hqc)
  rw [← faceRegion_congr ((hz.dual_rel_corner_iff ha hca).2 ⟨hqc, hgap⟩)] at hx
  exact mem_biUnion hca hx

end

/-- Glued edges have equal gaps. -/
theorem gapEnd_map {f : τ × Fin 4} (haf : a ≠ f.2) (hbf : b ≠ f.2) :
    Q.gapEnd (g.partner f).1 (g.vertexMap f a) (g.vertexMap f b) = Q.gapEnd f.1 a b := by
  unfold gapEnd
  congr 1
  funext m
  refine propext ⟨fun h p hp hle => ?_, fun h q hq hle => ?_⟩
  · rw [Q.mem_map f p (hp f.2 haf.symm hbf.symm)]
    refine h _ (fun e he he' => ?_) ((Point.map_apply _ _ _).trans_le hle)
    obtain ⟨d, rfl⟩ := (g.vertexMap f).surjective e
    rw [Point.map_apply]
    exact hp d (fun e => he (e ▸ rfl)) fun e => he' (e ▸ rfl)
  · obtain ⟨p, rfl⟩ : ∃ p : Point N, p.map (g.vertexMap f) = q :=
      ⟨q.map (g.vertexMap f)⁻¹, by rw [← Point.map_mul, mul_inv_cancel, Point.map_one]⟩
    have hp : ∀ e, e ≠ a → e ≠ b → p.1 e = 0 := fun e he he' => by
      rw [← Point.map_apply (g.vertexMap f)]
      exact hq _ ((g.vertexMap f).injective.ne he) ((g.vertexMap f).injective.ne he')
    rw [← Q.mem_map f p (hp f.2 haf.symm hbf.symm)]
    exact h p hp ((Point.map_apply _ _ _).symm.trans_le hle)

/-- Uncoloured corners are carried to uncoloured corners. -/
theorem corner_notMem_map {f : τ × Fin 4} (haf : a ≠ f.2) (h : Point.corner N a ∉ Q.pts f.1) :
    Point.corner N (g.vertexMap f a) ∉ Q.pts (g.partner f).1 := by
  rw [← Point.map_corner]
  exact fun e => h ((Q.mem_map f _ (by simp [Point.OnFace, Point.corner, haf.symm])).2 e)

/-- The stretching agrees on glued faces. -/
theorem permPoint_zoneShrink {f : τ × Fin 4} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ cornerBody a ∩ faceBoundary f.2) :
    Q.zoneShrink (g.partner f).1 (g.vertexMap f a) (permPoint (g.vertexMap f) y) =
      permPoint (g.vertexMap f) (Q.zoneShrink f.1 a y) := by
  have hya : (3 : ℝ) / 4 ≤ (y : Fin 4 → ℝ) a := hy.1
  obtain ⟨hfa, b, hba, hbf, h0⟩ := exists_edge_of_mem_faceBoundary (a := a) hy.2 (by linarith)
  set σ := g.vertexMap f
  have hyK : permPoint σ y ∈ cornerBody (σ a) := by
    show (3 : ℝ) / 4 ≤ (permPoint σ y : Fin 4 → ℝ) (σ a)
    rwa [permPoint_apply]
  have h0' : ∀ e, e ≠ σ a → e ≠ σ b → (permPoint σ y : Fin 4 → ℝ) e = 0 := fun e he he' => by
    obtain ⟨d, rfl⟩ := σ.surjective e
    rw [permPoint_apply]
    exact h0 d (fun e => he (e ▸ rfl)) fun e => he' (e ▸ rfl)
  obtain ⟨e1, e2, e3⟩ := zoneShrink_edge (Q := Q) (t := (g.partner f).1)
    (σ.injective.ne hba.symm) hyK h0'
  obtain ⟨f1, f2, f3⟩ := zoneShrink_edge (Q := Q) (t := f.1) hba.symm hy.1 h0
  have hr : Q.zoneReach (g.partner f).1 (σ a) (σ b) = Q.zoneReach f.1 a b := by
    rw [zoneReach, zoneReach, gapEnd_map hfa.symm hbf]
  refine DFunLike.ext _ _ fun e => ?_
  obtain ⟨d, rfl⟩ := σ.surjective e
  show (Q.zoneShrink _ _ _ : Fin 4 → ℝ) (σ d) = (permPoint σ _ : Fin 4 → ℝ) (σ d)
  rw [permPoint_apply]
  by_cases hda : d = a
  · subst hda
    rw [e3, f3, hr, permPoint_apply]
  by_cases hdb : d = b
  · subst hdb
    rw [e2, f2, hr, permPoint_apply]
  rw [e1 _ (σ.injective.ne hda) (σ.injective.ne hdb), f1 d hda hdb]

end State

end NormalSurfaces
