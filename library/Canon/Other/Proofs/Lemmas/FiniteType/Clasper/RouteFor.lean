import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.BandShapeExists

/-!
# The bent lines and the grown pieces

After the bend the lines meet the region of the old tree, outside the box of its leaf, only in
the lines at its other leaves; they miss the new node and edges; the line beside the arm crosses
the first new disk-leaf in one point and the bundle the second one at its levels.

## Main results

* `Canon.Clasper.RouteData.bentLines_inter_region`
* `Canon.Clasper.RouteData.boxSqueeze_notMem_bentLines`
* `Canon.Clasper.RouteData.bentLines_meet_first`, `Canon.Clasper.RouteData.bentLines_meet_second`
-/

noncomputable section

open Set

namespace Canon.Clasper

open UnknotTube (V)
open PlaneMotion (point shadow)
open ClasperModels (starChart starChart_succ nodeTurn_one nodeTurn_two)
open ClaspModel (clamp clamp_props)

namespace RouteData

variable {M : LeafModel} (D : RouteData M)

/-- The bent lines. -/
def bentLines : Set V := ⋃ q ∈ D.points, range (D.bentArcs q)

lemma strictMono_clamp : StrictMono (clamp 2 (2 + M.δ)) := strictMono_of_deriv_pos fun t => by
  obtain ⟨d, hd, h⟩ := ClaspModel.exists_hasDerivAt_clamp (b := 2) (B := 2 + M.δ) (by norm_num)
    (by linarith [M.delta_mem.1]) t
  rwa [h.deriv]

lemma abs_clamp_lt (t : ℝ) : |clamp 2 (2 + M.δ) t| < 2 + M.δ :=
  (clamp_props (by norm_num) (by linarith [M.delta_mem.1]) t).2

/-- A point of the bent lines: on the line beside the arm, on a line at another leaf, on a line
beside the bundle, or on the bundle. -/
lemma bentArcs_cases {q : ℂ} (hq : q ∈ D.points) (u : ℝ) :
    D.bentArcs q u = point (leafPoint (M := M)) u ∨
    (q ∈ M.S ∧ D.bentArcs q u = point q u) ∨
    (∃ b ∈ Ioo (-3 : ℝ) (-2), D.bentArcs q u = D.bend 1 1 1 ⟨D.side, D.route.L + b⟩ u) ∨
    ∃ a ∈ D.route.I, q = ⟨a, D.route.L⟩ ∧ D.bentArcs q u = D.bend 1 1 1 ⟨a, D.route.L⟩ u := by
  classical
  rcases hq with ((hS | hp) | ⟨a, ha, rfl⟩) | ⟨b, hb, rfl⟩
  · refine .inr (.inl ⟨hS, if_neg fun h => ?_⟩)
    obtain ⟨h1, h2⟩ := D.abscissa_mem _ h.1
    exact disjoint_left.1 M.others_outside hS (.inr ⟨⟨by linarith, by linarith⟩,
      by linarith [h.2, D.L_lt]⟩)
  · rw [mem_singleton_iff] at hp
    subst hp
    refine .inl (if_neg fun h => ?_)
    linarith [h.2, (leafPoint_im_mem (M := M)).1, D.L_lt]
  · exact .inr (.inr (.inr ⟨a, ha, rfl, if_pos ⟨.inr ha, le_rfl⟩⟩))
  · obtain ⟨h1, h2⟩ := D.offsets_subset hb
    exact .inr (.inr (.inl ⟨b, ⟨h1, h2⟩, if_pos ⟨mem_insert _ _, by dsimp; linarith⟩⟩))

/-- Where a bent line far out is: still far out, high above the tree, or in the plane of its
crossing in the column, above the box. -/
lemma bend_cases {a c : ℝ} (ha : a ∈ insert D.side D.route.I) (u : ℝ) :
    D.bend 1 1 1 ⟨a, D.route.L + c⟩ u 1 ≤ c ∧
    (D.bend 1 1 1 ⟨a, D.route.L + c⟩ u 1 = D.route.L + c ∨
      M.hi < D.bend 1 1 1 ⟨a, D.route.L + c⟩ u 2 ∨
      (D.bend 1 1 1 ⟨a, D.route.L + c⟩ u 1 = c ∧
        D.bend 1 1 1 ⟨a, D.route.L + c⟩ u 0 ∈ Icc (-9 / 2 : ℝ) (29 / 10) ∧
        2 < D.bend 1 1 1 ⟨a, D.route.L + c⟩ u 2)) := by
  have hL := D.L_lt
  obtain ⟨k0, k1⟩ := D.route.kappa_mem u
  simp only [bend, one_mul]
  refine ⟨by simp; nlinarith, ?_⟩
  by_cases hr : u ∈ Ioo D.route.zt D.route.ztop
  swap
  · left
    simp [D.route.kappa_eq_zero u hr]
  right
  by_cases hφ : D.route.phi u = 0
  · left
    have h0 : D.route.psi a = 0 := by
      rcases ha with rfl | ha
      exacts [D.psi_side, D.route.psi_eq_zero a ha]
    simp [hφ, h0]
    linarith [hr.1, D.hi_lt_top, D.top_lt_zt]
  · right
    simp [D.route.kappa_eq_one u hφ]
    exact ⟨D.phi_mem a ha u, D.descent a ha u (Ioo_subset_Icc_self hr)⟩

/-- In the region of the tree and outside the box of the leaf the bent lines are the lines at
the other leaves. -/
theorem bentLines_inter_region {p : V} (hp : p ∈ M.region) (hps : p ∉ slab) :
    p ∈ D.bentLines ↔ shadow p ∈ M.S := by
  classical
  obtain ⟨hC, hz⟩ := M.region_subset p hp
  constructor
  · intro h
    obtain ⟨q, hq, u, rfl⟩ := mem_iUnion₂.1 h
    have key : ∀ a ∈ insert D.side D.route.I, ∀ c ≤ 0, -3 ≤ c →
        D.bend 1 1 1 ⟨a, D.route.L + c⟩ u ≠ D.bentArcs q u := fun a ha c hc hc' e => by
      obtain ⟨-, h2 | h2 | ⟨h1, h0, h2⟩⟩ := D.bend_cases ha (c := c) u
      · refine D.notMem_C _ ?_ hC
        rw [← e]
        simp only [shadow, h2]
        linarith
      · rw [e] at h2
        linarith [hz.2]
      · refine hps (M.column_subset _ hp ?_)
        rw [← e]
        exact ⟨⟨by simp [shadow]; linarith [h0.1], by simp [shadow]; linarith [h0.2]⟩,
          by simp [shadow, h1, abs_le]; constructor <;> linarith⟩
    rcases D.bentArcs_cases hq u with e | ⟨hS, e⟩ | ⟨b, hb, e⟩ | ⟨a, ha, -, e⟩
    · refine absurd (M.column_subset _ hp ?_) hps
      rw [e, PlaneMotion.shadow_point]
      obtain ⟨h1, h2⟩ := leafPoint_im_mem (M := M)
      exact ⟨by norm_num [leafPoint], abs_le.2 ⟨by linarith, h2⟩⟩
    · rwa [e, PlaneMotion.shadow_point]
    · exact absurd e.symm (key D.side (mem_insert _ _) b (by linarith [hb.2]) hb.1.le)
    · exact absurd e.symm (by simpa using key a (.inr ha) 0 le_rfl (by norm_num))
  · intro hS
    refine mem_iUnion₂.2 ⟨shadow p, .inl (.inl (.inl hS)), p 2, ?_⟩
    rw [bentArcs, if_neg fun h => ?_, PlaneMotion.point_shadow]
    obtain ⟨h1, h2⟩ := D.abscissa_mem _ h.1
    exact disjoint_left.1 M.others_outside hS (.inr ⟨⟨by linarith, by linarith⟩,
      by linarith [h.2, D.L_lt]⟩)

/-- A point of a squeezed piece of the star, in the box or short of the new leaves along the last
two axes, is on no bent line. -/
theorem boxSqueeze_notMem_bentLines {p : V}
    (hp : (p 0 ∈ Icc (-3 : ℝ) 6 ∧ |p 1| ≤ 2 ∧ |p 2| ≤ 2) ∨
      (|p 0| ≤ 2 ∧ p 1 ≤ 16 ∧ |p 2| ≤ 2) ∨ (|p 0| ≤ 2 ∧ |p 1| ≤ 2 ∧ p 2 ≤ 16)) :
    boxSqueeze M.δ p ∉ D.bentLines := by
  classical
  intro h
  obtain ⟨q, hq, u, e⟩ := mem_iUnion₂.1 h
  have hδ := M.delta_mem
  have hm := strictMono_clamp (M := M)
  have hb : (0 : ℝ) ≤ 2 := by norm_num
  have hB : (2 : ℝ) < 2 + M.δ := by linarith [hδ.1]
  set r := boxSqueeze M.δ p
  have hr1 : r 1 = clamp 2 (2 + M.δ) (p 1) := by simp [r, boxSqueeze]
  have hr2 : r 2 = clamp 2 (2 + M.δ) (p 2) := by simp [r, boxSqueeze]
  have hr1' : |p 1| ≤ 2 → r 1 = p 1 := fun h => hr1.trans ((clamp_props hb hB _).1 h)
  have hr2' : |p 2| ≤ 2 → r 2 = p 2 := fun h => hr2.trans ((clamp_props hb hB _).1 h)
  have hr0' : p 0 ∈ Icc (-3 : ℝ) 6 → r 0 = p 0 := fun h => by
    simp only [r, boxSqueeze, PiLp.toLp_apply, Matrix.cons_val_zero]
    rw [(clamp_props (by norm_num) (by linarith [hδ.1]) _).1
      (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)]
    ring
  have hp0 : p 0 ∈ Icc (-3 : ℝ) 6 := by
    rcases hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    exacts [h, ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩,
      ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩]
  have hb1 := abs_lt.1 (abs_clamp_lt (M := M) (p 1))
  have hb2 := abs_lt.1 (abs_clamp_lt (M := M) (p 2))
  rw [← hr1] at hb1
  rw [← hr2] at hb2
  rcases D.bentArcs_cases hq u with e' | ⟨hS, e'⟩ | ⟨b, hb', e'⟩ | ⟨a, ha, -, e'⟩ <;>
    rw [e'] at e
  · -- the line beside the arm
    have e1 : clamp 2 (2 + M.δ) 18 = r 1 := by
      simpa [point, leafPoint] using congrArg (fun v : V => v 1) e
    rw [hr1] at e1
    have := hm.injective e1
    rcases hp with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · linarith [(abs_le.1 h).2]
    · linarith
    · linarith [(abs_le.1 h).2]
  · -- a line at another leaf
    refine disjoint_left.1 M.others_outside hS ?_
    rw [← PlaneMotion.shadow_point q u, e]
    rcases hp with ⟨h0, h, -⟩ | ⟨h0, -, -⟩ | ⟨h0, h, -⟩
    · exact .inl ⟨by simpa [shadow, hr0' h0] using h0, by simpa [shadow, hr1' h] using h⟩
    all_goals
      refine .inr ⟨?_, by simp [shadow]; linarith [hδ.2]⟩
      simp [shadow, hr0' hp0]
      constructor <;> linarith [(abs_le.1 h0).1, (abs_le.1 h0).2]
  · -- a line beside the bundle
    obtain ⟨-, hc⟩ := D.bend_cases (mem_insert D.side D.route.I) (c := b) u
    rw [e] at hc
    rcases hc with h2 | h2 | ⟨h1, -, h2⟩
    · linarith [D.L_lt, hb'.2, hδ.2]
    · linarith [M.lt_hi]
    · rcases hp with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
      · linarith [hr2' h, (abs_le.1 h).2]
      · linarith [hr2' h, (abs_le.1 h).2]
      · linarith [hr1' h, (abs_le.1 h).1, hb'.2]
  · -- the bundle
    have e0 : D.bend 1 1 1 ⟨a, D.route.L + 0⟩ u = r := by simpa using e
    obtain ⟨-, hc⟩ := D.bend_cases (.inr ha) (c := 0) u
    rw [e0] at hc
    rcases hc with h2 | h2 | ⟨-, -, h2⟩
    · linarith [D.L_lt, hδ.2]
    · linarith [M.lt_hi]
    rcases hp with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨hp0', -, h⟩
    · linarith [hr2' h, (abs_le.1 h).2]
    · linarith [hr2' h, (abs_le.1 h).2]
    have ex : a + D.route.phi u = p 0 := by
      rw [← hr0' hp0, ← e0]
      simp [bend]
    have hx : a + D.route.phi u ∈ Icc (-2 : ℝ) 2 := ex ▸ abs_le.1 hp0'
    have e2 : r 2 = u - D.route.psi (a + D.route.phi u) := by
      rw [← e0]
      simp [bend]
    by_cases hw : u ∈ Icc D.route.Za D.route.Zb
    · rw [D.route.level_eq a ha u hw, D.level_eq a ha, hr2] at e2
      linarith [hm.injective e2, (D.dist_mem a ha).1]
    · linarith [D.route.lt_outside a ha u hw hx, D.hi_lt_top, M.lt_hi]

/-- The line beside the arm crosses the first new disk-leaf once. -/
theorem bentLines_meet_first {p : V} (hp : p ∈ slab) :
    boxSqueeze M.δ (starChart 2 p) ∈ D.bentLines ↔ p 0 = 2 ∧ p 1 = 0 := by
  classical
  obtain ⟨⟨p0, p0'⟩, hp1, hp2⟩ := hp
  have hm := strictMono_clamp (M := M)
  have hδ := M.delta_mem
  have hb : (0 : ℝ) ≤ 2 := by norm_num
  have hB : (2 : ℝ) < 2 + M.δ := by linarith [hδ.1]
  have hr : boxSqueeze M.δ (starChart 2 p) = !₂[p 1, clamp 2 (2 + M.δ) (20 - p 0), p 2] := by
    rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, starChart_succ, nodeTurn_one]
    ext i
    fin_cases i <;> simp [boxSqueeze]
    · rw [(clamp_props (by norm_num) (by linarith) _).1
        (abs_le.2 ⟨by linarith [hp1.1], by linarith [hp1.2]⟩)]
      ring
    · exact (clamp_props hb hB _).1 (abs_le.2 ⟨hp2.1, hp2.2⟩)
  constructor
  · intro h
    obtain ⟨q, hq, u, e⟩ := mem_iUnion₂.1 h
    rw [hr] at e
    set c := clamp 2 (2 + M.δ) (20 - p 0)
    have hc : 2 < c := by
      have := hm (show (2 : ℝ) < 20 - p 0 by linarith)
      rwa [(clamp_props hb hB 2).1 (by norm_num)] at this
    have hc' := abs_lt.1 (abs_clamp_lt (M := M) (20 - p 0))
    rcases D.bentArcs_cases hq u with e' | ⟨hS, e'⟩ | ⟨b, hb', e'⟩ | ⟨a, ha, -, e'⟩ <;>
      rw [e'] at e
    · refine ⟨?_, ?_⟩
      · have e1 : clamp 2 (2 + M.δ) 18 = c := by
          simpa [point, leafPoint] using congrArg (fun v : V => v 1) e
        linarith [hm.injective e1]
      · simpa [point, leafPoint] using (congrArg (fun v : V => v 0) e).symm
    · refine absurd (?_ : q ∈ leafClearing) (disjoint_left.1 M.others_outside hS)
      rw [← PlaneMotion.shadow_point q u, e]
      refine .inr ⟨?_, by simp [shadow]; linarith [hc'.2, hδ.2]⟩
      simp [shadow]
      constructor <;> linarith [hp1.1, hp1.2]
    · obtain ⟨h1, -⟩ := D.bend_cases (mem_insert D.side D.route.I) (c := b) u
      rw [e] at h1
      simp at h1
      linarith [hb'.2]
    · have e0 : D.bend 1 1 1 ⟨a, D.route.L + 0⟩ u = !₂[p 1, c, p 2] := by simpa using e
      obtain ⟨h1, -⟩ := D.bend_cases (.inr ha) (c := 0) u
      rw [e0] at h1
      simp at h1
      linarith
  · rintro ⟨h0, h1⟩
    refine mem_iUnion₂.2 ⟨leafPoint (M := M), .inl (.inl (.inr rfl)), p 2, ?_⟩
    rw [bentArcs, if_neg fun h => by linarith [h.2, (leafPoint_im_mem (M := M)).1, D.L_lt], hr,
      h0, h1]
    ext i
    fin_cases i <;> simp [point, leafPoint]
    norm_num

/-- The bundle crosses the second new disk-leaf straight at its levels. -/
theorem bentLines_meet_second {p : V} (hp : p ∈ slab) :
    boxSqueeze M.δ (starChart 3 p) ∈ D.bentLines ↔
      p 1 = 0 ∧ ∃ a ∈ D.route.I, p 0 = 20 - D.dist a := by
  classical
  obtain ⟨⟨p0, p0'⟩, hp1, hp2⟩ := hp
  have hm := strictMono_clamp (M := M)
  have hδ := M.delta_mem
  have hb : (0 : ℝ) ≤ 2 := by norm_num
  have hB : (2 : ℝ) < 2 + M.δ := by linarith [hδ.1]
  have hr : boxSqueeze M.δ (starChart 3 p) = !₂[p 2, p 1, clamp 2 (2 + M.δ) (20 - p 0)] := by
    rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, starChart_succ, nodeTurn_two]
    ext i
    fin_cases i <;> simp [boxSqueeze]
    · rw [(clamp_props (by norm_num) (by linarith) _).1
        (abs_le.2 ⟨by linarith [hp2.1], by linarith [hp2.2]⟩)]
      ring
    · exact (clamp_props hb hB _).1 (abs_le.2 ⟨hp1.1, hp1.2⟩)
  constructor
  · intro h
    obtain ⟨q, hq, u, e⟩ := mem_iUnion₂.1 h
    rw [hr] at e
    set c := clamp 2 (2 + M.δ) (20 - p 0)
    have hc' := abs_lt.1 (abs_clamp_lt (M := M) (20 - p 0))
    rcases D.bentArcs_cases hq u with e' | ⟨hS, e'⟩ | ⟨b, hb', e'⟩ | ⟨a, ha, -, e'⟩ <;>
      rw [e'] at e
    · have e1 : (leafPoint (M := M)).im = p 1 := by
        simpa [point] using congrArg (fun v : V => v 1) e
      have := hm (show (2 : ℝ) < 18 by norm_num)
      rw [(clamp_props hb hB 2).1 (by norm_num)] at this
      simp only [leafPoint] at e1
      linarith [hp1.2]
    · refine absurd (?_ : q ∈ leafClearing) (disjoint_left.1 M.others_outside hS)
      rw [← PlaneMotion.shadow_point q u, e]
      refine .inl ⟨?_, by simpa [shadow] using abs_le.2 ⟨hp1.1, hp1.2⟩⟩
      simp [shadow]
      constructor <;> linarith [hp2.1, hp2.2]
    · obtain ⟨h1, -⟩ := D.bend_cases (mem_insert D.side D.route.I) (c := b) u
      rw [e] at h1
      simp at h1
      linarith [hb'.2, hp1.1]
    · have e0 : D.bend 1 1 1 ⟨a, D.route.L + 0⟩ u = !₂[p 2, p 1, c] := by simpa using e
      obtain ⟨-, hd⟩ := D.bend_cases (.inr ha) (c := 0) u
      rw [e0] at hd
      rcases hd with h2 | h2 | ⟨h1, -, -⟩
      · simp at h2
        linarith [D.L_lt, hp1.1]
      · simp at h2
        linarith [M.lt_hi]
      refine ⟨by simpa using h1, a, ha, ?_⟩
      have ex : a + D.route.phi u = p 2 := by
        simpa [bend] using congrArg (fun v : V => v 0) e0
      have e2 : u - D.route.psi (a + D.route.phi u) = c := by
        simpa [bend] using congrArg (fun v : V => v 2) e0
      by_cases hw : u ∈ Icc D.route.Za D.route.Zb
      · rw [D.route.level_eq a ha u hw, D.level_eq a ha] at e2
        linarith [hm.injective e2]
      · linarith [D.route.lt_outside a ha u hw (ex ▸ hp2), D.hi_lt_top, M.lt_hi]
  · rintro ⟨h1, a, ha, h0⟩
    obtain ⟨c1, c2⟩ := D.route.covers a ha
    obtain ⟨u, hu, eu⟩ := intermediate_value_Icc D.Za_le_Zb
      ((continuous_const (y := a)).add D.route.contDiff_phi.continuous).continuousOn
      (show p 2 ∈ Icc (a + D.route.phi D.route.Za) (a + D.route.phi D.route.Zb) from
        ⟨by linarith [hp2.1], by linarith [hp2.2]⟩)
    simp only [Pi.add_apply] at eu
    refine mem_iUnion₂.2 ⟨⟨a, D.route.L⟩, .inl (.inr ⟨a, ha, rfl⟩), u, ?_⟩
    rw [bentArcs, if_pos ⟨.inr ha, le_rfl⟩, hr, h0, h1, sub_sub_cancel, ← D.level_eq a ha,
      ← D.route.level_eq a ha u hu]
    have hk : D.route.kappa u = 1 := D.route.kappa_eq_one u fun hφ => by
      have := (D.abscissa_mem a (.inr ha)).2
      rw [hφ, add_zero] at eu
      linarith [hp2.1]
    ext i
    fin_cases i <;> simp [bend, eu, hk]

end RouteData

end Canon.Clasper
