import Canon.Other.Proofs.Lemmas.Knot.Tangle.RealisationFlattening

/-!
# What a closed diagram draws in space is drawn by the diagram

A plane framed graph in space that covers what a closed sliced diagram draws is moved by an affine
map into the cube, where its picture is a drawing of the diagram.

## Main results

* `Canon.SlicedTangle.Flattens.isDrawing`
* `Canon.SlicedTangle.exists_flattens`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.SlicedTangle

open Skein Skein.RibbonExamples RibbonGraphExamples

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The positions and depths of the branches of an elementary tangle are continuous. -/
theorem Generator.continuous_branches (l : ℝ) (g : Generator κ Coupon) (i : Fin g.numBranches) :
    Continuous (g.branches l i).pos ∧ Continuous (g.branches l i).depth := by
  have hs : Continuous swell := contDiff_swell.continuous
  have he : Continuous extremumParam :=
    (continuous_arcsin.comp (continuous_const.mul continuous_id)).div_const _
  cases g with
  | crossing a b o =>
    have hd := differentiable_overDepth.continuous
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      cases o <;> exact ⟨by simp [Generator.branches, risingBranch]; fun_prop,
        by first | exact hd | exact continuous_const⟩
  | cup a =>
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      exact ⟨by simp [Generator.branches]; fun_prop, continuous_const⟩
  | cap a =>
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      exact ⟨by simp [Generator.branches]; fun_prop, continuous_const⟩
  | @coupon s t box =>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Generator.branches, Fin.append_left, Fin.append_right, lowerLeg, upperLeg] <;>
      exact ⟨by fun_prop, continuous_const⟩

/-- The right wall is right of the middle of the coupon region. -/
lemma Generator.le_rightWall (l : ℝ) (g : Generator κ Coupon) (t : ℝ) :
    l + 7 / 8 ≤ g.rightWall l t := by
  have h0 : (0 : ℝ) ≤ g.src.length * (1 - swell t) + g.tgt.length * swell t :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (swell_le_one t)))
      (mul_nonneg (Nat.cast_nonneg _) (swell_nonneg t))
  rw [Generator.rightWall]
  linarith

/-- A point drawn in the layer of a slice is on a branch of the slice, with its colour and
direction inside. -/
theorem exists_shows_of_mem_layer {d : SlicedTangle κ Coupon [] []} {k : ℕ} {x : Slice κ Coupon}
    (hx : d.slices[k]? = some x)
    {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hq : q ∈ d.drawnStrands)
    (hz : q.2.1 2 ∈ Icc (k : ℝ) (k + 1)) :
    (∃ j, (x.leftBranch j).Shows k q) ∨
      (∃ i, (x.gen.branches x.left.length i).Shows k q) ∨ ∃ j, (x.rightBranch j).Shows k q := by
  obtain ⟨q', hq', e, hcol, hin⟩ := d.exists_point_of_mem_layer hx hq hz
  have key : ∀ b : Branch κ, (∀ t ∈ Icc b.lo b.hi, t ∈ Icc (0 : ℝ) 1) → b.Shows k q' →
      b.Shows k q := by
    rintro b hb ⟨t, ht, hp, hc, hs⟩
    refine ⟨t, ht, e ▸ hp, hcol ▸ hc, fun hi => ?_⟩
    have hlo := (hb _ ⟨le_rfl, hi.1.le.trans hi.2.le⟩).1
    have hhi := (hb _ ⟨hi.1.le.trans hi.2.le, le_rfl⟩).2
    have : q.2.1 2 = k + t := by rw [← e, hp]; simp [Branch.point]
    rw [← hin ⟨by linarith [hi.1], by linarith [hi.2]⟩]
    exact hs hi
  exact (x.drawn_cases k hq').imp (fun ⟨j, hj⟩ => ⟨j, key _ (fun _ h => h) hj⟩)
    (Or.imp (fun ⟨i, hi⟩ => ⟨i, key _ (fun _ h => (x.gen.branches_mem _ i h).1) hi⟩)
      fun ⟨j, hj⟩ => ⟨j, key _ (fun _ h => h) hj⟩)

namespace Flattens

variable {d : SlicedTangle κ Coupon [] []} {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
  {W N : ℝ} (h : Flattens d T W N)
include h

/-- The point at the position `a` in the cube. -/
private lemma position_lt {p : Space} {a : ℝ} :
    flatten W N p 0 < 2 / W * a - 1 ↔ p 0 < a := by
  have : (0 : ℝ) < 2 / W := div_pos two_pos h.width_pos
  simp [flatten_zero, mul_lt_mul_iff_of_pos_left this]

private lemma lt_position {p : Space} {a : ℝ} :
    2 / W * a - 1 < flatten W N p 0 ↔ a < p 0 := by
  have : (0 : ℝ) < 2 / W := div_pos two_pos h.width_pos
  simp [flatten_zero, mul_lt_mul_iff_of_pos_left this]

/-- A point of the picture comes from a strand or from a coupon. -/
lemma point_cases {z : Space} (hz : z ∈ (flatPicture T W N).points) :
    (∃ q ∈ d.drawnStrands, z = flatten W N q.2.1) ∨
      ∃ (k : ℕ) (x : Slice κ Coupon) (a : CouponLabel κ Coupon) (u : ℝ × ℝ),
        d.slices[k]? = some x ∧ x.gen = .coupon a.box ∧ u ∈ Icc (0 : ℝ × ℝ) 1 ∧
          z = flatten W N (couponBox k x.left.length u) := by
  rcases hz with hz | hz
  · rw [h.ribbonSet_eq] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    exact .inl ⟨q, hq, rfl⟩
  · obtain ⟨c, hc, p, rfl⟩ := mem_iUnion₂.1 hz
    rw [h.coupons_eq] at hc
    obtain ⟨q, ⟨k, x, hx, hg, hq⟩, rfl⟩ := hc
    exact .inr ⟨k, x, q.1, p, hx, hg, p.2, congrArg (flatten W N) (hq p)⟩

omit h in
/-- A coupon that meets the layer of a slice is that of the slice. -/
lemma coupon_in_layer {k : ℕ} {x : Slice κ Coupon} (hx : d.slices[k]? = some x) {m : ℕ}
    {y : Slice κ Coupon} (hy : d.slices[m]? = some y) {u : ℝ × ℝ} (hu : u ∈ Icc (0 : ℝ × ℝ) 1)
    (hz : couponBox m y.left.length u 2 ∈ Icc (k : ℝ) (k + 1)) : m = k ∧ y = x := by
  simp [couponBox] at hz
  have h0 : 0 ≤ u.2 ∧ u.2 ≤ 1 := ⟨hu.1.2, hu.2.2⟩
  have h1 : (m : ℝ) < k + 1 := by linarith [hz.2]
  have h2 : (k : ℝ) < m + 1 := by linarith [hz.1]
  obtain rfl : m = k := le_antisymm (Nat.lt_succ_iff.1 (by exact_mod_cast h1))
    (Nat.lt_succ_iff.1 (by exact_mod_cast h2))
  exact ⟨rfl, Option.some_injective _ (hy.symm.trans hx)⟩

variable {k : ℕ} {x : Slice κ Coupon} (hx : d.slices[k]? = some x)
include hx

private lemma left_isVertical :
    IsVertical ((flatPicture T W N).restrict
        {z | z 1 ∈ Icc (cubeHeight N k) (cubeHeight N (k + 1)) ∧
          z 0 < 2 / W * (x.left.length + 1 / 8) - 1})
      x.left (cubeHeight N k) (cubeHeight N (k + 1)) := by
  have hN := h.height_pos
  have hpos : ∀ j t, (x.leftBranch j).pos t < x.left.length + 1 / 8 := fun j t => by
    rw [x.leftBranch_pos]
    have : ((j : ℕ) : ℝ) + 1 ≤ x.left.length := by exact_mod_cast j.isLt
    linarith
  refine ⟨eq_empty_of_forall_notMem ?_,
    fun j y => flatten W N ((x.leftBranch j).point k (layerHeight N k y)), ?_,
    fun i j hij y _ => ?_⟩
  · rintro c ⟨hc, p, hp, hlt⟩
    rw [h.coupons_eq] at hc
    obtain ⟨q, ⟨m, y, hy, hg, hq⟩, rfl⟩ := hc
    simp only [Function.comp, hq p] at hp hlt
    obtain ⟨rfl, rfl⟩ := coupon_in_layer hx hy p.2 ((flatten_mem_Icc hN W _).1 hp)
    have := h.position_lt.1 hlt
    simp [couponBox] at this
    have h0 : (0 : ℝ) ≤ (p : ℝ × ℝ).1 := p.2.1.1
    linarith
  · have := h.isStrands (B := x.leftBranch) (k := k)
      (U := {z | z 1 ∈ Icc (cubeHeight N k) (cubeHeight N (k + 1)) ∧
          z 0 < 2 / W * (x.left.length + 1 / 8) - 1})
      (fun j => ⟨by simp [Slice.leftBranch, risingBranch]; fun_prop, continuous_const⟩)
      (fun q hq hU => ?_) (fun j t ht => ?_) (fun i i' t _ _ e => ?_)
    · convert this using 2 <;> simp [Slice.leftBranch, risingBranch]
    · obtain ⟨hy, hlt⟩ := hU
      have hz := (flatten_mem_Icc hN W _).1 hy
      have hlt := h.position_lt.1 hlt
      rcases exists_shows_of_mem_layer hx hq hz with hl | ⟨i, t, ht, e, -⟩ | ⟨j, t, ht, e, -⟩
      · exact hl
      · exfalso
        rw [e] at hlt
        simp [Branch.point] at hlt
        linarith [(x.gen.branches_mem _ i ht).2.1]
      · exfalso
        rw [e] at hlt
        simp [Branch.point, x.rightBranch_pos] at hlt
        linarith [x.gen.lt_rightWall x.left.length t, (j : ℕ).cast_nonneg (α := ℝ)]
    · obtain ⟨q, hq, e⟩ := (x.exists_drawn_point k).1 j t ht
      refine ⟨⟨(flatten_mem_Icc hN W _).2 ?_, h.position_lt.2 ?_⟩,
        q, d.mem_drawnStrands_iff_slice.2 ⟨k, x, hx, hq⟩, e⟩
      · simpa [Branch.point, Slice.leftBranch, risingBranch] using ht
      · simpa [Branch.point] using hpos j t
    · have := congrArg (fun z : Space => z 0) e
      simp [Branch.point, x.leftBranch_pos] at this
      exact Fin.ext this
  · show flatten W N ((x.leftBranch i).point k _) 0 < flatten W N ((x.leftBranch j).point k _) 0
    simp [flatten_zero, Branch.point, x.leftBranch_pos, h.width_pos]
    exact hij

private lemma right_isVertical :
    IsVertical ((flatPicture T W N).restrict
        {z | z 1 ∈ Icc (cubeHeight N k) (cubeHeight N (k + 1)) ∧
          2 / W * x.gen.rightWall x.left.length (layerHeight N k (z 1)) - 1 < z 0})
      x.right (cubeHeight N k) (cubeHeight N (k + 1)) := by
  have hN := h.height_pos
  have hh : ∀ p : Space, layerHeight N k (flatten W N p 1) = p 2 - k := fun p => by
    rw [flatten_one]; exact layerHeight_cubeHeight hN.ne' _ _
  refine ⟨eq_empty_of_forall_notMem ?_,
    fun j y => flatten W N ((x.rightBranch j).point k (layerHeight N k y)), ?_,
    fun i j hij y _ => ?_⟩
  · rintro c ⟨hc, p, hp, hlt⟩
    rw [h.coupons_eq] at hc
    obtain ⟨q, ⟨m, y, hy, hg, hq⟩, rfl⟩ := hc
    simp only [Function.comp, hq p] at hp hlt
    obtain ⟨rfl, rfl⟩ := coupon_in_layer hx hy p.2 ((flatten_mem_Icc hN W _).1 hp)
    have := h.lt_position.1 hlt
    have hb : (p : ℝ × ℝ).1 ≤ 1 := p.2.2.1
    have hw := y.gen.le_rightWall y.left.length
      (layerHeight N m (flatten W N (couponBox m y.left.length p) 1))
    have h0 : couponBox m y.left.length p 0 = y.left.length + 1 / 4 + (p : ℝ × ℝ).1 / 2 := by
      simp [couponBox]
    linarith
  · have := h.isStrands (B := x.rightBranch) (k := k)
      (U := {z | z 1 ∈ Icc (cubeHeight N k) (cubeHeight N (k + 1)) ∧
          2 / W * x.gen.rightWall x.left.length (layerHeight N k (z 1)) - 1 < z 0})
      (fun j => ⟨by
        have := contDiff_swell.continuous
        simp [Slice.rightBranch, risingBranch]; fun_prop, continuous_const⟩)
      (fun q hq hU => ?_) (fun j t ht => ?_) (fun i i' t _ _ e => ?_)
    · convert this using 2 <;> simp [Slice.rightBranch, risingBranch]
    · obtain ⟨hy, hlt⟩ := hU
      have hz := (flatten_mem_Icc hN W _).1 hy
      have hlt := h.lt_position.1 hlt
      rw [hh] at hlt
      rcases exists_shows_of_mem_layer hx hq hz with ⟨j, t, ht, e, -⟩ | ⟨i, t, ht, e, -⟩ | hr
      · exfalso
        rw [e] at hlt
        simp [Branch.point, x.leftBranch_pos] at hlt
        have : ((j : ℕ) : ℝ) + 1 ≤ x.left.length := by exact_mod_cast j.isLt
        linarith [x.gen.lt_rightWall x.left.length t]
      · exfalso
        rw [e] at hlt
        simp [Branch.point] at hlt
        linarith [(x.gen.branches_mem _ i ht).2.2.1]
      · exact hr
    · obtain ⟨q, hq, e⟩ := (x.exists_drawn_point k).2.2 j t ht
      refine ⟨⟨(flatten_mem_Icc hN W _).2 ?_, h.lt_position.2 ?_⟩,
        q, d.mem_drawnStrands_iff_slice.2 ⟨k, x, hx, hq⟩, e⟩
      · simpa [Branch.point, Slice.rightBranch, risingBranch] using ht
      · rw [hh]
        simp [Branch.point, x.rightBranch_pos]
        linarith [(j : ℕ).cast_nonneg (α := ℝ)]
    · have := congrArg (fun z : Space => z 0) e
      simp [Branch.point, x.rightBranch_pos] at this
      exact Fin.ext this
  · show flatten W N ((x.rightBranch i).point k _) 0 < flatten W N ((x.rightBranch j).point k _) 0
    simp [flatten_zero, Branch.point, x.rightBranch_pos, h.width_pos]
    exact hij

omit h hx in
/-- The part of the cube between the walls of a slice. -/
private def middle (x : Slice κ Coupon) (W N : ℝ) (k : ℕ) : Set Space :=
  {z | z 1 ∈ Icc (cubeHeight N k) (cubeHeight N (k + 1)) ∧
    2 / W * (x.left.length + 1 / 8) - 1 < z 0 ∧
    z 0 < 2 / W * x.gen.rightWall x.left.length (layerHeight N k (z 1)) - 1}

private lemma middle_isStrands :
    IsStrands ((flatPicture T W N).restrict (middle x W N k))
      (fun i => (x.gen.branches x.left.length i).orientedEnd)
      (fun i => cubeHeight N (k + (x.gen.branches x.left.length i).lo))
      (fun i => cubeHeight N (k + (x.gen.branches x.left.length i).hi))
      fun i y => flatten W N ((x.gen.branches x.left.length i).point k (layerHeight N k y)) := by
  have hN := h.height_pos
  have hh : ∀ p : Space, layerHeight N k (flatten W N p 1) = p 2 - k := fun p => by
    rw [flatten_one]; exact layerHeight_cubeHeight hN.ne' _ _
  refine h.isStrands k (x.gen.continuous_branches _) (fun q hq hU => ?_) (fun i t ht => ?_)
    fun i i' t hi hi' e =>
    (x.gen.branches_eq_of_point_eq k x.left.length (Ioo_subset_Icc_self hi) hi' e).2 hi
  · obtain ⟨hy, hlo, hhi⟩ := hU
    have hz := (flatten_mem_Icc hN W _).1 hy
    have hlo := h.lt_position.1 hlo
    have hhi := h.position_lt.1 hhi
    rw [hh] at hhi
    rcases exists_shows_of_mem_layer hx hq hz with ⟨j, t, ht, e, -⟩ | hg | ⟨j, t, ht, e, -⟩
    · exfalso
      rw [e] at hlo
      simp [Branch.point, x.leftBranch_pos] at hlo
      have : ((j : ℕ) : ℝ) + 1 ≤ x.left.length := by exact_mod_cast j.isLt
      linarith
    · exact hg
    · exfalso
      rw [e] at hhi
      simp [Branch.point, x.rightBranch_pos] at hhi
      linarith [(j : ℕ).cast_nonneg (α := ℝ)]
  · obtain ⟨q, hq, e⟩ := (x.exists_drawn_point k).2.1 i t ht
    obtain ⟨htI, hlo, hhi, -⟩ := x.gen.branches_mem _ i ht
    refine ⟨⟨(flatten_mem_Icc hN W _).2 ?_, h.lt_position.2 ?_, h.position_lt.2 ?_⟩,
      q, d.mem_drawnStrands_iff_slice.2 ⟨k, x, hx, hq⟩, e⟩
    · simpa [Branch.point] using htI
    · simp [Branch.point]; linarith
    · rw [hh]; simpa [Branch.point] using hhi

/-- The coupons between the walls of a slice. -/
private lemma middle_coupons :
    ((flatPicture T W N).restrict (middle x W N k)).coupons =
      {c | ∃ a : CouponLabel κ Coupon, x.gen = .coupon a.box ∧
        c = (fun p : Icc (0 : ℝ × ℝ) 1 => flatten W N (couponBox k x.left.length p), a)} := by
  have hN := h.height_pos
  ext c
  constructor
  · rintro ⟨hc, p, hp, -, -⟩
    rw [h.coupons_eq] at hc
    obtain ⟨q, ⟨m, y, hy, hg, hq⟩, rfl⟩ := hc
    simp only [Function.comp, hq p] at hp
    obtain ⟨rfl, rfl⟩ := coupon_in_layer hx hy p.2 ((flatten_mem_Icc hN W _).1 hp)
    exact ⟨q.1, hg, Prod.ext (funext fun p => congrArg (flatten W N) (hq p)) rfl⟩
  · rintro ⟨a, hg, rfl⟩
    refine ⟨?_, ⟨⟨(0, 0), ⟨⟨le_rfl, le_rfl⟩, ⟨zero_le_one, zero_le_one⟩⟩⟩,
      (flatten_mem_Icc hN W _).2 ?_, h.lt_position.2 ?_, h.position_lt.2 ?_⟩⟩
    · rw [h.coupons_eq]
      exact ⟨(a, fun p => couponBox k x.left.length p), ⟨k, x, hx, hg, fun p => rfl⟩, rfl⟩
    · simp [couponBox]; norm_num
    · simp [couponBox]; norm_num
    · have := x.gen.le_rightWall x.left.length (layerHeight N k
        (flatten W N (couponBox k x.left.length (0, 0)) 1))
      refine lt_of_lt_of_le ?_ this
      simp [couponBox]; norm_num

omit h hx in
/-- A family of strands is one with other names for the same ends and heights. -/
private lemma IsStrands.congr {P : SpacePicture κ Coupon} {n : ℕ} {e e' : Fin n → TangleEnd κ}
    {lo lo' hi hi' : Fin n → ℝ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : IsStrands P e lo hi γ) (he : e = e') (hl : lo = lo') (hh : hi = hi') :
    IsStrands P e' lo' hi' γ := he ▸ hl ▸ hh ▸ hγ

private lemma middle_isElementary :
    IsElementary ((flatPicture T W N).restrict (middle x W N k))
      (cubeHeight N k) (cubeHeight N (k + 1)) x.gen := by
  have hN := h.height_pos
  have hW := h.width_pos
  have hW2 : (0 : ℝ) < 2 / W := div_pos two_pos hW
  have hs := middle_isStrands h hx
  have hc := middle_coupons h hx
  obtain ⟨l, g, rt⟩ := x
  have hlh : ∀ z : ℝ, layerHeight N k (cubeHeight N (k + z)) = z := fun z => by
    rw [layerHeight_cubeHeight hN.ne', add_sub_cancel_left]
  have hrange : ∀ {lo hi y : ℝ}, y ∈ Icc (cubeHeight N (k + lo)) (cubeHeight N (k + hi)) →
      layerHeight N k y ∈ Icc lo hi := fun {lo hi y} hy => by
    rw [← cubeHeight_layerHeight hN.ne' k y] at hy
    exact ⟨by linarith [(cubeHeight_le_cubeHeight hN).1 hy.1],
      by linarith [(cubeHeight_le_cubeHeight hN).1 hy.2]⟩
  have hlow : ∀ {b y : ℝ}, y < cubeHeight N (k + b) → layerHeight N k y < b := fun {b y} hy => by
    rw [← cubeHeight_layerHeight hN.ne' k y] at hy
    linarith [(cubeHeight_lt_cubeHeight hN).1 hy]
  have hhigh : ∀ {b y : ℝ}, cubeHeight N (k + b) < y → b < layerHeight N k y := fun {b y} hy => by
    rw [← cubeHeight_layerHeight hN.ne' k y] at hy
    linarith [(cubeHeight_lt_cubeHeight hN).1 hy]
  have hcube : ∀ {a b : ℝ}, a < b → cubeHeight N (k + a) < cubeHeight N (k + b) :=
    fun hab => (cubeHeight_lt_cubeHeight hN).2 (by linarith)
  have hk0 : cubeHeight N (k : ℝ) = cubeHeight N (k + 0) := by rw [add_zero]
  cases g with
  | crossing a b o =>
    refine ⟨hc.trans (eq_empty_of_forall_notMem fun c ⟨_, e, _⟩ => by cases e), _,
      cubeHeight N (k + 1 / 2), ⟨?_, hcube (by norm_num)⟩,
      IsStrands.congr hs (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
        (funext (Fin.forall_fin_two.2 ⟨hk0.symm, hk0.symm⟩))
        (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)), fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
    · rw [hk0]; exact hcube (by norm_num)
    · have hu := hrange (lo := 0) (hi := 1 / 2) ⟨hk0 ▸ ht.1, ht.2.le⟩
      have := (swell_lt_half_iff ⟨hu.1, by linarith [hu.2]⟩).2 (hlow ht.2)
      simp [flatten_zero, Branch.point, Generator.branches, risingBranch, hW]
      linarith
    · have hu := hrange (lo := 1 / 2) (hi := 1) ⟨ht.1.le, ht.2⟩
      have := (half_lt_swell_iff ⟨by linarith [hu.1], hu.2⟩).2 (hhigh ht.1)
      simp [flatten_zero, Branch.point, Generator.branches, risingBranch, hW]
      linarith
    · simp only [flatten_zero, hlh]
      simp [Branch.point, Generator.branches, risingBranch]
      left
      rw [← one_div, swell_half]
      ring
    · simp only [hlh]
      cases o <;> simp [flatten_two, Branch.point, Generator.branches, risingBranch,
        overDepth_half, -one_div]
  | cup a =>
    refine ⟨hc.trans (eq_empty_of_forall_notMem fun c ⟨_, e, _⟩ => by cases e), _,
      cubeHeight N (k + 3 / 4), ⟨?_, hcube (by norm_num)⟩,
      IsStrands.congr hs (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
        (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
        (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)), ?_, fun t ht => ?_⟩
    · rw [hk0]; exact hcube (by norm_num)
    · simp only [hlh]
      simp [Branch.point, Generator.branches]
      norm_num [extremumParam]
      rw [show π / 2 / π = 1 / 2 by field_simp, swell_half]
      ring_nf
    · have hu := hrange (lo := 3 / 4) (hi := 1) ⟨ht.1.le, ht.2⟩
      have hy : 1 - layerHeight N k t ∈ Icc (0 : ℝ) (1 / 4) :=
        ⟨by linarith [hu.2], by linarith [hu.1]⟩
      obtain ⟨h0, h1⟩ := extremumParam_mem hy
      have := (swell_lt_half_iff ⟨h0, by linarith⟩).2
        (extremumParam_lt_half (by linarith [hhigh ht.1]))
      simp [flatten_zero, Branch.point, Generator.branches, hW]
      linarith
  | cap a =>
    refine ⟨hc.trans (eq_empty_of_forall_notMem fun c ⟨_, e, _⟩ => by cases e), _,
      cubeHeight N (k + 1 / 4), ⟨?_, hcube (by norm_num)⟩,
      IsStrands.congr hs (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
        (funext (Fin.forall_fin_two.2 ⟨hk0.symm, hk0.symm⟩))
        (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)), ?_, fun t ht => ?_⟩
    · rw [hk0]; exact hcube (by norm_num)
    · simp only [hlh]
      simp [Branch.point, Generator.branches]
      norm_num [extremumParam]
      rw [show π / 2 / π = 1 / 2 by field_simp, swell_half]
      ring_nf
    · have hy := hrange (lo := 0) (hi := 1 / 4) ⟨hk0 ▸ ht.1, ht.2.le⟩
      obtain ⟨h0, h1⟩ := extremumParam_mem hy
      have := (swell_lt_half_iff ⟨h0, by linarith⟩).2 (extremumParam_lt_half (hlow ht.2))
      simp [flatten_zero, Branch.point, Generator.branches, hW]
      linarith
  | @coupon s t box =>
    let c : Space := !₂[2 / W * (l.length + 1 / 4) - 1, cubeHeight N (k + 1 / 3), 0]
    have hc1 : c 1 = cubeHeight N (k + 1 / 3) := by simp [c]
    have hc2 : c 1 + 2 / N / 3 = cubeHeight N (k + 2 / 3) := by
      rw [hc1]; simp [cubeHeight]; ring
    have hbox : ∀ p, flatten W N (couponBox k l.length p) = flatCoupon c (1 / W) (2 / N / 3) p :=
      fun p => by
        ext i
        rw [flatCoupon_apply]
        fin_cases i <;>
          simp [c, flatten_zero, flatten_one, flatten_two, couponBox, cubeHeight] <;> ring
    refine ⟨c, 1 / W, 2 / N / 3, _, by positivity, by positivity, ?_, ?_, ?_,
      IsStrands.congr hs ?_ ?_ ?_, fun i => ?_, fun j => ?_, fun i i' hii y hy => ?_,
      fun j j' hjj y hy => ?_⟩
    · rw [hc1, hk0]; exact hcube (by norm_num)
    · rw [hc2]; exact hcube (by norm_num)
    · refine hc.trans (Set.ext fun z => ?_)
      constructor
      · rintro ⟨⟨s', t', box'⟩, e, rfl⟩
        cases e
        exact Prod.ext (funext fun p => hbox p) rfl
      · rintro rfl
        exact ⟨⟨s, t, box⟩, rfl, Prod.ext (funext fun p => (hbox p).symm) rfl⟩
    · refine funext (Fin.addCases (fun j => ?_) (fun j => ?_)) <;>
        simp [Generator.branches, lowerLeg, upperLeg]
    · refine funext (Fin.addCases (fun j => ?_) (fun j => ?_))
      · simp [Generator.branches, lowerLeg]
      · simp [Generator.branches, upperLeg, hc2]
    · refine funext (Fin.addCases (fun j => ?_) (fun j => ?_))
      · simp [Generator.branches, lowerLeg, hc1]
      · simp [Generator.branches, upperLeg]
    · simp only [hc1, hlh, ← hbox, Generator.branches, Fin.append_left, lowerLeg]
      congr 1
      simp [Branch.point, couponBox, CouponLabel.portPoint, swell]
    · simp only [hc2, hlh, ← hbox, Generator.branches, Fin.append_right, upperLeg]
      congr 1
      have e : 3 * (2 / 3 : ℝ) - 2 = 0 := by norm_num
      simp [Branch.point, couponBox, CouponLabel.portPoint, swell, e]
      ring
    · have hy' := hrange (lo := 0) (hi := 1 / 3) ⟨hk0 ▸ hy.1, hc1 ▸ hy.2⟩
      have hii' : ((i : ℕ) : ℝ) < (i' : ℕ) := by exact_mod_cast hii
      have hpos : 0 < 1 - swell (3 * layerHeight N k y) +
          swell (3 * layerHeight N k y) / (s.length + 1) / 2 := by
        rcases (swell_le_one (3 * layerHeight N k y)).eq_or_lt with e | e
        · rw [e]; simp; positivity
        · have := div_nonneg (div_nonneg (swell_nonneg (3 * layerHeight N k y))
            (by positivity : (0 : ℝ) ≤ s.length + 1)) zero_le_two
          linarith
      simp [flatten_zero, Branch.point, Generator.branches, lowerLeg, hW]
      have := mul_lt_mul_of_pos_right hii' hpos
      linear_combination this
    · have hy' := hrange (lo := 2 / 3) (hi := 1) ⟨hc2 ▸ hy.1, hy.2⟩
      have hjj' : ((j : ℕ) : ℝ) < (j' : ℕ) := by exact_mod_cast hjj
      have hpos : 0 < swell (3 * layerHeight N k y - 2) +
          (1 - swell (3 * layerHeight N k y - 2)) / (t.length + 1) / 2 := by
        rcases (swell_nonneg (3 * layerHeight N k y - 2)).eq_or_lt with e | e
        · rw [← e]; simp; positivity
        · have := div_nonneg (div_nonneg (sub_nonneg.2 (swell_le_one
            (3 * layerHeight N k y - 2))) (by positivity : (0 : ℝ) ≤ t.length + 1)) zero_le_two
          linarith
      simp [flatten_zero, Branch.point, Generator.branches, upperLeg, hW]
      have := mul_lt_mul_of_pos_right hjj' hpos
      linear_combination this

/-- In the layer of a slice the picture shows the slice. -/
theorem isSlice :
    IsSlice (flatPicture T W N) x (cubeHeight N k) (cubeHeight N (k + 1)) := by
  have hN := h.height_pos
  have hW2 : (0 : ℝ) < 2 / W := div_pos two_pos h.width_pos
  have hh : ∀ p : Space, layerHeight N k (flatten W N p 1) = p 2 - k := fun p => by
    rw [flatten_one]; exact layerHeight_cubeHeight hN.ne' _ _
  refine ⟨fun _ => 2 / W * (x.left.length + 1 / 8) - 1,
    fun y => 2 / W * x.gen.rightWall x.left.length (layerHeight N k y) - 1, continuousOn_const, ?_,
    fun y _ => ?_, fun z hz hy => ?_, left_isVertical h hx, middle_isElementary h hx,
    right_isVertical h hx⟩
  · refine (((continuous_const.mul ((x.gen.continuous_rightWall _).comp ?_)).sub
      continuous_const)).continuousOn
    unfold layerHeight
    fun_prop
  · have := x.gen.lt_rightWall x.left.length (layerHeight N k y)
    have := mul_lt_mul_of_pos_left this hW2
    linarith
  · have key : ∀ {p : Space} {a : ℝ}, p 0 ≠ a → flatten W N p 0 ≠ 2 / W * a - 1 :=
      fun hne e => by
        rw [flatten_zero] at e
        exact hne (mul_left_cancel₀ hW2.ne' (by linarith))
    rcases h.point_cases hz with ⟨q, hq, rfl⟩ | ⟨m, y, a, u, hy', hg, hu, rfl⟩
    · have hzk := (flatten_mem_Icc hN W _).1 hy
      show _ ∧ flatten W N q.2.1 0 ≠
        2 / W * x.gen.rightWall x.left.length (layerHeight N k (flatten W N q.2.1 1)) - 1
      rw [hh]
      have hR := x.gen.lt_rightWall x.left.length
      rcases exists_shows_of_mem_layer hx hq hzk with
        ⟨j, t, -, e, -⟩ | ⟨i, t, ht, e, -⟩ | ⟨j, t, -, e, -⟩ <;>
        rw [e, show (Branch.point _ (k : ℝ) t) 2 - (k : ℝ) = t by simp [Branch.point]]
      · have : ((j : ℕ) : ℝ) + 1 ≤ x.left.length := by exact_mod_cast j.isLt
        refine ⟨key ?_, key ?_⟩ <;> simp [Branch.point, x.leftBranch_pos] <;>
          linarith [hR t]
      · obtain ⟨-, h1, h2, -⟩ := x.gen.branches_mem _ i ht
        refine ⟨key ?_, key ?_⟩ <;> simp [Branch.point] <;> linarith
      · refine ⟨key ?_, key ?_⟩ <;> simp [Branch.point, x.rightBranch_pos] <;>
          linarith [hR t, (j : ℕ).cast_nonneg (α := ℝ)]
    · obtain ⟨rfl, rfl⟩ := coupon_in_layer hx hy' hu ((flatten_mem_Icc hN W _).1 hy)
      have h0 : couponBox m y.left.length u 0 = y.left.length + 1 / 4 + u.1 / 2 := by
        simp [couponBox]
      have h1 : (0 : ℝ) ≤ u.1 := hu.1.1
      have h2 : u.1 ≤ 1 := hu.2.1
      refine ⟨key ?_, key ?_⟩ <;> rw [h0]
      · intro e; linarith
      · intro e
        linarith [y.gen.le_rightWall y.left.length
          (layerHeight N m (flatten W N (couponBox m y.left.length u) 1))]

omit hx

/-- Above the last slice the picture is empty. -/
lemma isVertical_top :
    IsVertical ((flatPicture T W N).restrict {z | z 1 ∈ Icc (cubeHeight N d.slices.length) 1})
      [] (cubeHeight N d.slices.length) 1 := by
  have hN := h.height_pos
  have hno : ∀ p : Space, p 2 < d.slices.length →
      flatten W N p ∉ {z : Space | z 1 ∈ Icc (cubeHeight N d.slices.length) 1} := fun p hp hU => by
    rw [mem_ofPred_eq, flatten_one] at hU
    exact absurd ((cubeHeight_le_cubeHeight hN).1 hU.1) (not_le.2 hp)
  have hR : ((flatPicture T W N).restrict
      {z | z 1 ∈ Icc (cubeHeight N d.slices.length) 1}).ribbons = ∅ := by
    refine eq_empty_of_forall_notMem fun r hr => ?_
    obtain ⟨p, v, s, -, -, hq, hf, -⟩ := h.mem_ribbons hr.1
    exact hno p (d.height_lt_length hq) (by simpa [hf] using hr.2)
  refine ⟨eq_empty_of_forall_notMem ?_, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0,
    ?_, fun r hr => absurd hr (by rw [hR]; exact notMem_empty r)⟩, fun i => i.elim0⟩
  · rintro c ⟨hc, p, hp⟩
    rw [h.coupons_eq] at hc
    obtain ⟨q, ⟨m, y, hy, hg, hq⟩, rfl⟩ := hc
    obtain ⟨hm, -⟩ := List.getElem?_eq_some_iff.1 hy
    simp only [Function.comp, hq p] at hp
    refine hno _ ?_ hp
    have : (m : ℝ) + 1 ≤ d.slices.length := by exact_mod_cast hm
    have h2 : (p : ℝ × ℝ).2 ≤ 1 := p.2.2.2
    simp [couponBox]
    linarith
  · rw [RibbonPicture.ribbonSet, hR, image_empty]
    refine (eq_empty_of_forall_notMem fun z hz => ?_).symm
    exact (mem_iUnion.1 hz).choose.elim0

/-- From each line upwards the picture shows the rest of the word. -/
lemma isWordPicture :
    ∀ (w : List (Slice κ Coupon)) (k : ℕ) (s : List (TangleEnd κ)), k ≤ d.slices.length →
      d.slices.drop k = w → IsPath s w [] →
      IsWordPicture (flatPicture T W N) w s (cubeHeight N k) 1 := by
  have hN := h.height_pos
  intro w
  induction w with
  | nil =>
    intro k s hk hw hp
    obtain rfl : k = d.slices.length := le_antisymm hk (List.drop_eq_nil_iff.1 hw)
    obtain rfl : s = [] := hp
    exact h.isVertical_top
  | cons x w ih =>
    intro k s hk hw hp
    have hx : d.slices[k]? = some x := by
      rw [← List.head?_drop, hw]
      rfl
    obtain ⟨hk', -⟩ := List.getElem?_eq_some_iff.1 hx
    refine ⟨cubeHeight N (k + 1), ⟨(cubeHeight_lt_cubeHeight hN).2 (lt_add_one _), ?_⟩,
      h.isSlice hx, ?_⟩
    · have h1 : (k : ℝ) + 1 < N := lt_of_le_of_lt (by exact_mod_cast hk') h.length_lt
      have h2 : 2 / N * ((k : ℝ) + 1) < 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hN]
        linarith
      rw [cubeHeight]
      linarith
    · have := ih (k + 1) x.tgt hk' (by rw [← List.tail_drop, hw]; rfl) hp.2
      exact_mod_cast this

/-- A graph that covers what a closed diagram draws gives a drawing of the diagram. -/
theorem isDrawing : IsDrawing (flatPicture T W N) d := by
  have hN := h.height_pos
  refine ⟨fun z hz => ?_, ?_, h.isOfArcs⟩
  · have key : ∀ p : Space, p 0 ∈ Ioo (0 : ℝ) W → p 2 ∈ Icc (0 : ℝ) N →
        p 1 ∈ Icc (-1 : ℝ) 0 →
        |flatten W N p 0| < 1 ∧ |flatten W N p 1| ≤ 1 ∧ |flatten W N p 2| < 1 := by
      intro p h0 h2 h1
      have hW := h.width_pos
      rw [flatten_zero, flatten_one, flatten_two, abs_lt, abs_le, abs_lt]
      have a0 : 0 < 2 / W * p 0 := mul_pos (div_pos two_pos hW) h0.1
      have a1 : 2 / W * p 0 < 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hW]; linarith [h0.2]
      have b0 : 0 ≤ 2 / N * p 2 := mul_nonneg (div_pos two_pos hN).le h2.1
      have b1 : 2 / N * p 2 ≤ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hN]; linarith [h2.2]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2]
    rcases h.point_cases hz with ⟨q, hq, rfl⟩ | ⟨m, y, a, u, hy, hg, hu, rfl⟩
    · obtain ⟨k, x, hx, hqx⟩ := d.mem_drawnStrands_iff_slice.1 hq
      obtain ⟨h0, h1⟩ := x.drawn_mem k hqx
      have h2 := x.drawn_height k hqx
      exact key _ ⟨h0.1, h0.2.trans (h.width_lt k x hx)⟩
        ⟨(Nat.cast_nonneg k).trans h2.1, ((d.height_lt_length hq).trans h.length_lt).le⟩ h1
    · obtain ⟨hm, -⟩ := List.getElem?_eq_some_iff.1 hy
      have hm' : (m : ℝ) + 1 ≤ d.slices.length := by exact_mod_cast hm
      have hw : (y.left.length : ℝ) + 2 ≤ y.width := by
        have : y.left.length + 2 ≤ y.width := by simp [Slice.width, Slice.src]; omega
        exact_mod_cast this
      have := h.width_lt m y hy
      have := h.length_lt
      have u0 : (0 : ℝ) ≤ u.1 ∧ u.1 ≤ 1 := ⟨hu.1.1, hu.2.1⟩
      have u1 : (0 : ℝ) ≤ u.2 ∧ u.2 ≤ 1 := ⟨hu.1.2, hu.2.2⟩
      refine key _ ?_ ?_ ?_ <;> simp [couponBox] <;> constructor <;>
        linarith [(m : ℕ).cast_nonneg (α := ℝ), (y.left.length : ℕ).cast_nonneg (α := ℝ)]
  · have h0 : cubeHeight N (0 : ℕ) = -1 := by simp [cubeHeight]
    have := h.isWordPicture d.slices 0 [] (Nat.zero_le _) rfl d.isPath
    rwa [h0] at this

end Flattens

/-- Parameters for the affine map exist for every plane framed graph that covers what the diagram
draws. -/
theorem exists_flattens {d : SlicedTangle κ Coupon [] []}
    {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) Space} (hf : T.IsPlaneFramed)
    (hs : T.drawnStrands = d.drawnStrands) (hc : T.drawnCoupons = d.drawnCoupons) :
    ∃ W N : ℝ, Flattens d T W N := by
  refine ⟨((d.slices.map Slice.width).sum + 1 : ℕ), (d.slices.length + 1 : ℕ), hf, hs, hc,
    by exact_mod_cast Nat.lt_succ_self _, fun k x hx => ?_, by positivity⟩
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  exact_mod_cast Nat.lt_succ_of_le
    (List.single_le_sum (by simp) _ (List.mem_map_of_mem (List.getElem_mem hk)))

end Canon.SlicedTangle

end
