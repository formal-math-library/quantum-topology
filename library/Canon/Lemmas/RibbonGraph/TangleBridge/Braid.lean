/-
The tangles of the crossing of two points of ribbon diagrams.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Jets
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.Tangle.MorseWordStandard

/-!
# Diagrams without coupons as framed tangles: the crossing

The braiding of two objects of the category of ribbon diagrams is the diagram with the figure
`RibbonGraphB.Boundary.braidFigure`: the first object crosses from the half `y < 1 / 2` of the
square to the other half through the front, the second crosses the other way through the back.
For two objects with one point each, at the centre of the square and framed by the first
coordinate direction, the two world lines are explicit, and the diagram of a tangle of the
crossing reads as one box. So the tangles of the crossing have the class of the framed crossing
`FramedTangleB.crossing true (!d) (!e)`, the braiding of the one-letter words `[d]` and `[e]` in
the category of framed tangles.

* `RibbonGraphB.braidLine`: the two world lines.
* `RibbonGraphB.Boundary.mem_braidFigure_fst`: the points of the figure of the crossing.
* `RibbonGraphB.Diagram.IsTangle.isMorseWord_braid`: the word of a tangle of the crossing.
* `RibbonGraphB.Diagram.isClassOf_crossing_of_figure_eq_braidFigure`: the class of the crossing.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The world line of a point at the centre of the square in a crossing: for `ε = 1` the point
of the first factor, which passes in front, and for `ε = -1` the point of the second factor. -/
def braidLine (ε s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + ε * ((smoothStep (1 / 9) (2 / 9) s - smoothStep (7 / 9) (8 / 9) s) / 4),
    1 / 2 + ε * (smoothStep (4 / 9) (5 / 9) s / 2 - 1 / 4), s)

/-- The factor by which the blocks of a crossing shrink the first coordinate direction. -/
def braidScale (s : ℝ) : ℝ :=
  1 - (smoothStep (1 / 9) (2 / 9) s - smoothStep (7 / 9) (8 / 9) s) / 2

/-- The blocks of a crossing shrink the first coordinate direction by a positive factor. -/
theorem braidScale_pos (s : ℝ) : 0 < braidScale s := by
  have h1 := smoothStep_le_one (1 / 9) (2 / 9) s
  have h3 := smoothStep_nonneg (7 / 9) (8 / 9) s
  unfold braidScale
  linarith

/-- The world line of the centre of the first factor of a crossing. -/
theorem tube_cross_front (s : ℝ) :
    Block.tube (Block.cross Block.front Block.lHalf Block.rHalf) (1 / 2, 1 / 2, s) =
      braidLine 1 s := by
  simp only [Block.tube, Block.cross, Block.slide3, Block.front, Block.lHalf, Block.rHalf,
    Block.comp_rect, braidLine]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [Block.app_fst, Block.rect, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  · simp only [Block.app_snd, Block.rect, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring

/-- The world line of the centre of the second factor of a crossing. -/
theorem tube_cross_back (s : ℝ) :
    Block.tube (Block.cross Block.back Block.rHalf Block.lHalf) (1 / 2, 1 / 2, s) =
      braidLine (-1) s := by
  simp only [Block.tube, Block.cross, Block.slide3, Block.back, Block.lHalf, Block.rHalf,
    Block.comp_rect, braidLine]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [Block.app_fst, Block.rect, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  · simp only [Block.app_snd, Block.rect, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring

/-- The blocks of the first factor of a crossing move the first coordinate direction to a
positive multiple of itself. -/
theorem lin_cross_front (s : ℝ) :
    (Block.cross Block.front Block.lHalf Block.rHalf s).lin (1, 0) = (braidScale s, 0) := by
  simp only [Block.cross, Block.slide3, Block.front, Block.lHalf, Block.rHalf,
    Block.comp_rect, braidScale]
  refine Prod.ext ?_ ?_
  · simp only [Block.lin_fst, Block.rect, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  · simp only [Block.lin_snd, Block.rect, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring

/-- The blocks of the second factor of a crossing move the first coordinate direction to a
positive multiple of itself. -/
theorem lin_cross_back (s : ℝ) :
    (Block.cross Block.back Block.rHalf Block.lHalf s).lin (1, 0) = (braidScale s, 0) := by
  simp only [Block.cross, Block.slide3, Block.back, Block.lHalf, Block.rHalf,
    Block.comp_rect, braidScale]
  refine Prod.ext ?_ ?_
  · simp only [Block.lin_fst, Block.rect, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  · simp only [Block.lin_snd, Block.rect, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring

/-- The velocity of the world line of a point in a crossing. -/
theorem hasDerivAt_braidLine (ε s : ℝ) :
    HasDerivAt (braidLine ε)
      (ε * ((deriv (smoothStep (1 / 9) (2 / 9)) s - deriv (smoothStep (7 / 9) (8 / 9)) s) / 4),
        ε * (deriv (smoothStep (4 / 9) (5 / 9)) s / 2), 1) s := by
  have hd : ∀ a b : ℝ, HasDerivAt (smoothStep a b) (deriv (smoothStep a b) s) s := fun a b =>
    ((contDiff_smoothStep a b).differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 := ((((hd (1 / 9) (2 / 9)).sub (hd (7 / 9) (8 / 9))).div_const 4).const_mul ε).const_add
    (1 / 2)
  have h2 := ((((hd (4 / 9) (5 / 9)).div_const 2).sub_const (1 / 4)).const_mul ε).const_add
    (1 / 2)
  exact h1.prodMk (h2.prodMk (hasDerivAt_id s))

/-- The world line of a point in a crossing, in the box of tangles. -/
theorem toBox_braidLine (ε s : ℝ) :
    toBox (braidLine ε s) = (1 / 2 + ε * (smoothStep (4 / 9) (5 / 9) s / 2 - 1 / 4),
      -(ε * ((smoothStep (1 / 9) (2 / 9) s - smoothStep (7 / 9) (8 / 9) s) / 4)), s) := by
  simp [toBox, braidLine]

/-- The velocity of the world line of a point in a crossing, in the box of tangles. -/
theorem toBoxL_deriv_braidLine (ε s : ℝ) :
    toBoxL (deriv (braidLine ε) s) = (ε * (deriv (smoothStep (4 / 9) (5 / 9)) s / 2),
      -(ε * ((deriv (smoothStep (1 / 9) (2 / 9)) s - deriv (smoothStep (7 / 9) (8 / 9)) s) / 4)),
      1) := by
  rw [(hasDerivAt_braidLine ε s).deriv]
  simp

/-- The smooth step between `4 / 9` and `5 / 9` takes the value `1 / 2` only at `1 / 2`. -/
theorem eq_half_of_smoothStep_eq_half {s : ℝ} (h : smoothStep (4 / 9) (5 / 9) s = 1 / 2) :
    s = 1 / 2 := by
  have hab : (4 / 9 : ℝ) < 5 / 9 := by norm_num
  rcases le_or_gt s (4 / 9) with h1 | h1
  · rw [smoothStep_of_le hab h1] at h
    norm_num at h
  rcases le_or_gt (5 / 9) s with h2 | h2
  · rw [smoothStep_of_ge hab h2] at h
    norm_num at h
  have hmid : smoothStep (4 / 9) (5 / 9) (1 / 2) = 1 / 2 := smoothStep_half hab (by norm_num)
  exact (strictMonoOn_smoothStep hab).injOn ⟨h1.le, h2.le⟩ ⟨by norm_num, by norm_num⟩
    (h.trans hmid.symm)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the tube of an object with one point, framed by the first coordinate
direction, carried along a smooth path of blocks: the world line of the point, directed as the
point, with the first coordinate direction moved by the blocks as framing. -/
theorem Boundary.mem_tubeFigure_of_pts_eq_singleton {P : Boundary C} {p : ℝ × ℝ} {X : C}
    {d : Bool} (hP : P.pts = {(p, (1, 0), X, d)}) {Pth : ℝ → Block} (hPth : ContDiff ℝ ∞ Pth)
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ∀ s, Block.tube Pth (p.1, p.2, s) = γ s) {ν : ℝ → ℝ × ℝ}
    (hν : ∀ s, (Pth s).lin (1, 0) = ν s)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (P.tubeFigure Pth).1 ↔ ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
      z = (γ t, (x * outward d) • deriv γ t,
        y • ((ν t).1, (ν t).2, (0 : ℝ)) + w • deriv γ t, X) := by
  rw [P.mem_tubeFigure_fst hPth, hP]
  simp only [mem_singleton_iff, exists_eq_left, hγ, hν]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the figure of the crossing of two objects with one point each, at the centre
of the square and framed by the first coordinate direction: the two world lines. -/
theorem Boundary.mem_braidFigure_fst {P Q : Boundary C} {X Y : C} {d e : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hQ : Q.pts = {((1 / 2, 1 / 2), (1, 0), Y, e)})
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (Boundary.braidFigure P Q).1 ↔
      (∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
        z = (braidLine 1 t, (x * outward d) • deriv (braidLine 1) t,
          y • (braidScale t, (0 : ℝ), (0 : ℝ)) + w • deriv (braidLine 1) t, X)) ∨
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
        z = (braidLine (-1) t, (x * outward e) • deriv (braidLine (-1)) t,
          y • (braidScale t, (0 : ℝ), (0 : ℝ)) + w • deriv (braidLine (-1)) t, Y) := by
  have h1 := Boundary.mem_tubeFigure_of_pts_eq_singleton hP
    (Block.contDiff_slide3 _ _ _ _ :
      ContDiff ℝ ∞ (Block.cross Block.front Block.lHalf Block.rHalf))
    tube_cross_front lin_cross_front z
  have h2 := Boundary.mem_tubeFigure_of_pts_eq_singleton hQ
    (Block.contDiff_slide3 _ _ _ _ :
      ContDiff ℝ ∞ (Block.cross Block.back Block.rHalf Block.lHalf))
    tube_cross_back lin_cross_back z
  exact (mem_union z (P.tubeFigure _).1 (Q.tubeFigure _).1).trans (or_congr h1 h2)

namespace Diagram

variable {P Q : Boundary C} {X Y : C} {d e : Bool} {E : Diagram (P.tensor Q) (Q.tensor P)}
  {a c : ℕ} {T : FramedTangleB a c}

/-- A point of a tangle of a crossing, with its velocity, is a point of one of the two world
lines with a multiple of its velocity, negative for a point of direction `+`. -/
theorem IsTangle.exists_braidLine_of_mem_jets (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hQ : Q.pts = {((1 / 2, 1 / 2), (1, 0), Y, e)}) (hE : E.figure = Boundary.braidFigure P Q)
    (hT : E.IsTangle T) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.toTangleB.jets) :
    ∃ (ε : ℝ) (b : Bool), (ε = 1 ∧ b = d ∨ ε = -1 ∧ b = e) ∧ ∃ t ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ),
      j = (toBox (braidLine ε t), (-(k * outward b)) • toBoxL (deriv (braidLine ε) t)) := by
  obtain ⟨z, hz, rfl⟩ := hT.exists_of_mem_jets hj
  rw [hE, Boundary.mem_braidFigure_fst hP hQ] at hz
  rcases hz with ⟨t, ht, x, hx, y, -, w, rfl⟩ | ⟨t, ht, x, hx, y, -, w, rfl⟩
  · exact ⟨1, d, Or.inl ⟨rfl, rfl⟩, t, ht, x, hx, by simp only [map_smul, neg_smul]⟩
  · exact ⟨-1, e, Or.inr ⟨rfl, rfl⟩, t, ht, x, hx, by simp only [map_smul, neg_smul]⟩

/-- Every point of the two world lines of a crossing is a point of every tangle of the
crossing, with a multiple of the velocity of the world line as velocity. -/
theorem IsTangle.exists_jet_braidLine (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hQ : Q.pts = {((1 / 2, 1 / 2), (1, 0), Y, e)}) (hE : E.figure = Boundary.braidFigure P Q)
    (hT : E.IsTangle T) {ε : ℝ} {b : Bool} (h : ε = 1 ∧ b = d ∨ ε = -1 ∧ b = e) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k > (0 : ℝ), (toBox (braidLine ε t), (-(k * outward b)) • toBoxL (deriv (braidLine ε) t)) ∈
      T.toTangleB.jets := by
  have key : ∀ (U : C) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C),
      z = (braidLine ε t, (1 * outward b) • deriv (braidLine ε) t,
        (1 : ℝ) • (braidScale t, (0 : ℝ), (0 : ℝ)) + (0 : ℝ) • deriv (braidLine ε) t, U) →
      z ∈ E.figure.1 → ∃ k > (0 : ℝ),
        (toBox (braidLine ε t), (-(k * outward b)) • toBoxL (deriv (braidLine ε) t)) ∈
          T.toTangleB.jets := by
    rintro U z rfl hz
    obtain ⟨k, hk, hmem⟩ := hT.exists_jet hz
    refine ⟨k, hk, ?_⟩
    have e : k • -toBoxL ((1 * outward b) • deriv (braidLine ε) t) =
        (-(k * outward b)) • toBoxL (deriv (braidLine ε) t) := by
      rw [map_smul, one_mul, smul_neg, smul_smul, neg_smul]
    rw [← e]
    exact hmem
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine key X _ rfl ?_
    rw [hE, Boundary.mem_braidFigure_fst hP hQ]
    exact Or.inl ⟨t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩
  · refine key Y _ rfl ?_
    rw [hE, Boundary.mem_braidFigure_fst hP hQ]
    exact Or.inr ⟨t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩

/-- **The word of a crossing.** The diagram of a tangle of the crossing of two points, of
directions `d` and `e`, reads as one box: the crossing in which the strand of the first point,
which rises from left to right, passes in front. -/
theorem IsTangle.isMorseWord_braid (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hQ : Q.pts = {((1 / 2, 1 / 2), (1, 0), Y, e)}) (hE : E.figure = Boundary.braidFigure P Q)
    (hT : E.IsTangle T) :
    T.toTangleB.IsMorseWord [⟨[], .box (true, d, e), []⟩] := by
  have hab : (4 / 9 : ℝ) < 5 / 9 := by norm_num
  have h2 : smoothStep (4 / 9) (5 / 9) (1 / 2) = 1 / 2 := smoothStep_half hab (by norm_num)
  have h1 : smoothStep (1 / 9) (2 / 9) (1 / 2) = 1 :=
    smoothStep_of_ge (by norm_num) (by norm_num)
  have h3 : smoothStep (7 / 9) (8 / 9) (1 / 2) = 0 :=
    smoothStep_of_le (by norm_num) (by norm_num)
  have hm : 0 < deriv (smoothStep (4 / 9) (5 / 9)) (1 / 2) :=
    deriv_smoothStep_pos hab ⟨by norm_num, by norm_num⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨k, hk, hj⟩ := hT.exists_jet_braidLine hP hQ hE (Or.inl ⟨rfl, rfl⟩) hhalf
  obtain ⟨k', hk', hj'⟩ := hT.exists_jet_braidLine hP hQ hE (Or.inr ⟨rfl, rfl⟩) hhalf
  have hdesc := fun j hj => hT.exists_braidLine_of_mem_jets hP hQ hE (j := j) hj
  have hne : ∀ κ : ℝ, 0 < κ → ∀ b : Bool, -(κ * outward b) ≠ 0 := fun κ hκ b =>
    neg_ne_zero.2 (mul_ne_zero hκ.ne' (outward_ne_zero b))
  refine T.toTangleB.isMorseWord_singleton (x := 1 / 2) (z₀ := 1 / 2) ⟨by norm_num, ?_⟩
    ⟨by norm_num, ?_⟩ ?_ ?_ ?_
  · show (1 / 2 : ℝ) < T.width
    rw [hT.1]
    norm_num
  · show (1 / 2 : ℝ) < T.height
    rw [hT.2.1]
    norm_num
  · show T.toTangleB.IsCross (1 / 2, 1 / 2) true d e
    refine ⟨_, hj, _, hj', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [toBox_braidLine, TangleB.proj, h2]
      norm_num
    · simp only [toBox_braidLine, TangleB.proj, h2]
      norm_num
    · simp only [toBox_braidLine, h1, h3]
      norm_num
    · intro j'' hj'' hq
      obtain ⟨ε, b, hεb, t, ht, κ, hκ, rfl⟩ := hdesc j'' hj''
      simp only [toBox_braidLine, TangleB.proj, Prod.mk.injEq] at hq ⊢
      obtain ⟨-, rfl⟩ := hq
      rcases hεb with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl⟩
    · simp only [toBoxL_deriv_braidLine, Prod.smul_snd, smul_eq_mul, mul_one]
      exact hne k hk d
    · simp only [toBoxL_deriv_braidLine, Prod.smul_snd, smul_eq_mul, mul_one]
      exact hne k' hk' e
    · simp only [toBoxL_deriv_braidLine, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
      rw [mul_div_cancel_left₀ _ (hne k' hk' e), mul_div_cancel_left₀ _ (hne k hk d)]
      linarith
    · simp only [toBox_braidLine, h1, h3]
      norm_num
    · simp only [toBoxL_deriv_braidLine, Prod.smul_snd, smul_eq_mul, mul_one]
      cases d <;> simp [outward, hk, hk.le]
    · simp only [toBoxL_deriv_braidLine, Prod.smul_snd, smul_eq_mul, mul_one]
      cases e <;> simp [outward, hk', hk'.le]
  · intro j hj hz
    obtain ⟨ε, b, hεb, t, ht, κ, hκ, rfl⟩ := hdesc j hj
    simp only [toBox_braidLine] at hz ⊢
    subst hz
    rw [h2]
    ring
  · intro j hj hz
    obtain ⟨ε, b, hεb, t, ht, κ, hκ, rfl⟩ := hdesc j hj
    refine ⟨?_, ?_⟩
    · simp only [toBoxL_deriv_braidLine, Prod.smul_snd, smul_eq_mul, mul_one]
      exact hne κ hκ b
    · intro j' hj' hp
      obtain ⟨ε', b', hεb', t', ht', κ', hκ', rfl⟩ := hdesc j' hj'
      simp only [toBox_braidLine, TangleB.proj, Prod.mk.injEq] at hp hz ⊢
      obtain ⟨hx, rfl⟩ := hp
      rcases hεb with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hεb' with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨rfl, rfl, rfl⟩
      · exact absurd (eq_half_of_smoothStep_eq_half (by linarith)) hz
      · exact absurd (eq_half_of_smoothStep_eq_half (by linarith)) hz
      · exact ⟨rfl, rfl, rfl⟩

/-- A diagram with the figure of a crossing has no coupons. -/
theorem coupons_eq_zero_of_figure_eq_braidFigure {P Q : Boundary C}
    {E : Diagram (P.tensor Q) (Q.tensor P)} (hE : E.figure = Boundary.braidFigure P Q) :
    E.graph.coupons = 0 := by
  rw [coupons_eq_zero_iff_figure, hE]
  show (P.tubeFigure _).2 ∪ (Q.tubeFigure _).2 = ∅
  rw [Boundary.tubeFigure_snd, Boundary.tubeFigure_snd, union_self]

/-- **The class of a crossing.** The tangles of the crossing of two points at the centre of the
square, framed by the first coordinate direction, of directions `d` and `e`, have the class of
the framed crossing in which the strand from the lower left to the upper right end point passes
in front: the class of the braiding of the one-letter words `[d]` and `[e]` in the category of
framed tangles. -/
theorem isClassOf_crossing_of_figure_eq_braidFigure
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hQ : Q.pts = {((1 / 2, 1 / 2), (1, 0), Y, e)}) (hE : E.figure = Boundary.braidFigure P Q)
    (h0 : E.graph.coupons = 0) (hA : (P.tensor Q).IsCentred) (hB : (Q.tensor P).IsCentred) :
    (E.tangleClass h0 hA hB).IsClassOf (FramedTangleB.crossing true (!d) (!e)) := by
  have hfig : ∀ z ∈ E.figure.1, z.2.1.2.2 ≠ 0 ∧
      (z.1, z.2.1, ((1 : ℝ), (0 : ℝ), (0 : ℝ)), z.2.2.2) ∈ E.figure.1 := by
    intro z hz
    have hz' := hz
    rw [hE, Boundary.mem_braidFigure_fst hP hQ] at hz' ⊢
    have hframe : ∀ (t : ℝ) (v : ℝ × ℝ × ℝ), ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
        (braidScale t)⁻¹ • (braidScale t, (0 : ℝ), (0 : ℝ)) + (0 : ℝ) • v := by
      intro t v
      simp [(braidScale_pos t).ne']
    rcases hz' with ⟨t, ht, x, hx, y, hy, w, rfl⟩ | ⟨t, ht, x, hx, y, hy, w, rfl⟩
    · refine ⟨?_, Or.inl ⟨t, ht, x, hx, (braidScale t)⁻¹, inv_pos.2 (braidScale_pos t), 0, ?_⟩⟩
      · simp only [(hasDerivAt_braidLine 1 t).deriv, Prod.smul_snd, smul_eq_mul, mul_one]
        exact mul_ne_zero hx.ne' (outward_ne_zero d)
      · rw [← hframe]
    · refine ⟨?_, Or.inr ⟨t, ht, x, hx, (braidScale t)⁻¹, inv_pos.2 (braidScale_pos t), 0, ?_⟩⟩
      · simp only [(hasDerivAt_braidLine (-1) t).deriv, Prod.smul_snd, smul_eq_mul, mul_one]
        exact mul_ne_zero hx.ne' (outward_ne_zero e)
      · rw [← hframe]
  obtain ⟨T', -, hT'b, hT'⟩ := (E.isTangle_tangle h0 hA hB).exists_blackboard
    (fun z hz => (hfig z hz).1) (fun z hz => (hfig z hz).2)
  exact (hT'.isClassOf h0 hA hB).of_isMorseWord hT'b ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
    (by simp) (hT'.isMorseWord_braid hP hQ hE) (TangleB.isMorseWord_crossing true d e) (by simp)

end Diagram

end RibbonGraphB
