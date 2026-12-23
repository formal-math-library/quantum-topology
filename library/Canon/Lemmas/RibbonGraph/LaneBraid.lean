/-
Values of lanes that cross: the crossing of two, juxtapositions, crossings of neighbours.
-/
import Canon.Lemmas.RibbonGraph.Eval.Monoidal
import Canon.Lemmas.RibbonGraph.Lanes
import Canon.Lemmas.RibbonGraph.TangleBridge.Braid

/-!
# Lanes that cross

The crossing of two lanes has the braiding as value, the juxtaposition of two families of lanes
the tensor product of the values, and lanes of which only two neighbours cross, the first of them
in front, the braiding of two neighbouring factors.

## Main definitions and results

* `RibbonGraphB.Lanes.value_crossLanes`: the crossing of two lanes.
* `RibbonGraphB.Lanes.value_juxtapose`: juxtapositions.
* `RibbonGraphB.Lanes.permLanes`: the lanes of a permutation.
* `RibbonGraphB.Lanes.value_swap`: crossings of neighbours.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- Up to the time `1 / 9` a point of a crossing rests. -/
theorem braidLine_of_le (ε : ℝ) {s : ℝ} (hs : s ≤ 1 / 9) :
    braidLine ε s = (1 / 2, 1 / 2 - ε / 4, s) := by
  rw [braidLine, smoothStep_of_le (by norm_num) hs,
    smoothStep_of_le (by norm_num) (by linarith : s ≤ 7 / 9),
    smoothStep_of_le (by norm_num) (by linarith : s ≤ 4 / 9)]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only [] <;> ring

/-- From the time `8 / 9` on a point of a crossing rests. -/
theorem braidLine_of_ge (ε : ℝ) {s : ℝ} (hs : 8 / 9 ≤ s) :
    braidLine ε s = (1 / 2, 1 / 2 + ε / 4, s) := by
  rw [braidLine, smoothStep_of_ge (by norm_num) hs,
    smoothStep_of_ge (by norm_num) (by linarith : (2 : ℝ) / 9 ≤ s),
    smoothStep_of_ge (by norm_num) (by linarith : (5 : ℝ) / 9 ≤ s)]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only [] <;> ring

namespace Lanes

variable {k m a b : ℕ}

/-- Two lanes that cross, the first from the lower to the upper quarter of the centre line
through the front. -/
def crossLanes : Lanes 2 where
  pos i t := ((braidLine (![1, -1] i) t).1, (braidLine (![1, -1] i) t).2.1)
  contDiff_pos i := by
    have h1 := contDiff_smoothStep (1 / 9) (2 / 9)
    have h2 := contDiff_smoothStep (7 / 9) (8 / 9)
    have h3 := contDiff_smoothStep (4 / 9) (5 / 9)
    exact (contDiff_const.add (contDiff_const.mul ((h1.sub h2).div_const _))).prodMk
      (contDiff_const.add (contDiff_const.mul ((h3.div_const _).sub contDiff_const)))
  pos_mem i t := by
    have h1 := smoothStep_nonneg (1 / 9) (2 / 9) t
    have h1' := smoothStep_le_one (1 / 9) (2 / 9) t
    have h2 := smoothStep_nonneg (7 / 9) (8 / 9) t
    have h2' := smoothStep_le_one (7 / 9) (8 / 9) t
    have h3 := smoothStep_nonneg (4 / 9) (5 / 9) t
    have h3' := smoothStep_le_one (4 / 9) (5 / 9) t
    fin_cases i <;> simp only [openSquare, mem_prod, mem_Ioo, braidLine] <;> norm_num <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  pos_injective i j t h := by
    have key : ∀ ε : ℝ, braidLine ε t = braidLine (-ε) t → ε = 0 := by
      intro ε h
      by_contra hε
      simp only [braidLine, Prod.mk.injEq] at h
      obtain ⟨hx, hy, -⟩ := h
      have ht : t = 1 / 2 := eq_half_of_smoothStep_eq_half (by
        have := mul_left_cancel₀ hε (show ε * (smoothStep (4 / 9) (5 / 9) t / 2 - 1 / 4) =
          ε * 0 by linarith)
        linarith)
      subst ht
      rw [smoothStep_of_ge (by norm_num) (by norm_num : (2 / 9 : ℝ) ≤ 1 / 2),
        smoothStep_of_le (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 7 / 9)] at hx
      exact hε (by linarith)
    have h' : braidLine (![1, -1] i) t = braidLine (![1, -1] j) t :=
      Prod.ext (Prod.mk.inj h).1 (Prod.ext (Prod.mk.inj h).2 rfl)
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at h' ⊢
    · exact absurd (key 1 (by simpa using h')) (by norm_num)
    · exact absurd (key 1 (by simpa using h'.symm)) (by norm_num)
  const_near := ⟨1 / 9, by norm_num, fun i t => ⟨fun ht => by
      simp only [braidLine_of_le _ ht, braidLine_of_le _ (show (0 : ℝ) ≤ 1 / 9 by norm_num)],
    fun ht => by
      simp only [braidLine_of_ge _ (show 8 / 9 ≤ t by linarith),
        braidLine_of_ge _ (show (8 / 9 : ℝ) ≤ 1 by norm_num)]⟩⟩
  fst_zero i := by rw [braidLine_of_le _ (by norm_num)]
  fst_one i := by rw [braidLine_of_ge _ (by norm_num)]

/-- The two families of lanes side by side: the first in the lower half, the second in the
upper. -/
def juxtapose (L : Lanes a) (M : Lanes b) : Lanes (a + b) where
  pos := Fin.addCases (fun i t => Block.lHalf.app (L.pos i t))
    fun j t => Block.rHalf.app (M.pos j t)
  contDiff_pos i := by
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left, Block.lHalf, Block.app_rect]
      exact (contDiff_const.add (contDiff_const.mul (L.contDiff_pos i).fst)).prodMk
        (contDiff_const.add (contDiff_const.mul (L.contDiff_pos i).snd))
    | right j =>
      simp only [Fin.addCases_right, Block.rHalf, Block.app_rect]
      exact (contDiff_const.add (contDiff_const.mul (M.contDiff_pos j).fst)).prodMk
        (contDiff_const.add (contDiff_const.mul (M.contDiff_pos j).snd))
  pos_mem i t := by
    induction i using Fin.addCases with
    | left i =>
      have h := L.pos_mem i t
      simp only [Fin.addCases_left, Block.lHalf, Block.app_rect, openSquare, mem_prod,
        mem_Ioo] at h ⊢
      exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, by linarith [h.2.1], by linarith [h.2.2]⟩
    | right j =>
      have h := M.pos_mem j t
      simp only [Fin.addCases_right, Block.rHalf, Block.app_rect, openSquare, mem_prod,
        mem_Ioo] at h ⊢
      exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, by linarith [h.2.1], by linarith [h.2.2]⟩
  pos_injective i j t h := by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left, Block.lHalf, Block.app_rect, Prod.mk.injEq] at h
        rw [L.pos_injective i j t (Prod.ext (by linarith [h.1]) (by linarith [h.2]))]
      | right j =>
        have h1 := (L.pos_mem i t).2.2
        have h2 := (M.pos_mem j t).2.1
        simp only [Fin.addCases_left, Fin.addCases_right, Block.lHalf, Block.rHalf,
          Block.app_rect, Prod.mk.injEq] at h
        linarith [h.2]
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        have h1 := (L.pos_mem j t).2.2
        have h2 := (M.pos_mem i t).2.1
        simp only [Fin.addCases_left, Fin.addCases_right, Block.lHalf, Block.rHalf,
          Block.app_rect, Prod.mk.injEq] at h
        linarith [h.2]
      | right j =>
        simp only [Fin.addCases_right, Block.rHalf, Block.app_rect, Prod.mk.injEq] at h
        rw [M.pos_injective i j t (Prod.ext (by linarith [h.1]) (by linarith [h.2]))]
  const_near := by
    obtain ⟨δ, hδ, hL⟩ := L.const_near
    obtain ⟨δ', hδ', hM⟩ := M.const_near
    refine ⟨min δ δ', lt_min hδ hδ', fun i t => ?_⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      exact ⟨fun ht => by rw [(hL i t).1 (ht.trans (min_le_left _ _))],
        fun ht => by rw [(hL i t).2 (by linarith [min_le_left δ δ'])]⟩
    | right j =>
      simp only [Fin.addCases_right]
      exact ⟨fun ht => by rw [(hM j t).1 (ht.trans (min_le_right _ _))],
        fun ht => by rw [(hM j t).2 (by linarith [min_le_right δ δ'])]⟩
  fst_zero i := by
    induction i using Fin.addCases <;>
      simp [Block.lHalf, Block.rHalf, Block.app_rect, L.fst_zero, M.fst_zero]
  fst_one i := by
    induction i using Fin.addCases <;>
      simp [Block.lHalf, Block.rHalf, Block.app_rect, L.fst_one, M.fst_one]

/-- The lanes with their number written in another way. -/
def cast (h : a = b) (L : Lanes a) : Lanes b :=
  h ▸ L

/-- The positions of lanes with their number written in another way. -/
theorem cast_pos (h : a = b) (L : Lanes a) (i : Fin b) :
    (L.cast h).pos i = L.pos (Fin.cast h.symm i) := by
  subst h
  rfl

/-- The second coordinates of `k` evenly spaced points of the centre line. -/
def evenPos (k : ℕ) (i : Fin k) : ℝ :=
  ((i : ℝ) + 1) / ((k : ℝ) + 1)

/-- Evenly spaced points are in the square. -/
theorem evenPos_mem (k : ℕ) (i : Fin k) : evenPos k i ∈ Ioo (0 : ℝ) 1 := by
  have h : (i : ℝ) + 1 < (k : ℝ) + 1 := by
    have : ((i : ℕ) : ℝ) < (k : ℝ) := Nat.cast_lt.2 i.isLt
    linarith
  exact ⟨div_pos (by positivity) (by positivity), (div_lt_one (by positivity)).2 h⟩

/-- Evenly spaced points are listed in their order. -/
theorem strictMono_evenPos (k : ℕ) : StrictMono (evenPos k) := fun i j h => by
  unfold evenPos
  have : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 h
  gcongr

/-- Evenly spaced lanes that stay at rest. -/
def straight (k : ℕ) : Lanes k :=
  slide (evenPos k) (evenPos k) (evenPos_mem k) (evenPos_mem k) (strictMono_evenPos k).injective
    fun _ _ h => h

/-- The position of lanes at rest. -/
theorem straight_pos (k : ℕ) (i : Fin k) (t : ℝ) : (straight k).pos i t = (1 / 2, evenPos k i) :=
  Prod.ext rfl (by
    show (1 - smoothStep (1 / 3) (2 / 3) t) * evenPos k i +
      smoothStep (1 / 3) (2 / 3) t * evenPos k i = _
    ring)

/-- The depths of the lanes of a permutation: decreasing with the number of the lane. -/
def permDepth (k : ℕ) (i : Fin k) : ℝ :=
  ((k : ℝ) - i) / (4 * ((k : ℝ) + 1))

/-- The depths of the lanes of a permutation decrease. -/
theorem strictAnti_permDepth (k : ℕ) : StrictAnti (permDepth k) := fun i j h => by
  unfold permDepth
  have : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 h
  gcongr

/-- **The lanes of a permutation** `π`: the `i`-th from below goes to the place `π i`, and of two
lanes that cross the one that starts lower passes in front. -/
def permLanes (π : Equiv.Perm (Fin k)) : Lanes k where
  pos i t := (1 / 2 + midBump (1 / 6) t * permDepth k i,
    (1 - smoothStep (1 / 3) (2 / 3) t) * evenPos k i +
      smoothStep (1 / 3) (2 / 3) t * evenPos k (π i))
  contDiff_pos i := by
    have h := contDiff_smoothStep (1 / 3) (2 / 3)
    exact (contDiff_const.add (((Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const)).mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_id))).mul contDiff_const)).prodMk
      (((contDiff_const.sub h).mul contDiff_const).add (h.mul contDiff_const))
  pos_mem i t := by
    refine ⟨?_, MovingPoints.combo_mem_Ioo (evenPos_mem k i) (evenPos_mem k (π i))
      (smoothStep_nonneg _ _ _) (smoothStep_le_one _ _ _)⟩
    have hb : 0 ≤ midBump (1 / 6) t :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have hb' : midBump (1 / 6) t ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    have hik : ((i : ℕ) : ℝ) < (k : ℝ) := Nat.cast_lt.2 i.isLt
    have hd : 0 ≤ permDepth k i := div_nonneg (by linarith) (by positivity)
    have hd' : permDepth k i ≤ 1 / 4 := by
      rw [permDepth, div_le_iff₀ (by positivity)]
      linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ _)]
    constructor <;> nlinarith
  pos_injective i j t h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    by_cases hb : midBump (1 / 6) t = 0
    · refine (strictMono_evenPos k).injective ?_
      rcases mul_eq_zero.1 hb with h0 | h0
      · have ht := sub_nonpos.1 (Real.smoothTransition.zero_iff_nonpos.1 h0)
        rw [smoothStep_of_le (by norm_num) (by linarith : t ≤ 1 / 3)] at h2
        linarith
      · have ht := sub_nonpos.1 (Real.smoothTransition.zero_iff_nonpos.1 h0)
        rw [smoothStep_of_ge (by norm_num) (by linarith : (2 : ℝ) / 3 ≤ t)] at h2
        exact congrArg (evenPos k) (π.injective ((strictMono_evenPos k).injective (by linarith)))
    · exact (strictAnti_permDepth k).injective (mul_left_cancel₀ hb (add_left_cancel h1))
  const_near := by
    refine ⟨1 / 6, by norm_num, fun i t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · simp only [midBump, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht),
        Real.smoothTransition.zero_of_nonpos (show (0 : ℝ) - 1 / 6 ≤ 0 by norm_num),
        smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (show t ≤ 1 / 3 by linarith),
        smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
          (show (0 : ℝ) ≤ 1 / 3 by norm_num), zero_mul]
    · simp only [midBump, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht),
        Real.smoothTransition.zero_of_nonpos (show (1 : ℝ) - 1 / 6 - 1 ≤ 0 by norm_num),
        smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (show 2 / 3 ≤ t by linarith),
        smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
          (show (2 / 3 : ℝ) ≤ 1 by norm_num), mul_zero, zero_mul]
  fst_zero i := by
    simp [midBump, Real.smoothTransition.zero_of_nonpos]
  fst_one i := by
    simp [midBump, Real.smoothTransition.zero_of_nonpos]

/-- The start of the lanes of a permutation. -/
theorem snd_permLanes_zero (π : Equiv.Perm (Fin k)) (i : Fin k) :
    ((permLanes π).pos i 0).2 = evenPos k i := by
  show (1 - smoothStep (1 / 3) (2 / 3) 0) * _ + _ * _ = _
  rw [smoothStep_of_le (by norm_num) (by norm_num)]
  ring

/-- The end of the lanes of a permutation. -/
theorem snd_permLanes_one (π : Equiv.Perm (Fin k)) (i : Fin k) :
    ((permLanes π).pos i 1).2 = evenPos k (π i) := by
  show (1 - smoothStep (1 / 3) (2 / 3) 1) * _ + _ * _ = _
  rw [smoothStep_of_ge (by norm_num) (by norm_num)]
  ring

/-- The lanes of a permutation are layered by every rank that puts, of two lanes that are
exchanged, the one that starts lower above the other. -/
theorem layered_permLanes (π : Equiv.Perm (Fin k)) (rank : Fin k → ℝ)
    (h : ∀ i j, i < j → π j < π i → rank j < rank i) : (permLanes π).Layered rank := by
  intro t i j hy hr
  have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hr
  have hs0 := smoothStep_nonneg (1 / 3) (2 / 3) t
  have hs1 := smoothStep_le_one (1 / 3) (2 / 3) t
  change (1 - smoothStep (1 / 3) (2 / 3) t) * evenPos k i +
    smoothStep (1 / 3) (2 / 3) t * evenPos k (π i) =
    (1 - smoothStep (1 / 3) (2 / 3) t) * evenPos k j +
      smoothStep (1 / 3) (2 / 3) t * evenPos k (π j) at hy
  rcases hne.lt_or_gt with hij | hji
  · by_cases hπ : π j < π i
    · exact absurd (h i j hij hπ) hr.not_gt
    · have hπ' : π i < π j :=
        lt_of_le_of_ne (not_lt.1 hπ) fun e => hne (π.injective e)
      nlinarith [mul_nonneg hs0 (sub_nonneg.2 (strictMono_evenPos k hπ').le),
        mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 (strictMono_evenPos k hij).le),
        strictMono_evenPos k hπ', strictMono_evenPos k hij]
  · show 1 / 2 + midBump (1 / 6) t * permDepth k i < 1 / 2 + midBump (1 / 6) t * permDepth k j
    refine (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left (strictAnti_permDepth k hji) ?_)
    have hjp := strictMono_evenPos k hji
    refine mul_pos (Real.smoothTransition.pos_of_pos ?_) (Real.smoothTransition.pos_of_pos ?_)
    · by_contra ht
      rw [smoothStep_of_le (by norm_num) (by linarith : t ≤ 1 / 3)] at hy
      linarith
    · by_contra ht
      rw [smoothStep_of_ge (by norm_num) (by linarith : (2 : ℝ) / 3 ≤ t)] at hy
      have := (strictMono_evenPos k).injective (show evenPos k (π i) = evenPos k (π j) by linarith)
      exact hne (π.injective this)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

omit [RightRigidCategory V] in
/-- The first factor of a product of equal factors splits off without rebracketing. -/
theorem tensorListAppend_singleton_replicate (c : V) (k : ℕ) :
    (tensorListAppend [c] (List.replicate (k + 1) c)).hom =
      𝟙 (c ⊗ tensorList (List.replicate (k + 1) c)) := by
  rw [tensorListAppend_cons_hom]
  show (ρ_ c).inv ▷ _ ≫ (α_ c (𝟙_ V) _).hom ≫ c ◁ (λ_ _).hom ≫ 𝟙 _ = _
  simp

variable [BraidedCategory V]

/-- The braiding of two neighbours among `k` equal factors. -/
def neighbourHom (c : V) : ∀ (k : ℕ) (_ : Fin (k - 1)),
    tensorList (List.replicate k c) ⟶ tensorList (List.replicate k c)
  | 0, i => i.elim0
  | 1, i => i.elim0
  | j + 2, i => Fin.cases
      ((tensorListAppend [c, c] (List.replicate j c)).inv ≫
        (β_ c c).hom ▷ tensorList (List.replicate j c) ≫
          (tensorListAppend [c, c] (List.replicate j c)).hom)
      (fun l => c ◁ neighbourHom c (j + 1) l) i

variable [Preadditive V] [MonoidalPreadditive V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) (c : V)

/-- The value does not depend on the way the number of lanes is written. -/
theorem value_cast (h : a = b) (L : Lanes a) :
    (L.cast h).value hθ c =
      eqToHom (by rw [h]) ≫ L.value hθ c ≫ eqToHom (by rw [h]) := by
  subst h
  simp [cast]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The tensorator between objects with given lists of factors. -/
theorem evalObjTensor_hom_eq {A B : Boundary V} {l l' : List V}
    (hA : A.pointList.map Boundary.ptObj = l) (hB : B.pointList.map Boundary.ptObj = l') :
    (Boundary.evalObjTensor A B).hom =
      (eqToHom (congrArg tensorList hA) ⊗ₘ eqToHom (congrArg tensorList hB)) ≫
        (tensorListAppend l l').hom ≫
          eqToHom (show tensorList (l ++ l') = (A.tensor B).evalObj by
            rw [Boundary.evalObj_tensor, hA, hB]) := by
  subst hA hB
  simp [Boundary.evalObjTensor_hom]

omit [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V] [Preadditive V]
  [MonoidalPreadditive V] in
/-- Two coloured lanes that cross sweep out the figure of the braiding of two points. -/
theorem figure_crossLanes {P Q : Boundary V} {X Y : V} {d e : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) (hQ : Q.pts = {((1 / 2, 1 / 2), (1, 0), Y, e)}) :
    (crossLanes.tracks ![X, Y] ![d, e]).figure = Boundary.braidFigure P Q := by
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · rw [Boundary.mem_braidFigure_fst hP hQ]
    have hc : ∀ i, (crossLanes.tracks ![X, Y] ![d, e]).curve i = braidLine (![1, -1] i) :=
      fun i => funext fun s => rfl
    have hn : ∀ (t : ℝ) (x : ℝ), x • (braidScale t, (0 : ℝ), (0 : ℝ)) =
        (x * braidScale t) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := fun t x => by simp
    simp only [MovingPoints.figure, mem_ofPred_eq, ← MovingPoints.deriv_curve, hc, hn]
    constructor
    · rintro ⟨i, s, hs, x, hx, y, hy, w, rfl⟩
      have hb := braidScale_pos s
      fin_cases i
      · exact Or.inl ⟨s, hs, x, hx, y / braidScale s, div_pos hy hb, w, by
          simp [div_mul_cancel₀ _ hb.ne', MovingPoints.normal, tracks]⟩
      · exact Or.inr ⟨s, hs, x, hx, y / braidScale s, div_pos hy hb, w, by
          simp [div_mul_cancel₀ _ hb.ne', MovingPoints.normal, tracks]⟩
    · rintro (⟨s, hs, x, hx, y, hy, w, rfl⟩ | ⟨s, hs, x, hx, y, hy, w, rfl⟩)
      · exact ⟨0, s, hs, x, hx, y * braidScale s, mul_pos hy (braidScale_pos s), w, by
          simp [MovingPoints.normal, tracks]⟩
      · exact ⟨1, s, hs, x, hx, y * braidScale s, mul_pos hy (braidScale_pos s), w, by
          simp [MovingPoints.normal, tracks]⟩
  · show (∅ : Set _) = (P.tubeFigure _).2 ∪ (Q.tubeFigure _).2
    rw [Boundary.tubeFigure_snd, Boundary.tubeFigure_snd, union_self]

include hθ in
/-- **Two coloured lanes that cross** have the braiding as value. -/
theorem presentedVal_crossLanes {P Q : Boundary V} {X Y : V} {d e : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) (hQ : Q.pts = {((1 / 2, 1 / 2), (1, 0), Y, e)})
    (hA : (P.tensor Q).IsCentred) (hB : (Q.tensor P).IsCentred)
    (E : Diagram (P.tensor Q) (Q.tensor P))
    (hE : E.figure = (crossLanes.tracks ![X, Y] ![d, e]).figure) :
    E.presentedVal hθ hA hB = (Boundary.evalObjTensor P Q).inv ≫
      (β_ P.evalObj Q.evalObj).hom ≫ (Boundary.evalObjTensor Q P).hom :=
  (isCentredEvaluation_presentedVal hθ).braid P Q X Y d e hP hQ hA hB E
    (hE.trans (figure_crossLanes hP hQ))

/-- **The crossing of two lanes** has the braiding as value. -/
theorem value_crossLanes : crossLanes.value hθ c = (β_ c c).hom := by
  let P : Boundary V := Boundary.point (1 / 2, 1 / 2) ⟨⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num⟩ c true
  have hP : P.pts = {((1 / 2, 1 / 2), (1, 0), c, true)} := rfl
  have hPc : P.IsCentred := Boundary.isCentred_of_pts_eq_singleton hP
  have hPl : P.pointList.map Boundary.ptObj = [c] := by
    rw [Boundary.pointList_of_pts_eq_singleton hP]
    rfl
  have hend : ∀ (t : ℝ) (e : Fin 2 ≃ Fin 2), (∀ i, crossLanes.pos (e i) t =
      ((1 : ℝ) / 2, ![1 / 4, 3 / 4] i)) →
      (P.tensor P).pts = ((crossLanes.points c).boundary t).pts := by
    intro t e he
    have hr : ((crossLanes.points c).boundary t).pts =
        range fun i => (crossLanes.pos (e i) t, ((1 : ℝ), (0 : ℝ)), c, true) :=
      (e.surjective.range_comp fun i => (crossLanes.pos i t, ((1 : ℝ), (0 : ℝ)), c, true)).symm
    rw [hr]
    simp only [he]
    ext z
    simp only [Boundary.tensor, hP, image_singleton, mem_union, mem_singleton_iff, mem_range,
      Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect, Block.lin_rect, Fin.exists_fin_two]
    norm_num [eq_comm]
  have h0 := hend 0 (Equiv.refl _) fun i => by
    simp only [crossLanes, braidLine_of_le _ (show (0 : ℝ) ≤ 1 / 9 by norm_num)]
    fin_cases i <;> norm_num
  have h1 := hend 1 (Equiv.swap 0 1) fun i => by
    simp only [crossLanes, braidLine_of_ge _ (show (8 / 9 : ℝ) ≤ 1 by norm_num)]
    fin_cases i <;> norm_num
  obtain ⟨E, hE⟩ := (crossLanes.points c).exists_diagram (P.tensor P) (P.tensor P) h0 h1
  have hfig : E.figure = (crossLanes.tracks ![c, c] ![true, true]).figure :=
    hE.trans (congrArg MovingPoints.figure (by
      rw [show (![c, c] : Fin 2 → V) = fun _ => c from funext fun i => by fin_cases i <;> rfl,
        show (![true, true] : Fin 2 → Bool) = fun _ => true from
          funext fun i => by fin_cases i <;> rfl]))
  have hv := presentedVal_crossLanes hθ hP hP (hPc.tensor hPc) (hPc.tensor hPc) E hfig
  rw [crossLanes.presentedVal_eq hθ c _ _ h0 h1 hE] at hv
  have hβ : ∀ {Q : V} (hQ : Q = c), (β_ Q Q).hom =
      (eqToHom hQ ⊗ₘ eqToHom hQ) ≫ (β_ c c).hom ≫ (eqToHom hQ.symm ⊗ₘ eqToHom hQ.symm) := by
    rintro Q rfl
    simp
  have happ : (tensorListAppend [c] [c]).hom = 𝟙 (c ⊗ c) :=
    tensorListAppend_singleton_replicate c 0
  have hQ : P.evalObj = c := congrArg tensorList hPl
  have hμ : Boundary.evalObjTensor P P = (eqToIso hQ ⊗ᵢ eqToIso hQ) ≪≫
      eqToIso (show tensorList (List.replicate 2 c) = (P.tensor P).evalObj from
        (evalObj_eq c h0).symm) := Iso.ext (by
    rw [evalObjTensor_hom_eq hPl hPl, happ]
    erw [Category.id_comp]
    rfl)
  rw [hμ, hβ hQ] at hv
  have key : ∀ {X T W : V} (f g : T ⟶ T) (e0 e1 : X = T) (Q : W ≅ T),
      eqToHom e0 ≫ f ≫ eqToHom e1.symm = (Q ≪≫ eqToIso e0.symm).inv ≫
        (Q.hom ≫ g ≫ Q.inv) ≫ (Q ≪≫ eqToIso e0.symm).hom → f = g := by
    intro X T W f g e0 e1 Q h
    subst e0
    simpa using h
  exact key (crossLanes.value hθ c) _ (evalObj_eq c h0) (evalObj_eq c h1)
    (eqToIso hQ ⊗ᵢ eqToIso hQ) hv

omit [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V] [Preadditive V]
  [MonoidalPreadditive V] in
/-- Coloured lanes side by side sweep out the figure of the juxtaposition. -/
theorem figure_juxtapose (L : Lanes a) (M : Lanes b) (col : Fin (a + b) → V)
    (dir : Fin (a + b) → Bool) :
    ((L.juxtapose M).tracks col dir).figure =
      (L.tracks (fun i => col (Fin.castAdd b i)) fun i => dir (Fin.castAdd b i)).figure.map
          (Block.tube fun _ => Block.lHalf) ⊔
        (M.tracks (fun j => col (Fin.natAdd a j)) fun j => dir (Fin.natAdd a j)).figure.map
          (Block.tube fun _ => Block.rHalf) := by
  rw [MovingPoints.figure_eq_iSup_curveFigure, MovingPoints.figure_eq_iSup_curveFigure,
    MovingPoints.figure_eq_iSup_curveFigure, Figure.map_iSup, Figure.map_iSup,
    ← finSumFinEquiv.iSup_comp, iSup_sum]
  congr 1 <;> refine iSup_congr fun i => ?_
  · rw [curveFigure, curveFigure, curveFigureOn_map_tube_const _
      (((L.tracks _ _).contDiff_curve i).differentiable (by simp))]
    congr 1 <;> funext s <;>
      simp [juxtapose, tracks, MovingPoints.curve, MovingPoints.normal, Block.tube,
        Block.lHalf, Block.app_rect, Block.lin_rect]
  · rw [curveFigure, curveFigure, curveFigureOn_map_tube_const _
      (((M.tracks _ _).contDiff_curve i).differentiable (by simp))]
    congr 1 <;> funext s <;>
      simp [juxtapose, tracks, MovingPoints.curve, MovingPoints.normal, Block.tube,
        Block.rHalf, Block.app_rect, Block.lin_rect]

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  IsCentredEvaluation.functorBraided

open Functor.LaxMonoidal in
/-- **Lanes side by side** have the tensor product of the values as value. -/
theorem value_juxtapose (L : Lanes a) (M : Lanes b) :
    (L.juxtapose M).value hθ c =
      eqToHom (congrArg tensorList List.replicate_append_replicate.symm) ≫
        (tensorListAppend (List.replicate a c) (List.replicate b c)).inv ≫
          (L.value hθ c ⊗ₘ M.value hθ c) ≫
            (tensorListAppend (List.replicate a c) (List.replicate b c)).hom ≫
              eqToHom (congrArg tensorList List.replicate_append_replicate) := by
  have : MonoidalLinear ℤ V :=
    ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
  have hev := isCentredEvaluation_presentedVal hθ
  set N := L.juxtapose M
  have hb : ∀ t, (((L.points c).boundary t).tensor ((M.points c).boundary t)).pts =
      ((N.points c).boundary t).pts := fun t => by
    ext z
    simp only [Boundary.tensor, MovingPoints.boundary, points, tracks, mem_union, mem_image, mem_range]
    constructor
    · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
      · exact ⟨Fin.castAdd b i, by
          simp [N, juxtapose, Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]⟩
      · exact ⟨Fin.natAdd a j, by
          simp [N, juxtapose, Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect]⟩
    · rintro ⟨l, rfl⟩
      induction l using Fin.addCases with
      | left i => exact Or.inl ⟨_, ⟨i, rfl⟩, by
          simp [N, juxtapose, Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]⟩
      | right j => exact Or.inr ⟨_, ⟨j, rfl⟩, by
          simp [N, juxtapose, Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect]⟩
  obtain ⟨H, hH⟩ := (N.points c).exists_diagram _ _ (hb 0) (hb 1)
  have hT : (L.points c).diagram.IsTensor (M.points c).diagram H := by
    show H.figure = _
    rw [hH, MovingPoints.figure_diagram, MovingPoints.figure_diagram]
    exact figure_juxtapose L M _ _
  let A₁ : (RibbonCat.centred ℤ V).FullSubcategory := ⟨_, L.isCentred_zero c⟩
  let B₁ : (RibbonCat.centred ℤ V).FullSubcategory := ⟨_, L.isCentred_one c⟩
  let A₂ : (RibbonCat.centred ℤ V).FullSubcategory := ⟨_, M.isCentred_zero c⟩
  let B₂ : (RibbonCat.centred ℤ V).FullSubcategory := ⟨_, M.isCentred_one c⟩
  let x : A₁ ⟶ B₁ := ObjectProperty.homMk ((L.points c).diagram.toHom ℤ)
  let y : A₂ ⟶ B₂ := ObjectProperty.homMk ((M.points c).diagram.toHom ℤ)
  have h := μ_natural (hev.functor ℤ) x y
  have hx : (hev.functor ℤ).map x = (L.points c).diagram.presentedVal hθ (L.isCentred_zero c)
      (L.isCentred_one c) := hev.evalHom_toHom ℤ _ _ _
  have hy : (hev.functor ℤ).map y = (M.points c).diagram.presentedVal hθ (M.isCentred_zero c)
      (M.isCentred_one c) := hev.evalHom_toHom ℤ _ _ _
  have hxy : (hev.functor ℤ).map (x ⊗ₘ y) = H.presentedVal hθ
      ((L.isCentred_zero c).tensor (M.isCentred_zero c))
      ((L.isCentred_one c).tensor (M.isCentred_one c)) :=
    (congrArg (hev.evalHom ℤ _ _) (RibbonCat.tensorHom_toHom ℤ hT)).trans
      (hev.evalHom_toHom ℤ _ _ H)
  rw [hx, hy, hxy, N.presentedVal_eq hθ c _ _ (hb 0) (hb 1) hH,
    L.presentedVal_eq hθ c _ _ rfl rfl (L.points c).figure_diagram,
    M.presentedVal_eq hθ c _ _ rfl rfl (M.points c).figure_diagram] at h
  have key : ∀ {P₁ P₂ Q₁ Q₂ T₁ T₂ W W' X Y : V} (f : T₁ ⟶ T₁) (g : T₂ ⟶ T₂) (n : W' ⟶ W')
      (app : T₁ ⊗ T₂ ≅ W) (eW : W = W') (e₁ : P₁ = T₁) (e₂ : P₂ = T₂) (e₃ : Q₁ = T₁)
      (e₄ : Q₂ = T₂) (eX : X = W') (eY : Y = W') (eX' : W = X) (eY' : W = Y),
      ((eqToHom e₁ ≫ f ≫ eqToHom e₃.symm) ⊗ₘ (eqToHom e₂ ≫ g ≫ eqToHom e₄.symm)) ≫
          ((eqToHom e₃ ⊗ₘ eqToHom e₄) ≫ app.hom ≫ eqToHom eY') =
        ((eqToHom e₁ ⊗ₘ eqToHom e₂) ≫ app.hom ≫ eqToHom eX') ≫
          (eqToHom eX ≫ n ≫ eqToHom eY.symm) →
      n = eqToHom eW.symm ≫ app.inv ≫ (f ⊗ₘ g) ≫ app.hom ≫ eqToHom eW := by
    intro P₁ P₂ Q₁ Q₂ T₁ T₂ W W' X Y f g n app eW e₁ e₂ e₃ e₄ eX eY eX' eY' h
    subst e₁ e₂ e₃ e₄ eX' eY' eW
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp, id_tensorHom_id] at h ⊢
    exact (Iso.eq_inv_comp app).2 h.symm
  have hμA := evalObjTensor_hom_eq (L.map_ptObj_pointList c 0) (M.map_ptObj_pointList c 0)
  have hμB := evalObjTensor_hom_eq (L.map_ptObj_pointList c 1) (M.map_ptObj_pointList c 1)
  have eW : tensorList (List.replicate a c ++ List.replicate b c) =
      tensorList (List.replicate (a + b) c) :=
    congrArg tensorList List.replicate_append_replicate
  refine key (L.value hθ c) (M.value hθ c) (N.value hθ c)
    (tensorListAppend (List.replicate a c) (List.replicate b c)) eW (L.evalObj_boundary c 0)
    (M.evalObj_boundary c 0) (L.evalObj_boundary c 1) (M.evalObj_boundary c 1)
    (evalObj_eq c (hb 0)) (evalObj_eq c (hb 1)) (eW.trans (evalObj_eq c (hb 0)).symm)
    (eW.trans (evalObj_eq c (hb 1)).symm) ?_
  rw [← hμA, ← hμB]
  exact h

/-- Layered lanes that increase at the bottom and, numbered through a permutation `σ`, at the top
have the same value. -/
theorem value_eq_of_perm (L M : Lanes k) {rank : Fin k → ℝ}
    (hrank : Function.Injective rank) (hL : L.Layered rank) (hM : M.Layered rank)
    (σ : Equiv.Perm (Fin k)) (hL0 : StrictMono fun p => (L.pos p 0).2)
    (hM0 : StrictMono fun p => (M.pos p 0).2) (hL1 : StrictMono fun p => (L.pos (σ p) 1).2)
    (hM1 : StrictMono fun p => (M.pos (σ p) 1).2) : L.value hθ c = M.value hθ c :=
  value_eq_of_layered hθ c L M hrank hL hM (fun _ _ h => hL0 (hM0.lt_iff_lt.1 h)) fun p q h => by
    obtain ⟨p, rfl⟩ := σ.surjective p
    obtain ⟨q, rfl⟩ := σ.surjective q
    exact hM1 (hL1.lt_iff_lt.1 h)

/-- Lanes at rest have the identity as value. -/
theorem value_straight (k : ℕ) : (straight k).value hθ c = 𝟙 _ :=
  value_slide hθ c _ _ _ _

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V]
  [Preadditive V] [MonoidalPreadditive V] in
/-- Lanes side by side are layered when both families are. -/
theorem layered_juxtapose {L : Lanes a} {M : Lanes b} {rank : Fin (a + b) → ℝ}
    (hL : L.Layered fun i => rank (Fin.castAdd b i))
    (hM : M.Layered fun j => rank (Fin.natAdd a j)) : (L.juxtapose M).Layered rank := by
  intro t i j hy hr
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [juxtapose, Fin.addCases_left, Block.lHalf, Block.app_rect] at hy ⊢
      linarith [hL t i j (by linarith) hr]
    | right j =>
      simp only [juxtapose, Fin.addCases_left, Fin.addCases_right, Block.lHalf, Block.rHalf,
        Block.app_rect] at hy
      linarith [(L.pos_mem i t).2.2, (M.pos_mem j t).2.1]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [juxtapose, Fin.addCases_left, Fin.addCases_right, Block.lHalf, Block.rHalf,
        Block.app_rect] at hy
      linarith [(L.pos_mem j t).2.2, (M.pos_mem i t).2.1]
    | right j =>
      simp only [juxtapose, Fin.addCases_right, Block.rHalf, Block.app_rect] at hy ⊢
      linarith [hM t i j (by linarith) hr]

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V]
  [Preadditive V] [MonoidalPreadditive V] in
/-- The crossing of two lanes is layered by every rank that is higher for the first lane. -/
theorem layered_crossLanes {rank : Fin 2 → ℝ} (h : rank 1 < rank 0) :
    crossLanes.Layered rank := by
  have hh : ∀ ε : ℝ, (braidLine ε (1 / 2)).1 = 1 / 2 + ε / 4 := fun ε => by
    simp only [braidLine]
    rw [smoothStep_of_ge (by norm_num) (by norm_num : (2 / 9 : ℝ) ≤ 1 / 2),
      smoothStep_of_le (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 7 / 9)]
    ring
  intro t i j hy hr
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hy hr ⊢
  · exact absurd hr (lt_irrefl _)
  · exact absurd h hr.not_gt
  · simp [crossLanes, braidLine] at hy
    obtain rfl : t = 1 / 2 := eq_half_of_smoothStep_eq_half (by norm_num at hy ⊢; linarith)
    simp only [crossLanes, hh]
    norm_num
  · exact absurd hr (lt_irrefl _)

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V]
  [Preadditive V] [MonoidalPreadditive V] in
/-- The position of the first of lanes side by side, the first family having one lane. -/
theorem juxtapose_straight_pos_zero (M : Lanes b) (h : 1 + b = b + 1) (t : ℝ) :
    (((straight 1).juxtapose M).cast h).pos 0 t =
      Block.lHalf.app ((straight 1).pos 0 t) := by
  rw [cast_pos, show Fin.cast h.symm 0 = Fin.castAdd b (0 : Fin 1) from Fin.ext rfl]
  simp [juxtapose]

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V]
  [Preadditive V] [MonoidalPreadditive V] in
/-- The position of a further lane of lanes side by side, the first family having one lane. -/
theorem juxtapose_straight_pos_succ (M : Lanes b) (h : 1 + b = b + 1) (q : Fin b) (t : ℝ) :
    (((straight 1).juxtapose M).cast h).pos q.succ t = Block.rHalf.app (M.pos q t) := by
  rw [cast_pos, show Fin.cast h.symm q.succ = Fin.natAdd 1 q from
    Fin.ext (by simp [Nat.add_comm])]
  simp [juxtapose]

/-- **Crossings of neighbours.** Lanes in the order of their numbers at the bottom, with only the
neighbours `i` and `i + 1` exchanged at the top, layered by a rank that is higher for `i` than
for `i + 1`, have the braiding of the two neighbouring factors as value. -/
theorem value_swap : ∀ (k : ℕ) (L : Lanes k) (i : Fin (k - 1)) (rank : Fin k → ℝ),
    Function.Injective rank → rank ⟨i + 1, by omega⟩ < rank ⟨i, by omega⟩ → L.Layered rank →
    StrictMono (fun p => (L.pos p 0).2) →
    StrictMono (fun p => (L.pos (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ p) 1).2) →
    L.value hθ c = neighbourHom c k i
  | 0, _, i, _, _, _, _, _, _ => i.elim0
  | 1, _, i, _, _, _, _, _, _ => i.elim0
  | j + 2, L, i, rank, hinj, hr, hL, hL0, hL1 => by
    induction i using Fin.cases with
    | zero =>
      have e : 2 + j = j + 2 := Nat.add_comm 2 j
      set M := (crossLanes.juxtapose (straight j)).cast e
      have hM : M.value hθ c = neighbourHom c (j + 2) (0 : Fin (j + 1)) := by
        rw [value_cast, value_juxtapose, value_crossLanes, value_straight]
        erw [tensorHom_id]
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans,
          eqToHom_trans_assoc]
        show _ = (tensorListAppend [c, c] (List.replicate j c)).inv ≫
          (β_ c c).hom ▷ tensorList (List.replicate j c) ≫
            (tensorListAppend [c, c] (List.replicate j c)).hom
        erw [Category.id_comp, Category.comp_id]
        rfl
      have hy : ∀ p, (M.pos p 0).2 = if h : p.val < 2 then ((p.val : ℝ) * 2 + 1) / 8 else
          1 / 2 + evenPos j ⟨p.val - 2, by have := p.isLt; omega⟩ / 2 := by
        intro p
        rw [cast_pos]
        generalize hp : Fin.cast e.symm p = p'
        have hpv : p.val = p'.val := by rw [← hp]; rfl
        induction p' using Fin.addCases with
        | left q =>
          simp only [Fin.val_castAdd] at hpv
          simp only [juxtapose, Fin.addCases_left, Block.lHalf, Block.app_rect, crossLanes,
            braidLine_of_le _ (show (0 : ℝ) ≤ 1 / 9 by norm_num)]
          rw [dif_pos (by omega), hpv]
          fin_cases q <;> norm_num
        | right q =>
          simp only [Fin.val_natAdd] at hpv
          simp only [juxtapose, Fin.addCases_right, Block.rHalf, Block.app_rect, straight_pos]
          rw [dif_neg (by omega), show (⟨p.val - 2, _⟩ : Fin j) = q from
            Fin.ext (by simp only; omega)]
          ring
      have hy' : ∀ p, (M.pos (Equiv.swap 0 1 p) 1).2 = (M.pos p 0).2 := by
        intro p
        rw [cast_pos, cast_pos]
        generalize hp : Fin.cast e.symm p = p'
        have hp2 : p = Fin.cast e p' := by rw [← hp]; rfl
        induction p' using Fin.addCases with
        | left q =>
          fin_cases q
          · rw [hp2, show Equiv.swap (0 : Fin (j + 2)) 1 (Fin.cast e (Fin.castAdd j ⟨0, _⟩)) =
              Fin.cast e (Fin.castAdd j 1) by
              rw [show Fin.cast e (Fin.castAdd j (⟨0, _⟩ : Fin 2)) = 0 from Fin.ext rfl,
                Equiv.swap_apply_left]
              exact Fin.ext rfl]
            simp [juxtapose, Block.lHalf, Block.app_rect, crossLanes,
              braidLine_of_le _ (show (0 : ℝ) ≤ 1 / 9 by norm_num),
              braidLine_of_ge _ (show (8 / 9 : ℝ) ≤ 1 by norm_num)]
            norm_num
          · rw [hp2, show Equiv.swap (0 : Fin (j + 2)) 1 (Fin.cast e (Fin.castAdd j ⟨1, _⟩)) =
              Fin.cast e (Fin.castAdd j 0) by
              rw [show Fin.cast e (Fin.castAdd j (⟨1, _⟩ : Fin 2)) = 1 from Fin.ext rfl,
                Equiv.swap_apply_right]
              exact Fin.ext rfl]
            simp [juxtapose, Block.lHalf, Block.app_rect, crossLanes,
              braidLine_of_le _ (show (0 : ℝ) ≤ 1 / 9 by norm_num),
              braidLine_of_ge _ (show (8 / 9 : ℝ) ≤ 1 by norm_num)]
            norm_num
        | right q =>
          rw [hp2, Equiv.swap_apply_of_ne_of_ne
            (fun h => by simpa [Fin.ext_iff] using congrArg Fin.val h)
            (fun h => by simpa [Fin.ext_iff] using congrArg Fin.val h)]
          simp [juxtapose, straight_pos]
      have hmono : StrictMono fun p => (M.pos p 0).2 := by
        intro p q hpq
        have hpq' : p.val < q.val := hpq
        simp only [hy]
        split_ifs <;> try omega
        · have : (p.val : ℝ) < (q.val : ℝ) := Nat.cast_lt.2 hpq'
          linarith
        · have hq := (evenPos_mem j ⟨q.val - 2, by omega⟩).1
          have : (p.val : ℝ) ≤ 1 := by exact_mod_cast (by omega : p.val ≤ 1)
          linarith
        · have : evenPos j ⟨p.val - 2, by omega⟩ < evenPos j ⟨q.val - 2, by omega⟩ :=
            strictMono_evenPos j (Fin.mk_lt_mk.2 (by omega))
          linarith
      rw [← hM]
      refine value_eq_of_perm hθ c L M hinj hL ?_ (Equiv.swap 0 1) hL0 hmono hL1
        (by simpa only [hy'] using hmono)
      intro t p q
      simp only [M, cast_pos]
      have hlay : (crossLanes.juxtapose (straight j)).Layered fun p => rank (Fin.cast e p) :=
        layered_juxtapose (layered_crossLanes hr) (layered_slide _ _ _ _ _)
      exact hlay t (Fin.cast e.symm p) (Fin.cast e.symm q)
    | succ i =>
      have e : 1 + (j + 1) = j + 1 + 1 := Nat.add_comm 1 (j + 1)
      set σ : Equiv.Perm (Fin (j + 1)) :=
        Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩
      set S := permLanes σ
      set M := ((straight 1).juxtapose S).cast e
      have hab : ∀ p q : Fin (j + 1), p < q → σ q < σ p →
          (p : ℕ) = i ∧ (q : ℕ) = i + 1 := by
        intro p q hpq h
        simp only [σ, Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff] at hpq h
        split_ifs at h <;> (try simp only at *) <;> omega
      have hlayS : S.Layered fun p => rank p.succ := layered_permLanes σ _ fun p q hpq h => by
        obtain ⟨h1, h2⟩ := hab p q hpq h
        convert hr using 2 <;> exact Fin.ext (by simp [h1, h2, Fin.val_succ])
      have hS0 : StrictMono fun p => (S.pos p 0).2 := fun p q h => by
        simpa only [S, snd_permLanes_zero] using strictMono_evenPos _ h
      have hS1 : StrictMono fun p => (S.pos (σ p) 1).2 := fun p q h => by
        simp only [S, snd_permLanes_one, σ, Equiv.swap_apply_self]
        exact strictMono_evenPos _ h
      have hSv : S.value hθ c = neighbourHom c (j + 1) i :=
        value_swap (j + 1) S i (fun p => rank p.succ) (hinj.comp (Fin.succ_injective _))
          (by convert hr using 2 <;> simp) hlayS hS0 hS1
      have hM : M.value hθ c = neighbourHom c (j + 2) i.succ := by
        rw [value_cast, value_juxtapose, value_straight, id_tensorHom, hSv, Category.assoc,
          Category.assoc, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
        show _ = c ◁ neighbourHom c (j + 1) i
        erw [Category.id_comp, Category.comp_id]
        have h1 : (tensorListAppend (List.replicate 1 c) (List.replicate (j + 1) c)).hom = 𝟙 _ :=
          tensorListAppend_singleton_replicate c j
        refine (Iso.inv_comp_eq _).2 ?_
        erw [h1, Category.comp_id, Category.id_comp]
        rfl
      rw [← hM]
      refine value_eq_of_perm hθ c L M hinj hL ?_ (Equiv.swap ⟨i + 1, by omega⟩
        ⟨i + 1 + 1, by omega⟩) hL0 ?_ hL1 ?_
      · intro t p q
        simp only [M, cast_pos]
        have hlay : ((straight 1).juxtapose S).Layered fun p => rank (Fin.cast e p) :=
          layered_juxtapose (layered_slide _ _ _ _ _) (by
            convert hlayS using 2 with p
            congr 1
            exact Fin.ext (by simp))
        exact hlay t (Fin.cast e.symm p) (Fin.cast e.symm q)
      · intro p q hpq
        induction q using Fin.cases with
        | zero => exact absurd hpq (Fin.not_lt_zero _)
        | succ q =>
          simp only [M]
          rw [juxtapose_straight_pos_succ]
          induction p using Fin.cases with
          | zero =>
            rw [juxtapose_straight_pos_zero]
            simp only [Block.lHalf, Block.rHalf, Block.app_rect]
            linarith [((straight 1).pos_mem 0 0).2.2, (S.pos_mem q 0).2.1]
          | succ p =>
            rw [juxtapose_straight_pos_succ]
            simp only [Block.rHalf, Block.app_rect]
            linarith [hS0 (Fin.succ_lt_succ_iff.1 hpq)]
      · have hsw : ∀ p : Fin (j + 1), Equiv.swap (⟨i + 1, by omega⟩ : Fin (j + 2))
            ⟨i + 1 + 1, by omega⟩ p.succ = (σ p).succ := fun p =>
          (Fin.succ_injective _).swap_apply ⟨i, by omega⟩ ⟨i + 1, by omega⟩ p
        intro p q hpq
        induction q using Fin.cases with
        | zero => exact absurd hpq (Fin.not_lt_zero _)
        | succ q =>
          simp only [M]
          rw [hsw, juxtapose_straight_pos_succ]
          induction p using Fin.cases with
          | zero =>
            rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
              juxtapose_straight_pos_zero]
            simp only [Block.lHalf, Block.rHalf, Block.app_rect]
            linarith [((straight 1).pos_mem 0 1).2.2, (S.pos_mem (σ q) 1).2.1]
          | succ p =>
            rw [hsw, juxtapose_straight_pos_succ]
            simp only [Block.rHalf, Block.app_rect]
            linarith [hS1 (Fin.succ_lt_succ_iff.1 hpq)]

end Lanes

end RibbonGraphB

end
