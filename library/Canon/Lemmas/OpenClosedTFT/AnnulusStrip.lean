/-
The annulus as an open cobordism: two arrangements of intervals and an embedding in the strip.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Canon.Lemmas.OpenClosedTFT.AnnulusSurfaces
import Canon.Lemmas.OpenClosedTFT.DisjointCylinders
import Canon.Lemmas.Skein.BoundarySegment
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Annuli with intervals on one circle

The circle `circle × {0}` of the annulus carries two intervals, the circle `circle × {1}` is
free.

* `OpenClosedAnnulusStrip.throughAnnulus`: one interval comes in and one goes out.
* `OpenClosedAnnulusStrip.capAnnulus`: both intervals come in.
* `OpenClosedAnnulusStrip.strings_through`, `OpenClosedAnnulusStrip.strings_cap`: these are all
  the string boundaries, and every component has free boundary.
* `OpenClosedAnnulusStrip.stripMap`: an embedding of the annulus in `ℝ × [0, 1]` that takes the
  two intervals onto `[3 / 4, 5 / 4] × {0}` and `[3 / 4, 5 / 4] × {1}` and nothing else to the
  two edges: the circle with the intervals runs round the rectangle `[3 / 4, 5 / 4] × [0, 1]`,
  the other circle round the rectangle of half the size with the same centre.
-/

open Set Surface.CutExamples OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory
open OpenClosedAnnulus
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedAnnulusStrip

/-! ### The direction of a segment -/

/-- A piece cannot have both directions. -/
theorem not_both_directions {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 2) W} {p : Piece W} :
    ¬ (HasDirection o true p ∧ HasDirection o false p) := by
  rintro ⟨h, h'⟩
  rcases p with ⟨P, δ | ⟨x, y⟩⟩
  · exact Bool.noConfusion ((show δ = true from h).symm.trans (show δ = false from h'))
  · obtain ⟨ψ, hψ, hr, h0, h1⟩ := h
    obtain ⟨ψ', hψ', hr', h0', -⟩ := h'
    have key := (Skein.BoundaryDirection.eq_of_range_eq hψ hψ'
      (hr.trans hr'.symm)).1
    have hxy : x = y := (h0.symm.trans key).trans h0'
    have hinj := hψ.2.2.1 (Skein.HalfPlaneBoundary.bpt_mem_standardHalfDisc (by norm_num))
      (Skein.HalfPlaneBoundary.bpt_mem_standardHalfDisc (by norm_num))
      ((h0.trans hxy).trans h1.symm)
    have h2 := congrArg (fun q : EuclideanHalfSpace 2 => q.1 1) hinj
    simp only [Skein.HalfPlaneBoundary.bpt_val_one] at h2
    norm_num at h2

/-- A short segment of the lower circle runs with the boundary orientation from its smaller
angle. -/
theorem hasDirection_edge {s t : ℝ} (h : s < t) (h1 : t ≤ s + 1) :
    HasDirection annulusOrientation true (annulusEdge s t, Sum.inr (annulusPt s, annulusPt t)) := by
  obtain ⟨ψ, hψ, hp⟩ := exists_isOrientedHalfDisc_annulusEdgeParam h h1
  refine ⟨ψ, hψ, ?_, ?_, ?_⟩
  · rw [← range_annulusEdgeParam h]
    exact congrArg range (funext fun u => (hp u).symm)
  · have h0 := (hp 0).symm
    simpa [annulusEdgeParam] using h0
  · have h0 := (hp 1).symm
    simpa [annulusEdgeParam] using h0

/-- The opposite reading of a short segment runs against the boundary orientation. -/
theorem hasDirection_edge_rev {s t : ℝ} (h : s < t) (h1 : t ≤ s + 1) :
    HasDirection annulusOrientation false
      (annulusEdge s t, Sum.inr (annulusPt t, annulusPt s)) := by
  obtain ⟨ψ, hψ, hr, h0, h1⟩ := hasDirection_edge h h1
  exact ⟨ψ, hψ, hr, h0, h1⟩

/-! ### The two surfaces -/

/-- One interval comes in at the angles from `0` to `1`, one goes out at those from `2` to `3`. -/
def throughAnnulus : OpenClosedBorderedSurface.{0} Unit := openStrings () () (some ()) true

/-- The pieces of `capAnnulus`: the second interval is read from the angle `2`. -/
def capPiece : Fin 5 → Piece Annulus
  | 2 => (annulusEdge 2 3, Sum.inr (annulusPt 2, annulusPt 3))
  | i => stringPiece true i

theorem carrier_capPiece (i : Fin 5) : (capPiece i).carrier = (stringPiece true i).carrier := by
  fin_cases i <;> rfl

theorem ends_capPiece (i : Fin 5) : (capPiece i).ends = (stringPiece true i).ends := by
  fin_cases i <;> first | rfl | exact pair_comm _ _

/-- Both intervals come in. -/
def capAnnulus : OpenClosedBorderedSurface.{0} Unit where
  W := Annulus
  orientation := annulusOrientation
  n := 5
  piece := capPiece
  label := stringLabel () () (some ())
  isPieceOf := by
    intro i
    have h3 := three_lt_two_pi
    fin_cases i
    exacts [throughAnnulus.isPieceOf (0 : Fin 5), throughAnnulus.isPieceOf (1 : Fin 5),
      isPieceOf_annulusEdge (by norm_num) (by norm_num) (by linarith) (by linarith),
      throughAnnulus.isPieceOf (3 : Fin 5), throughAnnulus.isPieceOf (4 : Fin 5)]
  boundary_subset := by
    simp only [carrier_capPiece]
    exact throughAnnulus.boundary_subset
  meet i j hij z hz := by
    rw [carrier_capPiece, carrier_capPiece] at hz
    rw [ends_capPiece]
    exact throughAnnulus.meet i j hij z hz
  ends_subset i z hz := by
    rw [ends_capPiece] at hz
    simp only [carrier_capPiece]
    exact throughAnnulus.ends_subset i z hz

/-- The first interval comes in. -/
theorem isString_through_zero : IsString throughAnnulus true (some ((), ())) (0 : Fin 5) :=
  ⟨rfl, hasDirection_edge (by norm_num) (by norm_num), rfl, _, _, _, rfl,
    ⟨(3 : Fin 5), annulusPt_two_pi ▸ right_mem_annulusEdge three_lt_two_pi.le, rfl⟩,
    (1 : Fin 5), left_mem_annulusEdge (by norm_num), rfl⟩

/-- The second interval goes out. -/
theorem isString_through_two : IsString throughAnnulus false (some ((), ())) (2 : Fin 5) :=
  ⟨rfl, hasDirection_edge_rev (by norm_num) (by norm_num), rfl, _, _, _, rfl,
    ⟨(3 : Fin 5), left_mem_annulusEdge three_lt_two_pi.le, rfl⟩,
    (1 : Fin 5), right_mem_annulusEdge (by norm_num), rfl⟩

/-- The first interval of the cap comes in. -/
theorem isString_cap_zero : IsString capAnnulus true (some ((), ())) (0 : Fin 5) :=
  ⟨rfl, hasDirection_edge (by norm_num) (by norm_num), rfl, _, _, _, rfl,
    ⟨(3 : Fin 5), annulusPt_two_pi ▸ right_mem_annulusEdge three_lt_two_pi.le, rfl⟩,
    (1 : Fin 5), left_mem_annulusEdge (by norm_num), rfl⟩

/-- The second interval of the cap comes in. -/
theorem isString_cap_two : IsString capAnnulus true (some ((), ())) (2 : Fin 5) :=
  ⟨rfl, hasDirection_edge (by norm_num) (by norm_num), rfl, _, _, _, rfl,
    ⟨(1 : Fin 5), right_mem_annulusEdge (by norm_num), rfl⟩,
    (3 : Fin 5), left_mem_annulusEdge three_lt_two_pi.le, rfl⟩

instance : ConnectedSpace Annulus :=
  annulusHomeomorph.symm.surjective.connectedSpace annulusHomeomorph.symm.continuous

theorem top_meets_component (x : Annulus) :
    (connectedComponent x ∩ range annulusTopPt).Nonempty :=
  ⟨annulusTopPt 0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, mem_range_self 0⟩

/-- The two intervals are the string boundaries of `throughAnnulus`, and it has free boundary. -/
theorem strings_through :
    IsEnumeration throughAnnulus (fun _ : Fin 1 => some ((), ())) (fun _ : Fin 1 => some ((), ()))
        (![0] : Fin 1 → Fin 5) (![2] : Fin 1 → Fin 5) ∧
      (∀ k, throughAnnulus.label k = none →
        k ∈ range (![0] : Fin 1 → Fin 5) ∪ range (![2] : Fin 1 → Fin 5)) ∧
      ∀ x : throughAnnulus.W, ∃ k, throughAnnulus.label k ≠ none ∧
        (connectedComponent x ∩ (throughAnnulus.piece k).carrier).Nonempty := by
  have hall : ∀ k, throughAnnulus.label k = none → k = (0 : Fin 5) ∨ k = (2 : Fin 5) := by
    intro k hk
    change Fin 5 at k
    fin_cases k
    exacts [Or.inl rfl, absurd hk (Option.some_ne_none ()), Or.inr rfl,
      absurd hk (Option.some_ne_none ()), absurd hk (Option.some_ne_none ())]
  refine ⟨⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _,
    fun i => ?_, fun i => ?_, fun k s hk => ?_, fun k s hk => ?_⟩, fun k hk => ?_,
    fun x => ⟨(4 : Fin 5), Option.some_ne_none (), top_meets_component x⟩⟩
  · fin_cases i
    exact isString_through_zero
  · fin_cases i
    exact isString_through_two
  · rcases hall k hk.1 with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact (not_both_directions ⟨hk.2.1, isString_through_two.2.1⟩).elim
  · rcases hall k hk.1 with rfl | rfl
    · exact (not_both_directions ⟨isString_through_zero.2.1, hk.2.1⟩).elim
    · exact ⟨0, rfl⟩
  · rcases hall k hk with rfl | rfl
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨0, rfl⟩

/-- The two intervals are the string boundaries of `capAnnulus`, and it has free boundary. -/
theorem strings_cap :
    IsEnumeration capAnnulus (fun _ : Fin 2 => some ((), ())) (fun _ : Fin 0 => some ((), ()))
        (![0, 2] : Fin 2 → Fin 5) (Fin.elim0 : Fin 0 → Fin 5) ∧
      (∀ k, capAnnulus.label k = none →
        k ∈ range (![0, 2] : Fin 2 → Fin 5) ∪ range (Fin.elim0 : Fin 0 → Fin 5)) ∧
      ∀ x : capAnnulus.W, ∃ k, capAnnulus.label k ≠ none ∧
        (connectedComponent x ∩ (capAnnulus.piece k).carrier).Nonempty := by
  have hall : ∀ k, capAnnulus.label k = none → k = (0 : Fin 5) ∨ k = (2 : Fin 5) := by
    intro k hk
    change Fin 5 at k
    fin_cases k
    exacts [Or.inl rfl, absurd hk (Option.some_ne_none ()), Or.inr rfl,
      absurd hk (Option.some_ne_none ()), absurd hk (Option.some_ne_none ())]
  refine ⟨⟨(by decide : Function.Injective (![0, 2] : Fin 2 → Fin 5)),
    Function.injective_of_subsingleton _, fun i => ?_, fun i => i.elim0, fun k s hk => ?_,
    fun k s hk => ?_⟩, fun k hk => ?_,
    fun x => ⟨(4 : Fin 5), Option.some_ne_none (), top_meets_component x⟩⟩
  · fin_cases i
    exacts [isString_cap_zero, isString_cap_two]
  · rcases hall k hk.1 with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · rcases hall k hk.1 with rfl | rfl
    · exact (not_both_directions ⟨isString_cap_zero.2.1, hk.2.1⟩).elim
    · exact (not_both_directions ⟨isString_cap_two.2.1, hk.2.1⟩).elim
  · rcases hall k hk with rfl | rfl
    exacts [Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩]

/-! ### The circle round the rectangle -/

/-- The horizontal coordinate, in units of half a rectangle width from the left side, at the
angle `θ`. -/
def across (θ : ℝ) : ℝ := max 0 (min θ (min 1 (3 - θ)))

/-- The height at the angle `θ`. -/
def up (θ : ℝ) : ℝ := min (max (θ - 1) 0) (min 1 ((2 * Real.pi - θ) / (2 * Real.pi - 3)))

theorem up_aux {θ : ℝ} (h : θ ≤ 3) : 1 ≤ (2 * Real.pi - θ) / (2 * Real.pi - 3) := by
  rw [le_div_iff₀ (by linarith [three_lt_two_pi])]
  linarith

/-- The four sides. -/
theorem sides {θ : ℝ} (h : θ ∈ Icc 0 (2 * Real.pi)) :
    (θ ≤ 1 ∧ across θ = θ ∧ up θ = 0) ∨ (1 ≤ θ ∧ θ ≤ 2 ∧ across θ = 1 ∧ up θ = θ - 1) ∨
      (2 ≤ θ ∧ θ ≤ 3 ∧ across θ = 3 - θ ∧ up θ = 1) ∨
        (3 ≤ θ ∧ across θ = 0 ∧ up θ * (2 * Real.pi - 3) = 2 * Real.pi - θ) := by
  have hd : 0 < 2 * Real.pi - 3 := by linarith [three_lt_two_pi]
  unfold across up
  rcases le_total θ 1 with h1 | h1
  · refine Or.inl ⟨h1, ?_, ?_⟩
    · rw [min_eq_left (show (1 : ℝ) ≤ 3 - θ by linarith), min_eq_left h1, max_eq_right h.1]
    · rw [max_eq_right (show θ - 1 ≤ 0 by linarith), min_eq_left (up_aux (by linarith)),
        min_eq_left zero_le_one]
  rcases le_total θ 2 with h2 | h2
  · refine Or.inr (Or.inl ⟨h1, h2, ?_, ?_⟩)
    · rw [min_eq_left (show (1 : ℝ) ≤ 3 - θ by linarith), min_eq_right h1,
        max_eq_right zero_le_one]
    · rw [max_eq_left (show 0 ≤ θ - 1 by linarith), min_eq_left (up_aux (by linarith)),
        min_eq_left (by linarith)]
  rcases le_total θ 3 with h3 | h3
  · refine Or.inr (Or.inr (Or.inl ⟨h2, h3, ?_, ?_⟩))
    · rw [min_eq_right (show 3 - θ ≤ 1 by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith)]
    · rw [max_eq_left (show 0 ≤ θ - 1 by linarith), min_eq_left (up_aux h3),
        min_eq_right (by linarith)]
  · refine Or.inr (Or.inr (Or.inr ⟨h3, ?_, ?_⟩))
    · rw [min_eq_right (show 3 - θ ≤ 1 by linarith), min_eq_right (by linarith),
        max_eq_left (by linarith)]
    · have hq : (2 * Real.pi - θ) / (2 * Real.pi - 3) ≤ 1 := by
        rw [div_le_one hd]
        linarith
      rw [max_eq_left (show 0 ≤ θ - 1 by linarith), min_eq_right hq,
        min_eq_right (by linarith), div_mul_cancel₀ _ hd.ne']

/-- The angle in `[0, 2 π)` goes once round the rectangle. -/
theorem injOn_side : InjOn (fun θ => (across θ, up θ)) (Ico 0 (2 * Real.pi)) := by
  intro s hs t ht e
  simp only [Prod.mk.injEq] at e
  have hd : 0 < 2 * Real.pi - 3 := by linarith [three_lt_two_pi]
  rcases sides (Ico_subset_Icc_self hs) with
      ⟨a1, b, c⟩ | ⟨a1, a2, b, c⟩ | ⟨a1, a2, b, c⟩ | ⟨a1, b, c⟩ <;>
    rcases sides (Ico_subset_Icc_self ht) with
      ⟨a1', b', c'⟩ | ⟨a1', a2', b', c'⟩ | ⟨a1', a2', b', c'⟩ | ⟨a1', b', c'⟩ <;>
    nlinarith [hs.1, hs.2, ht.1, ht.2, e.1, e.2]

theorem side_zero_eq : (across 0, up 0) = (across (0 + 2 * Real.pi), up (0 + 2 * Real.pi)) := by
  have h3 := three_lt_two_pi
  simp only [across, up, zero_add, Prod.mk.injEq]
  have hp : 0 ≤ 2 * Real.pi / (2 * Real.pi - 3) := div_nonneg (by linarith) (by linarith)
  constructor <;> norm_num [h3.le, hp]

instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The closed loop round the rectangle, as a function on the circle. -/
def loop (z : Circle) : ℝ × ℝ :=
  AddCircle.liftIco (2 * Real.pi) 0 (fun θ => (across θ, up θ))
    (AddCircle.homeomorphCircle'.symm z)

theorem continuous_loop : Continuous loop :=
  (AddCircle.liftIco_zero_continuous (by simpa using side_zero_eq)
    (by unfold across up; fun_prop)).comp AddCircle.homeomorphCircle'.symm.continuous

theorem loop_exp_of_mem {θ : ℝ} (h : θ ∈ Ico 0 (2 * Real.pi)) :
    loop (Circle.exp θ) = (across θ, up θ) := by
  have e : AddCircle.homeomorphCircle'.symm (Circle.exp θ) = (θ : AddCircle (2 * Real.pi)) :=
    (Homeomorph.symm_apply_eq _).2 (AddCircle.homeomorphCircle'_apply_mk θ).symm
  rw [loop, e, AddCircle.liftIco_coe_apply (by simpa using h)]

theorem exists_angle (z : Circle) : ∃ θ ∈ Ico 0 (2 * Real.pi), z = Circle.exp θ := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨θ, hθ, e⟩ := exists_mem_Ico_annulusPt t
  exact ⟨θ, hθ, congrArg Prod.fst
    ((Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).injective e)⟩

/-- The loop in rectangle coordinates has distance one from the centre. -/
theorem loop_norm (z : Circle) :
    max |2 * (loop z).1 - 1| |2 * (loop z).2 - 1| = 1 := by
  obtain ⟨θ, hθ, rfl⟩ := exists_angle z
  rw [loop_exp_of_mem hθ]
  have hd : 0 < 2 * Real.pi - 3 := by linarith [three_lt_two_pi]
  rcases sides (Ico_subset_Icc_self hθ) with
      ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩ <;> simp only [b, c]
  · rw [max_eq_right] <;> norm_num [abs_le]
    constructor <;> linarith [hθ.1]
  · rw [max_eq_left] <;> norm_num [abs_le]
    constructor <;> linarith
  · rw [max_eq_right] <;> norm_num [abs_le]
    constructor <;> linarith
  · rw [max_eq_left] <;> norm_num [abs_le]
    constructor <;> nlinarith [hθ.2]

theorem loop_injective : Function.Injective loop := by
  intro z w e
  obtain ⟨s, hs, rfl⟩ := exists_angle z
  obtain ⟨t, ht, rfl⟩ := exists_angle w
  rw [loop_exp_of_mem hs, loop_exp_of_mem ht] at e
  rw [injOn_side hs ht e]

/-! ### The embedding in the strip -/

/-- The annulus in the strip: the loop, shrunk towards the centre as the height grows. -/
def stripMap (x : Annulus) : ℝ × ℝ :=
  (1 + (1 - annulusHeight x / 2) * ((loop (annulusHomeomorph x).1).1 / 2 - 1 / 4),
    1 / 2 + (1 - annulusHeight x / 2) * ((loop (annulusHomeomorph x).1).2 - 1 / 2))

theorem continuous_stripMap : Continuous stripMap := by
  have h1 := continuous_annulusHeight
  have h2 : Continuous fun x => loop (annulusHomeomorph x).1 :=
    continuous_loop.comp (continuous_fst.comp annulusHomeomorph.continuous)
  exact (continuous_const.add ((continuous_const.sub (h1.div_const 2)).mul
    ((h2.fst.div_const 2).sub continuous_const))).prodMk
    (continuous_const.add ((continuous_const.sub (h1.div_const 2)).mul
      (h2.snd.sub continuous_const)))

theorem height_mem (x : Annulus) : annulusHeight x ∈ Icc (0 : ℝ) 1 := (annulusHomeomorph x).2.2

theorem isEmbedding_stripMap : Topology.IsEmbedding stripMap := by
  refine (continuous_stripMap.isClosedEmbedding fun x y h => ?_).isEmbedding
  simp only [stripMap, Prod.mk.injEq] at h
  have hx := height_mem x
  have hy := height_mem y
  have key : ∀ w, (1 - annulusHeight w / 2) = max
      |4 * ((stripMap w).1 - 1)| |2 * ((stripMap w).2 - 1 / 2)| := by
    intro w
    have hw : 0 ≤ 1 - annulusHeight w / 2 := by linarith [(height_mem w).2]
    have e1 : 4 * ((stripMap w).1 - 1) =
        (1 - annulusHeight w / 2) * (2 * (loop (annulusHomeomorph w).1).1 - 1) := by
      simp only [stripMap]; ring
    have e2 : 2 * ((stripMap w).2 - 1 / 2) =
        (1 - annulusHeight w / 2) * (2 * (loop (annulusHomeomorph w).1).2 - 1) := by
      simp only [stripMap]; ring
    rw [e1, e2, abs_mul, abs_mul, abs_of_nonneg hw, ← mul_max_of_nonneg _ _ hw, loop_norm,
      mul_one]
  have hs : annulusHeight x = annulusHeight y := by
    have := (key x).trans ((show _ = _ by simp only [stripMap, h.1, h.2]).trans (key y).symm)
    linarith
  rw [hs] at h
  have hne : 1 - annulusHeight y / 2 ≠ 0 := by linarith [hy.2]
  have hl : loop (annulusHomeomorph x).1 = loop (annulusHomeomorph y).1 := by
    refine Prod.ext ?_ ?_
    · have := mul_left_cancel₀ hne (add_left_cancel h.1); linarith
    · have := mul_left_cancel₀ hne (add_left_cancel h.2); linarith
  exact annulusHomeomorph.injective (Prod.ext (loop_injective hl) (Subtype.ext hs))

theorem stripMap_snd_mem (x : Annulus) : (stripMap x).2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨θ, hθ, e⟩ := exists_angle (annulusHomeomorph x).1
  have hs := height_mem x
  have hd : 0 < 2 * Real.pi - 3 := by linarith [three_lt_two_pi]
  simp only [stripMap, e, loop_exp_of_mem hθ]
  rcases sides (Ico_subset_Icc_self hθ) with
      ⟨-, -, c⟩ | ⟨a, a', -, c⟩ | ⟨-, -, -, c⟩ | ⟨a, -, c⟩
  · rw [c]; constructor <;> linarith [hs.1, hs.2]
  · rw [c]; constructor <;> nlinarith [hs.1, hs.2]
  · rw [c]; constructor <;> linarith [hs.1, hs.2]
  · have : 0 ≤ up θ ∧ up θ ≤ 1 := ⟨by nlinarith [hθ.2], by nlinarith⟩
    constructor <;> nlinarith [hs.1, hs.2]

theorem coord_annulusPt (θ : ℝ) : (annulusHomeomorph (annulusPt θ)).1 = Circle.exp θ :=
  congrArg Prod.fst
    ((Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).symm_apply_apply (Circle.exp θ, ⊥))

theorem stripMap_annulusPt {θ : ℝ} (h : θ ∈ Ico 0 (2 * Real.pi)) :
    stripMap (annulusPt θ) = (3 / 4 + across θ / 2, up θ) := by
  simp only [stripMap, annulusHeight_annulusPt, coord_annulusPt, loop_exp_of_mem h, Prod.mk.injEq]
  constructor <;> ring

theorem stripMap_lower {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 1) :
    stripMap (annulusPt θ) = (3 / 4 + θ / 2, 0) := by
  have h3 := three_lt_two_pi
  rw [stripMap_annulusPt ⟨h.1, by linarith [h.2]⟩]
  rcases sides (θ := θ) ⟨h.1, by linarith [h.2]⟩ with
      ⟨-, b, c⟩ | ⟨a, -, b, c⟩ | ⟨a, -, -, -⟩ | ⟨a, -, -⟩
  · rw [b, c]
  · have : θ = 1 := le_antisymm h.2 a
    rw [b, c, this]; norm_num
  all_goals linarith [h.2]

theorem stripMap_upper {θ : ℝ} (h : θ ∈ Icc (2 : ℝ) 3) :
    stripMap (annulusPt θ) = (3 / 4 + (3 - θ) / 2, 1) := by
  have h3 := three_lt_two_pi
  rw [stripMap_annulusPt ⟨by linarith [h.1], by linarith [h.2]⟩]
  rcases sides (θ := θ) ⟨by linarith [h.1], by linarith [h.2]⟩ with
      ⟨a, -, -⟩ | ⟨-, a, b, c⟩ | ⟨-, -, b, c⟩ | ⟨a, b, c⟩
  · linarith [h.1]
  · have : θ = 2 := le_antisymm a h.1
    rw [b, c, this]; norm_num
  · rw [b, c]
  · have : θ = 3 := le_antisymm h.2 a
    subst this
    have : up 3 = 1 := mul_right_cancel₀ (by linarith : 2 * Real.pi - 3 ≠ 0) (by rw [c, one_mul])
    rw [b, this]; norm_num

theorem image_lower : stripMap '' annulusEdge 0 1 = Icc (3 / 4 : ℝ) (5 / 4) ×ˢ {(0 : ℝ)} := by
  ext ⟨X, Y⟩
  constructor
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, e⟩
    rw [stripMap_lower hθ, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, rfl⟩
  · rintro ⟨hX, rfl⟩
    have hm : 2 * (X - 3 / 4) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hX.1], by linarith [hX.2]⟩
    exact ⟨_, ⟨_, hm, rfl⟩, by rw [stripMap_lower hm]; ring_nf⟩

theorem image_upper : stripMap '' annulusEdge 2 3 = Icc (3 / 4 : ℝ) (5 / 4) ×ˢ {(1 : ℝ)} := by
  ext ⟨X, Y⟩
  constructor
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, e⟩
    rw [stripMap_upper hθ, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨⟨by linarith [hθ.2], by linarith [hθ.1]⟩, rfl⟩
  · rintro ⟨hX, rfl⟩
    have hm : 3 - 2 * (X - 3 / 4) ∈ Icc (2 : ℝ) 3 := ⟨by linarith [hX.2], by linarith [hX.1]⟩
    exact ⟨_, ⟨_, hm, rfl⟩, by rw [stripMap_upper hm]; ring_nf⟩

/-- Only the two intervals go to the edges of the strip. -/
theorem stripMap_edges (x : Annulus) :
    ((stripMap x).2 = 0 → x ∈ annulusEdge 0 1) ∧ ((stripMap x).2 = 1 → x ∈ annulusEdge 2 3) := by
  obtain ⟨θ, hθ, e⟩ := exists_angle (annulusHomeomorph x).1
  have hs := height_mem x
  have hd : 0 < 2 * Real.pi - 3 := by linarith [three_lt_two_pi]
  have hu : 0 ≤ up θ ∧ up θ ≤ 1 := by
    rcases sides (Ico_subset_Icc_self hθ) with
        ⟨-, -, c⟩ | ⟨a, a', -, c⟩ | ⟨-, -, -, c⟩ | ⟨a, -, c⟩
    · rw [c]; norm_num
    · rw [c]; constructor <;> linarith
    · rw [c]; norm_num
    · exact ⟨by nlinarith [hθ.2], by nlinarith⟩
  have hx : annulusHeight x = 0 → x = annulusPt θ := fun h0 =>
    annulusHomeomorph.injective (Prod.ext (e.trans (coord_annulusPt θ).symm)
      (Subtype.ext (h0.trans (annulusHeight_annulusPt θ).symm)))
  simp only [stripMap, e, loop_exp_of_mem hθ]
  constructor <;> intro h
  · have h0 : annulusHeight x = 0 := by
      nlinarith [hs.1, mul_nonneg (show 0 ≤ 1 - annulusHeight x / 2 by linarith [hs.2]) hu.1]
    refine ⟨θ, ?_, (hx h0).symm⟩
    rw [h0] at h
    rcases sides (Ico_subset_Icc_self hθ) with
        ⟨a, -, -⟩ | ⟨a, -, -, c⟩ | ⟨-, -, -, c⟩ | ⟨-, -, c⟩
    · exact ⟨hθ.1, a⟩
    · exact ⟨hθ.1, by linarith⟩
    · linarith
    · nlinarith [hθ.2]
  · have h0 : annulusHeight x = 0 := by
      nlinarith [hs.1, mul_nonneg (show 0 ≤ 1 - annulusHeight x / 2 by linarith [hs.2])
        (sub_nonneg.2 hu.2)]
    refine ⟨θ, ?_, (hx h0).symm⟩
    rw [h0] at h
    rcases sides (Ico_subset_Icc_self hθ) with
        ⟨-, -, c⟩ | ⟨-, a, -, c⟩ | ⟨a, a', -, -⟩ | ⟨a, -, c⟩
    · linarith
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨a, a'⟩
    · exact ⟨by linarith, by nlinarith⟩

end OpenClosedAnnulusStrip

end
