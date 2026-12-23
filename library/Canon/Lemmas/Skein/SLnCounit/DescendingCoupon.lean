/-
Coupons of a sink or source in the plane, whose legs descend to the bottom.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.PlanarDrawing
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.Skein.SLnCounit.LaneEntries
import Canon.Lemmas.Skein.SLnCounit.ValuesRow
import Canon.Lemmas.Skein.SLnCounit.ValuesTurn

/-!
# A vertex above its legs

One coupon of a sink or source is drawn in the plane of the centres with level bases, and its
legs rise from the bottom to the bottom base, each one a graph over the height, in the order of
their numbers.  Whatever the graphs, the value has the weights of the vertex as entries.

## Main definitions

* `Skein.SLnCounit.descGraph`, `Skein.SLnCounit.descColouring`: the coloured graph.
* `Skein.SLnCounit.IsDescending`: such curves and squares.

## Main results

* `Skein.SLnCounit.IsDescending.exists_diagram`: they form a diagram.
* `Skein.SLnCounit.IsDescending.entry_presentedVal`: its entries.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-- One coupon with `n` legs on its bottom base, all upwards for `k = true` and all downwards
for `k = false`. -/
@[reducible]
def descGraph (n : ℕ) (k : Bool) : RibbonGraphB where
  ribbons := n
  coupons := 1
  dir _ := k
  annular _ := false
  legs _ top := if top then [] else List.ofFn fun j => (j, true)
  legs_nodup _ top := by
    cases top
    · exact List.nodup_ofFn.2 fun i j h => congrArg Prod.fst h
    · exact List.nodup_nil
  legs_disjoint c top c' top' hne := by
    cases top <;> cases top' <;> simp only [Bool.false_eq_true, if_false, if_true,
      List.disjoint_nil_left, List.disjoint_nil_right]
    exact (hne (Prod.ext (Subsingleton.elim (α := Fin 1) c c') rfl)).elim
  annular_not_leg _ _ _ _ h := by simp at h

variable {n : ℕ} {k : Bool}

/-- A base is free exactly when it is a bottom base. -/
theorem descGraph_isFree_iff {b : Fin n × Bool} : (descGraph n k).IsFree b ↔ b.2 = false := by
  obtain ⟨j, e⟩ := b
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases e
    · rfl
    · exact absurd (List.mem_ofFn.2 ⟨j, rfl⟩) (h.2 (0 : Fin 1) false)
  · refine ⟨rfl, fun c top hm => ?_⟩
    cases top
    · obtain ⟨i, hi⟩ := List.mem_ofFn.1 hm
      exact absurd ((congrArg Prod.snd hi).trans h) (by simp)
    · simp at hm

section Colour

variable {R : Type u} [CommRing R] (v : Rˣ)

variable (n k) in
/-- The colours at the bottom base of the coupon. -/
theorem baseColour_descGraph (c : Fin (descGraph n k).coupons) :
    (descGraph n k).baseColour (fun _ => colour (R := R) v) c false =
      tensorList (List.replicate n (⟨.gen (!k)⟩ : VectorCat R n v)) := by
  refine congrArg tensorList (List.eq_replicate_iff.2 ⟨by simp [descGraph], ?_⟩)
  intro X hX
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hX
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
  cases k <;> rfl

variable (n k) in
/-- The colouring by the vector representation and the vertex. -/
def descColouring : (descGraph n k).Colouring (VectorCat R n v) where
  ribbon _ := colour v
  coupon c := eqToHom (baseColour_descGraph n k v c) ≫ (listPowIso n v (!k) n).hom ≫
    vertexColour v (!k)

end Colour

/-- **The legs descend**: they are graphs over the height between the bottom and the bottom
base, in the order of their numbers at every height, vertical at the bottom over the places
`y`. -/
structure IsDescending (P : PlanarCurves (descGraph n k)) (y : Fin n → ℝ) : Prop where
  contDiff : ∀ j, ContDiff ℝ ∞ (P.curve j)
  rises : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv (P.curve j) s).2
  start : ∀ j, P.curve j 0 = (y j, 0)
  vertical : ∀ j, ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (P.curve j s).1 = y j
  height : ∀ j, (P.curve j 1).2 = P.low 0
  below : ∀ j, (P.curve j 1).1 ∈ Ioo (P.across 0 (0, 0)) (P.across 0 (1, 0))
  ordered : ∀ j l, j < l → ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    (P.curve j s).2 = (P.curve l s').2 → (P.curve j s).1 < (P.curve l s').1
  inside : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (P.curve j s).1 ∈ Ioo (0 : ℝ) 1
  contDiff_across : ContDiff ℝ ∞ (P.across 0)
  across_increases : ∀ q ∈ unitSquare, 0 < fderiv ℝ (P.across 0) q (1, 0)
  across_mem : ∀ q ∈ unitSquare, P.across 0 q ∈ Ioo (0 : ℝ) 1
  low_pos : 0 < P.low 0
  high_pos : 0 < P.high 0
  top_lt : P.low 0 + P.high 0 < 1

namespace IsDescending

variable {P : PlanarCurves (descGraph n k)} {y : Fin n → ℝ}

/-- The height of a leg grows. -/
theorem strictMonoOn_height (h : IsDescending P y) (j : Fin n) :
    StrictMonoOn (fun s => (P.curve j s).2) (Icc 0 1) := by
  have hd : ∀ s, HasDerivAt (fun s => (P.curve j s).2) (deriv (P.curve j) s).2 s := fun s =>
    (((h.contDiff j).differentiable (by simp)) s).hasDerivAt.snd
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(hd s).deriv]
  exact h.rises j s (Ioo_subset_Icc_self hs)

/-- The places at the bottom increase. -/
theorem strictMono_start (h : IsDescending P y) : StrictMono y := fun j l hjl => by
  have h0 := h.ordered j l hjl 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)
  rw [h.start, h.start] at h0
  exact h0 rfl

/-- The places at the bottom lie in the unit interval. -/
theorem start_mem (h : IsDescending P y) (j : Fin n) : y j ∈ Ioo (0 : ℝ) 1 := by
  have h0 := h.inside j 0 (left_mem_Icc.2 zero_le_one)
  rwa [h.start] at h0

/-- A leg is between the bottom and the base. -/
theorem height_mem (h : IsDescending P y) (j : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (P.curve j s).2 ∈ Icc 0 (P.low 0) := by
  have h0 := (h.strictMonoOn_height j).monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
  have h1 := (h.strictMonoOn_height j).monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2
  simp only [h.start] at h0
  simp only [h.height] at h1
  exact ⟨h0, h1⟩

variable {R : Type u} [CommRing R] {v : Rˣ} {A B : Boundary (VectorCat R n v)}

/-- **The drawing is good.** -/
theorem isGood (h : IsDescending P y)
    (hA : A.pts = range fun j => (((1 : ℝ) / 2, y j), ((1 : ℝ), (0 : ℝ)), colour v, k))
    (hB : B.pts = ∅) : P.IsGood (descColouring n k v) A B where
  annular _ := rfl
  contDiff := h.contDiff
  regular r s hs e := (h.rises r s hs).ne' (congrArg Prod.snd e)
  injective r r' s hs s' hs' e := by
    rcases lt_trichotomy r r' with hlt | rfl | hlt
    · exact absurd (congrArg Prod.fst e)
        (h.ordered r r' hlt s hs s' hs' (congrArg Prod.snd e)).ne
    · exact ⟨rfl, (h.strictMonoOn_height r).injOn hs hs' (congrArg Prod.snd e)⟩
    · exact absurd (congrArg Prod.fst e).symm
        (h.ordered r' r hlt s' hs' s hs (congrArg Prod.snd e).symm).ne
  contDiff_across c := by
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h.contDiff_across
  across_increases c := by
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h.across_increases
  high_pos c := by
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h.high_pos
  square_mem c q hq := by
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have h2 := h.high_pos
    refine ⟨h.across_mem q hq, ?_, ?_⟩ <;> simp only [PlanarCurves.square] <;>
      nlinarith [hq.2.1, hq.2.2, h.low_pos, h.top_lt]
  square_injective c c' _ _ _ _ _ := Subsingleton.elim (α := Fin 1) c c'
  avoids r c s hs q hq e := by
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have e2 : (P.curve r s).2 = P.low 0 + P.high 0 * q.2 := congrArg Prod.snd e
    have h1 := (h.height_mem r hs).2
    have hq2 : q.2 = 0 := by
      refine le_antisymm ?_ hq.2.1
      by_contra hlt
      nlinarith [mul_pos h.high_pos (not_le.1 hlt)]
    rw [hq2, mul_zero, add_zero] at e2
    exact ⟨true, false, List.mem_ofFn.2 ⟨r, rfl⟩,
      (h.strictMonoOn_height r).injOn hs (right_mem_Icc.2 zero_le_one)
        (e2.trans (h.height r).symm), hq2⟩
  attached c top := by
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    cases top
    · have hc : Continuous fun x => P.across 0 (x, 0) :=
        h.contDiff_across.continuous.comp (continuous_id.prodMk continuous_const)
      have hx : ∀ j, ∃ x ∈ Ioo (0 : ℝ) 1, P.across 0 (x, 0) = (P.curve j 1).1 := fun j =>
        intermediate_value_Ioo zero_le_one hc.continuousOn (h.below j)
      choose x hx hxe using hx
      have hmono : StrictMonoOn (fun x => P.across 0 (x, 0)) (Icc 0 1) := by
        have hline : ∀ x, HasDerivAt (fun x => P.across 0 (x, 0))
            (fderiv ℝ (P.across 0) (x, 0) (1, 0)) x := fun x =>
          (h.contDiff_across.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_id x).prodMk (hasDerivAt_const x 0))
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc.continuousOn fun x hx => ?_
        rw [interior_Icc] at hx
        rw [(hline x).deriv]
        exact h.across_increases _ ⟨Ioo_subset_Icc_self hx, left_mem_Icc.2 zero_le_one⟩
      refine ⟨List.ofFn x, ?_, fun a ha => ?_, forall₂_ofFn fun j => ⟨?_, ?_⟩⟩
      · rw [List.sortedLT_iff_pairwise, List.pairwise_ofFn]
        intro i j hij
        refine (hmono.lt_iff_lt (Ioo_subset_Icc_self (hx i)) (Ioo_subset_Icc_self (hx j))).1 ?_
        show P.across 0 (x i, 0) < P.across 0 (x j, 0)
        rw [hxe, hxe]
        exact h.ordered i j hij 1 (right_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
          (by rw [h.height, h.height])
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
        exact hx j
      · exact Prod.ext (by simp [PlanarCurves.square, level, hxe])
          (by simp [PlanarCurves.square, level, h.height])
      · simpa [outward, level] using h.rises j 1 (right_mem_Icc.2 zero_le_one)
    · exact ⟨[], List.sortedLT_iff_pairwise.2 List.Pairwise.nil, fun _ hx => by simp at hx,
        List.Forall₂.nil⟩
  mem r s hs hf := by
    have h0 : 0 < s := lt_of_le_of_ne hs.1 fun e =>
      hf false (descGraph_isFree_iff.2 rfl) e.symm
    have h1 := (h.strictMonoOn_height r) (left_mem_Icc.2 zero_le_one) hs h0
    simp only [h.start] at h1
    exact ⟨h.inside r s hs, h1, by
      linarith [(h.height_mem r hs).2, h.high_pos, h.top_lt]⟩
  free b hb := by
    obtain ⟨r, e⟩ := b
    obtain rfl : e = false := descGraph_isFree_iff.1 hb
    refine ⟨false, (((1 : ℝ) / 2, y r), ((1 : ℝ), (0 : ℝ)), colour v, k), ?_, rfl, ?_, ?_,
      h.vertical r⟩
    · show _ ∈ A.pts
      rw [hA]
      exact ⟨r, rfl⟩
    · cases k <;> rfl
    · exact h.start r
  covered top a ha := by
    cases top
    · obtain ⟨j, rfl⟩ : a ∈ range _ := hA ▸ ha
      exact ⟨(j, false), descGraph_isFree_iff.2 rfl, h.start j⟩
    · simp [hB] at ha

/-- The drawing is a diagram. -/
theorem exists_diagram (h : IsDescending P y)
    (hA : A.pts = range fun j => (((1 : ℝ) / 2, y j), ((1 : ℝ), (0 : ℝ)), colour v, k))
    (hB : B.pts = ∅) :
    ∃ D : Diagram A B, D.shape = P.shape (descColouring n k v) := by
  refine (h.isGood hA hB).exists_diagram ?_ fun a ha => by simp [hB] at ha
  intro a ha
  obtain ⟨j, rfl⟩ : a ∈ range _ := hA ▸ ha
  exact ⟨rfl, rfl⟩

end IsDescending

/-! ### Standard legs -/

/-- The place at the height `z` of a standard leg: it slides from `a` to `b` below the height
`1 / 2` and then bends as the leg of a drawn coupon over `b`. -/
def stepPath (a b z : ℝ) : ℝ :=
  ((1 - smoothStep (1 / 3) (2 / 3) (2 * z)) * a + smoothStep (1 / 3) (2 / 3) (2 * z) * b) *
      (1 - smoothStep (1 / 3) (2 / 3) (6 * z - 3) / 2) +
    smoothStep (1 / 3) (2 / 3) (6 * z - 3) / 4

/-- A standard leg is smooth. -/
theorem contDiff_stepPath (a b : ℝ) : ContDiff ℝ ∞ (stepPath a b) := by
  have h1 := (contDiff_smoothStep (1 / 3) (2 / 3)).comp
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℝ => 2 * z)
  have h2 := (contDiff_smoothStep (1 / 3) (2 / 3)).comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const) : ContDiff ℝ ∞ fun z : ℝ => 6 * z - 3)
  exact ((((contDiff_const.sub h1).mul contDiff_const).add (h1.mul contDiff_const)).mul
    (contDiff_const.sub (h2.div_const 2))).add (h2.div_const 4)

/-- A standard leg starts vertically. -/
theorem stepPath_of_le (a b : ℝ) {z : ℝ} (hz : z ≤ 1 / 6) : stepPath a b z = a := by
  rw [stepPath, smoothStep_of_le (by norm_num) (show 2 * z ≤ 1 / 3 by linarith),
    smoothStep_of_le (by norm_num) (show 6 * z - 3 ≤ 1 / 3 by linarith)]
  ring

/-- Standard legs do not meet. -/
theorem stepPath_lt {a a' b b' : ℝ} (ha : a < a') (hb : b < b') (z : ℝ) :
    stepPath a b z < stepPath a' b' z := by
  have h1 := smoothStep_nonneg (1 / 3 : ℝ) (2 / 3) (2 * z)
  have h2 := smoothStep_le_one (1 / 3 : ℝ) (2 / 3) (2 * z)
  have h3 := smoothStep_le_one (1 / 3 : ℝ) (2 / 3) (6 * z - 3)
  unfold stepPath
  set σ := smoothStep (1 / 3 : ℝ) (2 / 3) (2 * z)
  have hm : (1 - σ) * a + σ * b < (1 - σ) * a' + σ * b' := by
    rcases eq_or_lt_of_le h2 with e | e
    · rw [e]
      simpa using hb
    · nlinarith [mul_le_mul_of_nonneg_left hb.le h1, mul_lt_mul_of_pos_left ha (sub_pos.2 e)]
  linarith [mul_lt_mul_of_pos_right hm
    (show 0 < 1 - smoothStep (1 / 3 : ℝ) (2 / 3) (6 * z - 3) / 2 by linarith)]

/-- A standard leg stays in the unit interval. -/
theorem stepPath_mem {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (z : ℝ) :
    stepPath a b z ∈ Ioo (0 : ℝ) 1 := by
  have h0 := smoothStep_nonneg (1 / 3 : ℝ) (2 / 3) (6 * z - 3)
  have h1 := smoothStep_le_one (1 / 3 : ℝ) (2 / 3) (6 * z - 3)
  obtain ⟨hm0, hm1⟩ := MovingPoints.combo_mem_Ioo ha hb
    (smoothStep_nonneg (1 / 3 : ℝ) (2 / 3) (2 * z))
    (smoothStep_le_one (1 / 3 : ℝ) (2 / 3) (2 * z))
  unfold stepPath
  set m := (1 - smoothStep (1 / 3 : ℝ) (2 / 3) (2 * z)) * a +
    smoothStep (1 / 3 : ℝ) (2 / 3) (2 * z) * b
  set t := smoothStep (1 / 3 : ℝ) (2 / 3) (6 * z - 3)
  constructor <;> nlinarith [mul_pos hm0 (show 0 < 1 - t / 2 by linarith),
    mul_pos (sub_pos.2 hm1) (show 0 < 1 - t / 2 by linarith)]

/-- A standard leg ends over the middle half. -/
theorem stepPath_end (a b : ℝ) : stepPath a b (2 / 3) = b / 2 + 1 / 4 := by
  have h1 : smoothStep (1 / 3 : ℝ) (2 / 3) (2 * (2 / 3)) = 1 :=
    smoothStep_of_ge (by norm_num) (by norm_num)
  have h2 : smoothStep (1 / 3 : ℝ) (2 / 3) (6 * (2 / 3) - 3) = 1 :=
    smoothStep_of_ge (by norm_num) (by norm_num)
  rw [stepPath, h1, h2]
  ring

/-- The standard legs with given heights, and their square. -/
def stepCurves (k : Bool) (a b : Fin n → ℝ) (Z : Fin n → ℝ → ℝ) :
    PlanarCurves (descGraph n k) where
  curve j s := (stepPath (a j) (b j) (Z j s), Z j s)
  across _ q := 1 / 4 + q.1 / 2
  low _ := 2 / 3
  high _ := 1 / 6

/-- The standard square increases along its levels. -/
theorem fderiv_standard_across (q : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => 1 / 4 + q.1 / 2) q (1, 0) = 1 / 2 := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => 1 / 4 + q.1 / 2)
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    ((hasFDerivAt_fst.const_mul (2 : ℝ)⁻¹).const_add (1 / 4)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by ring)
  rw [h.fderiv]
  simp

/-- Standard legs descend. -/
theorem isDescending_stepCurves {a b : Fin n → ℝ} (ha : StrictMono a) (hb : StrictMono b)
    (ha' : ∀ j, a j ∈ Ioo (0 : ℝ) 1) (hb' : ∀ j, b j ∈ Ioo (0 : ℝ) 1) {Z : Fin n → ℝ → ℝ}
    (hZ : ∀ j, ContDiff ℝ ∞ (Z j)) (hpos : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (Z j) s)
    (h0 : ∀ j, Z j 0 = 0) (h1 : ∀ j, Z j 1 = 2 / 3) :
    IsDescending (stepCurves k a b Z) a where
  contDiff j := ((contDiff_stepPath _ _).comp (hZ j)).prodMk (hZ j)
  rises j s hs := by
    have hd : HasDerivAt (fun s => (stepPath (a j) (b j) (Z j s), Z j s))
        (deriv (fun s => stepPath (a j) (b j) (Z j s)) s, deriv (Z j) s) s :=
      ((((contDiff_stepPath _ _).comp (hZ j)).differentiable (by simp) s).hasDerivAt).prodMk
        (((hZ j).differentiable (by simp) s).hasDerivAt)
    show 0 < (deriv (fun s => (stepPath (a j) (b j) (Z j s), Z j s)) s).2
    rw [hd.deriv]
    exact hpos j s hs
  start j := by
    show (stepPath _ _ (Z j 0), Z j 0) = _
    rw [h0, stepPath_of_le _ _ (by norm_num)]
  vertical j := by
    have h : ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), Z j s ≤ 1 / 6 :=
      mem_nhdsWithin_of_mem_nhds ((hZ j).continuous.continuousAt.preimage_mem_nhds
        (Iic_mem_nhds (by rw [h0]; norm_num)))
    filter_upwards [h] with s hs using stepPath_of_le _ _ hs
  height j := h1 j
  below j := by
    show stepPath _ _ (Z j 1) ∈ Ioo (1 / 4 + (0 : ℝ) / 2) (1 / 4 + (1 : ℝ) / 2)
    rw [h1, stepPath_end]
    exact ⟨by linarith [(hb' j).1], by linarith [(hb' j).2]⟩
  ordered j l hjl s _ s' _ e := by
    show stepPath _ _ (Z j s) < stepPath _ _ (Z l s')
    rw [show Z j s = Z l s' from e]
    exact stepPath_lt (ha hjl) (hb hjl) _
  inside j s _ := stepPath_mem (ha' j) (hb' j) _
  contDiff_across := contDiff_const.add (contDiff_fst.div_const 2)
  across_increases q _ := by
    show 0 < fderiv ℝ (fun q : ℝ × ℝ => 1 / 4 + q.1 / 2) q (1, 0)
    rw [fderiv_standard_across]
    norm_num
  across_mem q hq := by
    show 1 / 4 + q.1 / 2 ∈ Ioo (0 : ℝ) 1
    exact ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  low_pos := by norm_num [stepCurves]
  high_pos := by norm_num [stepCurves]
  top_lt := by norm_num [stepCurves]

/-! ### Deformations -/

/-- The curves and squares between two systems. -/
def betweenCurves (P Q : PlanarCurves (descGraph n k)) (u : ℝ) :
    PlanarCurves (descGraph n k) where
  curve j s := (1 - u) • P.curve j s + u • Q.curve j s
  across c q := (1 - u) * P.across c q + u * Q.across c q
  low c := (1 - u) * P.low c + u * Q.low c
  high c := (1 - u) * P.high c + u * Q.high c

/-- A combination of two positive numbers is positive. -/
theorem combo_pos {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < (1 - u) * x + u * y := by
  rcases eq_or_lt_of_le hu.2 with rfl | e
  · simpa using hy
  · nlinarith [mul_pos (sub_pos.2 e) hx, mul_nonneg hu.1 hy.le]

namespace IsDescending

variable {P Q : PlanarCurves (descGraph n k)} {y : Fin n → ℝ}

/-- Descending legs whose heights are proportional are joined by descending legs. -/
theorem between (hP : IsDescending P y) (hQ : IsDescending Q y) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ j s, (Q.curve j s).2 = κ * (P.curve j s).2) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsDescending (betweenCurves P Q u) y := by
  have hd : ∀ j s, HasDerivAt ((betweenCurves P Q u).curve j)
      ((1 - u) • deriv (P.curve j) s + u • deriv (Q.curve j) s) s := fun j s =>
    (((hP.contDiff j).differentiable (by simp) s).hasDerivAt.const_smul (1 - u)).add
      (((hQ.contDiff j).differentiable (by simp) s).hasDerivAt.const_smul u)
  have hsc : ∀ j s, ((betweenCurves P Q u).curve j s).2 =
      ((1 - u) * 1 + u * κ) * (P.curve j s).2 := fun j s => by
    simp [betweenCurves, hκ]
    ring
  refine
    { contDiff := fun j => ((hP.contDiff j).const_smul _).add ((hQ.contDiff j).const_smul _)
      rises := fun j s hs => ?_
      start := fun j => ?_
      vertical := fun j => ?_
      height := fun j => ?_
      below := fun j => ?_
      ordered := fun j l hjl s hs s' hs' e => ?_
      inside := fun j s hs => ?_
      contDiff_across := (contDiff_const.mul hP.contDiff_across).add
        (contDiff_const.mul hQ.contDiff_across)
      across_increases := fun q hq => ?_
      across_mem := fun q hq => ?_
      low_pos := combo_pos hP.low_pos hQ.low_pos hu
      high_pos := combo_pos hP.high_pos hQ.high_pos hu
      top_lt := ?_ }
  · rw [(hd j s).deriv]
    simpa using combo_pos (hP.rises j s hs) (hQ.rises j s hs) hu
  · simp [betweenCurves, hP.start, hQ.start]
    ring
  · filter_upwards [hP.vertical j, hQ.vertical j] with s h1 h2
    simp [betweenCurves, h1, h2]
    ring
  · simp [betweenCurves, hP.height, hQ.height]
  · have hb := hP.below j
    have hb' := hQ.below j
    simp only [betweenCurves, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    constructor
    · nlinarith [combo_pos (sub_pos.2 hb.1) (sub_pos.2 hb'.1) hu]
    · nlinarith [combo_pos (sub_pos.2 hb.2) (sub_pos.2 hb'.2) hu]
  · rw [hsc, hsc] at e
    have e' := mul_left_cancel₀ (combo_pos one_pos hκ0 hu).ne' e
    have h1 := hP.ordered j l hjl s hs s' hs' e'
    have h2 := hQ.ordered j l hjl s hs s' hs' (by rw [hκ, hκ, e'])
    simp only [betweenCurves, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith [combo_pos (sub_pos.2 h1) (sub_pos.2 h2) hu]
  · simp only [betweenCurves, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    exact MovingPoints.combo_mem_Ioo (hP.inside j s hs) (hQ.inside j s hs) hu.1 hu.2
  · have h : HasFDerivAt ((betweenCurves P Q u).across 0)
        ((1 - u) • fderiv ℝ (P.across 0) q + u • fderiv ℝ (Q.across 0) q) q :=
      ((hP.contDiff_across.differentiable (by simp) q).hasFDerivAt.const_mul _).add
        ((hQ.contDiff_across.differentiable (by simp) q).hasFDerivAt.const_mul _)
    rw [h.fderiv]
    simpa using combo_pos (hP.across_increases q hq) (hQ.across_increases q hq) hu
  · exact MovingPoints.combo_mem_Ioo (hP.across_mem q hq) (hQ.across_mem q hq) hu.1 hu.2
  · simp only [betweenCurves]
    nlinarith [combo_pos (sub_pos.2 hP.top_lt) (sub_pos.2 hQ.top_lt) hu]

end IsDescending

/-! ### The value -/

/-- A ribbon that runs through a retracted one, in the same direction and with the same
horizontal framing, has its points. -/
theorem exists_piece_iff {V : Type*} (top : Bool) {γ η : ℝ → ℝ × ℝ × ℝ} {c e σ s : ℝ}
    (hc : 0 < c) (hη : DifferentiableAt ℝ η (c * s + e))
    (hγ : γ =ᶠ[𝓝 s] fun s => squeeze top (η (c * s + e))) (X : V)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V) :
    (∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ w : ℝ, z = (γ s, (a * σ) • deriv γ s,
        b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + w • deriv γ s, X)) ↔
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ w : ℝ, z = (squeeze top (η (c * s + e)),
        squeezeL ((a * σ) • deriv η (c * s + e)),
        squeezeL (b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + w • deriv η (c * s + e)), X) := by
  have hd : deriv γ s = c • squeezeL (deriv η (c * s + e)) := by
    rw [hγ.deriv_eq]
    have hl : HasDerivAt (fun s => c * s + e) c s := (hasDerivAt_const_mul c).add_const e
    exact ((hasFDerivAt_squeeze top (η (c * s + e))).comp_hasDerivAt s
      (hη.hasDerivAt.scomp s hl)).deriv.trans (map_smul _ _ _)
  have hν : squeezeL ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (1, 0, 0) := by simp [squeezeL_apply]
  simp only [hd, hγ.eq_of_nhds, map_add, map_smul, hν, smul_smul]
  constructor
  · rintro ⟨a, ha, b, hb, w, rfl⟩
    exact ⟨a * c, mul_pos ha hc, b, hb, w * c, by rw [show a * c * σ = a * σ * c by ring]⟩
  · rintro ⟨a, ha, b, hb, w, rfl⟩
    refine ⟨a / c, div_pos ha hc, b, hb, w / c, ?_⟩
    rw [show a / c * σ * c = a * σ by field_simp, div_mul_cancel₀ w hc.ne']

variable {R : Type u} [CommRing R] (v : Rˣ)

/-- The signed colours of a row. -/
theorem ends_rowW_replicate (k : Bool) : ∀ m, ends (rowW (R := R) (n := n) v k m) =
    List.replicate m (colour v, k)
  | 0 => rfl
  | m + 1 => by
    show [(colour v, k)] ++ ends (rowW v k m) = _
    rw [ends_rowW_replicate k m]
    rfl

/-- The place of the `j`-th point of a row. -/
def rowEndPlace (k : Bool) (j : Fin n) : ℝ :=
  rowY (rowW (R := R) (n := n) v k n)
    (Fin.cast (by rw [ends_rowW_replicate, List.length_replicate]) j)

/-- **The stack of a slide and a drawn coupon**: standard legs with linear heights have the
weights of the vertex as entries. -/
theorem entry_presentedVal_stepCurves {y : Fin n → ℝ} (hy : StrictMono y)
    (hy' : ∀ j, y j ∈ Ioo (0 : ℝ) 1) {A B : Boundary (VectorCat R n v)}
    (hAp : A.pts = range fun j => (((1 : ℝ) / 2, y j), ((1 : ℝ), (0 : ℝ)), colour v, k))
    (hBp : B.pts = ∅) (hA : A.IsCentred) (hB : B.IsCentred) {D : Diagram A B}
    (hD : D.shape = (stepCurves k y (rowEndPlace v k) fun _ s => 2 / 3 * s).shape
      (descColouring n k v)) (w : Fin n → Fin n) :
    entry (D.presentedVal (VectorCat.isRibbon_twist v) hA hB) (List.ofFn w) [] =
      vertexOut v w := by
  obtain rfl : B = boundary FreeMonoidalCategory.unit := Boundary.eq_of_pts_eq hBp
  set X := rowW (R := R) (n := n) v k n with hX
  set b := rowEndPlace (R := R) (n := n) v k with hbdef
  have hlen : (ends X).length = n := by rw [ends_rowW_replicate, List.length_replicate]
  have hend : ∀ i, rowEnd X i = (colour (R := R) v, k) := fun i => by
    have hm : ∀ a ∈ ends X, a = (colour (R := R) v, k) := by
      rw [hX, ends_rowW_replicate]
      exact fun a => List.eq_of_mem_replicate
    exact hm _ (List.getElem_mem _)
  have hbi : ∀ i : Fin (ends X).length, b (Fin.cast hlen i) = rowY X i := fun i => rfl
  have hb : StrictMono b := fun i j hij => strictMono_rowY _ (by exact hij)
  have hb' : ∀ j, b j ∈ Ioo (0 : ℝ) 1 := fun j => rowY_mem _ _
  set L := Lanes.slide y b hy' hb' hy.injective fun i j hij => hb (hy.lt_iff_lt.1 hij) with hL
  set W := strandTracks (R := R) (n := n) v L fun _ => !k
  -- the slide
  have h0 : A.pts = (W.boundary 0).pts := by
    rw [hAp]
    refine congrArg range (funext fun j => ?_)
    show _ = (L.pos j 0, ((1 : ℝ), (0 : ℝ)), colour v, !!k)
    rw [hL, Lanes.slide_pos_zero, Bool.not_not]
  have h1 : (boundary X).pts = (W.boundary 1).pts := by
    ext a
    rw [mem_boundary_pts_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨Fin.cast hlen i, ?_⟩
      show (L.pos _ 1, ((1 : ℝ), (0 : ℝ)), colour v, !!k) = _
      rw [hL, Lanes.slide_pos_one, Bool.not_not, hend, hbi]
    · rintro ⟨j, rfl⟩
      refine ⟨Fin.cast hlen.symm j, ?_⟩
      show (L.pos j 1, ((1 : ℝ), (0 : ℝ)), colour v, !!k) = _
      rw [hL, Lanes.slide_pos_one, Bool.not_not, hend]
      rfl
  obtain ⟨F, hF⟩ := W.exists_diagram A (boundary X) h0 h1
  set f : obj X ⟶ obj FreeMonoidalCategory.unit := rowHom v (rowGenIso v k n)
  -- the stack
  have hS : F.IsStack (couponDrawing f) D := by
    rw [← D.ofShape_eq _ hD]
    have hlo : ∀ j, ∀ s ≤ (3 / 4 : ℝ),
        (fun s => ((1 / 2 : ℝ), stepPath (y j) (b j) (2 / 3 * s), 2 / 3 * s)) =ᶠ[𝓝 s]
          fun s => squeeze false (W.curve j (4 / 3 * s + 0)) := fun j s hs => by
      filter_upwards [Iio_mem_nhds (show s < 5 / 6 by linarith)] with u hu
      rw [stepPath, smoothStep_of_le (by norm_num)
        (show 6 * (2 / 3 * u) - 3 ≤ 1 / 3 by linarith [mem_Iio.1 hu])]
      simp [squeeze, MovingPoints.curve, W, L, Lanes.tracks, Lanes.slide, level,
        show 2 * (2 / 3 * u) = 4 / 3 * u by ring]
      ring
    have hhi : ∀ j, ∀ s ≥ (3 / 4 : ℝ),
        (fun s => ((1 / 2 : ℝ), stepPath (y j) (b j) (2 / 3 * s), 2 / 3 * s)) =ᶠ[𝓝 s]
          fun s => squeeze true (leg false (b j) (4 * s + -3)) := fun j s hs => by
      filter_upwards [Ioi_mem_nhds (show 1 / 2 < s by linarith)] with u hu
      rw [stepPath, smoothStep_of_ge (by norm_num)
        (show 2 / 3 ≤ 2 * (2 / 3 * u) by linarith [mem_Ioi.1 hu]), leg_apply]
      simp only [squeeze, level, legStep, Bool.false_eq_true, if_false, if_true,
        show 6 * (2 / 3 * u) - 3 = 4 * u + -3 by ring]
      exact Prod.ext rfl (Prod.ext (by ring) (by ring))
    have dlo : ∀ j t, DifferentiableAt ℝ (W.curve j) t := fun j t =>
      (W.contDiff_curve j).differentiable (by simp) t
    have dhi : ∀ j t, DifferentiableAt ℝ (leg false (b j)) t := fun j t =>
      (contDiff_leg _ _).differentiable (by simp) t
    have hG : ∀ i, (couponDrawing f).strand (legEquivFin X .unit (.inl i)) =
          leg false (rowY X i) ∧
        (couponDrawing f).graph.dir (legEquivFin X .unit (.inl i)) = k ∧
        (couponDrawing f).colouring.ribbon (legEquivFin X .unit (.inl i)) = colour v := fun i => by
      refine ⟨?_, ?_, ?_⟩
      · show legCurve ((legEquivFin X .unit).symm _) = _
        rw [Equiv.symm_apply_apply]
        rfl
      · show legDir ((legEquivFin X .unit).symm _) = _
        rw [Equiv.symm_apply_apply]
        exact congrArg Prod.snd (hend i)
      · show legCol ((legEquivFin X .unit).symm _) = _
        rw [Equiv.symm_apply_apply]
        exact congrArg Prod.fst (hend i)
    refine ⟨?_, ?_⟩
    · rw [Figure.map_squeeze, Figure.map_squeeze, hF]
      ext z
      constructor
      · rintro ⟨(j : Fin n), s, hs, hz⟩
        rcases le_total s (3 / 4) with h | h
        · obtain ⟨a, ha, c, hc, w, rfl⟩ := (exists_piece_iff false (by norm_num) (dlo j _)
            (hlo j s h) (colour v) z).1 hz
          refine Or.inl ⟨_, ⟨j, 4 / 3 * s + 0, ⟨by linarith [hs.1], by linarith⟩, a, ha, c, hc,
            w, rfl⟩, ?_⟩
          simp [W, MovingPoints.deriv_curve, MovingPoints.normal, Lanes.tracks]
          rfl
        · obtain ⟨a, ha, c, hc, w, rfl⟩ := (exists_piece_iff true (by norm_num) (dhi j _)
            (hhi j s h) (colour v) z).1 hz
          refine Or.inr ⟨_, ⟨legEquivFin X .unit (.inl (Fin.cast hlen.symm j)), 4 * s + -3,
            ⟨by linarith, by linarith [hs.2]⟩, a, ha, c, hc, w, rfl⟩, ?_⟩
          obtain ⟨e1, e2, e3⟩ := hG (Fin.cast hlen.symm j)
          rw [e1, e2, e3, ← hbi]
          rfl
      · rintro (⟨_, ⟨j, t, ht, a, ha, c, hc, w, rfl⟩, rfl⟩ |
          ⟨_, ⟨r, t, ht, a, ha, c, hc, w, rfl⟩, rfl⟩)
        · refine ⟨j, 3 / 4 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
            (exists_piece_iff false (c := 4 / 3) (e := 0) (by norm_num) (dlo j _)
              (hlo j _ (by linarith [ht.2])) (colour v) _).2 ⟨a, ha, c, hc, w, ?_⟩⟩
          simp [W, MovingPoints.deriv_curve, MovingPoints.normal, Lanes.tracks,
            show 4 / 3 * (3 / 4 * t) = t by ring]
          rfl
        · obtain ⟨i | i, rfl⟩ := (legEquivFin X .unit).surjective r
          · refine ⟨Fin.cast hlen i, (t + 3) / 4, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
              (exists_piece_iff true (c := 4) (e := -3) (by norm_num) (dhi _ _)
                (hhi _ _ (by linarith [ht.1])) (colour v) _).2 ⟨a, ha, c, hc, w, ?_⟩⟩
            obtain ⟨e1, e2, e3⟩ := hG i
            rw [e1, e2, e3, ← hbi, show 4 * ((t + 3) / 4) + -3 = t by ring]
            rfl
          · exact i.elim0
    · rw [Figure.map_squeeze, Figure.map_squeeze, hF]
      rw [show W.figure.2 = ∅ from rfl, image_empty, empty_union]
      refine Eq.trans ?_ (range_comp _ _)
      refine congrArg range (funext fun c => Prod.ext ?_ ?_)
      · funext q
        show ((1 / 2 : ℝ), (1 / 4 + q.1.1 / 2, 2 / 3 + 1 / 6 * q.1.2)) =
          squeeze true (RibbonDiagramB.square q.1)
        rw [square_eq_flatPlaque]
        simp only [squeeze, flatPlaque, level, if_true]
        exact Prod.ext rfl (Prod.ext (by ring) (by ring))
      · show Arrow.mk (eqToHom _ ≫ _) = Arrow.mk (eqToHom _ ≫ _ ≫ eqToHom _)
        have h0 : tensorList (endObjs X) =
            tensorList (List.replicate n (⟨.gen (!k)⟩ : VectorCat R n v)) := by
          rw [endObjs_eq_map, ends_rowW_replicate, List.map_replicate]
          cases k <;> rfl
        refine Eq.trans ?_ (Assembly.arrow_mk_eqToHom _ _ _).symm
        refine Eq.trans ?_ (congrArg Arrow.mk (eqToHom_listPowIso_comp_vertexColour v
          (Preserves.rowGenIso v k n) h0))
        exact (arrow_mk_eqToHom_comp _ _).trans (arrow_mk_eqToHom_comp _ _).symm
  -- the value
  rw [hS.presentedVal_eq (VectorCat.isRibbon_twist v) hA (isCentred_boundary X) hB]
  have hFv := (sameEntries_lanesVal L (fun _ => !k) hA (isCentred_boundary X) h0 h1 hF).trans
    (sameEntries_lanesVal_slide hy' hb' hy.injective (fun i j hij => hb (hy.lt_iff_lt.1 hij))
      (fun _ => !k) (X := (boundary X).evalObj) (by
        rw [Boundary.eq_of_pts_eq h1]
        exact strandCount_strandTracks L _ 1))
  rw [(hFv.comp (SameEntries.refl _)).2.2, Category.id_comp,
    entry_presentedVal_of_hasValue (hasValue_presentedVal _ (RibbonDiagramB.coupon X .unit f))
      (figure_couponDrawing f)]
  exact entry_rowHom v (Preserves.rowGenIso v k n) w

variable {v}

/-- **The entries of a vertex above descending legs are its weights.** -/
theorem IsDescending.entry_presentedVal {P : PlanarCurves (descGraph n k)} {y : Fin n → ℝ}
    (h : IsDescending P y) {A B : Boundary (VectorCat R n v)}
    (hAp : A.pts = range fun j => (((1 : ℝ) / 2, y j), ((1 : ℝ), (0 : ℝ)), colour v, k))
    (hBp : B.pts = ∅) (hA : A.IsCentred) (hB : B.IsCentred) {D : Diagram A B}
    (hD : D.shape = P.shape (descColouring n k v)) (w : Fin n → Fin n) :
    entry (D.presentedVal (VectorCat.isRibbon_twist v) hA hB) (List.ofFn w) [] =
      vertexOut v w := by
  set hθ := VectorCat.isRibbon_twist (R := R) (n := n) v
  set b := rowEndPlace (R := R) (n := n) v k
  have hb : StrictMono b := fun i j hij => strictMono_rowY _ (by exact hij)
  have hb' : ∀ j, b j ∈ Ioo (0 : ℝ) 1 := fun j => rowY_mem _ _
  set κ := 2 / 3 / P.low 0 with hκ
  have hκ0 : 0 < κ := div_pos (by norm_num) h.low_pos
  set Z : Fin n → ℝ → ℝ := fun j s => κ * (P.curve j s).2
  have hZ : ∀ j, ContDiff ℝ ∞ (Z j) := fun j => contDiff_const.mul (h.contDiff j).snd
  have hZd : ∀ j s, deriv (Z j) s = κ * (deriv (P.curve j) s).2 := fun j s => by
    have hd : HasDerivAt (fun s => (P.curve j s).2) (deriv (P.curve j) s).2 s :=
      ((h.contDiff j).differentiable (by simp) s).hasDerivAt.snd
    exact (hd.const_mul κ).deriv
  have hQ := isDescending_stepCurves (k := k) h.strictMono_start hb h.start_mem hb' hZ
    (fun j s hs => by rw [hZd]; exact mul_pos hκ0 (h.rises j s hs))
    (fun j => by simp [Z, h.start]) (fun j => by
      simp only [Z, h.height, hκ]
      field_simp [h.low_pos.ne'])
  -- first the places, then the heights
  obtain ⟨D₁, hD₁⟩ := hQ.exists_diagram hAp hBp
  have e1 : D.presentedVal hθ hA hB = D₁.presentedVal hθ hA hB := by
    refine PlanarCurves.presentedVal_eq_of_family hθ (betweenCurves P (stepCurves k y b Z))
      (fun r => ?_) (fun c => ?_) (fun c => ?_) (fun c => ?_)
      (fun u hu => (h.between hQ hκ0 (fun j s => rfl) hu).isGood hAp hBp) hA hB ?_ ?_
    · exact (((contDiff_const.sub contDiff_fst).smul ((h.contDiff r).comp contDiff_snd))).add
        (contDiff_fst.smul ((hQ.contDiff r).comp contDiff_snd))
    · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ((contDiff_const.sub contDiff_fst).mul (h.contDiff_across.comp contDiff_snd)).add
        (contDiff_fst.mul (hQ.contDiff_across.comp contDiff_snd))
    · exact ((contDiff_const.sub contDiff_id).mul contDiff_const).add
        (contDiff_id.mul contDiff_const)
    · exact ((contDiff_const.sub contDiff_id).mul contDiff_const).add
        (contDiff_id.mul contDiff_const)
    · rw [hD, show betweenCurves P (stepCurves k y b Z) 0 = P by cases P; simp [betweenCurves]]
    · rw [hD₁, show betweenCurves P (stepCurves k y b Z) 1 = stepCurves k y b Z by
        simp [betweenCurves, stepCurves]]
  set W : ℝ → Fin n → ℝ → ℝ := fun u j s => (1 - u) * Z j s + u * (2 / 3 * s)
  have hW : ∀ u ∈ Icc (0 : ℝ) 1, IsDescending (stepCurves k y b (W u)) y := fun u hu => by
    refine isDescending_stepCurves h.strictMono_start hb h.start_mem hb'
      (fun j => (contDiff_const.mul (hZ j)).add (contDiff_const.mul
        (contDiff_const.mul contDiff_id))) (fun j s hs => ?_)
      (fun j => by simp [W, Z, h.start]) (fun j => ?_)
    · have hd : HasDerivAt (W u j) ((1 - u) * deriv (Z j) s + u * (2 / 3)) s :=
        (((hZ j).differentiable (by simp) s).hasDerivAt.const_mul _).add
          ((hasDerivAt_const_mul (2 / 3 : ℝ)).const_mul u)
      rw [hd.deriv, hZd]
      exact combo_pos (mul_pos hκ0 (h.rises j s hs)) (by norm_num) hu
    · simp only [W, Z, h.height, hκ]
      field_simp [h.low_pos.ne']
      ring
  obtain ⟨D₂, hD₂⟩ := (hW 1 (right_mem_Icc.2 zero_le_one)).exists_diagram hAp hBp
  have e2 : D₁.presentedVal hθ hA hB = D₂.presentedVal hθ hA hB := by
    refine PlanarCurves.presentedVal_eq_of_family hθ (fun u => stepCurves k y b (W u))
      (fun r => ?_) (fun _ => ?_) (fun _ => contDiff_const) (fun _ => contDiff_const)
      (fun u hu => (hW u hu).isGood hAp hBp) hA hB ?_ hD₂
    · have hw : ContDiff ℝ ∞ fun z : ℝ × ℝ => W z.1 r z.2 :=
        ((contDiff_const.sub contDiff_fst).mul ((hZ r).comp contDiff_snd)).add
          (contDiff_fst.mul (contDiff_const.mul contDiff_snd))
      exact ((contDiff_stepPath _ _).comp hw).prodMk hw
    · exact contDiff_const.add (contDiff_snd.fst.div_const 2)
    · simp [hD₁, W]
  rw [e1, e2]
  refine entry_presentedVal_stepCurves v h.strictMono_start h.start_mem hAp hBp hA hB ?_ w
  simp [hD₂, W, b]

end Skein.SLnCounit

end
