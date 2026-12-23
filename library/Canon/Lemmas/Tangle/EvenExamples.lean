/-
Tangles whose end points stand over integer points of the boundary lines, for use as examples and
counterexamples of tangles with standard ends: vertical strands over `1, …, k`, an arch with
vertical feet, a crossing of the strands over `1` and `2`, a half circle over `1` and `2`, two
strands that leave the plane `y = 0` at their lower ends, an arch beside a circle, and two strands
beside a hanging arch.  The file gives the sets of end points and the velocities near the end
points of tangles whose arcs are such curves, and general facts on tangles whose set of end
points is prescribed: the number of arcs, the points on the faces of the box, the vertical
collars, the lengths of the words of signs.  Further sections show that whether the arcs are
vertical near their ends depends only on the image of the tangle, and that products, rescalings
and juxtapositions of tangles keep the arcs vertical near their ends and the end points over the
expected positions.
-/
import Canon.Tangle.Elementary
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.ProductWords
import Canon.Lemmas.Tangle.Rescale
import Canon.Lemmas.Tangle.WordExamples
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

open Set
open scoped ContDiff Topology

namespace TangleB

/-! ### Points over a set of positions -/

/-- The points `(x, 0, z)` at the height `z` in the plane `y = 0` over a set `S` of positions
`x`. -/
def pointsOver (S : Set ℝ) (z : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (fun x : ℝ => (x, (0 : ℝ), z)) '' S

/-- A point lies over `S` at the height `z` when its position is in `S`, it is in the plane
`y = 0` and its height is `z`. -/
theorem mem_pointsOver {S : Set ℝ} {z : ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ pointsOver S z ↔ q.1 ∈ S ∧ q.2.1 = 0 ∧ q.2.2 = z := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨q.1, h1, Prod.ext rfl (Prod.ext h2.symm h3.symm)⟩

/-- The points over a set of two positions. -/
theorem pointsOver_pair (x y z : ℝ) : pointsOver {x, y} z = {(x, 0, z), (y, 0, z)} :=
  image_pair _ _ _

/-- There is no point over the empty set of positions. -/
theorem pointsOver_empty (z : ℝ) : pointsOver ∅ z = ∅ :=
  image_empty _

/-- The sets of points at the heights `0` and `1` over two sets of positions determine these two
sets. -/
theorem pointsOver_union_eq_iff {S₀ S₁ S₀' S₁' : Set ℝ} :
    pointsOver S₀ 0 ∪ pointsOver S₁ 1 = pointsOver S₀' 0 ∪ pointsOver S₁' 1 ↔
      S₀ = S₀' ∧ S₁ = S₁' := by
  constructor
  · intro h
    constructor
    · ext x
      have := congrArg (fun A : Set (ℝ × ℝ × ℝ) => (x, (0 : ℝ), (0 : ℝ)) ∈ A) h
      simpa [mem_pointsOver] using this
    · ext x
      have := congrArg (fun A : Set (ℝ × ℝ × ℝ) => (x, (0 : ℝ), (1 : ℝ)) ∈ A) h
      simpa [mem_pointsOver] using this
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The points `(k, 0, z)` for the integers `k` from `1` to `j` are the points over the positions
`1, …, j`. -/
theorem image_natCast_Icc_eq_pointsOver (j : ℕ) (z : ℝ) :
    (fun k : ℕ => ((k : ℝ), (0 : ℝ), z)) '' Icc 1 j =
      pointsOver ((fun k : ℕ => (k : ℝ)) '' Icc 1 j) z := by
  rw [pointsOver, image_image]

/-- The set of positions `1, …, j` determines `j`. -/
theorem natCast_image_Icc_injective {j j' : ℕ}
    (h : (fun k : ℕ => (k : ℝ)) '' Icc 1 j = (fun k : ℕ => (k : ℝ)) '' Icc 1 j') : j = j' := by
  have h' : Icc 1 j = Icc 1 j' := Nat.cast_injective.image_injective h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : j' ∈ Icc 1 j := by
      rw [h']
      exact ⟨by omega, le_rfl⟩
    have := this.2
    omega
  · have : j ∈ Icc 1 j' := by
      rw [← h']
      exact ⟨by omega, le_rfl⟩
    have := this.2
    omega

/-- The set of positions `1, …, j` is empty exactly when `j = 0`. -/
theorem natCast_image_Icc_eq_empty_iff (j : ℕ) :
    (fun k : ℕ => (k : ℝ)) '' Icc 1 j = ∅ ↔ j = 0 := by
  rw [image_eq_empty, Icc_eq_empty_iff]
  omega

/-- The set of positions `1, …, j` is the pair `1, 2` exactly when `j = 2`. -/
theorem natCast_image_Icc_eq_pair_iff (j : ℕ) :
    (fun k : ℕ => (k : ℝ)) '' Icc 1 j = {1, 2} ↔ j = 2 := by
  have h2 : (fun k : ℕ => (k : ℝ)) '' Icc 1 2 = {1, 2} := by
    have : (Icc 1 2 : Set ℕ) = {1, 2} := by
      ext k
      simp only [mem_Icc, mem_insert_iff, mem_singleton_iff]
      omega
    rw [this, image_pair]
    norm_num
  constructor
  · intro h
    exact natCast_image_Icc_injective (h.trans h2.symm)
  · rintro rfl
    exact h2

/-- Two sets of integer points on the lines at the heights `0` and `1` agree only when they have
the same numbers of points on each line. -/
theorem integerPoints_union_injective {j₀ j₁ j₀' j₁' : ℕ}
    (h : (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 j₀ ∪
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 j₁ =
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 j₀' ∪
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 j₁') : j₀ = j₀' ∧ j₁ = j₁' := by
  simp only [image_natCast_Icc_eq_pointsOver] at h
  obtain ⟨h0, h1⟩ := pointsOver_union_eq_iff.1 h
  exact ⟨natCast_image_Icc_injective h0, natCast_image_Icc_injective h1⟩

/-! ### Tangles with a prescribed set of end points -/

variable {a c : ℕ}

/-- A tangle whose end points are the points over `S₀` at the height `0` and over `S₁` at the
height `1` has its end points at the integer points `1, …, j₀` and `1, …, j₁` of these lines
exactly when `S₀` and `S₁` are these sets of integers. -/
theorem range_endPoint_eq_iff {T : TangleB a c} {S₀ S₁ : Set ℝ}
    (hT : range T.endPoint = pointsOver S₀ 0 ∪ pointsOver S₁ 1) (j₀ j₁ : ℕ) :
    range T.endPoint =
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 j₀ ∪
          (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 j₁ ↔
      S₀ = (fun k : ℕ => (k : ℝ)) '' Icc 1 j₀ ∧ S₁ = (fun k : ℕ => (k : ℝ)) '' Icc 1 j₁ := by
  rw [hT, image_natCast_Icc_eq_pointsOver, image_natCast_Icc_eq_pointsOver,
    pointsOver_union_eq_iff]

/-- The end points of a tangle with one arc. -/
theorem range_endPoint_one (T : TangleB 1 c) : range T.endPoint = {T.arc 0 0, T.arc 0 1} := by
  ext q
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨(0, false), rfl⟩
    · exact ⟨(0, true), by simp [endPoint]⟩

/-- The end points of a tangle with two arcs. -/
theorem range_endPoint_two (T : TangleB 2 c) :
    range T.endPoint = {T.arc 0 0, T.arc 0 1, T.arc 1 0, T.arc 1 1} := by
  ext q
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩
    fin_cases i <;> cases b <;> simp [endPoint]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(0, false), rfl⟩
    · exact ⟨(0, true), by simp [endPoint]⟩
    · exact ⟨(1, false), rfl⟩
    · exact ⟨(1, true), by simp [endPoint]⟩

/-- A tangle without arcs has no end points. -/
theorem range_endPoint_zero (T : TangleB 0 c) : range T.endPoint = ∅ := by
  rw [range_eq_empty_iff]
  exact ⟨fun e => e.1.elim0⟩

/-- The points of the bottom line among the integer points of the lines at the heights `0` and
`1`. -/
theorem integerPoints_union_inter_zero (j₀ j₁ : ℕ) :
    ((fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 j₀ ∪
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 j₁) ∩ {p | p.2.2 = 0} =
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 j₀ := by
  ext q
  constructor
  · rintro ⟨hq | ⟨k, -, rfl⟩, hz⟩
    · exact hq
    · exact absurd hz one_ne_zero
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Or.inl ⟨k, hk, rfl⟩, rfl⟩

/-- The points of the line at the height `1` among the integer points of the lines at the heights
`0` and `1`. -/
theorem integerPoints_union_inter_one (j₀ j₁ : ℕ) :
    ((fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 j₀ ∪
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 j₁) ∩ {p | p.2.2 = 1} =
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 j₁ := by
  ext q
  constructor
  · rintro ⟨⟨k, -, rfl⟩ | hq, hz⟩
    · exact absurd hz zero_ne_one
    · exact hq
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Or.inr ⟨k, hk, rfl⟩, rfl⟩

/-- In a tangle of height `1` whose end points are the integer points `1, …, j₀` of the bottom
line and `1, …, j₁` of the top line, these are all the points of the tangle on the bottom face
and on the top face. -/
theorem carrier_inter_of_range_endPoint (T : TangleB a c) (hh : T.height = 1) {j₀ j₁ : ℕ}
    (h : range T.endPoint =
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 j₀ ∪
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 j₁) :
    T.carrier ∩ {p | p.2.2 = 0} = (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 j₀ ∧
      T.carrier ∩ {p | p.2.2 = 1} = (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 j₁ := by
  have hr := T.range_endPoint
  rw [h, hh] at hr
  constructor
  · rw [← integerPoints_union_inter_zero j₀ j₁, hr]
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq]
    tauto
  · rw [← integerPoints_union_inter_one j₀ j₁, hr]
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq]
    tauto

/-- There are `j` points `(k, 0, z)` with `k` an integer from `1` to `j`. -/
theorem ncard_image_natCast_Icc (j : ℕ) (z : ℝ) :
    ((fun k : ℕ => ((k : ℝ), (0 : ℝ), z)) '' Icc 1 j).ncard = j := by
  have hinj : Function.Injective fun k : ℕ => ((k : ℝ), (0 : ℝ), z) := fun k k' hk =>
    Nat.cast_injective (congrArg Prod.fst hk)
  rw [ncard_image_of_injective _ hinj, ← Finset.coe_Icc, ncard_coe_finset, Nat.card_Icc]
  omega

/-- A tangle whose end points are the integer points `1, …, j₀` of the bottom line and `1, …, j₁`
of the line at the height `1` has `j₀ + j₁` end points, hence half as many arcs. -/
theorem two_mul_arcs_eq_of_range_endPoint (T : TangleB a c) {j₀ j₁ : ℕ}
    (h : range T.endPoint =
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 j₀ ∪
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 j₁) : 2 * a = j₀ + j₁ := by
  have hl : (range T.endPoint).ncard = 2 * a := by
    rw [← image_univ, ncard_image_of_injective _ T.endPoint_injective, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hdisj : Disjoint ((fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 j₀)
      ((fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 j₁) := by
    rw [disjoint_left]
    rintro q ⟨k, -, rfl⟩ ⟨k', -, hk'⟩
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hk'
    simp at this
  rw [← hl, h, ncard_union_eq hdisj ((finite_Icc 1 j₀).image _) ((finite_Icc 1 j₁).image _),
    ncard_image_natCast_Icc, ncard_image_natCast_Icc]

/-- In a tangle of height `1` whose end points are the integer points `1, …, j₀` of the bottom
line and `1, …, j₁` of the top line, the word of signs of the bottom line has `j₀` letters and
that of the top line has `j₁` letters. -/
theorem length_words_of_range_endPoint (T : TangleB a c) (hh : T.height = 1) {j₀ j₁ : ℕ}
    (h : range T.endPoint =
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 j₀ ∪
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 j₁) :
    T.botWord.length = j₀ ∧ T.topWord.length = j₁ := by
  have hbot : T.endPoint '' {e | T.IsTopEnd e ↔ false = true} =
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 j₀ := by
    ext q
    constructor
    · rintro ⟨e, he, rfl⟩
      have hne : ¬ T.IsTopEnd e := fun ht => by simpa using he.1 ht
      have hmem : T.endPoint e ∈ range T.endPoint := mem_range_self e
      rw [h] at hmem
      rcases hmem with hq | ⟨k, -, hk⟩
      · exact hq
      · exact absurd (by rw [IsTopEnd, ← hk, hh]) hne
    · intro hq
      have hmem : q ∈ range T.endPoint := by
        rw [h]
        exact Or.inl hq
      obtain ⟨e, rfl⟩ := hmem
      refine ⟨e, ⟨fun ht => ?_, fun hf => by simp at hf⟩, rfl⟩
      obtain ⟨k, -, hk⟩ := hq
      rw [IsTopEnd, ← hk, hh] at ht
      norm_num at ht
  have htop : T.endPoint '' {e | T.IsTopEnd e ↔ true = true} =
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 j₁ := by
    ext q
    constructor
    · rintro ⟨e, he, rfl⟩
      have ht : T.IsTopEnd e := he.2 rfl
      have hmem : T.endPoint e ∈ range T.endPoint := mem_range_self e
      rw [h] at hmem
      rcases hmem with ⟨k, -, hk⟩ | hq
      · rw [IsTopEnd, ← hk, hh] at ht
        norm_num at ht
      · exact hq
    · intro hq
      have hmem : q ∈ range T.endPoint := by
        rw [h]
        exact Or.inr hq
      obtain ⟨e, rfl⟩ := hmem
      refine ⟨e, ⟨fun _ => rfl, fun _ => ?_⟩, rfl⟩
      obtain ⟨k, -, hk⟩ := hq
      rw [IsTopEnd, ← hk, hh]
  have hlen : ∀ top : Bool, (T.faceWord top).length =
      {e : Fin a × Bool | T.IsTopEnd e ↔ top = true}.ncard := by
    intro top
    rw [length_faceWord, ← ncard_coe_finset]
    congr 1
    ext e
    simp
  constructor
  · rw [botWord, hlen, ← ncard_image_of_injective _ T.endPoint_injective, hbot,
      ncard_image_natCast_Icc]
  · rw [topWord, hlen, ← ncard_image_of_injective _ T.endPoint_injective, htop,
      ncard_image_natCast_Icc]

/-! ### Velocities of curves that are vertical near their ends -/

namespace Curve

/-- A curve whose velocity is vertical before the parameter `1/3` and after the parameter `2/3`
has vertical velocity on the parameter intervals of length `1/4` at both ends of the unit
interval. -/
theorem vertical_near_ends {γ : ℝ → ℝ × ℝ × ℝ}
    (h0 : ∀ t : ℝ, t < 1 / 3 → (deriv γ t).1 = 0 ∧ (deriv γ t).2.1 = 0)
    (h1 : ∀ t : ℝ, 2 / 3 < t → (deriv γ t).1 = 0 ∧ (deriv γ t).2.1 = 0) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 4) ∪ Icc (1 - 1 / 4) 1, (deriv γ t).1 = 0 ∧ (deriv γ t).2.1 = 0 := by
  rintro t (ht | ht)
  · exact h0 t (by linarith [ht.2])
  · exact h1 t (by linarith [ht.1])

/-- The components of the velocity of a differentiable curve in the directions `x` and `y` are the
derivatives of its first two coordinates. -/
theorem hasDerivAt_fst_snd {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun s => ((γ s).1, (γ s).2.1)) ((deriv γ t).1, (deriv γ t).2.1) t := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  exact h1.prodMk h2

/-- A differentiable curve whose velocity is vertical at all parameters of an interval stays on
one vertical line over that interval. -/
theorem eq_of_deriv_vertical {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) {u v : ℝ}
    (h : ∀ t ∈ Icc u v, (deriv γ t).1 = 0 ∧ (deriv γ t).2.1 = 0) {t : ℝ} (ht : t ∈ Icc u v) :
    (γ t).1 = (γ u).1 ∧ (γ t).2.1 = (γ u).2.1 := by
  have hcont : ContinuousOn (fun s => ((γ s).1, (γ s).2.1)) (Icc u v) :=
    fun s _ => (hasDerivAt_fst_snd (hγ s)).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Ico u v,
      HasDerivWithinAt (fun s => ((γ s).1, (γ s).2.1)) 0 (Ici s) s := by
    intro s hs
    have h0 := hasDerivAt_fst_snd (hγ s)
    obtain ⟨e1, e2⟩ := h s ⟨hs.1, hs.2.le⟩
    rw [e1, e2] at h0
    exact h0.hasDerivWithinAt
  have key := constant_of_has_deriv_right_zero hcont hderiv t ht
  exact ⟨congrArg (fun p : ℝ × ℝ => p.1) key, congrArg (fun p : ℝ × ℝ => p.2) key⟩

end Curve

/-- An arc of a tangle whose velocity is vertical at the parameters of the intervals of length
`ε` at both ends of the unit interval runs there along the vertical lines through its two end
points, in the plane `y = 0`. -/
theorem arc_eq_of_vertical (T : TangleB a c) (i : Fin a) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0) :
    (∀ t ∈ Icc (0 : ℝ) ε, (T.arc i t).1 = (T.arc i 0).1 ∧ (T.arc i t).2.1 = 0) ∧
      ∀ t ∈ Icc (1 - ε) 1, (T.arc i t).1 = (T.arc i 1).1 ∧ (T.arc i t).2.1 = 0 := by
  have hd : Differentiable ℝ (T.arc i) := (T.arc_contDiff i).differentiable (by simp)
  have y0 : (T.arc i 0).2.1 = 0 := (T.arc_zero_mem i).2.2.1
  have y1 : (T.arc i 1).2.1 = 0 := (T.arc_one_mem i).2.2.1
  constructor
  · intro t ht
    have := Curve.eq_of_deriv_vertical hd (fun s hs => h s (Or.inl hs)) ht
    exact ⟨this.1, this.2.trans y0⟩
  · intro t ht
    have h1 : (1 : ℝ) ∈ Icc (1 - ε) 1 := ⟨by linarith, le_rfl⟩
    have e1 := Curve.eq_of_deriv_vertical hd (fun s hs => h s (Or.inr hs)) h1
    have et := Curve.eq_of_deriv_vertical hd (fun s hs => h s (Or.inr hs)) ht
    exact ⟨et.1.trans e1.1.symm, (et.2.trans e1.2.symm).trans y1⟩

/-- Where the velocity of an arc of a tangle is vertical, it is a non-zero multiple of the
vertical unit vector. -/
theorem deriv_arc_eq_of_vertical (T : TangleB a c) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0) :
    ∃ v : ℝ, v ≠ 0 ∧ deriv (T.arc i) t = (0, 0, v) := by
  refine ⟨(deriv (T.arc i) t).2.2, fun hv => ?_, Prod.ext h.1 (Prod.ext h.2 rfl)⟩
  exact T.arc_deriv_ne_zero i t ht (Prod.ext h.1 (Prod.ext h.2 hv))

/-! ### Vertical strands -/

/-- The end points of a tangle whose arcs are vertical strands are the points over their
positions at the heights `0` and `h`, where `h` is the height of the box. -/
theorem range_endPoint_of_strands {k : ℕ} {T : TangleB k c} {p : Fin k → ℝ} {d : Fin k → Bool}
    (hT : ∀ i, T.arc i = Curve.strand (p i) T.height (d i)) :
    range T.endPoint = pointsOver (range p) 0 ∪ pointsOver (range p) T.height := by
  have key : ∀ (i : Fin k) (b : Bool),
      T.endPoint (i, b) = (p i, 0, if b = d i then 0 else T.height) := by
    intro i b
    show T.arc i (if b then 1 else 0) = _
    rw [hT i]
    cases b <;> cases d i <;> simp [Curve.strand]
  ext q
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩
    rw [key]
    by_cases hb : b = d i
    · rw [if_pos hb]
      exact Or.inl ⟨p i, mem_range_self i, rfl⟩
    · rw [if_neg hb]
      exact Or.inr ⟨p i, mem_range_self i, rfl⟩
  · rintro (⟨x, ⟨i, rfl⟩, rfl⟩ | ⟨x, ⟨i, rfl⟩, rfl⟩)
    · exact ⟨(i, d i), by rw [key]; simp⟩
    · exact ⟨(i, !d i), by rw [key]; simp⟩

/-- The velocity of an arc that is a vertical strand is vertical everywhere. -/
theorem deriv_arc_of_strands {k : ℕ} {T : TangleB k c} {p : Fin k → ℝ} {d : Fin k → Bool}
    (hT : ∀ i, T.arc i = Curve.strand (p i) T.height (d i)) (i : Fin k) (t : ℝ) :
    deriv (T.arc i) t = (0, 0, if d i then -T.height else T.height) := by
  rw [hT i]
  exact Curve.deriv_strand (p i) T.height (d i) t

/-- The positions `1, …, k` are pairwise different. -/
theorem integerStrands_pos_injective (k : ℕ) :
    Function.Injective fun i : Fin k => ((i : ℕ) : ℝ) + 1 :=
  fun _ _ h => Fin.ext (Nat.cast_injective (add_right_cancel h))

/-- The positions `1, …, k` lie strictly between `0` and `k + 1`. -/
theorem integerStrands_pos_mem (k : ℕ) (i : Fin k) :
    ((i : ℕ) : ℝ) + 1 ∈ Ioo (0 : ℝ) ((k : ℝ) + 1) := by
  have : ((i : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast i.2
  exact ⟨by positivity, by linarith⟩

/-- The tangle of `k` vertical strands over the points `1, …, k` of the bottom line, all directed
downwards, in the box of width `k + 1` and height `1`. -/
noncomputable def integerStrands (k : ℕ) : TangleB k 0 :=
  signedStrands ((k : ℝ) + 1) 1 (by positivity) one_pos (fun i : Fin k => ((i : ℕ) : ℝ) + 1)
    (fun _ => true) (integerStrands_pos_injective k) (integerStrands_pos_mem k)

/-- The positions of the strands of `TangleB.integerStrands` are the integers `1, …, k`. -/
theorem range_integerStrands_pos (k : ℕ) :
    range (fun i : Fin k => ((i : ℕ) : ℝ) + 1) = (fun j : ℕ => (j : ℝ)) '' Icc 1 k := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(i : ℕ) + 1, ⟨by omega, by have := i.2; omega⟩, by push_cast; rfl⟩
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨j - 1, by omega⟩, ?_⟩
    have : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub h1]
      simp
    simp [this]

/-- The `i`-th strand of `TangleB.integerStrands` descends at unit speed over the point
`i + 1`, counting from `i = 0`. -/
theorem integerStrands_arc (k : ℕ) (i : Fin k) (t : ℝ) :
    (integerStrands k).arc i t = (((i : ℕ) : ℝ) + 1, 0, 1 - t) := by
  show Curve.strand (((i : ℕ) : ℝ) + 1) 1 true t = _
  simp [Curve.strand]

/-! ### An arch with vertical feet -/

/-- The tangle with one arc in the box of width `w` and height `1` whose feet stand over the
points `x` and `x + 1`, on the bottom line for `top = false` and on the top line for
`top = true`: the arc leaves its first foot, over `x`, vertically, turns once at the height `1/2`
and arrives vertically at its second foot. -/
noncomputable def bendTangle (w x : ℝ) (top : Bool) (hx : 0 < x) (hxw : x + 1 < w) :
    TangleB 1 0 where
  width := w
  height := 1
  width_pos := by linarith
  height_pos := one_pos
  arc := fun _ => Curve.bendArc x 1 top
  circle := fun j => j.elim0
  arc_contDiff := fun _ => Curve.bendArc_contDiff _ _ _
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => Curve.bendArc_deriv_ne_zero _ one_ne_zero _ t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun _ _ _ _ _ _ h =>
    ⟨Subsingleton.elim _ _, Curve.bendArc_injective _ one_ne_zero _ _ _ h⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox := fun _ _ ht =>
    Curve.bendArc_mem_box hx (by linarith) (by linarith) hxw _ ht
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem := fun _ =>
    Curve.bendArc_mem_ends hx (by linarith) (by linarith) hxw _ (Or.inl rfl)
  arc_one_mem := fun _ =>
    Curve.bendArc_mem_ends hx (by linarith) (by linarith) hxw _ (Or.inr rfl)

section bendTangle

variable {w x : ℝ} {top : Bool} {hx : 0 < x} {hxw : x + 1 < w}

/-- The feet of the arch with vertical feet: it runs from the point over `x` to the point over
`x + 1`. -/
theorem bendTangle_arc_ends (i : Fin 1) :
    (bendTangle w x top hx hxw).arc i 0 = (x, 0, if top then 1 else 0) ∧
      (bendTangle w x top hx hxw).arc i 1 = (x + 1, 0, if top then 1 else 0) :=
  ⟨Curve.bendArc_zero x 1 top, Curve.bendArc_one x 1 top⟩

/-- The end points of the arch with feet on the bottom line are the points over `x` and `x + 1`
at the height `0`. -/
theorem range_endPoint_bendTangle_false :
    range (bendTangle w x false hx hxw).endPoint = pointsOver {x, x + 1} 0 ∪ pointsOver ∅ 1 := by
  rw [range_endPoint_one, pointsOver_pair, pointsOver_empty, union_empty,
    (bendTangle_arc_ends 0).1, (bendTangle_arc_ends 0).2]
  rfl

/-- The end points of the arch with feet on the top line are the points over `x` and `x + 1` at
the height `1`. -/
theorem range_endPoint_bendTangle_true :
    range (bendTangle w x true hx hxw).endPoint = pointsOver ∅ 0 ∪ pointsOver {x, x + 1} 1 := by
  rw [range_endPoint_one, pointsOver_pair, pointsOver_empty, empty_union,
    (bendTangle_arc_ends 0).1, (bendTangle_arc_ends 0).2]
  rfl

/-- The arc of the arch with vertical feet has vertical velocity near both of its ends. -/
theorem bendTangle_vertical (i : Fin 1) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 4) ∪ Icc (1 - 1 / 4) 1,
      (deriv ((bendTangle w x top hx hxw).arc i) t).1 = 0 ∧
        (deriv ((bendTangle w x top hx hxw).arc i) t).2.1 = 0 :=
  Curve.vertical_near_ends
    (fun t ht => by
      show (deriv (Curve.bendArc x 1 top) t).1 = 0 ∧ (deriv (Curve.bendArc x 1 top) t).2.1 = 0
      rw [Curve.deriv_bendArc_of_lt x 1 top ht]
      exact ⟨rfl, rfl⟩)
    (fun t ht => by
      show (deriv (Curve.bendArc x 1 top) t).1 = 0 ∧ (deriv (Curve.bendArc x 1 top) t).2.1 = 0
      rw [Curve.deriv_bendArc_of_gt x 1 top ht]
      exact ⟨rfl, rfl⟩)

/-- The end points of the arch hanging from the top line. -/
theorem bendTangle_true_endPoint (i : Fin 1) (b : Bool) :
    (bendTangle w x true hx hxw).endPoint (i, b) = (if b then x + 1 else x, 0, 1) := by
  cases b
  · exact (bendTangle_arc_ends i).1
  · exact (bendTangle_arc_ends i).2

/-- Both ends of the arch hanging from the top line lie on the top face. -/
theorem bendTangle_true_isTopEnd (e : Fin 1 × Bool) :
    (bendTangle w x true hx hxw).IsTopEnd e := by
  obtain ⟨i, b⟩ := e
  rw [IsTopEnd, bendTangle_true_endPoint]
  rfl

/-- The bottom word of the arch hanging from the top line is empty. -/
theorem botWord_bendTangle_true : (bendTangle w x true hx hxw).botWord = [] := by
  rw [botWord, faceWord_eq_map _ false (L := []) (fun e => by simp [bendTangle_true_isTopEnd])
    List.Pairwise.nil]
  rfl

/-- The top word of the arch hanging from the top line: it leaves its left foot downwards and
arrives at its right foot upwards. -/
theorem topWord_bendTangle_true : (bendTangle w x true hx hxw).topWord = [true, false] := by
  rw [topWord, faceWord_eq_map _ true (L := [(0, false), (0, true)])]
  · simp [endSign, bendTangle_true_isTopEnd]
  · rintro ⟨i, b⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    cases b <;> simp [bendTangle_true_isTopEnd]
  · simp [bendTangle_true_endPoint]

end bendTangle

/-! ### A crossing with vertical ends -/

/-- The tangle with two arcs in the box of width `3` and height `1` that exchange the positions
`1` and `2`: arc `0` rises from `(1, 0, 0)` to `(2, 0, 1)` and arc `1` from `(2, 0, 0)` to
`(1, 0, 1)`, both vertical near their ends; arc `0` passes in front of arc `1` for `pos = true`
and behind it for `pos = false`. -/
noncomputable def integerCrossing (pos : Bool) : TangleB 2 0 where
  width := 3
  height := 1
  width_pos := by norm_num
  height_pos := one_pos
  arc := ![Curve.crossArc 1 1 (crossSign pos), Curve.crossArc 2 (-1) (-crossSign pos)]
  circle := fun j => j.elim0
  arc_contDiff := Fin.forall_fin_two.2
    ⟨Curve.crossArc_contDiff _ _ _, Curve.crossArc_contDiff _ _ _⟩
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := Fin.forall_fin_two.2
    ⟨fun t _ => Curve.crossArc_deriv_ne_zero _ _ _ t,
      fun t _ => Curve.crossArc_deriv_ne_zero _ _ _ t⟩
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact fun t _ t' _ h => ⟨rfl, Curve.crossArc_injective _ _ _ _ _ h⟩
    · exact fun t _ t' _ h => absurd h
        (Curve.crossArc_ne (by norm_num) (by norm_num) (crossSign_ne_neg pos) t t')
    · exact fun t _ t' _ h => absurd h.symm
        (Curve.crossArc_ne (by norm_num) (by norm_num) (crossSign_ne_neg pos) t' t)
    · exact fun t _ t' _ h => ⟨rfl, Curve.crossArc_injective _ _ _ _ _ h⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox := Fin.forall_fin_two.2
    ⟨fun _ ht => Curve.crossArc_mem_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (abs_crossSign_le pos) ht,
      fun _ ht => Curve.crossArc_mem_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_neg]; exact abs_crossSign_le pos) ht⟩
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem := Fin.forall_fin_two.2
    ⟨Curve.crossArc_mem_ends _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inl rfl),
      Curve.crossArc_mem_ends _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inl rfl)⟩
  arc_one_mem := Fin.forall_fin_two.2
    ⟨Curve.crossArc_mem_ends _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr rfl),
      Curve.crossArc_mem_ends _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr rfl)⟩

/-- The end points of the crossing with vertical ends are the points over `1` and `2` at the
heights `0` and `1`. -/
theorem range_endPoint_integerCrossing (pos : Bool) :
    range (integerCrossing pos).endPoint = pointsOver {1, 2} 0 ∪ pointsOver {1, 2} 1 := by
  rw [range_endPoint_two, pointsOver_pair, pointsOver_pair]
  show {Curve.crossArc 1 1 (crossSign pos) 0, Curve.crossArc 1 1 (crossSign pos) 1,
    Curve.crossArc 2 (-1) (-crossSign pos) 0, Curve.crossArc 2 (-1) (-crossSign pos) 1} = _
  rw [Curve.crossArc_zero, Curve.crossArc_one, Curve.crossArc_zero, Curve.crossArc_one]
  norm_num
  ext q
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- The end points of the two arcs of the crossing with vertical ends, and the side of the plane
`y = 0` on which each passes the other, half way up. -/
theorem integerCrossing_arc (pos : Bool) :
    (integerCrossing pos).arc 0 0 = (1, 0, 0) ∧ (integerCrossing pos).arc 0 1 = (2, 0, 1) ∧
      (integerCrossing pos).arc 1 0 = (2, 0, 0) ∧ (integerCrossing pos).arc 1 1 = (1, 0, 1) ∧
      (integerCrossing pos).arc 0 (1 / 2) = (3 / 2, crossSign pos / 4, 1 / 2) ∧
      (integerCrossing pos).arc 1 (1 / 2) = (3 / 2, -crossSign pos / 4, 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Curve.crossArc_zero 1 1 (crossSign pos)
  · show Curve.crossArc 1 1 (crossSign pos) 1 = _
    rw [Curve.crossArc_one]
    norm_num
  · exact Curve.crossArc_zero 2 (-1) (-crossSign pos)
  · show Curve.crossArc 2 (-1) (-crossSign pos) 1 = _
    rw [Curve.crossArc_one]
    norm_num
  · show Curve.crossArc 1 1 (crossSign pos) (1 / 2) = _
    rw [Curve.crossArc_half]
    norm_num
  · show Curve.crossArc 2 (-1) (-crossSign pos) (1 / 2) = _
    rw [Curve.crossArc_half]
    norm_num

/-- The arcs of the crossing with vertical ends have vertical velocity near both of their
ends. -/
theorem integerCrossing_vertical (pos : Bool) (i : Fin 2) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 4) ∪ Icc (1 - 1 / 4) 1,
      (deriv ((integerCrossing pos).arc i) t).1 = 0 ∧
        (deriv ((integerCrossing pos).arc i) t).2.1 = 0 := by
  have key : ∀ a d e : ℝ, ∀ t ∈ Icc (0 : ℝ) (1 / 4) ∪ Icc (1 - 1 / 4) 1,
      (deriv (Curve.crossArc a d e) t).1 = 0 ∧ (deriv (Curve.crossArc a d e) t).2.1 = 0 :=
    fun a d e => Curve.vertical_near_ends
      (fun t ht => by rw [Curve.deriv_crossArc_of_lt a d e ht]; exact ⟨rfl, rfl⟩)
      (fun t ht => by rw [Curve.deriv_crossArc_of_gt a d e ht]; exact ⟨rfl, rfl⟩)
  fin_cases i
  · exact key 1 1 (crossSign pos)
  · exact key 2 (-1) (-crossSign pos)

/-! ### A half circle -/

/-- The half circle of radius `1/2` about the point `(3/2, 0, 0)`, written with the cosine and
the sine, is an arch of `TangleB.Curve.arch`. -/
theorem arc_eq_arch_of_halfCircle {T : TangleB 1 c}
    (hT : ∀ t, T.arc 0 t = (3 / 2 - Real.cos (Real.pi * t) / 2, 0, Real.sin (Real.pi * t) / 2))
    (i : Fin 1) : T.arc i = Curve.arch (3 / 2) 0 (1 / 2) (1 / 2) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  funext t
  rw [hT t, Curve.arch]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · show 3 / 2 - Real.cos (Real.pi * t) / 2 = 3 / 2 - 1 / 2 * Real.cos (Real.pi * t)
    ring
  · show Real.sin (Real.pi * t) / 2 = 0 + 1 / 2 * Real.sin (Real.pi * t)
    ring

/-- The end points of a tangle whose arc is the half circle over the points `1` and `2` are the
points over `1` and `2` at the height `0`. -/
theorem range_endPoint_of_arch {T : TangleB 1 c}
    (hT : ∀ i, T.arc i = Curve.arch (3 / 2) 0 (1 / 2) (1 / 2)) :
    range T.endPoint = pointsOver {1, 2} 0 ∪ pointsOver ∅ 1 := by
  rw [range_endPoint_one, pointsOver_pair, pointsOver_empty, union_empty, hT 0,
    Curve.arch_zero, Curve.arch_one]
  norm_num

/-- At its two end points the half circle has vertical velocity. -/
theorem arch_vertical_at_ends {T : TangleB 1 c}
    (hT : ∀ i, T.arc i = Curve.arch (3 / 2) 0 (1 / 2) (1 / 2)) (i : Fin 1) :
    ∀ t ∈ ({0, 1} : Set ℝ), (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0 := by
  rintro t (rfl | rfl)
  · rw [hT i, Curve.deriv_arch_zero]
    exact ⟨rfl, rfl⟩
  · rw [hT i, Curve.deriv_arch_one]
    exact ⟨rfl, rfl⟩

/-- On no parameter interval at its initial point is the velocity of the half circle vertical
throughout: between its end points it moves to the right. -/
theorem arch_not_vertical {T : TangleB 1 c}
    (hT : ∀ i, T.arc i = Curve.arch (3 / 2) 0 (1 / 2) (1 / 2)) (i : Fin 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ t ∈ Icc (0 : ℝ) ε, (deriv (T.arc i) t).1 ≠ 0 := by
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (deriv (T.arc i) t).1 := by
    intro t ht
    rw [hT i, Curve.deriv_arch]
    have := (Curve.sin_pi_mul_mem_Ioc ht).1
    have hpi := Real.pi_pos
    show 0 < Real.pi * (1 / 2) * Real.sin (Real.pi * t)
    positivity
  refine ⟨min ε (1 / 2), ⟨le_min hε.le (by norm_num), min_le_left _ _⟩, ?_⟩
  refine (hpos _ ⟨lt_min hε (by norm_num), ?_⟩).ne'
  exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)

/-- The tangle with one arc in the box of width `3` and height `1`: the upper half circle of
radius `1/2` about the point `(3/2, 0, 0)`, run from its foot over `1` to its foot over `2`. Its
velocity is vertical at the two feet, and nowhere else. -/
noncomputable def integerArch : TangleB 1 0 :=
  halfCircleCap 3 1 (3 / 2) (1 / 2) true (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The arc of the half circle. -/
theorem integerArch_arc (i : Fin 1) :
    integerArch.arc i = Curve.arch (3 / 2) 0 (1 / 2) (1 / 2) :=
  rfl

/-- The arc of the half circle, written with the cosine and the sine. -/
theorem integerArch_arc_apply (i : Fin 1) (t : ℝ) :
    integerArch.arc i t = (3 / 2 - Real.cos (Real.pi * t) / 2, 0, Real.sin (Real.pi * t) / 2) := by
  rw [integerArch_arc, Curve.arch]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · show 3 / 2 - 1 / 2 * Real.cos (Real.pi * t) = 3 / 2 - Real.cos (Real.pi * t) / 2
    ring
  · show 0 + 1 / 2 * Real.sin (Real.pi * t) = Real.sin (Real.pi * t) / 2
    ring

/-! ### Strands that lean at their lower ends -/

/-- The curve that descends from `(x, 0, 1)` to `(x, 0, 0)` in the plane over the position `x`:
it is the vertical segment down to the height `2/3`, and below the height `1/3` it is the
straight segment `y = z`, so that it arrives at its lower end point at an angle of 45 degrees to
the bottom face. -/
noncomputable def Curve.leanArc (x : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (x, Curve.smoothStep t * (1 - t), 1 - t)

/-- A leaning strand is smooth. -/
theorem Curve.leanArc_contDiff (x : ℝ) : ContDiff ℝ ∞ (Curve.leanArc x) :=
  contDiff_const.prodMk
    ((Curve.smoothStep_contDiff.mul (contDiff_const.sub contDiff_id)).prodMk
      (contDiff_const.sub contDiff_id))

/-- The velocity of a leaning strand. -/
theorem Curve.deriv_leanArc (x t : ℝ) :
    deriv (Curve.leanArc x) t =
      (0, deriv Curve.smoothStep t * (1 - t) + Curve.smoothStep t * (-1), -1) := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h2 := (Curve.smoothStep_differentiableAt t).hasDerivAt.mul h1
  exact ((hasDerivAt_const t x).prodMk (h2.prodMk h1)).deriv

/-- A leaning strand has non-zero velocity. -/
theorem Curve.deriv_leanArc_ne_zero (x t : ℝ) : deriv (Curve.leanArc x) t ≠ 0 := by
  rw [Curve.deriv_leanArc]
  intro h
  have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  norm_num at this

/-- Down to the height `2/3` a leaning strand is vertical. -/
theorem Curve.deriv_leanArc_of_lt (x : ℝ) {t : ℝ} (h : t < 1 / 3) :
    deriv (Curve.leanArc x) t = (0, 0, -1) := by
  apply Curve.deriv_eq_of_eventually_vertical (x := x) (y := 0) (z := 1)
  filter_upwards [Iio_mem_nhds h] with s hs
  simp [Curve.leanArc, Curve.smoothStep_of_le (le_of_lt hs), sub_eq_add_neg]

/-- At its lower end point a leaning strand is not vertical: it moves in the direction `y` at
unit speed. -/
theorem Curve.deriv_leanArc_one (x : ℝ) : deriv (Curve.leanArc x) 1 = (0, -1, -1) := by
  rw [Curve.deriv_leanArc, Curve.smoothStep_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)]
  norm_num

/-- The velocity of the leaning strands never has a component in the direction `x`. -/
theorem leanArc_deriv_fst {T : TangleB 2 c}
    (hT : ∀ i : Fin 2, T.arc i = Curve.leanArc (((i : ℕ) : ℝ) + 1)) (i : Fin 2) (t : ℝ) :
    (deriv (T.arc i) t).1 = 0 := by
  rw [hT i, Curve.deriv_leanArc]

/-- Near their upper ends the leaning strands are vertical. -/
theorem leanArc_vertical_near_zero {T : TangleB 2 c}
    (hT : ∀ i : Fin 2, T.arc i = Curve.leanArc (((i : ℕ) : ℝ) + 1)) (i : Fin 2) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 4), (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0 := by
  intro t ht
  rw [hT i, Curve.deriv_leanArc_of_lt _ (by linarith [ht.2])]
  exact ⟨rfl, rfl⟩

/-- At their lower end points the leaning strands are not vertical. -/
theorem leanArc_deriv_one {T : TangleB 2 c}
    (hT : ∀ i : Fin 2, T.arc i = Curve.leanArc (((i : ℕ) : ℝ) + 1)) (i : Fin 2) :
    (deriv (T.arc i) 1).2.1 = -1 := by
  rw [hT i, Curve.deriv_leanArc_one]

/-- The tangle with two arcs in the box of width `3` and height `1` that descend from the points
over `1` and `2` of the top line to the points over `1` and `2` of the bottom line: each is
vertical near its upper end, and leaves the plane `y = 0` near its lower end, where it meets the
bottom face at an angle of 45 degrees. -/
noncomputable def leaningStrands : TangleB 2 0 where
  width := 3
  height := 1
  width_pos := by norm_num
  height_pos := one_pos
  arc := fun i => Curve.leanArc (((i : ℕ) : ℝ) + 1)
  circle := fun j => j.elim0
  arc_contDiff := fun _ => Curve.leanArc_contDiff _
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => Curve.deriv_leanArc_ne_zero _ t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i i' t _ t' _ h => by
    have hx : ((i : ℕ) : ℝ) + 1 = ((i' : ℕ) : ℝ) + 1 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
    have hz : 1 - t = 1 - t' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    exact ⟨Fin.ext (Nat.cast_injective (add_right_cancel hx)), by linarith⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox := fun i t ht => by
    have hi : ((i : ℕ) : ℝ) ≤ 1 := by
      have := i.2
      exact_mod_cast (by omega : (i : ℕ) ≤ 1)
    have h0 := Curve.smoothStep_nonneg t
    have h1 := Curve.smoothStep_le_one t
    have hy0 : 0 ≤ Curve.smoothStep t * (1 - t) := mul_nonneg h0 (by linarith [ht.2])
    have hy1 : Curve.smoothStep t * (1 - t) < 1 := by nlinarith [ht.1, ht.2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Curve.leanArc]
    · positivity
    · linarith
    · linarith
    · exact hy1
    · linarith [ht.2]
    · linarith [ht.1]
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem := fun i => by
    have hi : ((i : ℕ) : ℝ) ≤ 1 := by
      have := i.2
      exact_mod_cast (by omega : (i : ℕ) ≤ 1)
    refine ⟨?_, ?_, ?_, Or.inr ?_⟩ <;> simp only [Curve.leanArc]
    · positivity
    · linarith
    · simp [Curve.smoothStep_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    · norm_num
  arc_one_mem := fun i => by
    have hi : ((i : ℕ) : ℝ) ≤ 1 := by
      have := i.2
      exact_mod_cast (by omega : (i : ℕ) ≤ 1)
    refine ⟨?_, ?_, ?_, Or.inl ?_⟩ <;> simp only [Curve.leanArc]
    · positivity
    · linarith
    · simp
    · norm_num

/-- The arcs of the leaning strands. -/
theorem leaningStrands_arc (i : Fin 2) :
    leaningStrands.arc i = Curve.leanArc (((i : ℕ) : ℝ) + 1) :=
  rfl

/-- The arcs of the leaning strands, written with the smooth transition function of Mathlib. -/
theorem leaningStrands_arc_apply (i : Fin 2) (t : ℝ) :
    leaningStrands.arc i t =
      (((i : ℕ) : ℝ) + 1, Real.smoothTransition (3 * t - 1) * (1 - t), 1 - t) :=
  rfl

/-! ### Vertical ends and changes of parametrisation -/

/-- An arc whose velocity is vertical at the parameters of `[0, 1]` near `0` and near `1` is
vertical on parameter intervals at both ends. -/
theorem exists_vertical_collar_of_eventually {γ : ℝ → ℝ × ℝ × ℝ}
    (h0 : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Icc (0 : ℝ) 1 → (deriv γ t).1 = 0 ∧ (deriv γ t).2.1 = 0)
    (h1 : ∀ᶠ t in 𝓝 (1 : ℝ), t ∈ Icc (0 : ℝ) 1 → (deriv γ t).1 = 0 ∧ (deriv γ t).2.1 = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv γ t).1 = 0 ∧ (deriv γ t).2.1 = 0 := by
  obtain ⟨δ₀, hδ₀, hb0⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min (min δ₀ δ₁ / 2) 1, lt_min (by positivity) one_pos, fun t ht => ?_⟩
  have hlt0 : min (min δ₀ δ₁ / 2) 1 < δ₀ :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_left δ₀ δ₁])
  have hlt1 : min (min δ₀ δ₁ / 2) 1 < δ₁ :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_right δ₀ δ₁])
  have hle : min (min δ₀ δ₁ / 2) 1 ≤ 1 := min_le_right _ _
  rcases ht with ht | ht
  · refine hb0 ?_ ⟨ht.1, ht.2.trans hle⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 hlt0
  · refine hb1 ?_ ⟨by linarith [ht.1], ht.2⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]

/-- Reversing components of a tangle keeps the arcs vertical near their ends. -/
theorem exists_vertical_collar_reverse (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool)
    (i : Fin a)
    (h : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv ((T.reverse s r).arc i) t).1 = 0 ∧ (deriv ((T.reverse s r).arc i) t).2.1 = 0 := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hd : Differentiable ℝ (T.arc i) := (T.arc_contDiff i).differentiable (by simp)
  have key : deriv ((T.reverse s r).arc i) t =
      (if s i then (-1 : ℝ) else 1) • deriv (T.arc i) (revParam (s i) t) :=
    deriv_comp_revParam (s i) hd t
  have hmem : revParam (s i) t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1 := by
    cases s i
    · exact ht
    · simp only [revParam, if_true]
      rcases ht with ht | ht
      · exact Or.inr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · exact Or.inl ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨e1, e2⟩ := h _ hmem
  rw [key]
  exact ⟨by rw [Prod.smul_fst, e1, smul_zero], by rw [Prod.smul_snd, Prod.smul_fst, e2, smul_zero]⟩

/-- An orientation-preserving change of parametrisation keeps the arcs vertical near their
ends. -/
theorem IsReparamVia.exists_vertical_collar {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    {τ : Equiv.Perm (Fin c)} {φ : Fin a → ℝ → ℝ} {ψ : Fin c → ℝ → ℝ}
    (hR : T.IsReparamVia T' σ τ φ ψ) (i : Fin a)
    (h : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (T'.arc (σ i)) t).1 = 0 ∧ (deriv (T'.arc (σ i)) t).2.1 = 0 := by
  obtain ⟨ε, hε, h⟩ := h
  have hφ := hR.arc_diffeo i
  have h0 := hR.arc_zero i
  have h1 := hR.arc_one i
  have hd : Differentiable ℝ (T.arc i) := (T.arc_contDiff i).differentiable (by simp)
  have hd' : Differentiable ℝ (T'.arc (σ i)) := (T'.arc_contDiff (σ i)).differentiable (by simp)
  -- the velocity of the reparametrised arc
  have key : ∀ t ∈ Icc (0 : ℝ) 1,
      deriv (T'.arc (σ i)) t = deriv (φ i) t • deriv (T.arc i) (φ i t) := by
    intro t ht
    have hcomp : HasDerivAt (fun u => T.arc i (φ i u)) (deriv (φ i) t • deriv (T.arc i) (φ i t))
        t := (hd (φ i t)).hasDerivAt.scomp t (hφ.hasDerivAt t)
    rw [deriv_eq_of_eqOn_Icc ht (hd' t) hcomp.differentiableAt (fun u hu => hR.arc_eq i hu)]
    exact hcomp.deriv
  -- the parameter change is continuous at `0` and at `1`
  have hcont : Continuous (φ i) := hφ.contDiff.continuous
  have hc0 : ∀ᶠ t in 𝓝 (0 : ℝ), φ i t < ε := by
    have : φ i 0 < ε := by rw [h0]; exact hε
    exact hcont.continuousAt.eventually (Iio_mem_nhds this)
  have hc1 : ∀ᶠ t in 𝓝 (1 : ℝ), 1 - ε < φ i t := by
    have : 1 - ε < φ i 1 := by rw [h1]; linarith
    exact hcont.continuousAt.eventually (Ioi_mem_nhds this)
  refine exists_vertical_collar_of_eventually ?_ ?_
  · filter_upwards [hc0] with t ht ht01
    obtain ⟨e1, e2⟩ := h _ (Or.inl ⟨(hφ.mem_Icc h0 h1 ht01).1, ht.le⟩)
    rw [key t ht01]
    exact ⟨by rw [Prod.smul_fst, e1, smul_zero],
      by rw [Prod.smul_snd, Prod.smul_fst, e2, smul_zero]⟩
  · filter_upwards [hc1] with t ht ht01
    obtain ⟨e1, e2⟩ := h _ (Or.inr ⟨ht.le, (hφ.mem_Icc h0 h1 ht01).2⟩)
    rw [key t ht01]
    exact ⟨by rw [Prod.smul_fst, e1, smul_zero],
      by rw [Prod.smul_snd, Prod.smul_fst, e2, smul_zero]⟩

/-- Whether all arcs of a tangle are vertical near their ends depends only on the box and on the
image of the tangle. -/
theorem exists_vertical_collar_of_carrier_eq {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier)
    (h : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0) (i : Fin a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (T'.arc i) t).1 = 0 ∧ (deriv (T'.arc i) t).2.1 = 0 := by
  obtain ⟨s, r, σ, τ, φ, ψ, hR⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
  have := hR.exists_vertical_collar (σ.symm i)
    (exists_vertical_collar_reverse T s r (σ.symm i) (h (σ.symm i)))
  rwa [Equiv.apply_symm_apply] at this

/-! ### Vertical ends, products and rescalings -/

/-- Near an end point of an arc that is vertical near its ends, all directions of the oriented
image of the tangle are vertical. -/
theorem eventually_vertical_of_mem_orientedCarrier (S : TangleB a c) (j : Fin a) {s₀ : ℝ}
    (hs₀ : s₀ = 0 ∨ s₀ = 1)
    (hv : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (S.arc j) t).1 = 0 ∧ (deriv (S.arc j) t).2.1 = 0) :
    ∀ᶠ q in 𝓝 (S.arc j s₀), ∀ v, (q, v) ∈ S.orientedCarrier → v.1 = 0 ∧ v.2.1 = 0 := by
  obtain ⟨ε, hε, hv⟩ := hv
  have hs₀' : s₀ ∈ Icc (0 : ℝ) 1 := by
    rcases hs₀ with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hU : Ioo (s₀ - ε) (s₀ + ε) ∈ 𝓝 s₀ := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [S.eventually_mem_carrier_imp_arc j hs₀' hU] with q hq v hqv
  obtain ⟨s, ⟨hsU, hs01⟩, rfl⟩ := hq (S.mem_carrier_iff_exists.2 ⟨v, hqv⟩)
  have hmem : (S.arc j s, (1 : ℝ) • deriv (S.arc j) s) ∈ S.orientedCarrier :=
    S.mem_orientedCarrier_arc j hs01 one_pos
  obtain ⟨k, -, rfl⟩ := S.exists_pos_smul_eq_of_mem_orientedCarrier hmem hqv
  have hcollar : s ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1 := by
    rcases hs₀ with rfl | rfl
    · exact Or.inl ⟨hs01.1, by linarith [hsU.2]⟩
    · exact Or.inr ⟨by linarith [hsU.1], hs01.2⟩
  obtain ⟨e1, e2⟩ := hv s hcollar
  rw [one_smul]
  exact ⟨by rw [Prod.smul_fst, e1, smul_zero], by rw [Prod.smul_snd, Prod.smul_fst, e2, smul_zero]⟩

section Product

variable {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}

/-- The end points of a product are the lower end points of its lower factor and the upper end
points of its upper factor, moved up. -/
theorem IsProduct.range_endPoint_of_pointsOver (h : IsProduct T₁ T₂ T) {S₀ S₁ S₁' S₂ : Set ℝ}
    (h₁ : range T₁.endPoint = pointsOver S₁' 0 ∪ pointsOver S₂ T₁.height)
    (h₂ : range T₂.endPoint = pointsOver S₀ 0 ∪ pointsOver S₁ T₂.height) :
    range T.endPoint = pointsOver S₀ 0 ∪ pointsOver S₂ T.height := by
  have hp₁ := T₁.height_pos
  have hp₂ := T₂.height_pos
  rw [T₁.range_endPoint] at h₁
  rw [T₂.range_endPoint] at h₂
  rw [T.range_endPoint, h.carrier_eq, h.height_eq]
  ext p
  simp only [mem_inter_iff, mem_union, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨hp | ⟨q, hq, rfl⟩, hz⟩
    · have hz2 := T₂.snd_snd_mem_Icc_of_mem_carrier hp
      have hz0 : p.2.2 = 0 := by
        rcases hz with hz | hz
        · exact hz
        · linarith [hz2.2]
      have hmem : p ∈ pointsOver S₀ 0 ∪ pointsOver S₁ T₂.height := by
        rw [← h₂]
        exact ⟨hp, Or.inl hz0⟩
      rcases hmem with hmem | hmem
      · exact Or.inl hmem
      · have := (mem_pointsOver.1 hmem).2.2
        linarith
    · have hz1 := T₁.snd_snd_mem_Icc_of_mem_carrier hq
      have hz' : q.2.2 = T₁.height := by
        rcases hz with hz | hz
        · have : q.2.2 + T₂.height = 0 := hz
          linarith [hz1.1]
        · have : q.2.2 + T₂.height = T₁.height + T₂.height := hz
          linarith
      have hmem : q ∈ pointsOver S₁' 0 ∪ pointsOver S₂ T₁.height := by
        rw [← h₁]
        exact ⟨hq, Or.inr hz'⟩
      rcases hmem with hmem | hmem
      · have := (mem_pointsOver.1 hmem).2.2
        linarith
      · obtain ⟨m1, m2, m3⟩ := mem_pointsOver.1 hmem
        refine Or.inr (mem_pointsOver.2 ⟨?_, ?_, ?_⟩)
        · simpa using m1
        · simpa using m2
        · show q.2.2 + T₂.height = T₁.height + T₂.height
          rw [m3]
  · rintro (hp | hp)
    · have hmem : p ∈ T₂.carrier ∩ {p | p.2.2 = 0 ∨ p.2.2 = T₂.height} := by
        rw [h₂]
        exact Or.inl hp
      exact ⟨Or.inl hmem.1, Or.inl (mem_pointsOver.1 hp).2.2⟩
    · obtain ⟨m1, m2, m3⟩ := mem_pointsOver.1 hp
      have hq : p - (0, 0, T₂.height) ∈ T₁.carrier ∩ {p | p.2.2 = 0 ∨ p.2.2 = T₁.height} := by
        rw [h₁]
        refine Or.inr (mem_pointsOver.2 ⟨?_, ?_, ?_⟩)
        · simpa using m1
        · simpa using m2
        · show p.2.2 - T₂.height = T₁.height
          rw [m3]
          ring
      exact ⟨Or.inr ⟨_, hq.1, by simp⟩, Or.inr m3⟩

/-- In a product of tangles whose arcs are vertical near their ends, the arcs are vertical near
their ends. -/
theorem IsProduct.exists_vertical_collar (h : IsProduct T₁ T₂ T)
    (h₁ : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (T₁.arc i) t).1 = 0 ∧ (deriv (T₁.arc i) t).2.1 = 0)
    (h₂ : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (T₂.arc i) t).1 = 0 ∧ (deriv (T₂.arc i) t).2.1 = 0) (i : Fin a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0 := by
  have hp₁ := T₁.height_pos
  have hp₂ := T₂.height_pos
  have hcont : Continuous (T.arc i) := (T.arc_contDiff i).continuous
  have key : ∀ t₀ : ℝ, t₀ = 0 ∨ t₀ = 1 → ∀ᶠ t in 𝓝 t₀,
      t ∈ Icc (0 : ℝ) 1 → (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0 := by
    intro t₀ ht₀
    have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := by
      rcases ht₀ with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have hend : (T.arc i t₀).2.2 = 0 ∨ (T.arc i t₀).2.2 = T.height := by
      rcases ht₀ with rfl | rfl
      · exact (T.arc_zero_mem i).2.2.2
      · exact (T.arc_one_mem i).2.2.2
    have hcar : T.arc i t₀ ∈ T.carrier := Or.inl (mem_iUnion.2 ⟨i, t₀, ht₀', rfl⟩)
    have hmemT : ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t, deriv (T.arc i) t) ∈ T.orientedCarrier := by
      intro t ht
      have := T.mem_orientedCarrier_arc i ht one_pos
      rwa [one_smul] at this
    rw [h.carrier_eq] at hcar
    rcases hend with hz | hz
    · -- an end point on the bottom face: it is an end point of the lower factor
      have hcar₂ : T.arc i t₀ ∈ T₂.carrier := by
        rcases hcar with hc | ⟨q, hq, e⟩
        · exact hc
        · have := (T₁.snd_snd_mem_Icc_of_mem_carrier hq).1
          have e' : q.2.2 + T₂.height = (T.arc i t₀).2.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
          linarith
      have hrange : T.arc i t₀ ∈ range T₂.endPoint := by
        rw [T₂.range_endPoint]
        exact ⟨hcar₂, Or.inl hz⟩
      obtain ⟨⟨j, b⟩, hjb⟩ := hrange
      have hjb' : T₂.arc j (if b then 1 else 0) = T.arc i t₀ := hjb
      have hs₀ : (if b then (1 : ℝ) else 0) = 0 ∨ (if b then (1 : ℝ) else 0) = 1 := by
        cases b <;> simp
      have hA := T₂.eventually_vertical_of_mem_orientedCarrier j hs₀ (h₂ j)
      rw [hjb'] at hA
      have hlow : ∀ᶠ q in 𝓝 (T.arc i t₀), q.2.2 < T₂.height := by
        have : (T.arc i t₀).2.2 < T₂.height := by rw [hz]; exact hp₂
        exact (continuous_snd.comp continuous_snd).continuousAt.eventually (Iio_mem_nhds this)
      filter_upwards [hcont.continuousAt.eventually hA, hcont.continuousAt.eventually hlow]
        with t hAt hlt ht
      rcases h.mem_orientedCarrier_iff.1 (hmemT t ht) with hm | hm
      · exact hAt _ hm
      · have := (T₁.snd_snd_mem_Icc_of_mem_orientedCarrier hm).1
        have e' : (T.arc i t - (0, 0, T₂.height)).2.2 = (T.arc i t).2.2 - T₂.height := rfl
        simp only at this
        rw [e'] at this
        linarith
    · -- an end point on the top face: it is an end point of the upper factor, moved up
      rw [h.height_eq] at hz
      obtain ⟨q₀, hq₀, e₀⟩ : ∃ q₀ ∈ T₁.carrier, q₀ + (0, 0, T₂.height) = T.arc i t₀ := by
        rcases hcar with hc | hc
        · have := (T₂.snd_snd_mem_Icc_of_mem_carrier hc).2
          linarith
        · exact hc
      have hq₀z : q₀.2.2 = T₁.height := by
        have e' : q₀.2.2 + T₂.height = (T.arc i t₀).2.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e₀
        linarith
      have hrange : q₀ ∈ range T₁.endPoint := by
        rw [T₁.range_endPoint]
        exact ⟨hq₀, Or.inr hq₀z⟩
      obtain ⟨⟨j, b⟩, hjb⟩ := hrange
      have hjb' : T₁.arc j (if b then 1 else 0) = q₀ := hjb
      have hs₀ : (if b then (1 : ℝ) else 0) = 0 ∨ (if b then (1 : ℝ) else 0) = 1 := by
        cases b <;> simp
      have hA := T₁.eventually_vertical_of_mem_orientedCarrier j hs₀ (h₁ j)
      rw [hjb'] at hA
      have hshift : Continuous fun t => T.arc i t - (0, 0, T₂.height) :=
        hcont.sub continuous_const
      have hval : T.arc i t₀ - (0, 0, T₂.height) = q₀ := by
        rw [← e₀]
        simp
      have hA' : ∀ᶠ t in 𝓝 t₀, ∀ v,
          (T.arc i t - (0, 0, T₂.height), v) ∈ T₁.orientedCarrier → v.1 = 0 ∧ v.2.1 = 0 := by
        have := hshift.continuousAt (x := t₀)
        rw [ContinuousAt, hval] at this
        exact this.eventually hA
      have hhigh : ∀ᶠ q in 𝓝 (T.arc i t₀), T₂.height < q.2.2 := by
        have : T₂.height < (T.arc i t₀).2.2 := by rw [hz]; linarith
        exact (continuous_snd.comp continuous_snd).continuousAt.eventually (Ioi_mem_nhds this)
      filter_upwards [hA', hcont.continuousAt.eventually hhigh] with t hAt hgt ht
      rcases h.mem_orientedCarrier_iff.1 (hmemT t ht) with hm | hm
      · have := (T₂.snd_snd_mem_Icc_of_mem_orientedCarrier hm).2
        simp only at this
        linarith
      · exact hAt _ hm
  exact exists_vertical_collar_of_eventually (key 0 (Or.inl rfl)) (key 1 (Or.inr rfl))

end Product

section Rescaling

variable {T T' : TangleB a c} {g : ℝ → ℝ}

/-- A rescaling of the height keeps the positions of the end points on the bottom and top
lines. -/
theorem IsRescalingVia.range_endPoint_of_pointsOver (hR : T.IsRescalingVia T' (fun x => x) g)
    {S₀ S₁ : Set ℝ} (h : range T.endPoint = pointsOver S₀ 0 ∪ pointsOver S₁ T.height) :
    range T'.endPoint = pointsOver S₀ 0 ∪ pointsOver S₁ T'.height := by
  have key : ∀ e, T'.endPoint e =
      ((T.endPoint e).1, (T.endPoint e).2.1, g (T.endPoint e).2.2) := fun e => hR.arc_eq e.1 _
  have hsub : ∀ {p : ℝ × ℝ × ℝ}, p ∈ pointsOver S₀ 0 ∪ pointsOver S₁ T.height →
      (p.1, p.2.1, g p.2.2) ∈ pointsOver S₀ 0 ∪ pointsOver S₁ T'.height := by
    rintro p (hp | hp)
    · obtain ⟨m1, m2, m3⟩ := mem_pointsOver.1 hp
      exact Or.inl (mem_pointsOver.2 ⟨m1, m2, by show g p.2.2 = 0; rw [m3, hR.snd_zero]⟩)
    · obtain ⟨m1, m2, m3⟩ := mem_pointsOver.1 hp
      exact Or.inr (mem_pointsOver.2 ⟨m1, m2, by show g p.2.2 = T'.height; rw [m3, hR.snd_height]⟩)
  ext p
  constructor
  · rintro ⟨e, rfl⟩
    rw [key]
    exact hsub (h ▸ mem_range_self e)
  · intro hp
    have hq : ∃ q ∈ pointsOver S₀ 0 ∪ pointsOver S₁ T.height, (q.1, q.2.1, g q.2.2) = p := by
      rcases hp with hp | hp
      · obtain ⟨m1, m2, m3⟩ := mem_pointsOver.1 hp
        exact ⟨(p.1, 0, 0), Or.inl (mem_pointsOver.2 ⟨m1, rfl, rfl⟩),
          Prod.ext rfl (Prod.ext m2.symm (by show g 0 = p.2.2; rw [hR.snd_zero, m3]))⟩
      · obtain ⟨m1, m2, m3⟩ := mem_pointsOver.1 hp
        exact ⟨(p.1, 0, T.height), Or.inr (mem_pointsOver.2 ⟨m1, rfl, rfl⟩),
          Prod.ext rfl (Prod.ext m2.symm (by show g T.height = p.2.2; rw [hR.snd_height, m3]))⟩
    obtain ⟨q, hq, rfl⟩ := hq
    rw [← h] at hq
    obtain ⟨e, rfl⟩ := hq
    exact ⟨e, key e⟩

/-- A rescaling of the box keeps the arcs vertical near their ends. -/
theorem IsRescalingVia.exists_vertical_collar {f : ℝ → ℝ} (hR : T.IsRescalingVia T' f g)
    (i : Fin a)
    (h : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (T'.arc i) t).1 = 0 ∧ (deriv (T'.arc i) t).2.1 = 0 := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hd : Differentiable ℝ (T.arc i) := (T.arc_contDiff i).differentiable (by simp)
  have harc : T'.arc i = fun t => (f (T.arc i t).1, (T.arc i t).2.1, g (T.arc i t).2.2) :=
    funext (hR.arc_eq i)
  have hder := hasDerivAt_scale (hR.diffeo_fst.hasDerivAt _) (hR.diffeo_snd.hasDerivAt _)
    (hd t).hasDerivAt
  obtain ⟨e1, e2⟩ := h t ht
  rw [harc, hder.deriv]
  exact ⟨by show _ * _ = (0 : ℝ); rw [e1, mul_zero], e2⟩

end Rescaling

/-! ### Strands stacked on themselves -/

/-- The oriented image of a tangle whose arcs are vertical strands: the points of the strands,
each with the vertical rays in the direction of the strand. -/
theorem mem_orientedCarrier_of_strands {k : ℕ} {T : TangleB k 0} {p : Fin k → ℝ}
    {d : Fin k → Bool} (hT : ∀ i, T.arc i = Curve.strand (p i) T.height (d i))
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ T.orientedCarrier ↔ ∃ i, q.1.1 = p i ∧ q.1.2.1 = 0 ∧ q.1.2.2 ∈ Icc 0 T.height ∧
      q.2.1 = 0 ∧ q.2.2.1 = 0 ∧ if d i then q.2.2.2 < 0 else 0 < q.2.2.2 := by
  rw [orientedCarrier_eq_iUnion, iUnion_of_empty fun j => curveRays (T.circle j) univ,
    union_empty, mem_iUnion]
  refine exists_congr fun i => ?_
  rw [hT i, curveRays_strand (p i) T.height_pos (d i)]
  rfl

/-- Division by two is an increasing diffeomorphism of the line. -/
theorem isIncrDiffeo_half : IsIncrDiffeo fun z : ℝ => z / 2 :=
  ⟨contDiff_id.div_const 2, fun t => by simp, fun y => ⟨2 * y, by ring⟩⟩

/-- Vertical strands directed downwards, stacked on themselves: the strands of twice the height
are a product of the strands with themselves, and are rescaled to them by halving the heights. -/
theorem isProduct_strands_self {k : ℕ} {T₀ T : TangleB k 0} {p : Fin k → ℝ}
    (hT₀ : ∀ i t, T₀.arc i t = (p i, 0, 1 - t)) (hT : ∀ i t, T.arc i t = (p i, 0, 2 * (1 - t)))
    (hh₀ : T₀.height = 1) (hh : T.height = 2) (hw : T.width = T₀.width) :
    IsProduct T₀ T₀ T ∧ T.IsRescalingVia T₀ (fun x => x) (fun z => z / 2) := by
  have e₀ : ∀ i, T₀.arc i = Curve.strand (p i) T₀.height true := fun i => by
    funext t
    rw [hT₀, hh₀, Curve.strand]
    simp
  have e : ∀ i, T.arc i = Curve.strand (p i) T.height true := fun i => by
    funext t
    rw [hT, hh, Curve.strand]
    simp
  refine ⟨⟨rfl, hw, by rw [hh, hh₀]; norm_num, fun x v => ?_, ?_⟩, ?_⟩
  · rw [mem_orientedCarrier_of_strands e₀, mem_orientedCarrier_of_strands e₀, hh₀]
    simp
  · ext ⟨q, v⟩
    rw [mem_union, mem_image_add_iff, mem_orientedCarrier_of_strands e,
      mem_orientedCarrier_of_strands e₀, mem_orientedCarrier_of_strands e₀, hh, hh₀]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, mem_Icc]
    constructor
    · rintro ⟨i, h1, h2, ⟨h3, h4⟩, h5⟩
      rcases le_total q.2.2 1 with h6 | h6
      · exact Or.inl ⟨i, h1, h2, ⟨h3, h6⟩, h5⟩
      · exact Or.inr ⟨i, h1, h2, ⟨by linarith, by linarith⟩, h5⟩
    · rintro (⟨i, h1, h2, ⟨h3, h4⟩, h5⟩ | ⟨i, h1, h2, ⟨h3, h4⟩, h5⟩)
      · exact ⟨i, h1, h2, ⟨h3, by linarith⟩, h5⟩
      · exact ⟨i, h1, h2, ⟨by linarith, by linarith⟩, h5⟩
  · refine IsRescalingVia.of_forall isIncrDiffeo_id isIncrDiffeo_half rfl hw (by norm_num)
      (by rw [hh, hh₀]; norm_num) (fun i t => ?_) (fun j => j.elim0)
    rw [hT₀, hT]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show 1 - t = 2 * (1 - t) / 2
    ring

/-! ### Tangles side by side -/

section Tensor

variable {a₁ c₁ a₂ c₂ : ℕ}

/-- Moving the points over a set of positions to the right moves the positions. -/
theorem image_add_pointsOver (S : Set ℝ) (z w : ℝ) :
    (fun p : ℝ × ℝ × ℝ => p + (w, 0, 0)) '' pointsOver S z =
      pointsOver ((fun x => x + w) '' S) z := by
  rw [pointsOver, pointsOver, image_image, image_image]
  refine image_congr fun x _ => ?_
  simp

/-- The points over a union of sets of positions. -/
theorem pointsOver_union (S S' : Set ℝ) (z : ℝ) :
    pointsOver (S ∪ S') z = pointsOver S z ∪ pointsOver S' z :=
  image_union _ _ _

/-- The end points of two tangles side by side are those of the left tangle and those of the
right tangle moved to the right by the width of the left one. -/
theorem range_endPoint_tensor (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂)
    (h : T₁.height = T₂.height) :
    range (tensor T₁ T₂ h).endPoint =
      range T₁.endPoint ∪ (fun p : ℝ × ℝ × ℝ => p + (T₁.width, 0, 0)) '' range T₂.endPoint := by
  ext p
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨(i, b), by simp [endPoint]⟩
    | right i => exact Or.inr ⟨_, ⟨(i, b), rfl⟩, by simp [endPoint]⟩
  · rintro (⟨⟨i, b⟩, rfl⟩ | ⟨_, ⟨⟨i, b⟩, rfl⟩, rfl⟩)
    · exact ⟨(Fin.castAdd a₂ i, b), by simp [endPoint]⟩
    · exact ⟨(Fin.natAdd a₁ i, b), by simp [endPoint]⟩

/-- The positions of the end points of two tangles side by side, on the lines at the heights
`0` and `1`. -/
theorem range_endPoint_tensor_of_pointsOver {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    (h : T₁.height = T₂.height) {S₀ S₁ S₀' S₁' : Set ℝ}
    (h₁ : range T₁.endPoint = pointsOver S₀ 0 ∪ pointsOver S₁ 1)
    (h₂ : range T₂.endPoint = pointsOver S₀' 0 ∪ pointsOver S₁' 1) :
    range (tensor T₁ T₂ h).endPoint =
      pointsOver (S₀ ∪ (fun x => x + T₁.width) '' S₀') 0 ∪
        pointsOver (S₁ ∪ (fun x => x + T₁.width) '' S₁') 1 := by
  rw [range_endPoint_tensor, h₁, h₂, image_union, image_add_pointsOver, image_add_pointsOver,
    pointsOver_union, pointsOver_union]
  exact union_union_union_comm _ _ _ _

/-- Two tangles side by side have arcs that are vertical near their ends when both have. -/
theorem exists_vertical_collar_tensor {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    (h : T₁.height = T₂.height)
    (h₁ : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (T₁.arc i) t).1 = 0 ∧ (deriv (T₁.arc i) t).2.1 = 0)
    (h₂ : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (T₂.arc i) t).1 = 0 ∧ (deriv (T₂.arc i) t).2.1 = 0) (i : Fin (a₁ + a₂)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv ((tensor T₁ T₂ h).arc i) t).1 = 0 ∧ (deriv ((tensor T₁ T₂ h).arc i) t).2.1 = 0 := by
  induction i using Fin.addCases with
  | left i =>
    rw [tensor_arc_castAdd]
    exact h₁ i
  | right i =>
    rw [tensor_arc_natAdd]
    obtain ⟨ε, hε, hv⟩ := h₂ i
    refine ⟨ε, hε, fun t ht => ?_⟩
    rw [deriv_add_const]
    exact hv t ht

end Tensor

/-! ### An arch beside a circle -/

/-- The round circle of radius `1/4` about the point `(1, 0, 1/2)`, in the box of width `2` and
height `1`. -/
noncomputable def smallCircle : TangleB 0 1 :=
  roundCircle 2 1 1 (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The arch with vertical feet over the points `1` and `2` of the bottom line, in the box of
width `3`, with the round circle of radius `1/4` about the point `(4, 0, 1/2)` to its right. -/
noncomputable def bendWithCircle : TangleB 1 1 :=
  tensor (bendTangle 3 1 false one_pos (by norm_num)) smallCircle rfl

/-- The arc and the closed curve of the arch beside a circle. -/
theorem bendWithCircle_apply :
    bendWithCircle.arc 0 0 = (1, 0, 0) ∧ bendWithCircle.arc 0 1 = (2, 0, 0) ∧
      ∀ t, bendWithCircle.circle 0 t =
        (4 + 1 / 4 * Real.cos (2 * Real.pi * t), 0,
          1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * t)) := by
  have harc : bendWithCircle.arc 0 = Curve.bendArc 1 1 false :=
    tensor_arc_castAdd (bendTangle 3 1 false one_pos (by norm_num)) smallCircle rfl (0 : Fin 1)
  have hcirc : bendWithCircle.circle 0 = fun t => Curve.circle 1 (1 / 2) (1 / 4) t + (3, 0, 0) :=
    tensor_circle_natAdd (bendTangle 3 1 false one_pos (by norm_num)) smallCircle rfl (0 : Fin 1)
  refine ⟨?_, ?_, fun t => ?_⟩
  · rw [harc, Curve.bendArc_zero]
    rfl
  · rw [harc, Curve.bendArc_one]
    norm_num
  · rw [hcirc]
    show Curve.circle 1 (1 / 2) (1 / 4) t + (3, 0, 0) = _
    rw [Curve.circle]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show 1 + 1 / 4 * Real.cos (2 * Real.pi * t) + 3 = 4 + 1 / 4 * Real.cos (2 * Real.pi * t)
      ring
    · show (0 : ℝ) + 0 = 0
      ring
    · show 1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * t) + 0 = _
      ring

/-- The end points of the arch beside a circle are the points over `1` and `2` at the height
`0`. -/
theorem range_endPoint_bendWithCircle :
    range bendWithCircle.endPoint = pointsOver {1, 2} 0 ∪ pointsOver ∅ 1 := by
  have h₂ : range smallCircle.endPoint = pointsOver ∅ 0 ∪ pointsOver ∅ 1 := by
    rw [range_endPoint_zero, pointsOver_empty, pointsOver_empty, union_empty]
  have := range_endPoint_tensor_of_pointsOver
    (T₁ := bendTangle 3 1 false one_pos (by norm_num)) (T₂ := smallCircle) rfl
    range_endPoint_bendTangle_false h₂
  rw [image_empty, union_empty, union_empty] at this
  rw [bendWithCircle, this]
  norm_num

/-- The arc of the arch beside a circle is vertical near its ends. -/
theorem bendWithCircle_vertical (i : Fin 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (bendWithCircle.arc i) t).1 = 0 ∧ (deriv (bendWithCircle.arc i) t).2.1 = 0 :=
  exists_vertical_collar_tensor (T₁ := bendTangle 3 1 false one_pos (by norm_num))
    (T₂ := smallCircle) rfl (fun i => ⟨1 / 4, by norm_num, bendTangle_vertical i⟩)
    (fun i => i.elim0) i

/-! ### Two strands beside a hanging arch -/

/-- The positions `1` and `2` lie strictly between `0` and `5/2`. -/
theorem twoStrands_pos_mem (i : Fin 2) : ((i : ℕ) : ℝ) + 1 ∈ Ioo (0 : ℝ) (5 / 2) := by
  have : ((i : ℕ) : ℝ) ≤ 1 := by
    have := i.2
    exact_mod_cast (by omega : (i : ℕ) ≤ 1)
  exact ⟨by positivity, by linarith⟩

/-- The vertical strand over the point `1`, directed upwards, and the vertical strand over the
point `2`, directed downwards, in the box of width `5/2` and height `1`. -/
noncomputable def twoStrands : TangleB 2 0 :=
  signedStrands (5 / 2) 1 (by norm_num) one_pos (fun i : Fin 2 => ((i : ℕ) : ℝ) + 1)
    ![false, true] (integerStrands_pos_injective 2) twoStrands_pos_mem

/-- The tangle with three arcs in the box of width `9/2` and height `1`: the vertical strand over
the point `1` directed upwards, the vertical strand over the point `2` directed downwards, and an
arch with vertical feet hanging from the points over `3` and `4` of the top line, run from `3`
to `4`. -/
noncomputable def strandsWithCup : TangleB 3 0 :=
  tensor twoStrands (bendTangle 2 (1 / 2) true (by norm_num) (by norm_num)) rfl

/-- The arcs of the two strands beside a hanging arch. -/
theorem strandsWithCup_arc :
    (∀ t, strandsWithCup.arc 0 t = (1, 0, t)) ∧ (∀ t, strandsWithCup.arc 1 t = (2, 0, 1 - t)) ∧
      strandsWithCup.arc 2 0 = (3, 0, 1) ∧ strandsWithCup.arc 2 1 = (4, 0, 1) := by
  have h0 : strandsWithCup.arc 0 = twoStrands.arc 0 :=
    tensor_arc_castAdd twoStrands (bendTangle 2 (1 / 2) true (by norm_num) (by norm_num)) rfl
      (0 : Fin 2)
  have h1 : strandsWithCup.arc 1 = twoStrands.arc 1 :=
    tensor_arc_castAdd twoStrands (bendTangle 2 (1 / 2) true (by norm_num) (by norm_num)) rfl
      (1 : Fin 2)
  have h2 : strandsWithCup.arc 2 = fun t => Curve.bendArc (1 / 2) 1 true t + (5 / 2, 0, 0) :=
    tensor_arc_natAdd twoStrands (bendTangle 2 (1 / 2) true (by norm_num) (by norm_num)) rfl
      (0 : Fin 1)
  refine ⟨fun t => ?_, fun t => ?_, ?_, ?_⟩
  · rw [h0]
    show Curve.strand (((0 : Fin 2) : ℕ) + 1) 1 false t = _
    simp [Curve.strand]
  · rw [h1]
    show Curve.strand (((1 : Fin 2) : ℕ) + 1) 1 true t = _
    simp [Curve.strand]
    norm_num
  · rw [h2]
    show Curve.bendArc (1 / 2) 1 true 0 + (5 / 2, 0, 0) = _
    rw [Curve.bendArc_zero]
    norm_num
  · rw [h2]
    show Curve.bendArc (1 / 2) 1 true 1 + (5 / 2, 0, 0) = _
    rw [Curve.bendArc_one]
    norm_num

/-- The set of positions `1, …, 4`. -/
theorem natCast_image_Icc_four :
    (fun k : ℕ => (k : ℝ)) '' Icc 1 4 = {1, 2} ∪ {3, 4} := by
  have : (Icc 1 4 : Set ℕ) = {1, 2, 3, 4} := by
    ext k
    simp only [mem_Icc, mem_insert_iff, mem_singleton_iff]
    omega
  rw [this]
  ext x
  simp only [mem_image, mem_insert_iff, mem_singleton_iff, mem_union]
  constructor
  · rintro ⟨k, rfl | rfl | rfl | rfl, rfl⟩ <;> norm_num
  · rintro ((rfl | rfl) | (rfl | rfl))
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩

/-- The end points of the two strands beside a hanging arch are the points over `1` and `2` at
the height `0` and the points over `1, …, 4` at the height `1`. -/
theorem range_endPoint_strandsWithCup :
    range strandsWithCup.endPoint =
      pointsOver ((fun k : ℕ => (k : ℝ)) '' Icc 1 2) 0 ∪
        pointsOver ((fun k : ℕ => (k : ℝ)) '' Icc 1 4) 1 := by
  have h₁ : range twoStrands.endPoint =
      pointsOver (range fun i : Fin 2 => ((i : ℕ) : ℝ) + 1) 0 ∪
        pointsOver (range fun i : Fin 2 => ((i : ℕ) : ℝ) + 1) 1 :=
    range_endPoint_of_strands (T := twoStrands) (d := ![false, true]) fun _ => rfl
  have := range_endPoint_tensor_of_pointsOver (T₁ := twoStrands)
    (T₂ := bendTangle 2 (1 / 2) true (by norm_num) (by norm_num)) rfl h₁
    range_endPoint_bendTangle_true
  rw [strandsWithCup, this, range_integerStrands_pos, image_empty, union_empty,
    natCast_image_Icc_four, (natCast_image_Icc_eq_pair_iff 2).2 rfl, image_pair]
  have hw : twoStrands.width = 5 / 2 := rfl
  rw [hw]
  norm_num

/-- The arcs of the two strands beside a hanging arch are vertical near their ends. -/
theorem strandsWithCup_vertical (i : Fin 3) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) ε ∪ Icc (1 - ε) 1,
      (deriv (strandsWithCup.arc i) t).1 = 0 ∧ (deriv (strandsWithCup.arc i) t).2.1 = 0 :=
  exists_vertical_collar_tensor (T₁ := twoStrands)
    (T₂ := bendTangle 2 (1 / 2) true (by norm_num) (by norm_num)) rfl
    (fun i => ⟨1, one_pos, fun t _ => by
      rw [deriv_arc_of_strands (T := twoStrands) (d := ![false, true]) (fun _ => rfl)]
      exact ⟨rfl, rfl⟩⟩)
    (fun i => ⟨1 / 4, by norm_num, bendTangle_vertical i⟩) i

/-- The words of signs of the two strands beside a hanging arch: on the bottom line the tangle
is directed upwards over `1` and downwards over `2`; on the top line it is directed upwards over
`1`, downwards over `2` and `3`, and upwards over `4`. -/
theorem strandsWithCup_words :
    strandsWithCup.botWord = [false, true] ∧
      strandsWithCup.topWord = [false, true, true, false] := by
  have hT := isTensor_tensor twoStrands (bendTangle 2 (1 / 2) true (by norm_num) (by norm_num)) rfl
  have hmono : StrictMono ((fun i : Fin 2 => ((i : ℕ) : ℝ) + 1) ∘ ⇑(Equiv.refl (Fin 2))) := by
    intro i j hij
    have : (i : ℕ) < (j : ℕ) := hij
    have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast this
    simpa using this
  have hw : ∀ top : Bool, twoStrands.faceWord top = [false, true] := fun top => by
    rw [twoStrands, faceWord_signedStrands top (Equiv.refl _) hmono]
    simp [List.ofFn_succ]
  constructor
  · show strandsWithCup.botWord = _
    rw [strandsWithCup, hT.botWord_eq, botWord_bendTangle_true]
    exact (List.append_nil _).trans (hw false)
  · show strandsWithCup.topWord = _
    rw [strandsWithCup, hT.topWord_eq, topWord_bendTangle_true]
    show twoStrands.faceWord true ++ _ = _
    rw [hw true]
    rfl

end TangleB
