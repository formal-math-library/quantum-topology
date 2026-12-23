/-
The cube of a double point turned by a quarter turn, and the crossings pressed flat.
-/
import Canon.Lemmas.Skein.DecoratedSingularLink

/-!
# Turning the cube of a double point

The cube about a double point of a decorated singular link has a first and a second axis, along
which the two bands of the double point run, and the dot is recorded with respect to them.  This
file shows that the choice is immaterial: turning the cube of one double point by a quarter turn
about its third axis exchanges the two bands and the two resolutions of that double point, and
with the dot changed over the decorated link stands for the same element.  It also shows that
both crossings are the standard double point with its bands pushed off the plane near the
origin: pressed into the plane they are the double point, and away from the middle of the cube
they are flat.

## Main definitions and results

* `Skein.IsCoordinateBall.comp_quarterTurn`: a coordinate ball turned by a quarter turn.
* `Skein.DecoratedSingularLink.turnAt`: the decorated link with the cube of one double point
  turned and its dot changed over.
* `Skein.DecoratedSingularLink.resolution_turnAt`,
  `Skein.DecoratedSingularLink.resolutionSum_turnAt`: its resolutions and its element.
* `Skein.image_pressFlat_crossingTangle`, `Skein.image_pressFlat_oppositeCrossingTangle`: the
  two crossings pressed into the plane.
* `Skein.DecoratedSingularLink.ball_mem_resolution_iff_of_one_le`: away from the middle of the
  cube of a double point the resolutions are the singular link.
* `Skein.DecoratedSingularLink.exists_pos_ball_mem_resolution_iff`,
  `Skein.DecoratedSingularLink.exists_neg_ball_mem_resolution_iff`: the band along the first
  axis of the cube passes above or below the plane according to the choice of the crossing.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open KauffmanSphere (E3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The pictures -/

/-- The standard double point is carried into itself by the quarter turn. -/
theorem image_quarterTurn_doublePointTangle :
    quarterTurn '' doublePointTangle = doublePointTangle := by
  rw [image_quarterTurn]
  ext p
  simp only [doublePointTangle, mem_union, mem_ofPred_eq]
  simp [abs_neg, or_comm]

/-- The quarter turn carries the crossing with the other strand on top onto the standard
crossing. -/
theorem image_quarterTurn_oppositeCrossingTangle :
    quarterTurn '' oppositeCrossingTangle = crossingTangle := by
  rw [image_quarterTurn]
  ext p
  simp only [oppositeCrossingTangle, crossingTangle, mem_union, mem_ofPred_eq]
  simp [hill_neg, abs_neg, or_comm]

/-- The upper strip of the crossing with the other strand on top turned by a quarter turn is the
upper strip of the standard crossing, run through backwards. -/
theorem quarterTurn_apply_oppositeOverStrip (t s : ℝ) :
    quarterTurn (oppositeOverStrip (t, s)) = overStrip (-t, s) := by
  rw [quarterTurn_apply]
  ext k
  fin_cases k <;> simp [oppositeOverStrip, overStrip, hill_neg]

/-- The lower strip of the crossing with the other strand on top turned by a quarter turn is the
lower strip of the standard crossing, with the opposite transverse direction. -/
theorem quarterTurn_apply_oppositeUnderStrip (t s : ℝ) :
    quarterTurn (oppositeUnderStrip (t, s)) = underStrip (t, -s) := by
  rw [quarterTurn_apply]
  ext k
  fin_cases k <;> simp [oppositeUnderStrip, underStrip]
  ring

/-- The map pressing `ℝ³` into the plane `z = 0`. -/
def pressFlat (p : E3) : E3 :=
  !₂[p 0, p 1, 0]

/-- A point of the cube pressed into the plane stays in the cube. -/
theorem pressFlat_mem_standardBall {p : E3} (hp : p ∈ standardBall) :
    pressFlat p ∈ standardBall := by
  intro k
  fin_cases k
  · simpa [pressFlat] using hp 0
  · simpa [pressFlat] using hp 1
  · simp [pressFlat]

/-- A point of the cube lifted to a height between `-1` and `1` stays in the cube. -/
theorem lift_mem_standardBall {p : E3} (hp : p ∈ standardBall) {z : ℝ} (hz : |z| ≤ 1) :
    (!₂[p 0, p 1, z] : E3) ∈ standardBall := by
  intro k
  fin_cases k
  · simpa using hp 0
  · simpa using hp 1
  · simpa using hz.trans (by norm_num)

/-- The standard crossing pressed into the plane is the standard double point. -/
theorem image_pressFlat_crossingTangle :
    pressFlat '' (crossingTangle ∩ standardBall) = doublePointTangle ∩ standardBall := by
  ext p
  constructor
  · rintro ⟨q, ⟨hq | hq, hqB⟩, rfl⟩
    · exact ⟨Or.inl ⟨by simpa [pressFlat] using hq.1, by simp [pressFlat]⟩,
        pressFlat_mem_standardBall hqB⟩
    · exact ⟨Or.inr ⟨by simpa [pressFlat] using hq.1, by simp [pressFlat]⟩,
        pressFlat_mem_standardBall hqB⟩
  · rintro ⟨hp | hp, hpB⟩
    · refine ⟨!₂[p 0, p 1, hill (p 0)], ⟨Or.inl ⟨by simpa using hp.1, by simp⟩,
        lift_mem_standardBall hpB ?_⟩, ?_⟩
      · rw [abs_of_nonneg (hill_nonneg _)]
        exact hill_le_one _
      · ext k
        fin_cases k <;> simp [pressFlat, hp.2]
    · refine ⟨!₂[p 0, p 1, -hill (p 1)], ⟨Or.inr ⟨by simpa using hp.1, by simp⟩,
        lift_mem_standardBall hpB ?_⟩, ?_⟩
      · rw [abs_neg, abs_of_nonneg (hill_nonneg _)]
        exact hill_le_one _
      · ext k
        fin_cases k <;> simp [pressFlat, hp.2]

/-- The crossing with the other strand on top pressed into the plane is the standard double
point. -/
theorem image_pressFlat_oppositeCrossingTangle :
    pressFlat '' (oppositeCrossingTangle ∩ standardBall) = doublePointTangle ∩ standardBall := by
  ext p
  constructor
  · rintro ⟨q, ⟨hq | hq, hqB⟩, rfl⟩
    · exact ⟨Or.inl ⟨by simpa [pressFlat] using hq.1, by simp [pressFlat]⟩,
        pressFlat_mem_standardBall hqB⟩
    · exact ⟨Or.inr ⟨by simpa [pressFlat] using hq.1, by simp [pressFlat]⟩,
        pressFlat_mem_standardBall hqB⟩
  · rintro ⟨hp | hp, hpB⟩
    · refine ⟨!₂[p 0, p 1, -hill (p 0)], ⟨Or.inl ⟨by simpa using hp.1, by simp⟩,
        lift_mem_standardBall hpB ?_⟩, ?_⟩
      · rw [abs_neg, abs_of_nonneg (hill_nonneg _)]
        exact hill_le_one _
      · ext k
        fin_cases k <;> simp [pressFlat, hp.2]
    · refine ⟨!₂[p 0, p 1, hill (p 1)], ⟨Or.inr ⟨by simpa using hp.1, by simp⟩,
        lift_mem_standardBall hpB ?_⟩, ?_⟩
      · rw [abs_of_nonneg (hill_nonneg _)]
        exact hill_le_one _
      · ext k
        fin_cases k <;> simp [pressFlat, hp.2]

/-- Away from the middle of the cube the standard crossing is the standard double point. -/
theorem mem_crossingTangle_iff_of_one_le {p : E3} (h : 1 ≤ |p 0| ∨ 1 ≤ |p 1|) :
    p ∈ crossingTangle ↔ p ∈ doublePointTangle := by
  have hx : 1 ≤ |p 0| → ¬ |p 0| ≤ 1 / 4 := fun h h' => by linarith
  have hy : 1 ≤ |p 1| → ¬ |p 1| ≤ 1 / 4 := fun h h' => by linarith
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨h1, ?_⟩
      rw [h2, hill_eq_zero_iff]
      exact h.resolve_right fun h' => hy h' h1
    · refine Or.inr ⟨h1, ?_⟩
      rw [h2, neg_eq_zero, hill_eq_zero_iff]
      exact h.resolve_left fun h' => hx h' h1
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨h1, ?_⟩
      rw [h2, eq_comm, hill_eq_zero_iff]
      exact h.resolve_right fun h' => hy h' h1
    · refine Or.inr ⟨h1, ?_⟩
      rw [h2, eq_comm, neg_eq_zero, hill_eq_zero_iff]
      exact h.resolve_left fun h' => hx h' h1

/-- Away from the middle of the cube the crossing with the other strand on top is the standard
double point. -/
theorem mem_oppositeCrossingTangle_iff_of_one_le {p : E3} (h : 1 ≤ |p 0| ∨ 1 ≤ |p 1|) :
    p ∈ oppositeCrossingTangle ↔ p ∈ doublePointTangle := by
  have hx : 1 ≤ |p 0| → ¬ |p 0| ≤ 1 / 4 := fun h h' => by linarith
  have hy : 1 ≤ |p 1| → ¬ |p 1| ≤ 1 / 4 := fun h h' => by linarith
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨h1, ?_⟩
      rw [h2, neg_eq_zero, hill_eq_zero_iff]
      exact h.resolve_right fun h' => hy h' h1
    · refine Or.inr ⟨h1, ?_⟩
      rw [h2, hill_eq_zero_iff]
      exact h.resolve_left fun h' => hx h' h1
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨h1, ?_⟩
      rw [h2, eq_comm, neg_eq_zero, hill_eq_zero_iff]
      exact h.resolve_right fun h' => hy h' h1
    · refine Or.inr ⟨h1, ?_⟩
      rw [h2, eq_comm, hill_eq_zero_iff]
      exact h.resolve_left fun h' => hx h' h1

/-- Over the point `(1/2, 0)` of the plane the standard crossing has the one point at height
`hill (1/2)`, on its upper band. -/
theorem half_mem_crossingTangle_iff {z : ℝ} :
    (!₂[1 / 2, 0, z] : E3) ∈ crossingTangle ↔ z = hill (1 / 2) := by
  simp only [crossingTangle, mem_union, mem_ofPred_eq]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · simpa using h
    · norm_num [abs_of_pos] at h
  · intro h
    exact Or.inl ⟨by simp, by simpa using h⟩

/-- Over the point `(1/2, 0)` of the plane the crossing with the other strand on top has the one
point at height `-hill (1/2)`, on its lower band. -/
theorem half_mem_oppositeCrossingTangle_iff {z : ℝ} :
    (!₂[1 / 2, 0, z] : E3) ∈ oppositeCrossingTangle ↔ z = -hill (1 / 2) := by
  simp only [oppositeCrossingTangle, mem_union, mem_ofPred_eq]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · simpa using h
    · norm_num [abs_of_pos] at h
  · intro h
    exact Or.inl ⟨by simp, by simpa using h⟩

/-- The hill is positive at `1/2`. -/
theorem hill_half_pos : 0 < hill (1 / 2) :=
  hill_pos_iff.2 (by rw [abs_of_pos] <;> norm_num)

/-- The points over `(1/2, 0)` at height between `-1` and `1` lie in the cube. -/
theorem half_mem_standardBall {z : ℝ} (hz : |z| ≤ 1) : (!₂[1 / 2, 0, z] : E3) ∈ standardBall := by
  intro k
  fin_cases k
  · norm_num [abs_of_pos]
  · norm_num
  · simpa using hz.trans (by norm_num)

/-! ### Coordinate balls -/

/-- A coordinate ball turned by a quarter turn about its third axis is a coordinate ball. -/
theorem IsCoordinateBall.comp_quarterTurn {φ : E3 → M} (h : IsCoordinateBall I φ) :
    IsCoordinateBall I (φ ∘ quarterTurn) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.comp quarterTurn.contDiff.contMDiff, fun x => ?_, ?_⟩
  · have hd1 : MDifferentiableAt 𝓘(ℝ, E3) I φ (quarterTurn x) := h1.mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) quarterTurn x :=
      (quarterTurn.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    rw [mfderiv_comp x hd1 hd2, mfderiv_eq_fderiv, quarterTurn.fderiv]
    exact (h2 (quarterTurn x)).comp quarterTurn.bijective
  · intro p hp q hq hpq
    exact quarterTurn.injective
      (h3 (quarterTurn_mem_standardBall hp) (quarterTurn_mem_standardBall hq) hpq)

omit [TopologicalSpace M] in
/-- Turning the `j`-th ball by a quarter turn does not change the cubes. -/
theorem update_comp_quarterTurn_image_standardBall {n : ℕ} (φ : Fin n → E3 → M) (j i : Fin n) :
    Function.update φ j (φ j ∘ quarterTurn) i '' standardBall = φ i '' standardBall := by
  by_cases h : i = j
  · subst h
    rw [Function.update_self, image_comp_quarterTurn_standardBall]
  · rw [Function.update_of_ne h]

omit [TopologicalSpace M] in
/-- Turning the `j`-th ball by a quarter turn exchanges the two crossings in it. -/
theorem update_comp_quarterTurn_image_crossing {n : ℕ} (φ : Fin n → E3 → M) (ε : Fin n → Bool)
    (j i : Fin n) :
    Function.update φ j (φ j ∘ quarterTurn) i ''
        ((if ε i then crossingTangle else oppositeCrossingTangle) ∩ standardBall) =
      φ i '' ((if Function.update ε j (!ε j) i then crossingTangle else oppositeCrossingTangle) ∩
        standardBall) := by
  by_cases h : i = j
  · subst h
    rw [Function.update_self, Function.update_self, image_comp_quarterTurn]
    cases ε i
    · simp [image_quarterTurn_oppositeCrossingTangle]
    · simp [← Kink.oppositeCrossingTangle_eq_image_quarterTurn]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

omit [TopologicalSpace M] in
/-- Turning the `j`-th ball by a quarter turn exchanges the two choices of a crossing in it. -/
theorem resolutionSet_update_comp_quarterTurn {n : ℕ} (S : Set M) (φ : Fin n → E3 → M)
    (ε : Fin n → Bool) (j : Fin n) :
    resolutionSet S (Function.update φ j (φ j ∘ quarterTurn)) ε =
      resolutionSet S φ (Function.update ε j (!ε j)) := by
  unfold resolutionSet
  rw [iUnion_congr (update_comp_quarterTurn_image_standardBall φ j),
    iUnion_congr (update_comp_quarterTurn_image_crossing φ ε j)]

namespace DecoratedSingularLink

variable {n : ℕ}

/-! ### The turned cube -/

/-- The decorated singular link `K` with the cube of its `j`-th double point turned by a quarter
turn about its third axis, which exchanges the two bands of the double point, and with the dot
at that double point changed over. -/
def turnAt (K : DecoratedSingularLink I M n) (j : Fin n) : DecoratedSingularLink I M n where
  carrier := K.carrier
  ball := Function.update K.ball j (K.ball j ∘ quarterTurn)
  dot := Function.update K.dot j (!K.dot j)
  isCoordinateBall i := by
    by_cases h : i = j
    · subst h
      rw [Function.update_self]
      exact (K.isCoordinateBall i).comp_quarterTurn
    · rw [Function.update_of_ne h]
      exact K.isCoordinateBall i
  pairwise_disjoint i i' h := by
    show Disjoint (Function.update K.ball j (K.ball j ∘ quarterTurn) i '' standardBall)
      (Function.update K.ball j (K.ball j ∘ quarterTurn) i' '' standardBall)
    rw [update_comp_quarterTurn_image_standardBall, update_comp_quarterTurn_image_standardBall]
    exact K.pairwise_disjoint h
  inter_ball i := by
    rw [update_comp_quarterTurn_image_standardBall, K.inter_ball i]
    by_cases h : i = j
    · subst h
      rw [Function.update_self, image_comp_quarterTurn, image_quarterTurn_doublePointTangle]
    · rw [Function.update_of_ne h]
  exists_bands ε := by
    obtain ⟨m, b, hb, hS, hstrip⟩ := K.exists_bands (Function.update ε j (!ε j))
    refine ⟨m, b, hb, ?_, fun i => ?_⟩
    · rw [← hS]
      exact resolutionSet_update_comp_quarterTurn K.carrier K.ball ε j
    · have hi := hstrip i
      by_cases h : i = j
      · subst h
        rw [Function.update_self] at hi ⊢
        cases hε : ε i
        · simp only [hε, Bool.not_false, if_true, Bool.false_eq_true, if_false] at hi ⊢
          exact ⟨hi.1.of_eq_reverse fun t s => by
              rw [Function.comp_apply, quarterTurn_apply_oppositeOverStrip],
            hi.2.of_eq_flip fun t s => by
              rw [Function.comp_apply, quarterTurn_apply_oppositeUnderStrip]⟩
        · simp only [hε, Bool.not_true, if_true, Bool.false_eq_true, if_false] at hi ⊢
          exact ⟨hi.1.of_eq_flip fun t s => by
              rw [Function.comp_apply, Kink.quarterTurn_overStrip],
            hi.2.of_eq_reverse fun t s => by
              rw [Function.comp_apply, Kink.quarterTurn_underStrip]⟩
      · rw [Function.update_of_ne h] at hi ⊢
        exact hi

/-- The resolutions of the link with a turned cube are those of the link itself, with the two
choices at that double point exchanged. -/
theorem resolution_turnAt [IsManifold I ∞ M] [T2Space M] (K : DecoratedSingularLink I M n)
    (j : Fin n) (ε : Fin n → Bool) :
    (K.turnAt j).resolution ε = K.resolution (Function.update ε j (!ε j)) :=
  FramedLink.ext (resolutionSet_update_comp_quarterTurn K.carrier K.ball ε j)

/-- Changing the choice at the `j`-th double point is an involution of the choices. -/
theorem update_not_involutive (j : Fin n) :
    Function.Involutive fun ε : Fin n → Bool => Function.update ε j (!ε j) := by
  intro ε
  simp

/-- **The turned cube gives the same element.**  The decorated link with the cube of a double
point turned by a quarter turn and the dot there changed over stands for the same element. -/
theorem resolutionSum_turnAt [IsManifold I ∞ M] [T2Space M] (K : DecoratedSingularLink I M n)
    (j : Fin n) :
    (K.turnAt j).resolutionSum = K.resolutionSum := by
  unfold resolutionSum
  refine Fintype.sum_equiv (update_not_involutive j).toPerm _ _ fun ε => ?_
  rw [resolution_turnAt]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  show (if ε i = Function.update K.dot j (!K.dot j) i then (1 : ℂ) else -1) =
    if Function.update ε j (!ε j) i = K.dot i then (1 : ℂ) else -1
  by_cases h : i = j
  · subst h
    rw [Function.update_self, Function.update_self]
    cases ε i <;> cases K.dot i <;> simp
  · rw [Function.update_of_ne h, Function.update_of_ne h]

/-! ### Flat bands -/

/-- In the ball of a double point a resolution is the crossing chosen there. -/
theorem ball_mem_resolution_iff [IsManifold I ∞ M] [T2Space M] (K : DecoratedSingularLink I M n)
    (ε : Fin n → Bool) (j : Fin n)
    {p : E3} (hp : p ∈ standardBall) :
    K.ball j p ∈ (K.resolution ε : Set M) ↔
      p ∈ (if ε j then crossingTangle else oppositeCrossingTangle) := by
  constructor
  · intro h
    have h' : K.ball j p ∈ (K.resolution ε : Set M) ∩ K.ball j '' standardBall :=
      ⟨h, mem_image_of_mem _ hp⟩
    rw [K.resolution_inter_ball ε j] at h'
    obtain ⟨q, ⟨hq, hqB⟩, hqe⟩ := h'
    exact (K.isCoordinateBall j).2.2 hqB hp hqe ▸ hq
  · intro h
    have h' : K.ball j p ∈ K.ball j ''
        ((if ε j then crossingTangle else oppositeCrossingTangle) ∩ standardBall) :=
      mem_image_of_mem _ ⟨h, hp⟩
    rw [← K.resolution_inter_ball ε j] at h'
    exact h'.1

/-- The band along the first axis of the cube of a double point passes above the plane of the
cube exactly in the resolutions whose choice at that double point is `true`. -/
theorem exists_pos_ball_mem_resolution_iff [IsManifold I ∞ M] [T2Space M]
    (K : DecoratedSingularLink I M n) (ε : Fin n → Bool)
    (j : Fin n) :
    (∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ K.ball j !₂[1 / 2, 0, z] ∈ (K.resolution ε : Set M)) ↔
      ε j = true := by
  constructor
  · rintro ⟨z, hz0, hz1, h⟩
    rw [K.ball_mem_resolution_iff ε j
      (half_mem_standardBall (abs_le.2 ⟨by linarith, hz1⟩))] at h
    by_contra hε
    rw [if_neg hε, half_mem_oppositeCrossingTangle_iff] at h
    linarith [hill_half_pos]
  · intro hε
    refine ⟨hill (1 / 2), hill_half_pos, hill_le_one _, ?_⟩
    rw [K.ball_mem_resolution_iff ε j (half_mem_standardBall
      (abs_le.2 ⟨by linarith [hill_half_pos], hill_le_one _⟩)), if_pos hε,
      half_mem_crossingTangle_iff]

/-- The band along the first axis of the cube of a double point passes below the plane of the
cube exactly in the resolutions whose choice at that double point is `false`. -/
theorem exists_neg_ball_mem_resolution_iff [IsManifold I ∞ M] [T2Space M]
    (K : DecoratedSingularLink I M n) (ε : Fin n → Bool)
    (j : Fin n) :
    (∃ z : ℝ, z < 0 ∧ -1 ≤ z ∧ K.ball j !₂[1 / 2, 0, z] ∈ (K.resolution ε : Set M)) ↔
      ε j = false := by
  constructor
  · rintro ⟨z, hz0, hz1, h⟩
    rw [K.ball_mem_resolution_iff ε j
      (half_mem_standardBall (abs_le.2 ⟨hz1, by linarith⟩))] at h
    by_contra hε
    rw [Bool.not_eq_false] at hε
    rw [if_pos hε, half_mem_crossingTangle_iff] at h
    linarith [hill_half_pos]
  · intro hε
    refine ⟨-hill (1 / 2), by linarith [hill_half_pos], by linarith [hill_le_one (1 / 2)], ?_⟩
    rw [K.ball_mem_resolution_iff ε j (half_mem_standardBall
      (abs_le.2 ⟨by linarith [hill_le_one (1 / 2)], by linarith [hill_half_pos]⟩)),
      if_neg (by simp [hε]), half_mem_oppositeCrossingTangle_iff]

/-- Away from the middle of the cube of a double point every resolution is the singular link:
the bands are pushed off the plane only near the double point. -/
theorem ball_mem_resolution_iff_of_one_le [IsManifold I ∞ M] [T2Space M]
    (K : DecoratedSingularLink I M n) (ε : Fin n → Bool)
    (j : Fin n) {p : E3} (hp : p ∈ standardBall) (h : 1 ≤ |p 0| ∨ 1 ≤ |p 1|) :
    K.ball j p ∈ (K.resolution ε : Set M) ↔ K.ball j p ∈ K.carrier := by
  rw [K.ball_mem_resolution_iff ε j hp, K.ball_mem_carrier_iff j hp]
  split_ifs
  · exact mem_crossingTangle_iff_of_one_le h
  · exact mem_oppositeCrossingTangle_iff_of_one_le h

/-- Pressed into the plane of the cube of a double point, every resolution is the singular
link. -/
theorem image_pressFlat_resolution (K : DecoratedSingularLink I M n) (ε : Fin n → Bool)
    (j : Fin n) :
    K.ball j '' (pressFlat '' ((if ε j then crossingTangle else oppositeCrossingTangle) ∩
      standardBall)) = K.carrier ∩ K.ball j '' standardBall := by
  rw [K.inter_ball j]
  split_ifs
  · rw [image_pressFlat_crossingTangle]
  · rw [image_pressFlat_oppositeCrossingTangle]

end DecoratedSingularLink

end Skein
