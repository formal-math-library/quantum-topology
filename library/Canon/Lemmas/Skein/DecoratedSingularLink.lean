/-
Resolutions of decorated singular framed links: one double point at a time.
-/
import Canon.Skein.DecoratedSingularLink
import Canon.Lemmas.Skein.DoublePointResolution
import Canon.Lemmas.Skein.Kink.Mirror

/-!
# Resolutions of decorated singular framed links

The element of the vector space on the isotopy classes of framed links that a decorated singular
link stands for is defined as one signed sum over all resolutions.  This file proves the
recursive description: a decorated link without double points stands for its own class, and a
decorated link with a double point stands for the signed difference of the two decorated links
in which that double point is resolved.  It also gives the decorated links with one double point
that come from a change of crossing, among them the singular kink in `ℝ³`, whose two resolutions
are not isotopic.

## Main definitions and results

* `Skein.DecoratedSingularLink.ofFramedLink`: a framed link as a decorated link without double
  points.
* `Skein.DecoratedSingularLink.resolveAt`: one double point of a decorated link resolved.
* `Skein.DecoratedSingularLink.resolutionSum_eq_resolveAt`: the recursion.
* `Skein.DecoratedSingularLink.resolutionSum_of_one`,
  `Skein.DecoratedSingularLink.resolutionSum_of_two`: one and two double points.
* `Skein.DecoratedSingularLink.withDot`, `Skein.DecoratedSingularLink.resolutionSum_withDot`:
  another decoration changes the element by a sign.
* `Skein.DecoratedSingularLink.ofCrossingChange`: the singular link between two framed links
  that differ by a change of crossing.
* `Skein.Kink.singularKink`: the singular kink, with
  `Skein.Kink.resolutionSum_singularKink_ne_zero`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open KauffmanSphere (E3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The pictures -/

/-- The origin lies on the standard double point. -/
theorem zero_mem_doublePointTangle : (0 : E3) ∈ doublePointTangle :=
  Or.inl ⟨by simp, by simp⟩

/-! ### Coordinate balls -/

/-- An oriented coordinate ball is a coordinate ball. -/
theorem IsOrientedBall.isCoordinateBall [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {φ : E3 → M} (h : IsOrientedBall o φ) : IsCoordinateBall I φ :=
  ⟨h.1, h.bijective_mfderiv, h.2.2⟩

/-- Coordinate balls exist only in manifolds of dimension three. -/
theorem IsCoordinateBall.finrank_eq {φ : E3 → M} (h : IsCoordinateBall I φ) :
    Module.finrank ℝ E = 3 := by
  have e : TangentSpace 𝓘(ℝ, E3) (0 : E3) ≃ₗ[ℝ] TangentSpace I (φ 0) :=
    LinearEquiv.ofBijective (mfderiv 𝓘(ℝ, E3) I φ 0).toLinearMap (h.2.1 0)
  have h1 : Module.finrank ℝ E3 = Module.finrank ℝ E := e.finrank_eq
  rw [← h1, finrank_euclideanSpace_fin]

/-- The exponential polar covering is a coordinate ball of `ℝ³`. -/
theorem isCoordinateBall_cover : IsCoordinateBall 𝓘(ℝ, E3) Kink.cover :=
  Kink.contMDiff_cover_bijective_mfderiv_injOn

namespace DecoratedSingularLink

variable [IsManifold I ∞ M] [T2Space M] {n : ℕ}

/-! ### The resolutions -/

/-- The underlying set of a resolution. -/
theorem coe_resolution (K : DecoratedSingularLink I M n) (ε : Fin n → Bool) :
    (K.resolution ε : Set M) = resolutionSet K.carrier K.ball ε :=
  rfl

/-- In the ball of a double point a resolution is the crossing chosen there. -/
theorem resolution_inter_ball (K : DecoratedSingularLink I M n) (ε : Fin n → Bool) (j : Fin n) :
    (K.resolution ε : Set M) ∩ K.ball j '' standardBall =
      K.ball j '' ((if ε j then crossingTangle else oppositeCrossingTangle) ∩ standardBall) := by
  ext x
  constructor
  · rintro ⟨⟨-, hx⟩ | hx, hB⟩
    · exact absurd (mem_iUnion.2 ⟨j, hB⟩) hx
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      by_cases hij : i = j
      · subst hij
        exact hi
      · exact absurd hB (disjoint_left.1 (K.pairwise_disjoint hij)
          (image_mono inter_subset_right hi))
  · exact fun hx => ⟨Or.inr (mem_iUnion.2 ⟨j, hx⟩), image_mono inter_subset_right hx⟩

/-- Outside the balls of the double points a resolution is the singular link. -/
theorem resolution_sdiff_iUnion (K : DecoratedSingularLink I M n) (ε : Fin n → Bool) :
    (K.resolution ε : Set M) \ ⋃ j, K.ball j '' standardBall =
      K.carrier \ ⋃ j, K.ball j '' standardBall := by
  ext x
  constructor
  · rintro ⟨h | h, hB⟩
    · exact h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact absurd (mem_iUnion.2 ⟨i, image_mono inter_subset_right hi⟩) hB
  · exact fun h => ⟨Or.inl h, h.2⟩

/-- In the ball of a double point the singular link is the standard double point. -/
theorem ball_mem_carrier_iff (K : DecoratedSingularLink I M n) (j : Fin n) {p : E3}
    (hp : p ∈ standardBall) : K.ball j p ∈ K.carrier ↔ p ∈ doublePointTangle := by
  constructor
  · intro h
    have h' : K.ball j p ∈ K.carrier ∩ K.ball j '' standardBall := ⟨h, mem_image_of_mem _ hp⟩
    rw [K.inter_ball j] at h'
    obtain ⟨q, ⟨hq, hqB⟩, hqe⟩ := h'
    exact (K.isCoordinateBall j).2.2 hqB hp hqe ▸ hq
  · intro h
    have h' : K.ball j p ∈ K.ball j '' (doublePointTangle ∩ standardBall) :=
      mem_image_of_mem _ ⟨h, hp⟩
    rw [← K.inter_ball j] at h'
    exact h'.1

/-- A double point lies on the singular link. -/
theorem ball_zero_mem_carrier (K : DecoratedSingularLink I M n) (j : Fin n) :
    K.ball j 0 ∈ K.carrier := by
  have h : K.ball j 0 ∈ K.ball j '' (doublePointTangle ∩ standardBall) :=
    mem_image_of_mem _ ⟨zero_mem_doublePointTangle, zero_mem_standardBall⟩
  rw [← K.inter_ball j] at h
  exact h.1

/-- A double point lies on none of the resolutions: each of them pushes the two strands off
it. -/
theorem ball_zero_notMem_resolution (K : DecoratedSingularLink I M n) (ε : Fin n → Bool)
    (j : Fin n) : K.ball j 0 ∉ (K.resolution ε : Set M) := by
  intro h
  have h' : K.ball j 0 ∈ (K.resolution ε : Set M) ∩ K.ball j '' standardBall :=
    ⟨h, mem_image_of_mem _ zero_mem_standardBall⟩
  rw [resolution_inter_ball] at h'
  obtain ⟨q, ⟨hq, hqB⟩, hqe⟩ := h'
  have hq0 : q = 0 := (K.isCoordinateBall j).2.2 hqB zero_mem_standardBall hqe
  subst hq0
  split_ifs at hq
  · exact zero_notMem_crossingTangle hq
  · exact zero_notMem_oppositeCrossingTangle hq

/-- Different choices of crossings give different framed links. -/
theorem resolution_injective (K : DecoratedSingularLink I M n) :
    Function.Injective K.resolution := by
  have key : ∀ (j : Fin n) (ε ε' : Fin n → Bool), K.resolution ε = K.resolution ε' →
      ε j = true → ε' j = false → False := by
    intro j ε ε' h h1 h2
    obtain ⟨hmem, hnot⟩ := overStrip_half_mem
    have h3 : K.ball j (overStrip (1 / 2, 0)) ∈
        (K.resolution ε : Set M) ∩ K.ball j '' standardBall := by
      rw [resolution_inter_ball, h1]
      exact mem_image_of_mem _ hmem
    rw [h, resolution_inter_ball, h2] at h3
    obtain ⟨q, ⟨hq, hqB⟩, hqe⟩ := h3
    have hq' : q = overStrip (1 / 2, 0) := (K.isCoordinateBall j).2.2 hqB hmem.2 hqe
    subst hq'
    exact hnot hq
  intro ε ε' h
  funext j
  cases h1 : ε j <;> cases h2 : ε' j
  · rfl
  · exact (key j ε' ε h.symm h2 h1).elim
  · exact (key j ε ε' h h1 h2).elim
  · rfl

/-- Every resolution of a decorated link with a double point is a non-empty framed link: it
contains the image of the point `(2, 0, 0)` of the cube of the first double point. -/
theorem resolution_nonempty (K : DecoratedSingularLink I M (n + 1)) (ε : Fin (n + 1) → Bool) :
    (K.resolution ε : Set M).Nonempty := by
  have hB : (!₂[2, 0, 0] : E3) ∈ standardBall := by
    intro k
    fin_cases k <;> norm_num
  have h0 : hill 2 = 0 := hill_eq_zero (by norm_num)
  have hT : (!₂[2, 0, 0] : E3) ∈
      (if ε 0 then crossingTangle else oppositeCrossingTangle) ∩ standardBall := by
    refine ⟨?_, hB⟩
    split_ifs
    · exact Or.inl ⟨by simp, by simp [h0]⟩
    · exact Or.inl ⟨by simp, by simp [h0]⟩
  have h : K.ball 0 !₂[2, 0, 0] ∈ (K.resolution ε : Set M) ∩ K.ball 0 '' standardBall := by
    rw [resolution_inter_ball]
    exact mem_image_of_mem _ hT
  exact ⟨_, h.1⟩

/-- No resolution of a decorated link with a double point is isotopic to the empty link. -/
theorem isotopyClass_resolution_ne_empty (K : DecoratedSingularLink I M (n + 1))
    (ε : Fin (n + 1) → Bool) :
    (K.resolution ε).isotopyClass ≠ (∅ : FramedLink I M).isotopyClass := by
  intro h
  have hiso : (K.resolution ε).IsotopicB ∅ := Quotient.exact h
  have he : K.resolution ε = ∅ := hiso.eq_empty_iff.2 rfl
  have hne := K.resolution_nonempty ε
  rw [he] at hne
  exact hne.ne_empty rfl

/-! ### No double points -/

/-- Without double points nothing is resolved. -/
theorem coe_resolution_of_zero (K : DecoratedSingularLink I M 0) (ε : Fin 0 → Bool) :
    (K.resolution ε : Set M) = K.carrier := by
  simp [coe_resolution, resolutionSet]

/-- A decorated link without double points stands for the class of the framed link that it
is. -/
theorem resolutionSum_of_zero (K : DecoratedSingularLink I M 0) (ε : Fin 0 → Bool) :
    K.resolutionSum =
      Finsupp.single (K.resolution ε).isotopyClass 1 := by
  rw [resolutionSum, Fintype.sum_unique, Fin.prod_univ_zero, one_smul]
  exact congrArg (fun ε => Finsupp.single (K.resolution ε).isotopyClass (1 : ℂ))
    (Subsingleton.elim _ _)

/-- A framed link as a decorated singular link without double points. -/
def ofFramedLink (L : FramedLink I M) : DecoratedSingularLink I M 0 where
  carrier := L
  ball j := j.elim0
  dot j := j.elim0
  isCoordinateBall j := j.elim0
  pairwise_disjoint i := i.elim0
  inter_ball j := j.elim0
  exists_bands ε := by
    obtain ⟨m, b, hb, hL⟩ := L.exists_bands
    refine ⟨m, b, hb, ?_, fun j => j.elim0⟩
    rw [← hL]
    simp [resolutionSet]
    rfl

/-- The framed link seen as a decorated link without double points is its own resolution. -/
theorem resolution_ofFramedLink (L : FramedLink I M) (ε : Fin 0 → Bool) :
    (ofFramedLink L).resolution ε = L :=
  FramedLink.ext (coe_resolution_of_zero _ ε)

/-- A framed link, seen as a decorated link without double points, stands for its class. -/
theorem resolutionSum_ofFramedLink (L : FramedLink I M) :
    (ofFramedLink L).resolutionSum = Finsupp.single L.isotopyClass 1 := by
  rw [resolutionSum_of_zero _ default, resolution_ofFramedLink]

/-! ### Resolving one double point -/

/-- Putting the crossings chosen by `ε` into the other balls of a singular link whose `j`-th
double point has been resolved gives the resolution of the singular link itself. -/
theorem resolutionSet_succAbove (K : DecoratedSingularLink I M (n + 1)) (j : Fin (n + 1))
    (b : Bool) (ε : Fin n → Bool) :
    resolutionSet (K.carrier \ K.ball j '' standardBall ∪
        K.ball j '' ((if b then crossingTangle else oppositeCrossingTangle) ∩ standardBall))
      (fun i => K.ball (j.succAbove i)) ε =
      resolutionSet K.carrier K.ball (j.insertNth b ε : Fin (n + 1) → Bool) := by
  have h := sdiff_union_sdiff_iUnion_union_iUnion K.carrier (fun i => K.ball i '' standardBall)
    (fun i => K.ball i '' ((if (j.insertNth b ε : Fin (n + 1) → Bool) i then crossingTangle
      else oppositeCrossingTangle) ∩ standardBall))
    (fun i => image_mono inter_subset_right) K.pairwise_disjoint j
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
  exact h

/-- The decorated singular link with one double point fewer obtained from `K` by resolving its
`j`-th double point: by the standard crossing of its ball if `b` is true, and by the crossing
with the other strand on top if `b` is false.  The other double points keep their balls and
their dots. -/
def resolveAt (K : DecoratedSingularLink I M (n + 1)) (j : Fin (n + 1)) (b : Bool) :
    DecoratedSingularLink I M n where
  carrier := K.carrier \ K.ball j '' standardBall ∪
    K.ball j '' ((if b then crossingTangle else oppositeCrossingTangle) ∩ standardBall)
  ball i := K.ball (j.succAbove i)
  dot i := K.dot (j.succAbove i)
  isCoordinateBall i := K.isCoordinateBall _
  pairwise_disjoint i i' h := K.pairwise_disjoint fun h' => h (Fin.succAbove_right_injective h')
  inter_ball i := by
    rw [sdiff_union_inter_eq (image_mono inter_subset_right)
      (K.pairwise_disjoint (Fin.succAbove_ne j i).symm)]
    exact K.inter_ball _
  exists_bands ε := by
    obtain ⟨m, c, hc, hS, hstrip⟩ := K.exists_bands (j.insertNth b ε)
    refine ⟨m, c, hc, ?_, fun i => ?_⟩
    · rw [← hS]
      exact K.resolutionSet_succAbove j b ε
    · have h := hstrip (j.succAbove i)
      rwa [Fin.insertNth_apply_succAbove] at h

/-- The resolutions of a decorated link with one double point resolved are the resolutions of
the link itself with that choice at the double point. -/
theorem resolution_resolveAt (K : DecoratedSingularLink I M (n + 1)) (j : Fin (n + 1)) (b : Bool)
    (ε : Fin n → Bool) :
    (K.resolveAt j b).resolution ε = K.resolution (j.insertNth b ε) :=
  FramedLink.ext (K.resolutionSet_succAbove j b ε)

/-- Resolving one double point changes the singular link only inside the ball of that double
point. -/
theorem resolveAt_carrier_sdiff (K : DecoratedSingularLink I M (n + 1)) (j : Fin (n + 1))
    (b : Bool) :
    (K.resolveAt j b).carrier \ K.ball j '' standardBall =
      K.carrier \ K.ball j '' standardBall := by
  ext x
  constructor
  · rintro ⟨h | h, hB⟩
    · exact h
    · exact absurd (image_mono inter_subset_right h) hB
  · exact fun h => ⟨Or.inl h, h.2⟩

/-- **The recursion.**  A decorated link with a double point stands for the difference of the
two decorated links in which that double point is resolved: the resolution by the standard
crossing of the ball minus the other one if the dot is true, and the other way round if it is
false. -/
theorem resolutionSum_eq_resolveAt (K : DecoratedSingularLink I M (n + 1)) (j : Fin (n + 1)) :
    K.resolutionSum = (if K.dot j then (1 : ℂ) else -1) •
      ((K.resolveAt j true).resolutionSum - (K.resolveAt j false).resolutionSum) := by
  have h := sum_prod_ite_smul_insertNth (R := ℂ) K.dot
    (fun ε => Finsupp.single (K.resolution ε).isotopyClass (1 : ℂ)) j
  simp only [← resolution_resolveAt] at h
  exact h

/-- A decorated link with one double point stands for the signed difference of its two
resolutions. -/
theorem resolutionSum_of_one (K : DecoratedSingularLink I M 1) :
    K.resolutionSum = (if K.dot 0 then (1 : ℂ) else -1) •
      (Finsupp.single (K.resolution fun _ => true).isotopyClass 1 -
        Finsupp.single (K.resolution fun _ => false).isotopyClass 1) := by
  have hins : ∀ b : Bool,
      ((0 : Fin 1).insertNth b (fun i : Fin 0 => i.elim0) : Fin 1 → Bool) = fun _ => b := by
    intro b
    refine funext fun i => ?_
    rw [Fin.fin_one_eq_zero i]
    exact Fin.insertNth_apply_same _ _ _
  rw [K.resolutionSum_eq_resolveAt 0, resolutionSum_of_zero _ fun i => i.elim0,
    resolutionSum_of_zero _ fun i => i.elim0, resolution_resolveAt, resolution_resolveAt, hins,
    hins]

/-- A decorated link with two double points stands for the signed sum of its four
resolutions. -/
theorem resolutionSum_of_two (K : DecoratedSingularLink I M 2) :
    K.resolutionSum =
      ((if K.dot 0 then (1 : ℂ) else -1) * if K.dot 1 then (1 : ℂ) else -1) •
        (Finsupp.single (K.resolution ![true, true]).isotopyClass 1 -
          Finsupp.single (K.resolution ![true, false]).isotopyClass 1 -
          Finsupp.single (K.resolution ![false, true]).isotopyClass 1 +
          Finsupp.single (K.resolution ![false, false]).isotopyClass 1) := by
  have hins : ∀ b c : Bool,
      ((0 : Fin 2).insertNth b (fun _ : Fin 1 => c) : Fin 2 → Bool) = ![b, c] := by
    intro b c
    refine funext fun i => ?_
    fin_cases i
    · exact Fin.insertNth_apply_same (α := fun _ => Bool) _ _ _
    · exact Fin.insertNth_apply_succAbove (α := fun _ => Bool) (0 : Fin 2) b (fun _ => c) 0
  have hdot : ∀ b : Bool, (K.resolveAt 0 b).dot 0 = K.dot 1 := fun _ => rfl
  rw [K.resolutionSum_eq_resolveAt 0, resolutionSum_of_one, resolutionSum_of_one, hdot, hdot,
    resolution_resolveAt, resolution_resolveAt, resolution_resolveAt, resolution_resolveAt,
    hins, hins, hins, hins, ← smul_sub, smul_smul]
  congr 1
  abel

/-- The cube of a double point does not contain another double point. -/
theorem ball_zero_notMem_ball (K : DecoratedSingularLink I M n) {i j : Fin n} (h : i ≠ j) :
    K.ball i 0 ∉ K.ball j '' standardBall := fun hj =>
  disjoint_left.1 (K.pairwise_disjoint h) (mem_image_of_mem _ zero_mem_standardBall) hj

/-! ### Changing the decoration -/

/-- The singular link `K` with the decoration `d`. -/
def withDot (K : DecoratedSingularLink I M n) (d : Fin n → Bool) : DecoratedSingularLink I M n :=
  { K with dot := d }

/-- Another decoration changes the element that a decorated link stands for by the sign `-1` for
each double point where the dot has changed. -/
theorem resolutionSum_withDot (K : DecoratedSingularLink I M n) (d : Fin n → Bool) :
    (K.withDot d).resolutionSum = (∏ j, if d j = K.dot j then (1 : ℂ) else -1) • K.resolutionSum :=
  sum_prod_ite_smul_eq_prod_smul K.dot d _

/-! ### The sum of the coefficients -/

/-- The coefficients of the element that a decorated link with at least one double point stands
for add up to zero. -/
theorem linearCombination_one_resolutionSum (K : DecoratedSingularLink I M (n + 1)) :
    Finsupp.linearCombination ℂ (fun _ : LinkClass I M => (1 : ℂ)) K.resolutionSum = 0 := by
  rw [resolutionSum, map_sum, ← sum_prod_ite_eq_zero (R := ℂ) K.dot]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [map_smul, Finsupp.linearCombination_single, one_smul, smul_eq_mul, mul_one]

/-- Double points exist only in manifolds of dimension three. -/
theorem finrank_eq_three (K : DecoratedSingularLink I M (n + 1)) : Module.finrank ℝ E = 3 :=
  (K.isCoordinateBall 0).finrank_eq

/-! ### A change of crossing -/

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] in
/-- The resolutions of the singular link between two framed links that differ by a change of
crossing in the ball `φ` are the two framed links. -/
theorem resolutionSet_of_crossingChange {φ : E3 → M} {Lp Lm : Set M}
    (hp : Lp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hm : Lm ∩ φ '' standardBall = φ '' (oppositeCrossingTangle ∩ standardBall))
    (hpm : Lp \ φ '' standardBall = Lm \ φ '' standardBall) (ε : Fin 1 → Bool) :
    resolutionSet (Lp \ φ '' standardBall ∪ φ '' (doublePointTangle ∩ standardBall))
      (fun _ => φ) ε = if ε 0 then Lp else Lm :=
  sdiff_iUnion_union_iUnion_crossingChange
    (sdiff_union_sdiff_self (image_mono inter_subset_right) Lp) hp hm hpm ε

/-- The decorated singular link with one double point between two framed links `Lp` and `Lm`
that differ by a change of crossing in the coordinate ball `φ`: in the ball `Lp` is the standard
crossing and `Lm` the crossing with the other strand on top, outside it the two links coincide,
and the singular link has the two strands pressed into a double point.  The truth value `d` is
the dot. -/
def ofCrossingChange (φ : E3 → M) (hφ : IsCoordinateBall I φ) (Lp Lm : FramedLink I M)
    (hbp : ∃ (m : ℕ) (b : Fin m → ℝ × ℝ → M), IsBandFamily I b ∧ (Lp : Set M) = bandSet b ∧
      IsCrossStrip b φ overStrip ∧ IsCrossStrip b φ underStrip)
    (hbm : ∃ (m : ℕ) (b : Fin m → ℝ × ℝ → M), IsBandFamily I b ∧ (Lm : Set M) = bandSet b ∧
      IsCrossStrip b φ oppositeOverStrip ∧ IsCrossStrip b φ oppositeUnderStrip)
    (hp : (Lp : Set M) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hm : (Lm : Set M) ∩ φ '' standardBall = φ '' (oppositeCrossingTangle ∩ standardBall))
    (hpm : (Lp : Set M) \ φ '' standardBall = (Lm : Set M) \ φ '' standardBall) (d : Bool) :
    DecoratedSingularLink I M 1 where
  carrier := (Lp : Set M) \ φ '' standardBall ∪ φ '' (doublePointTangle ∩ standardBall)
  ball _ := φ
  dot _ := d
  isCoordinateBall _ := hφ
  pairwise_disjoint i j h := absurd (Subsingleton.elim i j) h
  inter_ball _ := sdiff_union_inter_self (image_mono inter_subset_right)
  exists_bands ε := exists_bands_crossingChange hbp hbm
    (sdiff_union_sdiff_self (image_mono inter_subset_right) _) hp hm hpm ε

section OfCrossingChange

variable {φ : E3 → M} {hφ : IsCoordinateBall I φ} {Lp Lm : FramedLink I M}
  {hbp : ∃ (m : ℕ) (b : Fin m → ℝ × ℝ → M), IsBandFamily I b ∧ (Lp : Set M) = bandSet b ∧
    IsCrossStrip b φ overStrip ∧ IsCrossStrip b φ underStrip}
  {hbm : ∃ (m : ℕ) (b : Fin m → ℝ × ℝ → M), IsBandFamily I b ∧ (Lm : Set M) = bandSet b ∧
    IsCrossStrip b φ oppositeOverStrip ∧ IsCrossStrip b φ oppositeUnderStrip}
  {hp : (Lp : Set M) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)}
  {hm : (Lm : Set M) ∩ φ '' standardBall = φ '' (oppositeCrossingTangle ∩ standardBall)}
  {hpm : (Lp : Set M) \ φ '' standardBall = (Lm : Set M) \ φ '' standardBall} {d : Bool}

/-- The resolution by the standard crossing of the singular link of a change of crossing is the
first of the two framed links. -/
theorem resolution_ofCrossingChange_true :
    (ofCrossingChange φ hφ Lp Lm hbp hbm hp hm hpm d).resolution (fun _ => true) = Lp :=
  FramedLink.ext ((resolutionSet_of_crossingChange hp hm hpm _).trans (if_pos rfl))

/-- The resolution by the crossing with the other strand on top of the singular link of a change
of crossing is the second of the two framed links. -/
theorem resolution_ofCrossingChange_false :
    (ofCrossingChange φ hφ Lp Lm hbp hbm hp hm hpm d).resolution (fun _ => false) = Lm :=
  FramedLink.ext ((resolutionSet_of_crossingChange hp hm hpm _).trans (if_neg (by simp)))

/-- The singular link of a change of crossing stands for the signed difference of the two framed
links. -/
theorem resolutionSum_ofCrossingChange :
    (ofCrossingChange φ hφ Lp Lm hbp hbm hp hm hpm d).resolutionSum =
      (if d then (1 : ℂ) else -1) •
        (Finsupp.single Lp.isotopyClass 1 - Finsupp.single Lm.isotopyClass 1) := by
  rw [resolutionSum_of_one, resolution_ofCrossingChange_true, resolution_ofCrossingChange_false]
  rfl

end OfCrossingChange

end DecoratedSingularLink

/-- The two crossings of a Kauffman quadruple are the two resolutions of a decorated singular
link with one double point, which stands for their difference. -/
theorem IsKauffmanQuadruple.exists_decoratedSingularLink [IsManifold I ∞ M] [T2Space M]
    {o : Manifold.Orientation I M} {Lp Lm L0 Li : FramedLink I M}
    (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    ∃ K : DecoratedSingularLink I M 1, K.dot 0 = true ∧ K.resolution (fun _ => true) = Lp ∧
      K.resolution (fun _ => false) = Lm ∧
      K.resolutionSum =
        Finsupp.single Lp.isotopyClass 1 - Finsupp.single Lm.isotopyClass 1 := by
  obtain ⟨φ, hφ, hbp, hbm, hp, hm, -, -, hpm, -, -⟩ := h
  refine ⟨DecoratedSingularLink.ofCrossingChange φ hφ.isCoordinateBall Lp Lm hbp hbm hp hm hpm
    true, rfl, DecoratedSingularLink.resolution_ofCrossingChange_true,
    DecoratedSingularLink.resolution_ofCrossingChange_false, ?_⟩
  rw [DecoratedSingularLink.resolutionSum_ofCrossingChange]
  simp

namespace Kink

open DecoratedSingularLink

/-- The singular kink: the kink with its crossing pressed into a double point, with the dot that
counts the kink positively and the kink with the other strand on top negatively. -/
def singularKink : DecoratedSingularLink 𝓘(ℝ, E3) E3 1 :=
  ofCrossingChange cover isCoordinateBall_cover kink kinkMirror
    ⟨1, kinkBands, isBandFamily_kinkBands, coe_kink_eq_bandSet, isCrossStrip_kinkBands_over,
      isCrossStrip_kinkBands_under⟩
    ⟨1, kinkMirrorBands, isBandFamily_kinkMirrorBands, coe_kinkMirror_eq_bandSet,
      isCrossStrip_kinkMirrorBands_over, isCrossStrip_kinkMirrorBands_under⟩
    kink_inter_cover kinkMirror_inter_cover kink_diff_cover_eq_kinkMirror true

/-- The dot of the singular kink. -/
theorem singularKink_dot : singularKink.dot 0 = true :=
  rfl

/-- The resolution of the singular kink by the standard crossing is the kink. -/
theorem resolution_singularKink_true : singularKink.resolution (fun _ => true) = kink :=
  resolution_ofCrossingChange_true

/-- The resolution of the singular kink by the crossing with the other strand on top is the
kink with the other strand on top. -/
theorem resolution_singularKink_false :
    singularKink.resolution (fun _ => false) = kinkMirror :=
  resolution_ofCrossingChange_false

/-- The singular kink stands for the difference of the classes of the two kinks. -/
theorem resolutionSum_singularKink :
    singularKink.resolutionSum =
      Finsupp.single kink.isotopyClass 1 -
        Finsupp.single kinkMirror.isotopyClass 1 := by
  rw [singularKink, resolutionSum_ofCrossingChange]
  simp

/-- The singular kink does not stand for zero: the two kinks are not isotopic. -/
theorem resolutionSum_singularKink_ne_zero : singularKink.resolutionSum ≠ 0 := by
  rw [resolutionSum_singularKink, sub_ne_zero]
  intro h
  exact mk_kink_ne_mk_kinkMirror (Finsupp.single_left_injective one_ne_zero h)

end Kink

end Skein
