/-
Axis triples in squashed and turned balls.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Resolutions
import Canon.Lemmas.Skein.RogerYang.Quantum.Twist.Stages

/-!
# Axis triples in turned balls

The full turns of an axis ball are axis balls.  In the squashed ball two standard strands and
their resolutions are those of the ball itself, and a squashed ball may be turned any number of
times without meeting anything else of the link.  So two axis triples in a ball and in the ball
after some turns are joined by axis triples, one for each number of turns in between.

## Main statements

* `Skein.RogerYang.Quantum.IsAxisBall.comp_twist`: turned balls.
* `Skein.RogerYang.Quantum.IsAxisTriple.squash`: the triple in the squashed ball.
* `Skein.RogerYang.Quantum.exists_turnTriples`: the triples in between.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.RogerYang.Quantum

open Merge

theorem twist_add (j k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    twist (j + k) p = twist j (twist k p) := by
  ext i
  fin_cases i <;> simp [twist, add_mul, cos_add, sin_add] <;> ring

@[simp]
theorem twist_zero : twist 0 = id := by
  funext p
  ext i
  fin_cases i <;> simp [twist]

theorem twist_injective (k : ℤ) : Function.Injective (twist k) :=
  Function.LeftInverse.injective (twist_neg_twist k)

/-- The turns fix the points below the height `1 / 2` and above `3 / 4`. -/
theorem twist_eq_self {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 ≤ 1 / 2 ∨ 3 / 4 ≤ p 2) (k : ℤ) :
    twist k p = p := by
  have h : cos (k * twistAngle (p 2)) = 1 ∧ sin (k * twistAngle (p 2)) = 0 := by
    rcases hp with h | h
    · simp [twistAngle_of_le h]
    · rw [twistAngle_of_ge h]
      exact ⟨cos_int_mul_two_pi k, by simpa using sin_add_int_mul_two_pi 0 k⟩
  ext i
  fin_cases i <;> simp [twist, h]

theorem sq_twist (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    twist k p 0 ^ 2 + twist k p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simp [twist]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * sin_sq_add_cos_sq (k * twistAngle (p 2))

/-- The turns preserve the orientation. -/
theorem preserves_twist (k : ℤ) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) (twist k) := by
  intro p
  set a : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => k * twistAngle (q 2)
  have hcoord : ∀ i : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i)
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p := fun i =>
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt
  have ha : HasFDerivAt a (((k : ℝ) * deriv twistAngle (p 2)) •
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
    (((contDiff_twistAngle.differentiable (by simp) (p 2)).hasDerivAt.const_mul
      (k : ℝ))).comp_hasFDerivAt (f := fun q : EuclideanSpace ℝ (Fin 3) => q 2) p (hcoord 2)
  have hT := ((contDiff_twist k).differentiable (by simp) p).hasFDerivAt
  have g : ∀ i : Fin 3, HasFDerivAt (fun q => twist k q i)
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp (fderiv ℝ (twist k) p)) p := fun i =>
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p hT
  have h0 := fun w => DFunLike.congr_fun ((g 0).unique
    ((((hcoord 0).mul ha.cos).sub ((hcoord 1).mul ha.sin)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [twist, a]))) w
  have h1 := fun w => DFunLike.congr_fun ((g 1).unique
    ((((hcoord 0).mul ha.sin).add ((hcoord 1).mul ha.cos)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [twist, a]))) w
  have h2 := fun w => DFunLike.congr_fun ((g 2).unique
    ((hcoord 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by simp [twist]))) w
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at h0 h1 h2
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, h0, h1, h2]
  simp
  nlinarith [sin_sq_add_cos_sq (a p)]

/-- A set which agrees with `L` outside a set `B` is `L \ B` and what it has inside `B`. -/
theorem eq_diff_union_iff {α : Type*} {L X B R : Set α} (hR : R ⊆ B) :
    (X ∩ B = R ∧ L \ B = X \ B) ↔ X = L \ B ∪ R :=
  ⟨fun ⟨h1, h2⟩ => by rw [h2, ← h1, sdiff_union_inter], fun h => by
    subst h
    exact ⟨by rw [union_inter_distrib_right, disjoint_sdiff_left.inter_eq, empty_union,
      inter_eq_left.2 hR], by rw [union_sdiff_distrib, sdiff_idem, sdiff_eq_empty.2 hR,
      union_empty]⟩⟩

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {v : Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- **Turned balls.** -/
theorem IsAxisBall.comp_twist (hφ : IsAxisBall o V v φ) (k : ℤ) :
    IsAxisBall o V v (φ ∘ twist k) := by
  have hax : ∀ z : ℝ, twist k !₂[0, 0, z] = !₂[0, 0, z] := fun z => by
    ext i
    fin_cases i <;> simp [twist]
  refine ⟨⟨hφ.isOrientedBall.1.comp (contDiff_twist k).contMDiff,
    fun x => Manifold.Orientation.PreservesAt.comp (f := twist k) (g := φ)
      (hφ.isOrientedBall.2.1 _) (preserves_twist k x)
      (hφ.isOrientedBall.1.mdifferentiableAt (by simp))
      ((contDiff_twist k).contMDiff.mdifferentiableAt (by simp)),
    (hφ.injective.comp (twist_injective k)).injOn⟩, hφ.injective.comp (twist_injective k),
    fun p => ?_, fun z => by simpa [hax] using hφ.fst_axis z,
    by simpa [hax] using hφ.strictMono_axis, ?_⟩
  · rw [Function.comp_apply, hφ.mem_iff]
    have h := sq_twist k p
    constructor
    · rintro ⟨e0, e1⟩
      rw [e0, e1] at h
      constructor <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    · rintro ⟨e0, e1⟩
      simp [twist, e0, e1]
  · obtain ⟨ψ, h, hψ⟩ := hφ.exists_slab
    refine ⟨ψ, h, fun p hp => ?_⟩
    rw [Function.comp_apply, twist_eq_self (Or.inl (le_of_abs_le hp)), hψ p hp]

variable [T2Space Sbar]

/-- An axis triple is given by two standard strands and the joined sets. -/
theorem isAxisTriple_iff {L X Y : Link V} :
    IsAxisTriple o v φ L X Y ↔ IsAxisBall o V v φ ∧
      L.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall) ∧
      X.1 = L.1 \ φ '' standardBall ∪ φ '' (punctureResolution 1 ∩ standardBall) ∧
      Y.1 = L.1 \ φ '' standardBall ∪ φ '' (punctureResolution (-1) ∩ standardBall) := by
  have hR : ∀ e, φ '' (punctureResolution e ∩ standardBall) ⊆ φ '' standardBall := fun _ =>
    image_mono inter_subset_right
  exact ⟨fun h => ⟨h.1, h.2, (eq_diff_union_iff (hR _)).1 ⟨h.3, h.5⟩,
    (eq_diff_union_iff (hR _)).1 ⟨h.4, h.6⟩⟩, fun ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, ((eq_diff_union_iff (hR _)).2 h3).1, ((eq_diff_union_iff (hR _)).2 h4).1,
      ((eq_diff_union_iff (hR _)).2 h3).2, ((eq_diff_union_iff (hR _)).2 h4).2⟩⟩

/-- Two axis triples of one link in one ball have the same resolutions. -/
theorem IsAxisTriple.unique {L X Y X' Y' : Link V} (h : IsAxisTriple o v φ L X Y)
    (h' : IsAxisTriple o v φ L X' Y') : X = X' ∧ Y = Y' :=
  ⟨Subtype.ext ((isAxisTriple_iff.1 h).2.2.1.trans (isAxisTriple_iff.1 h').2.2.1.symm),
    Subtype.ext ((isAxisTriple_iff.1 h).2.2.2.trans (isAxisTriple_iff.1 h').2.2.2.symm)⟩

/-- **The triple in the squashed ball.** -/
theorem IsAxisTriple.squash {L X Y : Link V} (h : IsAxisTriple o v φ L X Y) :
    IsAxisTriple o v (fun p => φ (squashShift 1 0 p)) L X Y := by
  obtain ⟨hφ, hset, hX, hY⟩ := isAxisTriple_iff.1 h
  have key : ∀ e : ℝ, |e| = 1 →
      L.1 \ φ '' standardBall ∪ φ '' (punctureResolution e ∩ standardBall) =
        L.1 \ (fun p => φ (squashShift 1 0 p)) '' standardBall ∪
          (fun p => φ (squashShift 1 0 p)) '' (punctureResolution e ∩ standardBall) := by
    intro e he
    rw [punctureResolution_inter_standardBall he]
    refine join_squash_eq hφ.injective hset (isInnerBand_resBand he) fun p hp => ?_
    refine ⟨(abs_le.2 hp.1).trans (by norm_num), ?_⟩
    have h₁ : |hill p.1| ≤ 1 := by
      rw [hill, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    simp [resBand, abs_mul, he]
    linarith
  exact isAxisTriple_iff.2 ⟨hφ.comp_squash, inter_squash hφ.injective hset,
    hX.trans (key 1 abs_one), hY.trans (key (-1) (by simp))⟩

/-- The turns commute with the squash on the resolutions and on the strands, which they fix away
from the middle. -/
theorem twist_squashShift {e : ℝ} (he : |e| = 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ punctureStrands ∨ p ∈ punctureResolution e) (k : ℤ) :
    twist k (squashShift 1 0 p) = squashShift 1 0 (twist k p) := by
  by_cases hz : p 2 ≤ 1 / 2 ∨ 3 / 4 ≤ p 2
  · rw [twist_eq_self hz, twist_eq_self (by simpa using hz)]
  rw [not_or, not_le, not_le] at hz
  rcases hp with (⟨-, -, h⟩ | ⟨-, -, h⟩) | ⟨h1, h2⟩
  · linarith [(abs_le.1 h).1]
  · linarith [(abs_le.1 h).2]
  have hx : |p 0| ≤ 1 := by
    by_contra hc
    rcases lt_abs.1 (not_le.1 hc) with h | h
    · rw [Real.smoothTransition.one_of_one_le (by linarith)] at h2
      linarith [(abs_le.1 h2).2]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith)] at h2
      linarith [(abs_le.1 h2).1]
  have hy : |p 1| ≤ 1 := by
    rw [h1, abs_mul, he, one_mul, hill, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hsq := sq_twist k p
  have h0 : p 0 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hx
  have h0' : p 1 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hy
  rw [squashShift_of_le (hx.trans (by norm_num)) (hy.trans (by norm_num)),
    squashShift_of_le (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (twist k p 1)]) (by norm_num))
      (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (twist k p 0)]) (by norm_num))]

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The turned squashed ball meets a link in the two strands when the ball does. -/
theorem inter_squash_twist (hφ : Function.Injective φ) {X : Set (Sbar × ℝ)}
    (hset : X ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall)) (k : ℤ) :
    X ∩ ((fun p => φ (squashShift 1 0 p)) ∘ twist k) '' standardBall =
      ((fun p => φ (squashShift 1 0 p)) ∘ twist k) '' (punctureStrands ∩ standardBall) := by
  have hfix : ∀ p ∈ punctureStrands, p 2 ≤ 1 / 2 ∨ 3 / 4 ≤ p 2 := by
    rintro p (⟨-, -, h⟩ | ⟨-, -, h⟩)
    · exact Or.inr (by linarith [(abs_le.1 h).1])
    · exact Or.inl (by linarith [(abs_le.1 h).2])
  have hball : ∀ p ∈ standardBall, squashShift 1 0 (twist k p) ∈ standardBall := fun p hp =>
    squashShift_mem_standardBall (by simpa [twist] using hp 2)
  have hsq := inter_squash hφ hset
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    obtain ⟨q, ⟨hq, -⟩, e⟩ := hset.subset ⟨hx, mem_image_of_mem φ (hball p hp)⟩
    have hq' := hfix q hq
    have e' : q = squashShift 1 0 (twist k p) := hφ e
    have hz : p 2 ≤ 1 / 2 ∨ 3 / 4 ≤ p 2 := by simpa [e', twist] using hq'
    rw [twist_eq_self hz] at e'
    have hmem : ((fun p => φ (squashShift 1 0 p)) ∘ twist k) p ∈
        X ∩ (fun p => φ (squashShift 1 0 p)) '' standardBall :=
      ⟨hx, p, hp, by rw [Function.comp_apply, twist_eq_self hz]⟩
    obtain ⟨r, hr, er⟩ := hsq.subset hmem
    exact ⟨r, hr, by rw [Function.comp_apply, twist_eq_self (hfix r hr.1)]; exact er⟩
  · rintro ⟨p, hp, rfl⟩
    have e : twist k p = p := twist_eq_self (hfix p hp.1) k
    exact ⟨(hsq.symm.subset ⟨p, hp, by rw [Function.comp_apply, e]⟩).1,
      p, hp.2, rfl⟩

/-- **The triples in between.**  If a link has axis triples in a ball and in this ball after `k`
turns, it has axis triples in one smaller ball after every number of turns, with the first
resolutions at `0` and the second ones at `k`. -/
theorem exists_turnTriples {L X Y X' Y' : Link V} {k : ℤ} (h : IsAxisTriple o v φ L X Y)
    (h' : IsAxisTriple o v (φ ∘ twist k) L X' Y') :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (A B : ℤ → Link V),
      (∀ j, IsAxisTriple o v (ψ ∘ twist j) L (A j) (B j)) ∧
      A 0 = X ∧ B 0 = Y ∧ A k = X' ∧ B k = Y' := by
  set ψ := fun p => φ (squashShift 1 0 p)
  choose A B hAB using fun j : ℤ => exists_isAxisTriple (h.squash.1.comp_twist j)
    (inter_squash_twist h.1.injective h.2 j)
  obtain ⟨e1, e2⟩ := (show IsAxisTriple o v ψ L (A 0) (B 0) by simpa using hAB 0).unique h.squash
  have hk : IsAxisTriple o v (ψ ∘ twist k) L X' Y' := by
    obtain ⟨-, hset, hX, hY⟩ := isAxisTriple_iff.1 h'.squash
    have hsame : ∀ {e : ℝ}, |e| = 1 → ∀ S, S ⊆ punctureStrands ∪ punctureResolution e →
        (fun p => (φ ∘ twist k) (squashShift 1 0 p)) '' (S ∩ standardBall) =
          (ψ ∘ twist k) '' (S ∩ standardBall) := fun he S hS =>
      image_congr fun p hp => congrArg φ (twist_squashShift he (hS hp.1) k)
    have hS := hsame abs_one punctureStrands subset_union_left
    have hL : L.1 \ (fun p => (φ ∘ twist k) (squashShift 1 0 p)) '' standardBall =
        L.1 \ (ψ ∘ twist k) '' standardBall := by
      rw [← sdiff_inter_self_eq_sdiff, inter_comm, hset, hS,
        ← inter_squash_twist h.1.injective h.2 k, inter_comm, sdiff_inter_self_eq_sdiff]
    rw [hL, hsame abs_one _ subset_union_right] at hX
    rw [hL, hsame (by simp) _ subset_union_right] at hY
    exact isAxisTriple_iff.2 ⟨h.squash.1.comp_twist k, inter_squash_twist h.1.injective h.2 k,
      hX, hY⟩
  obtain ⟨e3, e4⟩ := (hAB k).unique hk
  exact ⟨ψ, A, B, hAB, e1, e2, e3, e4⟩

end Skein.RogerYang.Quantum
