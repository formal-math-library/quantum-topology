import Canon.Lemmas.SurfaceSubgroups.Model.Comparison
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Finite.List

/-!
# The model group is discrete in the plane

An element of the model group acts on the plane as the matrix of its normal form. A reduced word
takes the axis off the axis, so only the identity acts trivially. If the word moves a point of the
axis by at most one, each of its crossings costs a fixed positive amount and happens at a bounded
position, so its length and its exponents are bounded: the plane parts form a discrete subgroup of
`PSL(2, ℝ)`.

## Main results

* `SurfaceSubgroups.GluedPants.eq_one_of_fst_eq_one`: the plane part is faithful.
* `SurfaceSubgroups.IsReducedWord.bounds`: the length and exponents of a word moving little.
* `SurfaceSubgroups.GluedPants.discreteTopology_map_fst`: the plane part is discrete.
-/

open scoped MatrixGroups
open Matrix Real UpperHalfPlane

noncomputable section

namespace SurfaceSubgroups

open NearlyFuchsian (realTranslation)

variable {R : ℝ}

/-- Matrices of one class move the half-plane alike. -/
theorem smul_eq_of_toPSL_eq {g h : SL(2, ℝ)} (e : toPSL g = toPSL h) (z : ℍ) :
    g • z = h • z := by
  rcases toPSL_eq_iff.1 e with rfl | rfl
  · rfl
  · exact neg_smul_eq h z

/-- The point of the axis that a translation and a side take to position `v`. -/
theorem translation_sideMove_smul (t v : ℝ) (a : Bool) :
    (realTranslation t * sideMove a) • axisPoint (cond a (1 + t - v) (v - t)) = axisPoint v := by
  cases a with
  | true =>
    simp only [sideMove, gluingMove, mul_smul, realTranslation_smul_axisPoint, turn_smul_axisPoint,
      cond_true]
    congr 1
    ring
  | false =>
    simp only [sideMove, mul_one, realTranslation_smul_axisPoint, cond_false]
    congr 1
    ring

/-- The positions on the axis are determined by the points. -/
theorem axisPoint_injective : Function.Injective axisPoint := fun _ _ h =>
  exp_injective (congrArg UpperHalfPlane.im h)

/-- A reduced word moving a point of the axis to within distance one of a point of the axis has
bounded length and exponents and starts from a bounded position. -/
theorem IsReducedWord.bounds (hR : 20 ≤ R) : ∀ {l : List (ℤ × Bool)}, IsReducedWord l →
    ∀ u : ℝ, dist (axisPoint u) (wordMove R l • axisPoint 0) ≤ 1 →
      |u| ≤ exp 1 / sinh (halfSeam R) ∧
      sinh (halfSeam R) * l.length ≤ exp 1 * dist (axisPoint u) (wordMove R l • axisPoint 0) ∧
      ∀ p ∈ l, |(p.1 : ℝ)| ≤ 2 * (exp 1 / sinh (halfSeam R) + 1)
  | [], _, u, hd => by
    simp only [wordMove, one_smul, dist_axisPoint, sub_zero] at hd ⊢
    have hs := sinh_halfSeam_pos (by linarith : 0 < R)
    refine ⟨hd.trans ((one_le_div hs).2 ?_), by simp; positivity, by simp⟩
    linarith [sinh_halfSeam_le (by linarith : 2 ≤ R), one_le_exp zero_le_one]
  | p :: l, hl, u, hd => by
    have hs := sinh_halfSeam_pos (by linarith : 0 < R)
    have hcosh : 4 * cosh (dist (axisPoint u) (wordMove R (p :: l) • axisPoint 0)) <
        exp (R / 2) := by
      have h1 : cosh (dist (axisPoint u) (wordMove R (p :: l) • axisPoint 0)) ≤ cosh 1 :=
        cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg, abs_one])
      have h2 : cosh 1 ≤ exp 1 := by rw [cosh_eq]; linarith [exp_le_exp.2 (by norm_num : (-1 : ℝ) ≤ 1)]
      linarith [hundred_le_exp_half hR, exp_one_lt_d9]
    obtain ⟨v, hv⟩ := hl.exists_crossing hR hcosh
    set d := dist (axisPoint u) (wordMove R (p :: l) • axisPoint 0) with hdd
    set d₁ := dist (axisPoint u) (seamMove R • axisPoint v) with hd₁
    obtain ⟨n, a⟩ := p
    set w := cond a (1 + n * R - v) (v - n * R) with hw
    have h2 : dist (seamMove R • axisPoint v) (wordMove R ((n, a) :: l) • axisPoint 0) =
        dist (axisPoint w) (wordMove R l • axisPoint 0) := by
      rw [wordMove, stepMove, mul_smul, mul_smul (seamMove R), dist_smul,
        ← translation_sideMove_smul (n * R) v a, dist_smul]
    rw [h2] at hv
    have hd1 : d₁ ≤ 1 := by linarith [dist_nonneg (x := axisPoint w) (y := wordMove R l • axisPoint 0)]
    have hd0 : 0 ≤ d₁ := dist_nonneg
    obtain ⟨hw', hlen, hexp⟩ := bounds hR hl.tail w (by linarith)
    have hcross : sinh (halfSeam R) * cosh u ≤ exp 1 * d₁ := by
      refine (sinh_mul_cosh_le R u v).trans ?_
      rw [← hd₁, mul_comm]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.2 hd1) hd0
    have hu : |u| ≤ exp 1 / sinh (halfSeam R) := by
      rw [le_div_iff₀ hs]
      have habs : |u| ≤ cosh u := by
        rw [← cosh_abs]
        exact ((self_le_sinh_iff.2 (abs_nonneg u)).trans (sinh_lt_cosh |u|).le)
      linarith [mul_le_mul_of_nonneg_right habs hs.le,
        mul_le_mul_of_nonneg_left hd1 (exp_pos 1).le]
    refine ⟨hu, ?_, ?_⟩
    · have h1 : sinh (halfSeam R) ≤ exp 1 * d₁ :=
        (le_mul_of_one_le_right hs.le (one_le_cosh u)).trans hcross
      rw [← hv, List.length_cons, Nat.cast_succ]
      linarith
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · have huv := abs_le.1 ((abs_add_le_dist_cross R u v).trans (hd₁ ▸ hd1))
        have hu' := abs_le.1 hu
        have hw'' := abs_le.1 hw'
        have hnR : |(n : ℝ) * R| ≤ 2 * (exp 1 / sinh (halfSeam R) + 1) := by
          rw [abs_le]
          cases a <;> simp only [hw, cond_true, cond_false] at hw'' <;> constructor <;> linarith
        refine le_trans ?_ hnR
        rw [abs_mul]
        exact le_mul_of_one_le_right (abs_nonneg _) (le_abs.2 (Or.inl (by linarith)))
      · exact hexp q hq

namespace GluedPants

variable {Γ : Subgroup SL(2, ℂ)} (S : GluedPants Γ)

variable (R) in
/-- The plane part of a normal form. -/
theorem normalForm_fst (m : ℤ) (a : Bool) (l : List (ℤ × Bool)) :
    (S.normalForm R m a l).1 =
      toPSL (realTranslation (m * R) * sideMove a * wordMove R l) := by
  rw [normalForm, Prod.fst_mul, Prod.fst_mul, half_zpow_fst, wordElement_fst,
    show (S.sidePart a).1 = toPSL (sideMove a) by cases a <;> rfl]
  rfl

/-- An element of the model group that fixes the plane is the identity. -/
theorem eq_one_of_fst_eq_one (hR : 20 ≤ R) (hhex : S.ClosesUp) {δ : Moves S.Foot}
    (hδ : δ ∈ S.modelGroup R) (h : δ.1 = 1) : δ = 1 := by
  obtain ⟨m, a, l, hl, rfl⟩ := S.exists_reduced (by linarith : R ≠ 0) hhex hδ
  rw [normalForm_fst] at h
  have hfix : ∀ z : ℍ, (realTranslation (m * R) * sideMove a * wordMove R l) • z = z := fun z => by
    rw [smul_eq_of_toPSL_eq (h := 1) (h.trans (QuotientGroup.mk_one _).symm), one_smul]
  rcases eq_or_ne l [] with rfl | hne
  · have key : ∀ v : ℝ, cond a (1 + m * R - v) (v - m * R) = v := fun v => by
      apply axisPoint_injective
      conv_rhs => rw [← translation_sideMove_smul (m * R) v a]
      simpa [wordMove] using (hfix (axisPoint (cond a (1 + m * R - v) (v - m * R)))).symm
    cases a with
    | true =>
      have h0 := key 0
      have h1 := key 1
      simp only [cond_true] at h0 h1
      linarith
    | false =>
      have h0 := key 0
      simp only [cond_false, zero_sub, neg_eq_zero, mul_eq_zero, Int.cast_eq_zero] at h0
      obtain rfl := h0.resolve_right (by linarith)
      simp [normalForm, sidePart, wordElement]
  · have h0 := hfix (axisPoint 0)
    rw [mul_smul] at h0
    conv_rhs at h0 => rw [← translation_sideMove_smul (m * R) 0 a]
    have hre := re_pos_of_isNarrow (by linarith : 0 < R) (isNarrow_word hR hne hl) 0
    rw [smul_left_cancel _ h0, axisPoint_re] at hre
    exact absurd hre (lt_irrefl 0)

/-- Only finitely many elements of the model group move a given point of the axis by at most
one. -/
theorem finite_setOf_dist_le (hR : 20 ≤ R) (hhex : S.ClosesUp) :
    {δ ∈ S.modelGroup R | ∃ M : SL(2, ℝ), toPSL M = δ.1 ∧
      dist (axisPoint 0) (M • axisPoint 0) ≤ 1}.Finite := by
  set B := exp 1 / sinh (halfSeam R) with hB
  have hs := sinh_halfSeam_pos (by linarith : 0 < R)
  set N := ⌈2 * (B + 1)⌉₊ with hN
  have hN' : 2 * (B + 1) ≤ N := Nat.le_ceil _
  have hB0 : 0 ≤ B := by positivity
  have : Finite (Set.Icc (-(N : ℤ)) N ×ˢ (Set.univ : Set Bool) : Set (ℤ × Bool)) :=
    ((Set.finite_Icc _ _).prod Set.finite_univ).to_subtype
  refine ((((Set.finite_Icc (-(N : ℤ)) N).prod (Set.finite_univ (α := Bool))).prod
    ((List.finite_length_le (Set.Icc (-(N : ℤ)) N ×ˢ (Set.univ : Set Bool) : Set (ℤ × Bool)) N).image
      (List.map Subtype.val))).image fun q => S.normalForm R q.1.1 q.1.2 q.2).subset ?_
  rintro δ ⟨hδ, M, hM, hd⟩
  obtain ⟨m, a, l, hl, rfl⟩ := S.exists_reduced (by linarith : R ≠ 0) hhex hδ
  rw [normalForm_fst] at hM
  rw [smul_eq_of_toPSL_eq hM, mul_smul, ← translation_sideMove_smul (m * R) 0 a, dist_smul,
    translation_sideMove_smul] at hd
  obtain ⟨hw, hlen, hexp⟩ := hl.bounds hR _ hd
  have hcast : ∀ k : ℤ, |(k : ℝ)| ≤ 2 * (B + 1) → k ∈ Set.Icc (-(N : ℤ)) N := fun k hk => by
    have : |k| ≤ (N : ℤ) := by exact_mod_cast hk.trans hN'
    exact abs_le.1 this
  have hm : |(m : ℝ) * R| ≤ B + 1 := by
    rw [abs_le] at hw ⊢
    cases a <;> simp only [cond_true, cond_false] at hw <;> constructor <;> linarith
  have hm' : |(m : ℝ)| ≤ 2 * (B + 1) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < R)] at hm
    nlinarith [abs_nonneg (m : ℝ)]
  refine ⟨((m, a), l), ⟨⟨hcast m hm', trivial⟩,
    l.attachWith _ fun p hp => ⟨hcast p.1 (hexp p hp), trivial⟩, ?_, ?_⟩, rfl⟩
  · have : (l.length : ℝ) ≤ B := by
      rw [hB, le_div_iff₀ hs]
      linarith [mul_le_mul_of_nonneg_left hd (exp_pos 1).le]
    exact List.length_attachWith.trans_le
      (by exact_mod_cast le_trans this (by linarith : B ≤ (N : ℝ)))
  · exact List.attachWith_map_subtype_val _

/-- The plane parts of the model group form a discrete subgroup of `PSL(2, ℝ)`. -/
theorem discreteTopology_map_fst (hR : 20 ≤ R) (hhex : S.ClosesUp) :
    DiscreteTopology ((S.modelGroup R).map (MonoidHom.fst _ _)) := by
  refine discreteTopology_of_isOpen_singleton_one ?_
  set V := {M : SL(2, ℝ) | dist (axisPoint 0) (M • axisPoint 0) < 1}
  have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hclosed : ∀ q : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ, IsClosed {q} := fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← (QuotientGroup.isQuotientMap_mk _).isClosed_preimage]
    refine ((Set.toFinite {g, -g}).subset fun h hh => ?_).isClosed
    exact toPSL_eq_iff.1 hh
  set F := Prod.fst '' {δ ∈ S.modelGroup R | ∃ M : SL(2, ℝ), toPSL M = δ.1 ∧
      dist (axisPoint 0) (M • axisPoint 0) ≤ 1} \ {1}
  have hF : IsClosed F := by
    rw [← Set.biUnion_of_singleton F]
    exact ((S.finite_setOf_dist_le hR hhex).image _).sdiff.isClosed_biUnion fun q _ => hclosed q
  refine isOpen_induced_iff.2 ⟨toPSL '' V \ F,
    (QuotientGroup.isOpenMap_coe V hV).sdiff hF, Set.ext fun q => ?_⟩
  constructor
  · rintro ⟨⟨M, hM, hMq⟩, hq⟩
    obtain ⟨δ, hδ, hδq⟩ := q.2
    refine Subtype.ext ?_
    by_contra hne
    exact hq ⟨⟨δ, ⟨hδ, M, hMq.trans hδq.symm, hM.le⟩, hδq⟩, hne⟩
  · rintro rfl
    exact ⟨⟨1, by simp [V], rfl⟩, fun h => h.2 rfl⟩

end GluedPants

end SurfaceSubgroups
