import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Loops
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.UnitGradient
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Homotopy.Contractible

/-!
# The domes over the Seifert circles

Over each Seifert circle stands a wall, closed by a cap that is a graph over the domain inside the
circle. The caps of circles inside a circle are lower, so different domes are disjoint.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Function

namespace Canon.LinkDiagram.ProjectionFrame

open SeifertBand (ground spacePoint)

variable {D : LinkDiagram} {L : Link} (F : ProjectionFrame D L)

/-- The height at which the cap over a circle begins. -/
def capStart (k : F.SeifertCircle) : ℝ := 2 * (F.rank k : ℝ) + 1

lemma one_le_capStart (k : F.SeifertCircle) : 1 ≤ F.capStart k := by
  have : (0 : ℝ) ≤ F.rank k := Nat.cast_nonneg _
  rw [capStart]
  linarith

/-- The equation of the dome over a circle, increasing to the right of the circle. -/
def capEqn (k : F.SeifertCircle) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  F.levelSign k *
    (F.level k (ground y) * (F.capStart k + 1 - y 2) - expNegInvGlue (y 2 - F.capStart k))

/-- The dome over a circle: the wall and the cap. -/
def dome (k : F.SeifertCircle) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | 0 ≤ y 2 ∧ y 2 ≤ F.capStart k + 1 ∧ F.capEqn k y = 0}

lemma levelSign_ne_zero (k : F.SeifertCircle) : F.levelSign k ≠ 0 := by
  rcases (F.isJordanLevel k).sign_eq with h | h <;> simp [h]

lemma capEqn_eq_zero_iff {k : F.SeifertCircle} {y : EuclideanSpace ℝ (Fin 3)} :
    F.capEqn k y = 0 ↔
      F.level k (ground y) * (F.capStart k + 1 - y 2) = expNegInvGlue (y 2 - F.capStart k) := by
  rw [capEqn, mul_eq_zero, sub_eq_zero]
  exact or_iff_right (F.levelSign_ne_zero k)

/-- Up to the foot of the cap a dome is the wall over its circle. -/
lemma mem_dome_iff_of_le {k : F.SeifertCircle} {y : EuclideanSpace ℝ (Fin 3)}
    (h : y 2 ≤ F.capStart k) :
    y ∈ F.dome k ↔ 0 ≤ y 2 ∧ ground y ∈ range (F.loop k) := by
  have hb : 0 < F.capStart k + 1 - y 2 := by linarith
  rw [← (F.isJordanLevel k).eq_zero_iff, dome, mem_ofPred_eq, F.capEqn_eq_zero_iff,
    expNegInvGlue.zero_of_nonpos (x := y 2 - F.capStart k) (by linarith)]
  simp [hb.ne', show y 2 ≤ F.capStart k + 1 by linarith]

/-- A point of a dome is below its top, and over the closed domain inside the circle. -/
lemma dome_bounds {k : F.SeifertCircle} {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ F.dome k) :
    y 2 < F.capStart k + 1 ∧ 0 ≤ F.level k (ground y) := by
  obtain ⟨-, hb, h⟩ := hy
  rw [F.capEqn_eq_zero_iff] at h
  have hlt : y 2 < F.capStart k + 1 := hb.lt_of_ne fun he => by
    rw [he, sub_self, mul_zero, show F.capStart k + 1 - F.capStart k = 1 by ring] at h
    exact (expNegInvGlue.pos_of_pos one_pos).ne h
  exact ⟨hlt, (mul_nonneg_iff_of_pos_right (sub_pos.2 hlt)).1 (h ▸ expNegInvGlue.nonneg _)⟩

lemma level_pos_of_cap {k : F.SeifertCircle} {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ F.dome k)
    (h : F.capStart k < y 2) : 0 < F.level k (ground y) := by
  refine (mul_pos_iff_of_pos_right (sub_pos.2 (F.dome_bounds hy).1)).1 ?_
  rw [F.capEqn_eq_zero_iff.1 hy.2.2]
  exact expNegInvGlue.pos_of_pos (sub_pos.2 h)

lemma contDiff_capEqn (k : F.SeifertCircle) : ContDiff ℝ ∞ (F.capEqn k) :=
  contDiff_const.mul (((F.isJordanLevel k).smooth.comp ground.contDiff).mul
    (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff) |>.sub
      (expNegInvGlue.contDiff.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.sub contDiff_const)))

lemma isClosed_dome (k : F.SeifertCircle) : IsClosed (F.dome k) := by
  have h2 : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  exact (isClosed_le continuous_const h2).inter
    ((isClosed_le h2 continuous_const).inter
      (isClosed_eq (F.contDiff_capEqn k).continuous continuous_const))

lemma isCompact_nonneg_level (k : F.SeifertCircle) : IsCompact {x | 0 ≤ F.level k x} :=
  (F.isJordanLevel k).closure_pos ▸ (F.isJordanLevel k).isBounded_pos.isCompact_closure

lemma isCompact_dome (k : F.SeifertCircle) : IsCompact (F.dome k) := by
  refine ((((F.isCompact_nonneg_level k).prod isCompact_Icc).image
    SeifertBand.continuous_spacePoint).of_isClosed_subset (F.isClosed_dome k) fun y hy =>
      ⟨(ground y, y 2), ⟨(F.dome_bounds hy).2, hy.1, hy.2.1⟩, SeifertBand.spacePoint_ground y⟩)

/-- Different domes are disjoint. -/
lemma disjoint_dome {k k' : F.SeifertCircle} (h : k ≠ k') :
    Disjoint (F.dome k) (F.dome k') := by
  have key : ∀ a b : F.SeifertCircle, F.rank b < F.rank a →
      (∀ x, 0 ≤ F.level b x → 0 < F.level a x) → ∀ y ∈ F.dome a, y ∉ F.dome b := by
    intro a b hlt hin y hya hyb
    have h1 := hin _ (F.dome_bounds hyb).2
    have h2 : F.capStart a < y 2 := not_le.1 fun hle => by
      rw [((F.isJordanLevel a).eq_zero_iff _).2 ((F.mem_dome_iff_of_le hle).1 hya).2] at h1
      exact lt_irrefl _ h1
    have h3 : (F.rank b : ℝ) + 1 ≤ F.rank a := by exact_mod_cast hlt
    have h4 := (F.dome_bounds hyb).1
    rw [capStart] at h2 h4
    linarith
  refine disjoint_left.2 fun y hy hy' => ?_
  rcases F.rank_lt_or_disjoint h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h2
  · exact key k k' h1 h2 y hy hy'
  · exact key k' k h1 h2 y hy' hy
  · exact (h2 _ (F.dome_bounds hy).2).not_ge (F.dome_bounds hy').2

/-- The derivative of the equation of a dome. -/
lemma fderiv_capEqn (k : F.SeifertCircle) (y v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (F.capEqn k) y v = F.levelSign k *
      ((F.capStart k + 1 - y 2) * fderiv ℝ (F.level k) (ground y) (ground v) -
        (F.level k (ground y) + deriv expNegInvGlue (y 2 - F.capStart k)) * v 2) := by
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := y)
  have hl := (((F.isJordanLevel k).smooth.differentiable (by simp) _).hasFDerivAt).comp y
    (ground.hasFDerivAt (x := y))
  have he := ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero
    (y 2 - F.capStart k)).hasDerivAt.comp_hasFDerivAt y (h2.sub_const (F.capStart k))
  have h := ((hl.mul (h2.const_sub (F.capStart k + 1))).sub he).const_mul (F.levelSign k)
  have hf : HasFDerivAt (F.capEqn k) _ y := h
  rw [hf.fderiv]
  simp
  left
  ring

lemma deriv_expNegInvGlue_eq_zero {x : ℝ} (hx : x ≤ 0) : deriv expNegInvGlue x = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
    rw [expNegInvGlue.zero_of_nonpos hx]; exact expNegInvGlue.nonneg y)

/-- Along a wall the equation varies as the level function of the circle. -/
lemma fderiv_capEqn_of_mem_wall {k : F.SeifertCircle} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ F.dome k) (h : y 2 ≤ F.capStart k) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (F.capEqn k) y v = (F.capStart k + 1 - y 2) *
      (F.levelSign k * fderiv ℝ (F.level k) (ground y) (ground v)) := by
  rw [F.fderiv_capEqn, deriv_expNegInvGlue_eq_zero (by linarith),
    ((F.isJordanLevel k).eq_zero_iff _).2 ((F.mem_dome_iff_of_le h).1 hy).2]
  ring

lemma fderiv_level_deriv_loop (k : F.SeifertCircle) (t : ℝ) :
    fderiv ℝ (F.level k) (F.loop k t) (deriv (F.loop k) t) = 0 := by
  have h := (((F.isJordanLevel k).smooth.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
    (((F.isSmoothJordanCurve_loop k).smooth.differentiable (by simp) t).hasDerivAt)
  have h0 : F.level k ∘ F.loop k = fun _ => 0 :=
    funext fun s => ((F.isJordanLevel k).eq_zero_iff _).2 (mem_range_self s)
  rw [h0] at h
  exact h.unique (hasDerivAt_const t 0)

/-- The domes are regular. -/
lemma fderiv_capEqn_ne_zero {k : F.SeifertCircle} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ F.dome k) : fderiv ℝ (F.capEqn k) y ≠ 0 := fun h0 => by
  rcases le_or_gt (y 2) (F.capStart k) with h | h
  · obtain ⟨t, ht⟩ := ((F.mem_dome_iff_of_le h).1 hy).2
    have h1 := F.fderiv_capEqn_of_mem_wall hy h (spacePoint (rightOf (deriv (F.loop k) t)) 0)
    rw [h0, SeifertBand.ground_spacePoint, ← ht] at h1
    have h2 := mul_pos (show 0 < F.capStart k + 1 - y 2 by linarith)
      ((F.isJordanLevel k).fderiv_right t)
    rw [← h1] at h2
    simp at h2
  · have h1 := F.fderiv_capEqn k y (spacePoint 0 1)
    rw [h0, SeifertBand.ground_spacePoint] at h1
    have h2 : 0 ≤ deriv expNegInvGlue (y 2 - F.capStart k) := expNegInvGlue.monotone.deriv_nonneg
    simp [F.levelSign_ne_zero k] at h1
    linarith [F.level_pos_of_cap hy h]

lemma continuousOn_unitGradient_capEqn (k : F.SeifertCircle) :
    ContinuousOn (SeifertBand.unitGradient (F.capEqn k)) (F.dome k) :=
  SeifertBand.continuousOn_unitGradient isOpen_univ (F.contDiff_capEqn k).contDiffOn
    (subset_univ _) fun _ => F.fderiv_capEqn_ne_zero

/-- The cap of a dome, with its rim. -/
abbrev cap (k : F.SeifertCircle) : Set (EuclideanSpace ℝ (Fin 3)) :=
  F.dome k ∩ {y | F.capStart k ≤ y 2}

/-- The cap is mapped onto the closed domain inside the circle, one to one. -/
lemma bijOn_ground_cap (k : F.SeifertCircle) :
    BijOn ground (F.cap k) {x | 0 ≤ F.level k x} := by
  refine ⟨fun y hy => (F.dome_bounds hy.1).2, ?_, ?_⟩
  · suffices key : ∀ y ∈ F.cap k, ∀ y' ∈ F.cap k, ground y = ground y' → y 2 ≤ y' 2 → y = y' by
      intro y hy y' hy' he
      rcases le_total (y 2) (y' 2) with h | h
      exacts [key y hy y' hy' he h, (key y' hy' y hy he.symm h).symm]
    intro y hy y' hy' he hle
    rw [← SeifertBand.spacePoint_ground y, ← SeifertBand.spacePoint_ground y', he]
    congr 1
    rcases hle.eq_or_lt with h | h
    · exact h
    exfalso
    have h1 := F.capEqn_eq_zero_iff.1 hy.1.2.2
    have h2 := F.capEqn_eq_zero_iff.1 hy'.1.2.2
    rw [← he] at h2
    have h3 := F.level_pos_of_cap hy'.1 (hy.2.trans_lt h)
    rw [← he] at h3
    have h4 : expNegInvGlue (y 2 - F.capStart k) ≤ expNegInvGlue (y' 2 - F.capStart k) :=
      expNegInvGlue.monotone (by linarith)
    nlinarith
  · intro x (hx : 0 ≤ F.level k x)
    let φ := fun z => F.level k x * (F.capStart k + 1 - z) - expNegInvGlue (z - F.capStart k)
    have hc : Continuous φ := (continuous_const.mul (continuous_const.sub continuous_id)).sub
      ((expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_id.sub continuous_const))
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc'
      (show F.capStart k ≤ F.capStart k + 1 by linarith) hc.continuousOn
      (show (0 : ℝ) ∈ Icc (φ (F.capStart k + 1)) (φ (F.capStart k)) by
        simp [φ, hx, expNegInvGlue.nonneg])
    refine ⟨spacePoint x z, ⟨⟨(zero_le_one.trans (F.one_le_capStart k)).trans hz.1, hz.2, ?_⟩,
      hz.1⟩, rfl⟩
    rw [F.capEqn_eq_zero_iff]
    exact sub_eq_zero.1 hz0

/-- A dome is contractible: the wall slides up to the rim of the cap. -/
lemma contractibleSpace_dome (k : F.SeifertCircle) : ContractibleSpace (F.dome k) := by
  have hK := (F.isJordanLevel k).contractible
  have h2 : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have : CompactSpace (F.cap k) := isCompact_iff_compactSpace.1
    ((F.isCompact_dome k).inter_right (isClosed_le continuous_const h2))
  have hc : Continuous (F.bijOn_ground_cap k).equiv :=
    (ground.continuous.comp continuous_subtype_val).subtype_mk _
  have : ContractibleSpace (F.cap k) := hc.homeoOfEquivCompactToT2.contractibleSpace
  have hpt : ∀ y ∈ F.dome k, ∀ z, 0 ≤ z → z ≤ F.capStart k →
      spacePoint (ground y) (max (y 2) z) ∈ F.dome k := by
    intro y hy z hz hz'
    rcases le_total z (y 2) with h | h
    · rwa [max_eq_left h, SeifertBand.spacePoint_ground]
    · rw [max_eq_right h, F.mem_dome_iff_of_le (by rwa [SeifertBand.spacePoint_two]),
        SeifertBand.ground_spacePoint, SeifertBand.spacePoint_two]
      exact ⟨hz, ((F.mem_dome_iff_of_le (h.trans hz')).1 hy).2⟩
  have ha := zero_le_one.trans (F.one_le_capStart k)
  let i : C(F.cap k, F.dome k) := ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  let r : C(F.dome k, F.cap k) :=
    ⟨fun y => ⟨spacePoint (ground y.1) (max (y.1 2) (F.capStart k)),
      hpt _ y.2 _ ha le_rfl,
        show F.capStart k ≤ max (y.1 2) (F.capStart k) from le_max_right _ _⟩, by
      refine (SeifertBand.continuous_spacePoint.comp ((ground.continuous.comp
        continuous_subtype_val).prodMk ((h2.comp continuous_subtype_val).max
          continuous_const))).subtype_mk _⟩
  have hri : r.comp i = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun y => Subtype.ext ?_
    show spacePoint (ground y.1) (max (y.1 2) _) = y.1
    rw [max_eq_left y.2.2, SeifertBand.spacePoint_ground]
  have hir : (i.comp r).Homotopic (ContinuousMap.id _) := by
    refine ContinuousMap.Homotopic.symm ⟨
      { toFun := fun p => ⟨spacePoint (ground p.2.1) (max (p.2.1 2) (p.1 * F.capStart k)),
          hpt _ p.2.2 _ (mul_nonneg p.1.2.1 ha) (mul_le_of_le_one_left ha p.1.2.2)⟩
        continuous_toFun := ?_
        map_zero_left := fun y => Subtype.ext ?_
        map_one_left := fun y => Subtype.ext ?_ }⟩
    · exact (SeifertBand.continuous_spacePoint.comp ((ground.continuous.comp
        (continuous_subtype_val.comp continuous_snd)).prodMk
          ((h2.comp (continuous_subtype_val.comp continuous_snd)).max
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))).subtype_mk _
    · show spacePoint (ground y.1) (max (y.1 2) (0 * _)) = y.1
      rw [zero_mul, max_eq_left y.2.1, SeifertBand.spacePoint_ground]
    · show spacePoint (ground y.1) (max (y.1 2) (1 * _)) = _
      rw [one_mul]
      rfl
  exact (ContinuousMap.HomotopyEquiv.mk r i hir (hri ▸ .refl _)).contractibleSpace

end Canon.LinkDiagram.ProjectionFrame
