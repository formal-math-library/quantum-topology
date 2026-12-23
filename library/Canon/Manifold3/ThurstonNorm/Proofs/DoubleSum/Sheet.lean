/-
Sheets in a side given by maps to the circle, and their parallels.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Calculus
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.EulerBound
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.LevelBox
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.CrossingTurn

/-!
# Sheets in a side given by maps to the circle

The sheet of a map to the circle in a side is its level one there, regular and transversal to the
edge. Two sheets cross when they meet transversally, also on the edge. A sheet turned by a small
constant is a parallel copy, and still crosses.

## Main definitions

* `Manifold3.DoubleSum.sheet`, `Manifold3.DoubleSum.IsSideSheet`,
  `Manifold3.DoubleSum.IsCrossing`

## Main results

* `Manifold3.DoubleSum.IsSideSheet.isLevelPart`
* `Manifold3.DoubleSum.IsCrossing.exists_crossingBox`
* `Manifold3.DoubleSum.IsCrossing.exists_parallel`
-/

noncomputable section

open Set Filter Topology Function Real
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The level one of a map to the circle in the side `0 ≤ h`. -/
def sheet (h : N → ℝ) (φ : N → ℂ) : Set N := {x | 0 ≤ h x ∧ φ x = 1}

/-- A smooth map to the circle whose sheet in the compact side is regular and transversal to the
edge. -/
structure IsSideSheet (h : N → ℝ) (φ : N → ℂ) : Prop where
  isCompactSide : Chartwise.IsCompactSide h
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ
  norm_eq_one : ∀ x, ‖φ x‖ = 1
  regular : ∀ x ∈ sheet h φ, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) x ≠ 0
  transverse : ∀ x ∈ sheet h φ, h x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (nearTurn (φ y), h y)) x)

/-- Two sheets that meet transversally, also on the edge. -/
structure IsCrossing (h : N → ℝ) (φ ψ : N → ℂ) : Prop where
  left : IsSideSheet h φ
  right : IsSideSheet h ψ
  pair : ∀ x ∈ sheet h φ ∩ sheet h ψ, Surjective
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (nearTurn (φ y), nearTurn (ψ y))) x)
  triple : ∀ x ∈ sheet h φ ∩ sheet h ψ, h x = 0 → Surjective
    (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((nearTurn (φ y), nearTurn (ψ y)), h y)) x)

variable {h : N → ℝ} {φ ψ : N → ℂ}

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The map turned by a constant. -/
theorem turn_apply_const (φ : N → ℂ) (w : ℝ) (x : N) :
    turn φ (fun _ => w) x = φ x * (Circle.exp (2 * π * w) : ℂ) := rfl

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Two turns add. -/
theorem turn_turn (φ : N → ℂ) (u v : N → ℝ) :
    turn (turn φ u) v = turn φ (fun x => u x + v x) := funext fun x => by
  show φ x * _ * _ = φ x * _
  rw [mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, mul_add]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A product of turned maps is the product turned by the sum. -/
theorem turn_mul_turn (φ ψ : N → ℂ) (u v : N → ℝ) :
    (fun x => turn φ u x * turn ψ v x) = turn (fun x => φ x * ψ x) (fun x => u x + v x) :=
  funext fun x => by
    show φ x * _ * (ψ x * _) = φ x * ψ x * _
    rw [mul_add, Circle.exp_add, Circle.coe_mul]
    ring

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Where the real part is large the map takes the value one exactly where its turn vanishes. -/
theorem eq_one_iff_nearTurn {z : ℂ} (hz : ‖z‖ = 1) (hre : 1 / 4 ≤ z.re) :
    z = 1 ↔ nearTurn z = 0 := by
  rw [nearTurn_eq hre]
  refine ⟨fun e => by rw [e, signedTurn_one], fun h0 => ?_⟩
  simpa [h0] using (exp_signedTurn hz (by linarith)).symm

/-- Where the real part is large the turn adds. -/
theorem nearTurn_mul_exp {z : ℂ} (hz : ‖z‖ = 1) (hre : 1 / 4 ≤ z.re) {w : ℝ}
    (hw : |nearTurn z + w| < 1 / 5) :
    nearTurn (z * (Circle.exp (2 * π * w) : ℂ)) = nearTurn z + w := by
  have he : z * (Circle.exp (2 * π * w) : ℂ) = (Circle.exp (2 * π * (nearTurn z + w)) : ℂ) := by
    rw [mul_add, Circle.exp_add, Circle.coe_mul, nearTurn_eq hre,
      exp_signedTurn hz (by linarith)]
  rw [he, nearTurn_eq, signedTurn_exp (hw.trans (by norm_num))]
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hb : |2 * π * (nearTurn z + w)| ≤ 2 * π / 5 := by
    rw [abs_mul, abs_of_pos two_pi_pos]
    nlinarith [pi_pos]
  have h4 : Real.cos (2 * π / 5) ≤ Real.cos (2 * π * (nearTurn z + w)) := by
    rw [← Real.cos_abs (2 * π * (nearTurn z + w))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [pi_pos]) hb
  have h5 : (1 : ℝ) / 4 ≤ Real.cos (2 * π / 5) := by
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  linarith

namespace IsSideSheet

variable (hφ : IsSideSheet h φ)
include hφ

/-- The near turn of a sheet map is smooth. -/
theorem contMDiff_nearTurn : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => nearTurn (φ x) :=
  contDiff_nearTurn.contMDiff.comp hφ.contMDiff

/-- A sheet is closed. -/
theorem isClosed_sheet : IsClosed (sheet h φ) :=
  (isClosed_le continuous_const hφ.isCompactSide.contMDiff.continuous).inter
    (isClosed_eq hφ.contMDiff.continuous continuous_const)

/-- A sheet is compact. -/
theorem isCompact_sheet : IsCompact (sheet h φ) :=
  hφ.isCompactSide.isCompact.of_isClosed_subset hφ.isClosed_sheet fun _ hx => hx.1

/-- A sheet is where the real part is large and the turn vanishes, in the side. -/
theorem sheet_eq : sheet h φ =
    {x | x ∈ {x | 3 / 4 < (φ x).re} ∧ 0 ≤ h x ∧ nearTurn (φ x) = 0} := by
  ext x
  refine ⟨fun ⟨hx, h1⟩ => ⟨?_, hx, ?_⟩, fun ⟨(h34 : 3 / 4 < (φ x).re), hx, h0⟩ =>
    ⟨hx, (eq_one_iff_nearTurn (hφ.norm_eq_one x) (by linarith)).2 h0⟩⟩
  · simp only [mem_ofPred_eq, h1, Complex.one_re]; norm_num
  · exact (eq_one_iff_nearTurn (hφ.norm_eq_one x) (by rw [h1, Complex.one_re]; norm_num)).1 h1

/-- The sheet is a part of a level in the side. -/
theorem isLevelPart : IsLevelPart (sheet h φ) {x | 3 / 4 < (φ x).re} h
    (fun x => nearTurn (φ x)) :=
  ⟨hφ.isCompactSide, hφ.contMDiff_nearTurn,
    isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous),
    hφ.sheet_eq, hφ.isCompact_sheet, hφ.regular, hφ.transverse⟩

end IsSideSheet

/-- Crossing is symmetric. -/
theorem IsCrossing.symm (hc : IsCrossing h φ ψ) : IsCrossing h ψ φ := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 := fun x => (hc.left.contMDiff_nearTurn x).mdifferentiableAt hd
  have h2 := fun x => (hc.right.contMDiff_nearTurn x).mdifferentiableAt hd
  have h3 := fun x => (hc.left.isCompactSide.contMDiff x).mdifferentiableAt hd
  refine ⟨hc.right, hc.left, fun x hx => ?_, fun x hx h0 => ?_⟩
  · refine (surjective_mfderiv_pair_iff (h2 x) (h1 x)).2 fun a b => ?_
    obtain ⟨v, hv1, hv2⟩ := (surjective_mfderiv_pair_iff (h1 x) (h2 x)).1 (hc.pair x hx.symm) b a
    exact ⟨v, hv2, hv1⟩
  · refine (surjective_mfderiv_triple_iff (h2 x) (h1 x) (h3 x)).2 fun a b c => ?_
    obtain ⟨v, hv1, hv2, hv3⟩ :=
      (surjective_mfderiv_triple_iff (h1 x) (h2 x) (h3 x)).1 (hc.triple x hx.symm h0) b a c
    exact ⟨v, hv2, hv1, hv3⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A point of the sheet turned by a small constant is where the turn is minus the constant. -/
theorem mem_sheet_turn_iff (hφ : IsSideSheet h φ) {w : ℝ} (hw : |w| < 1 / 40) {x : N} :
    x ∈ sheet h (turn φ fun _ => w) ↔
      x ∈ {x | 7 / 8 ≤ (φ x).re ∧ 0 ≤ h x} ∧ nearTurn (φ x) = -w := by
  have hn := hφ.norm_eq_one x
  constructor
  · rintro ⟨hx, he⟩
    rw [turn_apply_const] at he
    have hz : φ x = (Circle.exp (2 * π * (-w)) : ℂ) := by
      rw [mul_neg, Circle.exp_neg, Circle.coe_inv]
      exact eq_inv_of_mul_eq_one_left he
    have hre : 7 / 8 ≤ (φ x).re := by
      rw [hz, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have := Real.one_sub_sq_div_two_le_cos (x := 2 * π * (-w))
      have hb : |2 * π * -w| ≤ 1 / 5 := by
        rw [abs_mul, abs_of_pos two_pi_pos, abs_neg]
        nlinarith [mul_le_mul pi_lt_four.le hw.le (abs_nonneg w) (by norm_num : (0 : ℝ) ≤ 4)]
      nlinarith [sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2]
    refine ⟨⟨hre, hx⟩, ?_⟩
    rw [nearTurn_eq (by linarith), hz, signedTurn_exp (by rw [abs_neg]; linarith)]
  · rintro ⟨⟨hre, hx⟩, h0⟩
    refine ⟨hx, ?_⟩
    rw [turn_apply_const, ← exp_signedTurn hn (by linarith), ← nearTurn_eq (by linarith), h0,
      ← Circle.coe_mul, ← Circle.exp_add, show 2 * π * -w + 2 * π * w = 0 by ring, Circle.exp_zero,
      Circle.coe_one]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Near the sheet the turn of the parallel is the turn plus the constant. -/
theorem nearTurn_turn_eventuallyEq (hφ : IsSideSheet h φ) {w : ℝ} (hw : |w| < 1 / 40) {x : N}
    (hx : x ∈ sheet h (turn φ fun _ => w)) :
    (fun y => nearTurn (turn φ (fun _ => w) y)) =ᶠ[𝓝 x] fun y => nearTurn (φ y) + w := by
  obtain ⟨⟨hre, -⟩, h0⟩ := (mem_sheet_turn_iff hφ hw).1 hx
  have h1 : ∀ᶠ y in 𝓝 x, 3 / 4 < (φ y).re ∧ |nearTurn (φ y) + w| < 1 / 5 :=
    ((Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt.eventually_const_lt
      (show 3 / 4 < (φ x).re by linarith)).and
      ((hφ.contMDiff_nearTurn.continuous.add continuous_const).abs.continuousAt.eventually_lt_const
        (show |nearTurn (φ x) + w| < 1 / 5 by rw [h0, neg_add_cancel, abs_zero]; norm_num))
  exact h1.mono fun y hy => nearTurn_mul_exp (hφ.norm_eq_one y) (by linarith [hy.1]) hy.2

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The differential of a function shifted by a constant. -/
theorem mfderiv_eq_of_shift {g g' : N → ℝ} {c : ℝ} {x : N}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) (he : g' =ᶠ[𝓝 x] fun y => g y + c) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g' x ∧ ∀ v, mvfderiv (𝓡 3) g' x v = mvfderiv (𝓡 3) g x v := by
  have h1 := hg.hasMFDerivAt.add (hasMFDerivAt_const c x)
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) g' x _ := h1.congr_of_eventuallyEq he
  refine ⟨h2.mdifferentiableAt, fun v => (DFunLike.congr_fun h2.mfderiv v :).trans ?_⟩
  show mvfderiv (𝓡 3) g x v + 0 = _
  exact add_zero _

/-- Near the crossings the pairs of small turns are taken regularly, and their preimages are
products with the crossings. -/
theorem IsCrossing.exists_crossingBox (hc : IsCrossing h φ ψ) :
    ∃ r > (0 : ℝ), r ≤ 1 / 40 ∧
      (∀ x ∈ {x | 7 / 8 ≤ (ψ x).re ∧ 0 ≤ h x} ∩ {x | 7 / 8 ≤ (φ x).re},
        ‖(nearTurn (φ x), nearTurn (ψ x))‖ < r → Surjective
            (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (nearTurn (φ y), nearTurn (ψ y))) x) ∧
          (h x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
            (fun y => ((nearTurn (φ y), nearTurn (ψ y)), h y)) x))) ∧
      ∀ A ⊆ Metric.ball (0 : ℝ × ℝ) r,
        Nonempty ({x | x ∈ {x | 7 / 8 ≤ (ψ x).re ∧ 0 ≤ h x} ∩ {x | 7 / 8 ≤ (φ x).re} ∧
            (nearTurn (φ x), nearTurn (ψ x)) ∈ A} ≃ₜ ↥(sheet h φ ∩ sheet h ψ) × A) := by
  have hhs := hc.left.isCompactSide
  have hψ := hc.right
  have hreψ : Continuous fun x => (ψ x).re := Complex.continuous_re.comp hψ.contMDiff.continuous
  have hreφ : Continuous fun x => (φ x).re :=
    Complex.continuous_re.comp hc.left.contMDiff.continuous
  set K : Set N := {x | 7 / 8 ≤ (ψ x).re ∧ 0 ≤ h x}
  have hKc : IsCompact K := hhs.isCompact.of_isClosed_subset
    ((isClosed_le continuous_const hreψ).inter
      (isClosed_le continuous_const hhs.contMDiff.continuous)) fun x hx => hx.2
  obtain ⟨r, hr, hreg, hbox⟩ := exists_levelBox
    (G := fun y => (nearTurn (φ y), nearTurn (ψ y)))
    (W := {x | 3 / 4 < (φ x).re} ∩ {x | 3 / 4 < (ψ x).re})
    (W₁ := {x | 7 / 8 < (ψ x).re} ∩ {x | 7 / 8 < (φ x).re}) (K := K ∩ {x | 7 / 8 ≤ (φ x).re})
    (C := sheet h φ ∩ sheet h ψ)
    ((isOpen_lt continuous_const hreφ).inter (isOpen_lt continuous_const hreψ)) hhs.contMDiff
    (hc.left.contMDiff_nearTurn.prodMk_space hψ.contMDiff_nearTurn)
    (by
      rw [hc.left.sheet_eq, hψ.sheet_eq]
      ext x
      exact ⟨fun ⟨⟨a, b, c⟩, d, _, e⟩ => ⟨⟨a, d⟩, b, Prod.ext c e⟩, fun ⟨⟨a, d⟩, b, e⟩ =>
        ⟨⟨a, b, congrArg Prod.fst e⟩, d, b, congrArg Prod.snd e⟩⟩)
    (hKc.inter_right (isClosed_le continuous_const hreφ))
    ((isOpen_lt continuous_const hreψ).inter (isOpen_lt continuous_const hreφ))
    (fun x hx => hx.1.2)
    (fun x hx h0 => by
      rw [hc.left.sheet_eq, hψ.sheet_eq]
      exact ⟨⟨show 3 / 4 < (φ x).re by linarith [show 7 / 8 ≤ (φ x).re from hx.2], hx.1.2,
        congrArg Prod.fst h0⟩, show 3 / 4 < (ψ x).re by linarith [hx.1.1], hx.1.2,
        congrArg Prod.snd h0⟩)
    (fun x hx => by
      simp only [mem_inter_iff, mem_ofPred_eq, hx.1.2, hx.2.2, Complex.one_re]; norm_num)
    (fun x hx hxh => ⟨⟨(show 7 / 8 < (ψ x).re from hx.1).le, hxh⟩,
      (show 7 / 8 < (φ x).re from hx.2).le⟩)
    hc.pair hc.triple
  refine ⟨min r (1 / 40), lt_min hr (by norm_num), min_le_right _ _, fun x hx hlt => ?_,
    fun A hA => ?_⟩
  · obtain ⟨h1, -, h2⟩ := hreg x hx (hlt.trans_le (min_le_left _ _))
    exact ⟨h1, h2⟩
  · obtain ⟨e, -⟩ := hbox A (hA.trans (Metric.ball_subset_ball (min_le_left _ _)))
    exact ⟨e⟩

/-- A small turn of a crossing sheet is a parallel one, crossing in a copy of the crossing. -/
theorem IsCrossing.exists_parallel (hc : IsCrossing h φ ψ) :
    ∃ ε > (0 : ℝ), ∀ w, |w| < ε → IsCrossing h φ (turn ψ fun _ => w) ∧
      Nonempty (sheet h ψ ≃ₜ sheet h (turn ψ fun _ => w)) ∧
      Nonempty (↥(sheet h φ ∩ sheet h ψ) ≃ₜ ↥(sheet h φ ∩ sheet h (turn ψ fun _ => w))) := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hhs := hc.left.isCompactSide
  have hψ := hc.right
  have hreψ : Continuous fun x => (ψ x).re := Complex.continuous_re.comp hψ.contMDiff.continuous
  set K : Set N := {x | 7 / 8 ≤ (ψ x).re ∧ 0 ≤ h x}
  have hKc : IsCompact K := hhs.isCompact.of_isClosed_subset
    ((isClosed_le continuous_const hreψ).inter
      (isClosed_le continuous_const hhs.contMDiff.continuous)) fun x hx => hx.2
  have hW₁ : IsOpen {x | 7 / 8 < (ψ x).re} := isOpen_lt continuous_const hreψ
  obtain ⟨r₁, hr₁, hreg₁, hbox₁⟩ := exists_levelBox (W := {x | 3 / 4 < (ψ x).re})
    (W₁ := {x | 7 / 8 < (ψ x).re}) (K := K) (C := sheet h ψ)
    (isOpen_lt continuous_const hreψ) hhs.contMDiff hψ.contMDiff_nearTurn hψ.sheet_eq hKc hW₁
    (fun x hx => hx.2) (fun x hx h0 => hψ.sheet_eq.superset
      ⟨show 3 / 4 < (ψ x).re by linarith [hx.1], hx.2, h0⟩)
    (fun x hx => by simp only [mem_ofPred_eq, hx.2, Complex.one_re]; norm_num)
    (fun x hx hxh => ⟨(show 7 / 8 < (ψ x).re from hx).le, hxh⟩)
    (fun x hx => surjective_mfderiv_of_ne_zero (hψ.regular x hx)) hψ.transverse
  set K₂ : Set N := K ∩ {x | 7 / 8 ≤ (φ x).re}
  obtain ⟨r₂, hr₂, -, hreg₂, hbox₂⟩ := hc.exists_crossingBox
  refine ⟨min (min r₁ r₂) (1 / 40), lt_min (lt_min hr₁ hr₂) (by norm_num), fun w hw => ?_⟩
  have hw1 : |w| < r₁ := hw.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hw2 : |w| < r₂ := hw.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hw3 : |w| < 1 / 40 := hw.trans_le (min_le_right _ _)
  set ψ' := turn ψ fun _ => w
  have hmem : ∀ {x}, x ∈ sheet h ψ' ↔ x ∈ K ∧ nearTurn (ψ x) = -w :=
    fun {x} => mem_sheet_turn_iff hψ hw3
  have hmem₂ : ∀ {x}, x ∈ sheet h φ ∩ sheet h ψ' ↔
      x ∈ K₂ ∧ (nearTurn (φ x), nearTurn (ψ x)) = (0, -w) := fun {x} => by
    rw [mem_inter_iff, hmem]
    refine ⟨fun ⟨a, b, c⟩ => ⟨⟨b, by simp only [mem_ofPred_eq, a.2, Complex.one_re]; norm_num⟩,
      Prod.ext ((eq_one_iff_nearTurn (hc.left.norm_eq_one x)
        (by rw [a.2, Complex.one_re]; norm_num)).1 a.2) c⟩,
      fun ⟨⟨b, d⟩, e⟩ => ⟨⟨b.2, (eq_one_iff_nearTurn (hc.left.norm_eq_one x)
        (by linarith [show 7 / 8 ≤ (φ x).re from d])).2 (congrArg Prod.fst e)⟩, b,
        congrArg Prod.snd e⟩⟩
  have hshift : ∀ x ∈ sheet h ψ',
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (ψ' y)) x ∧
      ∀ v, mvfderiv (𝓡 3) (fun y => nearTurn (ψ' y)) x v =
        mvfderiv (𝓡 3) (fun y => nearTurn (ψ y)) x v := fun x hx =>
    mfderiv_eq_of_shift ((hψ.contMDiff_nearTurn x).mdifferentiableAt hd)
      (nearTurn_turn_eventuallyEq hψ hw3 hx)
  have hnψ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ' := contMDiff_turn hψ.contMDiff contMDiff_const
  have hA₁ : ({-w} : Set ℝ) ⊆ Metric.ball 0 r₁ := by
    simpa [Real.norm_eq_abs] using hw1
  have hA₂ : ({(0, -w)} : Set (ℝ × ℝ)) ⊆ Metric.ball 0 r₂ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using hw2
  have hd' := fun (g : N → ℝ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) x =>
    (hg x).mdifferentiableAt hd
  refine ⟨⟨hc.left, ⟨hhs, hnψ', norm_turn hψ.norm_eq_one _, fun x hx => ?_, fun x hx h0 => ?_⟩,
    fun x hx => ?_, fun x hx h0 => ?_⟩, ?_, ?_⟩
  · have h1 := (hreg₁ x (hmem.1 hx).1 (by
      rw [(hmem.1 hx).2, norm_neg, Real.norm_eq_abs]; exact hw1)).1
    intro h0
    obtain ⟨v, hv⟩ := h1 (1 : ℝ)
    refine zero_ne_one (α := ℝ) (Eq.trans ?_ hv)
    exact ((DFunLike.congr_fun h0 v :).symm.trans ((hshift x hx).2 v))
  · have h1 := (hreg₁ x (hmem.1 hx).1 (by
      rw [(hmem.1 hx).2, norm_neg, Real.norm_eq_abs]; exact hw1)).2.2 h0
    refine (surjective_mfderiv_pair_iff (hshift x hx).1 (hd' _ hhs.contMDiff x)).2 fun a b => ?_
    obtain ⟨v, hv1, hv2⟩ := (surjective_mfderiv_pair_iff (hd' _ hψ.contMDiff_nearTurn x)
      (hd' _ hhs.contMDiff x)).1 h1 a b
    exact ⟨v, ((hshift x hx).2 v).trans hv1, hv2⟩
  · have h1 := (hreg₂ x (hmem₂.1 hx).1 (by
      rw [(hmem₂.1 hx).2]; simpa [Prod.norm_def] using hw2)).1
    refine (surjective_mfderiv_pair_iff (hd' _ hc.left.contMDiff_nearTurn x)
      (hshift x hx.2).1).2 fun a b => ?_
    obtain ⟨v, hv1, hv2⟩ := (surjective_mfderiv_pair_iff (hd' _ hc.left.contMDiff_nearTurn x)
      (hd' _ hψ.contMDiff_nearTurn x)).1 h1 a b
    exact ⟨v, hv1, ((hshift x hx.2).2 v).trans hv2⟩
  · have h1 := (hreg₂ x (hmem₂.1 hx).1 (by
      rw [(hmem₂.1 hx).2]; simpa [Prod.norm_def] using hw2)).2 h0
    refine (surjective_mfderiv_triple_iff (hd' _ hc.left.contMDiff_nearTurn x)
      (hshift x hx.2).1 (hd' _ hhs.contMDiff x)).2 fun a b c => ?_
    obtain ⟨v, hv1, hv2, hv3⟩ := (surjective_mfderiv_triple_iff
      (hd' _ hc.left.contMDiff_nearTurn x) (hd' _ hψ.contMDiff_nearTurn x)
      (hd' _ hhs.contMDiff x)).1 h1 a b c
    exact ⟨v, hv1, ((hshift x hx.2).2 v).trans hv2, hv3⟩
  · obtain ⟨e, -⟩ := hbox₁ _ hA₁
    exact ⟨((e.trans (Homeomorph.prodUnique _ _)).symm).trans
      (Homeomorph.setCongr (Set.ext fun x => (hmem (x := x)).symm))⟩
  · obtain ⟨e⟩ := hbox₂ _ hA₂
    exact ⟨((e.trans (Homeomorph.prodUnique _ _)).symm).trans
      (Homeomorph.setCongr (Set.ext fun x => (hmem₂ (x := x)).symm))⟩

end Manifold3.DoubleSum

end
