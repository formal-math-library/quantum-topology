/-
A thickened annulus of nonzero winding in the solid torus, lifted to the universal cover.
-/
import Canon.Lemmas.Port.Manifold.Torus.SelfMap
import Canon.Lemmas.Port.Notions.Manifold.SolidTorus
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension

/-!
# Thickened annuli in the universal cover of the solid torus

The solid torus is covered by `ℝ × D²`. A thickened annulus `c` in the solid torus whose core is
not null-homotopic lifts to a thickened strip `(ℝ × [0, 1]) × ℝ`, periodic up to the translation by
the winding `w`. The strip separates `ℝ × D²` into two halves, each of which is a retract.

## Main definitions

* `Manifold3.SeifertIsotopy.coverMap`, `Manifold3.SeifertIsotopy.shift`: the covering and its
  translations.
* `Manifold3.SeifertIsotopy.IsBandLift`: a lift of a thickened annulus.

## Main results

* `Manifold3.SeifertIsotopy.exists_isBandLift`
* `Manifold3.SeifertIsotopy.IsBandLift.exists_half`: the function that cuts out the two halves.
* `Manifold3.SeifertIsotopy.IsBandLift.exists_retraction`: a half is a retract.
-/

noncomputable section

open Set Function Topology Metric Real
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

open Port

/-- The universal cover `ℝ × D²` of the solid torus. -/
abbrev Cover : Type := ℝ × ClosedDisc

/-- The covering `ℝ × D² → S¹ × D²`, of period `2π`. -/
def coverMap : C(Cover, SolidTorus) := ⟨fun x => (Circle.exp x.1, x.2), by fun_prop⟩

/-- The translation of the cover by `j` periods. -/
def shift (j : ℤ) : Cover ≃ₜ Cover :=
  (Homeomorph.addRight ((j : ℝ) * (2 * π))).prodCongr (Homeomorph.refl _)

theorem coverMap_apply (x : Cover) : coverMap x = (Circle.exp x.1, x.2) := rfl

theorem shift_apply (j : ℤ) (x : Cover) : shift j x = (x.1 + j * (2 * π), x.2) := rfl

theorem shift_shift (i j : ℤ) (x : Cover) : shift i (shift j x) = shift (i + j) x := by
  simp only [shift_apply, Prod.mk.injEq, and_true]
  push_cast
  ring

theorem shift_zero (x : Cover) : shift 0 x = x := by simp [shift_apply]

theorem coverMap_eq_iff {x y : Cover} : coverMap x = coverMap y ↔ ∃ j : ℤ, x = shift j y := by
  simp only [coverMap_apply, shift_apply, Prod.ext_iff, Circle.exp_eq_exp]
  exact ⟨fun ⟨⟨j, hj⟩, h⟩ => ⟨j, hj, h⟩, fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h⟩⟩

theorem coverMap_shift (j : ℤ) (x : Cover) : coverMap (shift j x) = coverMap x :=
  coverMap_eq_iff.2 ⟨j, rfl⟩

theorem isOpenMap_coverMap : IsOpenMap coverMap :=
  Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id

theorem surjective_coverMap : Surjective coverMap := fun p =>
  ⟨(Circle.exp_surjective.hasRightInverse.choose p.1, p.2),
    Prod.ext (Circle.exp_surjective.hasRightInverse.choose_spec p.1) rfl⟩

theorem contractibleSpace_cover : ContractibleSpace Cover := by
  have : ContractibleSpace ClosedDisc :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  infer_instance

/-- A map that is periodic up to the translation by `w` periods is translated by `k * w` periods
over `k` periods. -/
theorem map_add_zsmul {L : (ℝ × I) × ℝ → Cover} {w : ℤ}
    (hw : ∀ u r t, L ((u + 2 * π, r), t) = shift w (L ((u, r), t))) (k : ℤ) (u : ℝ) (r : I)
    (t : ℝ) : L ((u + k * (2 * π), r), t) = shift (k * w) (L ((u, r), t)) := by
  induction k using Int.induction_on generalizing u with
  | zero => simp [shift_zero]
  | succ n ih =>
    rw [show u + ((n + 1 : ℤ) : ℝ) * (2 * π) = u + (n : ℤ) * (2 * π) + 2 * π by push_cast; ring,
      hw, ih, shift_shift]
    congr 2
    ring
  | pred n ih =>
    have h' := hw (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π)) r t
    rw [show u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = u + (-(n : ℤ) : ℤ) * (2 * π) by
      push_cast; ring, ih] at h'
    apply (shift w).injective
    rw [← h', shift_shift]
    congr 2
    ring

/-- A lift of the thickened annulus `c` to the cover, periodic up to `w` periods. -/
structure IsBandLift (c : C((Circle × I) × ℝ, SolidTorus)) (L : C((ℝ × I) × ℝ, Cover)) (w : ℤ) :
    Prop where
  isOpenEmbedding_band : IsOpenEmbedding c
  isOpenEmbedding : IsOpenEmbedding L
  ne_zero : w ≠ 0
  lifts : ∀ u r t, coverMap (L ((u, r), t)) = c ((Circle.exp u, r), t)
  period : ∀ u r t, L ((u + 2 * π, r), t) = shift w (L ((u, r), t))

/-- **The lift**: a thickened annulus with a core that is not null-homotopic lifts to a thickened
strip of the cover. -/
theorem exists_isBandLift {c : C((Circle × I) × ℝ, SolidTorus)} (hc : IsOpenEmbedding c)
    (hn : ¬ (⟨fun z => c ((z, 0), 0), by fun_prop⟩ : C(Circle, SolidTorus)).Nullhomotopic) :
    ∃ (L : C((ℝ × I) × ℝ, Cover)) (w : ℤ), IsBandLift c L w := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (c ((Circle.exp 0, 0), 0)).1
  obtain ⟨l, ⟨-, hl⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun x => (c ((Circle.exp x.1.1, x.1.2), x.2)).1, by fun_prop⟩ : C((ℝ × I) × ℝ, Circle))
    ((0, 0), 0) e₀ he₀
  have hl' : ∀ x : (ℝ × I) × ℝ, Circle.exp (l x) = (c ((Circle.exp x.1.1, x.1.2), x.2)).1 :=
    congrFun hl
  let L : C((ℝ × I) × ℝ, Cover) :=
    ⟨fun x => (l x, (c ((Circle.exp x.1.1, x.1.2), x.2)).2), by fun_prop⟩
  have hL : ∀ x, coverMap (L x) = c ((Circle.exp x.1.1, x.1.2), x.2) := fun x =>
    Prod.ext (hl' x) rfl
  -- the jump over a period is constant
  obtain ⟨w, hw⟩ : ∃ w : ℤ, ∀ u r t, L ((u + 2 * π, r), t) = shift w (L ((u, r), t)) := by
    have h : ∀ x : (ℝ × I) × ℝ, ∃ j : ℤ, L ((x.1.1 + 2 * π, x.1.2), x.2) = shift j (L x) :=
      fun x => coverMap_eq_iff.1 (by rw [hL, hL]; simp [Circle.periodic_exp x.1.1])
    choose j hj using h
    have hjc : Continuous j := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 <| by
      refine Continuous.congr
        (f := fun x => ((L ((x.1.1 + 2 * π, x.1.2), x.2)).1 - (L x).1) / (2 * π)) (by fun_prop)
        fun x => ?_
      simp only [comp_apply, hj x, shift_apply]
      field_simp
      ring
    exact ⟨j ((0, 0), 0), fun u r t => by
      rw [hj ((u, r), t), PreconnectedSpace.constant inferInstance hjc
        (x := ((u, r), t)) (y := ((0, 0), 0))]⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    -- a periodic lift descends, so the core would be null-homotopic
    refine hn ?_
    have hper : Periodic (fun u => L ((u, 0), 0)) (2 * π) := fun u => by
      simp [hw, shift_zero]
    let δ : Circle → Cover := fun z => L ((Complex.arg z, 0), 0)
    have hδ : ∀ u, δ (Circle.exp u) = L ((u, 0), 0) := fun u => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp u))
      show L ((Complex.arg (Circle.exp u : ℂ), 0), 0) = _
      rw [hm]
      exact hper.int_mul m u
    have hδc : Continuous δ := by
      rw [(Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
        Circle.exp.continuous Circle.exp_surjective).continuous_iff]
      exact (L.continuous.comp (by fun_prop : Continuous fun u : ℝ => (((u, 0), 0) :
        (ℝ × I) × ℝ))).congr fun u => (hδ u).symm
    have := contractibleSpace_cover
    convert ((id_nullhomotopic Cover).comp_left ⟨δ, hδc⟩).comp_right coverMap using 1
    ext1 z
    show c ((z, 0), 0) = coverMap (δ z)
    rw [show δ z = L ((Complex.arg z, 0), 0) from rfl, hL]
    simp [Circle.exp_arg]
  -- the lift is an open embedding
  have hLi : Injective L := fun x y hxy => by
    obtain ⟨⟨u, r⟩, t⟩ := x
    obtain ⟨⟨u', r'⟩, t'⟩ := y
    have h := hc.injective ((hL _).symm.trans ((congrArg coverMap hxy).trans (hL _)))
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨hu, rfl⟩, rfl⟩ := h
    obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 hu
    rw [map_add_zsmul hw, shift_apply] at hxy
    have hk : ((k * w : ℤ) : ℝ) * (2 * π) = 0 := by linarith [congrArg Prod.fst hxy]
    have : k * w = 0 := by
      exact_mod_cast (mul_eq_zero.1 hk).resolve_right (by positivity)
    simp [(mul_eq_zero.1 this).resolve_right hw0]
  have hLo : IsOpenMap L := fun O hO => isOpen_iff_forall_mem_open.2 ?_
  · exact ⟨L, w, hc, .of_continuous_injective_isOpenMap L.continuous hLi hLo, hw0,
      fun _ _ _ => hL _, hw⟩
  rintro _ ⟨y, hy, rfl⟩
  -- near `L y` the covering is injective
  set U : Set Cover := {x | |x.1 - (L y).1| < π}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hUi : InjOn coverMap U := fun x hx x' hx' he => by
    obtain ⟨j, rfl⟩ := coverMap_eq_iff.1 he
    have hx1 : |x'.1 + j * (2 * π) - (L y).1| < π := hx
    have hj : |(j : ℝ)| < 1 := by
      rw [abs_lt] at hx1 ⊢
      have hx'0 : |x'.1 - (L y).1| < π := hx'
      have hx'1 := abs_lt.1 hx'0
      constructor <;> nlinarith [Real.pi_pos]
    obtain rfl : j = 0 := by
      have : |j| < 1 := by exact_mod_cast hj
      simpa using Int.abs_lt_one_iff.1 this
    rw [shift_zero]
  set O' := O ∩ L ⁻¹' U
  have hem : IsOpenMap fun x : (ℝ × I) × ℝ => ((Circle.exp x.1.1, x.1.2), x.2) :=
    (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id).prodMap IsOpenMap.id
  have hV : IsOpen (coverMap '' (L '' O')) := by
    rw [image_image, funext hL, ← image_image c (fun x : (ℝ × I) × ℝ =>
      ((Circle.exp x.1.1, x.1.2), x.2))]
    exact hc.isOpenMap _ (hem _ (hO.inter (hU.preimage L.continuous)))
  refine ⟨U ∩ coverMap ⁻¹' (coverMap '' (L '' O')), fun x hx => ?_,
    hU.inter (hV.preimage coverMap.continuous), by simp [U, Real.pi_pos],
    mem_image_of_mem _ ⟨y, ⟨hy, by simp [U, Real.pi_pos]⟩, rfl⟩⟩
  obtain ⟨hxU, _, ⟨y', hy', rfl⟩, he⟩ := hx
  exact ⟨y', hy'.1, hUi hy'.2 hxU he⟩

namespace IsBandLift

variable {c : C((Circle × I) × ℝ, SolidTorus)} {L : C((ℝ × I) × ℝ, Cover)} {w : ℤ}

theorem period_zsmul (h : IsBandLift c L w) (k : ℤ) (u : ℝ) (r : I) (t : ℝ) :
    L ((u + k * (2 * π), r), t) = shift (k * w) (L ((u, r), t)) :=
  map_add_zsmul h.period k u r t

/-- The points over the thickened annulus are the translates of its lift. -/
theorem coverMap_eq_band_iff (h : IsBandLift c L w) {x : Cover} {z : Circle} {r : I} {t : ℝ} :
    coverMap x = c ((z, r), t) ↔ ∃ (j : ℤ) (u : ℝ), Circle.exp u = z ∧
      x = shift j (L ((u, r), t)) := by
  constructor
  · intro hx
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    rw [← h.lifts, coverMap_eq_iff] at hx
    obtain ⟨j, hj⟩ := hx
    exact ⟨j, u, rfl, hj⟩
  · rintro ⟨j, u, rfl, rfl⟩
    rw [coverMap_shift, h.lifts]

/-- The lifted slabs of bounded thickness are closed. -/
theorem isClosed_slab (h : IsBandLift c L w) {J : Set ℝ} (hJ : IsCompact J) :
    IsClosed (L '' {x | x.2 ∈ J}) := by
  let D : (ℝ × I) × ℝ → ℝ := fun x => (L x).1 - w * x.1.1
  have hD : ∀ u r t, D ((u + 2 * π, r), t) = D ((u, r), t) := fun u r t => by
    simp only [D, h.period, shift_apply]
    ring
  obtain ⟨B, hB⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod
    (isCompact_univ (X := I))).prod hJ).bddAbove_image
    (f := fun x => |D x|) (by fun_prop : Continuous fun x => |D x|).continuousOn
  have hbd : ∀ u r t, t ∈ J → |D ((u, r), t)| ≤ B := fun u r t ht => by
    have hper : Periodic (fun u => D ((u, r), t)) (2 * π) := fun u => hD u r t
    obtain ⟨u', hu', he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos u
    rw [he]
    exact hB ⟨((u', r), t), ⟨⟨Ico_subset_Icc_self hu', trivial⟩, ht⟩, rfl⟩
  refine isClosed_iff_clusterPt.2 fun x hx => ?_
  -- near `x` only a compact part of the slab counts
  set R := (|x.1| + 1 + B) / |(w : ℝ)| with hR
  set K := L '' ((Icc (-R) R ×ˢ univ) ×ˢ J)
  have hK : IsClosed K :=
    (((isCompact_Icc.prod isCompact_univ).prod hJ).image L.continuous).isClosed
  by_contra hxn
  have hxK : x ∉ K := fun hk => hxn (by
    obtain ⟨y, hy, rfl⟩ := hk
    exact ⟨y, hy.2, rfl⟩)
  obtain ⟨y, ⟨hy1, hy2⟩, ⟨⟨⟨u, r⟩, t⟩, ht, rfl⟩⟩ := clusterPt_iff_nonempty.1 hx
    (((hK.isOpen_compl.inter (isOpen_lt (by fun_prop : Continuous fun y : Cover => |y.1|)
      continuous_const)).mem_nhds ⟨hxK, show |x.1| < |x.1| + 1 by linarith⟩))
    (Filter.mem_principal_self _)
  refine hy1 ⟨((u, r), t), ⟨⟨abs_le.1 ?_, trivial⟩, ht⟩, rfl⟩
  rw [hR, le_div_iff₀ (abs_pos.2 (by exact_mod_cast h.ne_zero)), ← abs_mul]
  have h1 := hbd u r t ht
  have h2 : |(L ((u, r), t)).1| < |x.1| + 1 := hy2
  have h3 : |(L ((u, r), t)).1 - D ((u, r), t)| ≤ _ := abs_sub _ _
  rw [mul_comm]
  simp only [D, sub_sub_cancel] at h1 h3
  linarith

/-- The ramp across a thickened strip. -/
def ramp (t : ℝ) : ℝ := max 0 (min 1 (t + 1 / 2))

theorem ramp_neg (t : ℝ) : ramp (-t) = 1 - ramp t := by
  unfold ramp
  rcases le_total t (-(1 / 2)) with h | h
  · rw [min_eq_left (by linarith : (1 : ℝ) ≤ -t + 1 / 2), max_eq_right zero_le_one,
      min_eq_right (by linarith : t + 1 / 2 ≤ 1), max_eq_left (by linarith : t + 1 / 2 ≤ 0),
      sub_zero]
  · rcases le_total t (1 / 2) with h' | h'
    · rw [min_eq_right (by linarith : -t + 1 / 2 ≤ 1), min_eq_right (by linarith : t + 1 / 2 ≤ 1),
        max_eq_right (by linarith : (0 : ℝ) ≤ -t + 1 / 2),
        max_eq_right (by linarith : (0 : ℝ) ≤ t + 1 / 2)]
      ring
    · rw [min_eq_left (by linarith : (1 : ℝ) ≤ t + 1 / 2), max_eq_right zero_le_one,
        min_eq_right (by linarith : -t + 1 / 2 ≤ 1), max_eq_left (by linarith : -t + 1 / 2 ≤ 0),
        sub_self]

theorem half_le_ramp_iff {t : ℝ} : 1 / 2 ≤ ramp t ↔ 0 ≤ t := by
  unfold ramp
  refine ⟨fun h => ?_, fun h => le_max_of_le_right (le_min (by norm_num) (by linarith))⟩
  by_contra ht
  have := min_le_right (1 : ℝ) (t + 1 / 2)
  rcases max_cases (0 : ℝ) (min 1 (t + 1 / 2)) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith [not_le.1 ht]

theorem ramp_eq_half_iff {t : ℝ} : ramp t = 1 / 2 ↔ t = 0 := by
  refine ⟨fun h => le_antisymm ?_ (half_le_ramp_iff.1 h.ge), fun h => by norm_num [h, ramp]⟩
  have := half_le_ramp_iff.1 (show 1 / 2 ≤ ramp (-t) by rw [ramp_neg, h]; norm_num)
  linarith

/-- **The halves**: a function equal to a half exactly on the strip, which rises across it and is
invariant under the translation that preserves the strip. -/
theorem exists_half (h : IsBandLift c L w) :
    ∃ g : C(Cover, ℝ), (∀ a t, g (L (a, t)) = ramp t) ∧
      (∀ x, g x = 1 / 2 ↔ ∃ a, x = L (a, 0)) ∧ ∀ x, g (shift w x) = g x := by
  classical
  set S := L '' {x | x.2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2)} with hSdef
  have hS : IsClosed S := h.isClosed_slab isCompact_Icc
  set G := h.isOpenEmbedding.toOpenPartialHomeomorph L
  let f : Cover → Circle := fun x =>
    if x ∈ range L then Circle.exp (2 * π * ramp (G.symm x).2) else 1
  have hfL : ∀ y, f (L y) = Circle.exp (2 * π * ramp y.2) := fun y => by
    simp only [f, mem_range_self, if_true, G, h.isOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have hone : ∀ t : ℝ, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → Circle.exp (2 * π * ramp t) = 1 :=
    fun t ht => by
      rcases le_or_gt t (1 / 2) with ht' | ht'
      · have : t + 1 / 2 ≤ 0 := by
          by_contra hneg
          exact ht ⟨by linarith, ht'⟩
        rw [show ramp t = 0 from max_eq_left ((min_le_right _ _).trans this), mul_zero,
          Circle.exp_zero]
      · rw [show ramp t = 1 by rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one],
          mul_one, Circle.exp_two_pi]
  have hfS : ∀ x ∉ S, f x = 1 := fun x hx => by
    by_cases hxL : x ∈ range L
    · obtain ⟨y, rfl⟩ := hxL
      rw [hfL]
      exact hone _ fun hy => hx ⟨y, hy, rfl⟩
    · exact if_neg hxL
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ S
    · obtain ⟨y, -, rfl⟩ := hx
      rw [← h.isOpenEmbedding.continuousAt_iff]
      exact (by unfold ramp; fun_prop : Continuous fun y : (ℝ × I) × ℝ =>
        Circle.exp (2 * π * ramp y.2)).continuousAt.congr
          (Filter.Eventually.of_forall fun y => (hfL y).symm)
    · exact continuousAt_const.congr (Filter.eventually_of_mem (hS.isOpen_compl.mem_nhds hx)
        fun y hy => (hfS y hy).symm)
  -- the real lift
  have := contractibleSpace_cover
  have : LocallyPathConnectedSpace ClosedDisc :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f (L ((0, 0), 0)))
  obtain ⟨l, ⟨-, hl⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨f, hfc⟩ : C(Cover, Circle)) (L ((0, 0), 0)) e₀ he₀
  have hl' : ∀ x, Circle.exp (l x) = f x := congrFun hl
  have hint : ∀ x y, f x = Circle.exp (2 * π * y) → ∃ n : ℤ, l x / (2 * π) = y + n := fun x y hy => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hl' x).trans hy)
    exact ⟨n, by rw [hn]; field_simp⟩
  choose n hn using fun y : (ℝ × I) × ℝ => hint (L y) (ramp y.2) (hfL y)
  have hnc : Continuous n := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 <| by
    refine Continuous.congr (f := fun y => l (L y) / (2 * π) - ramp y.2)
      (by unfold ramp; fun_prop) fun y => ?_
    show l (L y) / (2 * π) - ramp y.2 = n y
    linarith [hn y]
  set n₀ := n ((0, 0), 0)
  let g : C(Cover, ℝ) := ⟨fun x => l x / (2 * π) - n₀, by fun_prop⟩
  have hgL : ∀ a t, g (L (a, t)) = ramp t := fun a t => by
    show l (L (a, t)) / (2 * π) - n₀ = _
    rw [hn, PreconnectedSpace.constant inferInstance hnc (y := ((0, 0), 0))]
    show ramp t + (n₀ : ℝ) - n₀ = _
    simp
  refine ⟨g, hgL, fun x => ⟨fun hx => ?_, fun ⟨a, ha⟩ => ?_⟩, fun x => ?_⟩
  · by_cases hxS : x ∈ S
    · obtain ⟨⟨a, t⟩, -, rfl⟩ := hxS
      rw [hgL, ramp_eq_half_iff] at hx
      exact ⟨a, hx ▸ rfl⟩
    · obtain ⟨m, hm⟩ := hint x 0 (by simp [hfS x hxS])
      exfalso
      have hh : ((2 * (m - n₀) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        have : l x / (2 * π) - n₀ = 1 / 2 := hx
        push_cast
        linarith
      have := Int.cast_injective hh
      omega
  · rw [ha, hgL, ramp_eq_half_iff]
  · -- both sides lift the same map
    have hLw : ∀ a t, shift w (L (a, t)) = L ((a.1 + 2 * π, a.2), t) := fun a t =>
      (h.period a.1 a.2 t).symm
    have hfw : ∀ x, f (shift w x) = f x := fun x => by
      by_cases hxL : x ∈ range L
      · obtain ⟨⟨a, t⟩, rfl⟩ := hxL
        rw [hLw, hfL, hfL]
      · by_cases hxL' : shift w x ∈ range L
        · obtain ⟨⟨⟨u, r⟩, t⟩, he⟩ := hxL'
          refine absurd ⟨((u - 2 * π, r), t), (shift w).injective ?_⟩ hxL
          rw [hLw, ← he]
          simp
        · exact (if_neg hxL').trans (if_neg hxL).symm
    have hd : ∀ x, ∃ k : ℤ, g (shift w x) = g x + k := fun x => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hl' _).trans ((hfw x).trans (hl' x).symm))
      exact ⟨k, show l (shift w x) / (2 * π) - n₀ = l x / (2 * π) - n₀ + k by
        rw [hk]; field_simp; ring⟩
    choose k hk using hd
    have hkc : Continuous k := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 <| by
      refine Continuous.congr (f := fun x => g (shift w x) - g x) (by fun_prop) fun x => ?_
      simp [hk x]
    have h0 : k x = k (L ((0, 0), 0)) := PreconnectedSpace.constant inferInstance hkc
    have h1 := hk (L ((0, 0), 0))
    rw [hLw, hgL, hgL] at h1
    have : (k (L ((0, 0), 0)) : ℝ) = 0 := by linarith
    rw [hk x, h0, this, add_zero]

/-- **A half is a retract** of the cover, its complement collapsing to the strip. -/
theorem exists_retraction (h : IsBandLift c L w) {g : C(Cover, ℝ)}
    (hhalf : ∀ x, g x = 1 / 2 ↔ ∃ a, x = L (a, 0)) :
    ∃ ρ : C(Cover, Cover), (∀ x, 1 / 2 ≤ g (ρ x)) ∧ (∀ x, 1 / 2 ≤ g x → ρ x = x) ∧
      ∀ x, g x ≤ 1 / 2 → g (ρ x) = 1 / 2 := by
  classical
  have hemb : IsClosedEmbedding fun a : ℝ × I => L (a, 0) := by
    refine ⟨h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0), ?_⟩
    convert h.isClosed_slab (isCompact_singleton (x := (0 : ℝ))) using 1
    ext x
    exact ⟨fun ⟨a, ha⟩ => ⟨(a, 0), rfl, ha⟩,
      fun ⟨⟨a, t⟩, (ht : t = 0), ha⟩ => ⟨a, ht ▸ ha⟩⟩
  obtain ⟨A, hA⟩ := ContinuousMap.exists_extension' hemb
    (ContinuousMap.fst : C(ℝ × I, ℝ))
  obtain ⟨B, hB⟩ := ContinuousMap.exists_extension' hemb
    (⟨fun a => (a.2 : ℝ), by fun_prop⟩ : C(ℝ × I, ℝ))
  let E : Cover → Cover := fun x => L ((A x, projIcc 0 1 zero_le_one (B x)), 0)
  have hE : ∀ a, E (L (a, 0)) = L (a, 0) := fun a => by
    have h1 : A (L (a, 0)) = a.1 := congrFun hA a
    have h2 : B (L (a, 0)) = (a.2 : ℝ) := congrFun hB a
    simp only [E, h1, h2, projIcc_val]
  have hEc : Continuous E := by simp only [E]; fun_prop
  refine ⟨⟨fun x => if 1 / 2 ≤ g x then x else E x, ?_⟩, fun x => ?_, fun x hx => if_pos hx,
    fun x hx => ?_⟩
  · refine Continuous.if_le continuous_id hEc continuous_const g.continuous fun x hx => ?_
    obtain ⟨a, rfl⟩ := (hhalf x).1 hx.symm
    exact (hE a).symm
  · show 1 / 2 ≤ g (if 1 / 2 ≤ g x then x else E x)
    split_ifs with hx
    · exact hx
    · exact ((hhalf _).2 ⟨_, rfl⟩).ge
  · show g (if 1 / 2 ≤ g x then x else E x) = 1 / 2
    split_ifs with hx'
    · exact le_antisymm hx hx'
    · exact (hhalf _).2 ⟨_, rfl⟩

end IsBandLift

end Manifold3.SeifertIsotopy

end
