import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Lifting
import Canon.Other.Proofs.Lemmas.Manifold.BallComplement
import Canon.Other.Proofs.Lemmas.Manifold.CyclicLift.Comparison
import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.GeneralPosition

/-!
# Sheets without lift and their classes

A sheet has a product box, so it is two-sided. A map to the circle with a sheet has no lift when
the sheet has connected complement, and conversely for a connected sheet, which is then no sphere
in an irreducible manifold. In zero surgery on a knot two such sheets are one turned by a real
function, and a part of a sheet without lift carries a sheet without lift.

## Main results

* `Canon.Sutured.IsCircleSheet.exists_box`, `Canon.Sutured.IsCircleSheet.isTwoSided`
* `Canon.Sutured.IsCircleSheet.not_hasLift`, `Canon.Sutured.IsCircleSheet.isConnected_compl`
* `Canon.Sutured.IsCircleSheet.exists_genus`
* `Canon.Sutured.IsCircleSheet.isEmpty_homeomorph_sphere`
* `Canon.Sutured.IsCircleSheet.exists_turn_eq`
* `Canon.Sutured.IsCircleSheet.exists_sheet_of_clopen`
-/

noncomputable section

open Set Function Filter Topology Metric Real
open scoped Manifold ContDiff Real unitInterval

namespace Canon.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {φ f : M → ℂ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Turning by a continuous function does not matter for the existence of a lift. -/
theorem hasLift_turn_iff {u : M → ℝ} (hu : Continuous u) :
    HasLift (turn φ u) ↔ HasLift φ := by
  refine ⟨fun ⟨v, hv⟩ => ⟨⟨fun x => v x - 2 * π * u x, by fun_prop⟩, fun x => ?_⟩,
    fun ⟨v, hv⟩ => ⟨⟨fun x => v x + 2 * π * u x, by fun_prop⟩, fun x => ?_⟩⟩
  · show (Circle.exp (v x - 2 * π * u x) : ℂ) = φ x
    rw [Circle.exp_sub, Circle.coe_div, hv, turn]
    exact mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)
  · show (Circle.exp (v x + 2 * π * u x) : ℂ) = turn φ u x
    rw [Circle.exp_add, Circle.coe_mul, hv, turn]

/-- A point of the circle of positive real part and zero imaginary part is one. -/
theorem eq_one_of_im_eq_zero {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) (him : z.im = 0) : z = 1 := by
  have h : ‖(z.re : ℂ)‖ = 1 := by
    rwa [show (z.re : ℂ) = z from Complex.ext rfl (by simp [him])]
  rw [Complex.norm_real, Real.norm_of_nonneg hre.le] at h
  exact Complex.ext (by simpa using h) (by simpa using him)

/-- An odd smooth function that is `±1/2` outside `[-1, 1]`, with slope one half at zero. -/
def stepProfile (t : ℝ) : ℝ := t / (2 * √(t ^ 2 + (1 - smoothTransition (t ^ 2))))

theorem stepProfile_radicand_pos (t : ℝ) : 0 < t ^ 2 + (1 - smoothTransition (t ^ 2)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · linarith [smoothTransition.le_one (t ^ 2), sq_pos_of_ne_zero ht]

theorem contDiff_stepProfile : ContDiff ℝ ∞ stepProfile := by
  refine contDiff_id.div (contDiff_const.mul (ContDiff.sqrt ?_ fun t =>
    (stepProfile_radicand_pos t).ne')) fun t => ?_
  · exact (contDiff_id.pow 2).add
      (contDiff_const.sub (smoothTransition.contDiff.comp (contDiff_id.pow 2)))
  · exact mul_ne_zero two_ne_zero (sqrt_pos.2 (stepProfile_radicand_pos t)).ne'

theorem hasDerivAt_stepProfile_zero : HasDerivAt stepProfile (1 / 2) 0 := by
  have hd : DifferentiableAt ℝ (fun t => (2 * √(t ^ 2 + (1 - smoothTransition (t ^ 2))))⁻¹) 0 := by
    refine (((ContDiff.sqrt ?_ fun t => (stepProfile_radicand_pos t).ne').differentiable
      (n := ∞) (by simp)).const_mul 2 0).inv (by simp)
    exact (contDiff_id.pow 2).add
      (contDiff_const.sub (smoothTransition.contDiff.comp (contDiff_id.pow 2)))
  exact (((hasDerivAt_id (0 : ℝ)).mul hd.hasDerivAt).congr_deriv (by simp)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => by simp [stepProfile, div_eq_mul_inv])

theorem stepProfile_of_one_le {t : ℝ} (h : 1 ≤ |t|) : stepProfile t = t / (2 * |t|) := by
  rw [stepProfile, smoothTransition.one_of_one_le (by nlinarith [sq_abs t]), sub_self, add_zero,
    sqrt_sq_eq_abs]

theorem abs_stepProfile_le (t : ℝ) : |stepProfile t| ≤ 1 / 2 := by
  have hp := sqrt_pos.2 (stepProfile_radicand_pos t)
  have ht : |t| ≤ √(t ^ 2 + (1 - smoothTransition (t ^ 2))) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by linarith [smoothTransition.le_one (t ^ 2)])
  rw [stepProfile, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * _),
    div_le_iff₀ (by positivity)]
  linarith

theorem stepProfile_pos_iff {t : ℝ} : 0 < stepProfile t ↔ 0 < t := by
  rw [stepProfile, lt_div_iff₀ (mul_pos two_pos (sqrt_pos.2 (stepProfile_radicand_pos t))),
    zero_mul]

theorem stepProfile_eq_zero_iff {t : ℝ} : stepProfile t = 0 ↔ t = 0 := by
  rw [stepProfile, div_eq_zero_iff]
  simp [(sqrt_pos.2 (stepProfile_radicand_pos t)).ne']

/-- On the right half of the circle the signed turn is the arcsine of the imaginary part, in
turns. -/
theorem signedTurn_eq_arcsin {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) :
    signedTurn z = arcsin z.im / (2 * π) := by
  have hs := Complex.normSq_apply z
  rw [Complex.normSq_eq_norm_sq, hz] at hs
  have hsq : √(1 - z.im ^ 2) = z.re := by
    rw [show 1 - z.im ^ 2 = z.re ^ 2 by linear_combination hs, sqrt_sq hre.le]
  rw [signedTurn, arcsin_eq_arctan (abs_lt.1 (by nlinarith [sq_abs z.im, abs_nonneg z.im] :
    |z.im| < 1)), hsq]

namespace IsCircleSheet

/-- The map to the circle of a sheet. -/
def toCircle (hf : IsCircleSheet f) : C(M, Circle) :=
  ⟨fun x => ⟨f x, mem_sphere_zero_iff_norm.2 (hf.norm_eq_one x)⟩,
    hf.contMDiff.continuous.subtype_mk _⟩

theorem coe_toCircle (hf : IsCircleSheet f) (x : M) : (hf.toCircle x : ℂ) = f x := rfl

theorem toCircle_eq_one_iff (hf : IsCircleSheet f) {x : M} : hf.toCircle x = 1 ↔ f x = 1 := by
  rw [← Circle.coe_eq_one, coe_toCircle]

theorem contMDiff_im (hf : IsCircleSheet f) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (f x).im :=
  Complex.imCLM.contDiff.contMDiff.comp hf.contMDiff

theorem isClosed_sheet (hf : IsCircleSheet f) : IsClosed {x | f x = 1} :=
  isClosed_eq hf.contMDiff.continuous continuous_const

theorem sheet_eq (hf : IsCircleSheet f) :
    {x | f x = 1} = {x | x ∈ {y | 0 < (f y).re} ∧ (0 : ℝ) ≤ 1 ∧ (f x).im = 0} := by
  ext x
  exact ⟨fun h => ⟨by simp [show f x = 1 from h], zero_le_one, by simp [show f x = 1 from h]⟩,
    fun h => eq_one_of_im_eq_zero (hf.norm_eq_one x) h.1 h.2.2⟩

variable [CompactSpace M]

theorem isCompact_sheet (hf : IsCircleSheet f) : IsCompact {x | f x = 1} :=
  hf.isClosed_sheet.isCompact

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem _root_.Canon.Sutured.isCompactSide_one [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    Chartwise.IsCompactSide fun _ : M => (1 : ℝ) :=
  ⟨contMDiff_const, fun _ h => absurd h one_ne_zero, by simpa using isCompact_univ (X := M)⟩

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- A sheet has a product box, in which the imaginary part is a positive multiple of the
height. -/
theorem exists_box (hf : IsCircleSheet f) :
    ∃ (e : ↥{x | f x = 1} × Ioo (-1 : ℝ) 1 → M) (r : ℝ), 0 < r ∧ IsOpenEmbedding e ∧
      (∀ x, e (x, ⟨0, by simp⟩) = x) ∧
      ∀ p, 0 < (f (e p)).re ∧ (f (e p)).im = r * p.2 := by
  obtain ⟨O, hO, hSO, hOre, r, hr, hbox⟩ := exists_productBox
    (isOpen_lt continuous_const (Complex.continuous_re.comp hf.contMDiff.continuous))
    hf.contMDiff_im.contMDiffOn (contMDiffOn_const (c := (1 : ℝ))) hf.sheet_eq hf.isCompact_sheet
    (fun x hx => surjective_mfderiv_of_ne_zero (hf.regular x hx))
    fun _ _ h => absurd h one_ne_zero
  obtain ⟨e, he2, -, he1⟩ := hbox r ⟨hr, le_rfl⟩
  let s : Ioo (-1 : ℝ) 1 ≃ₜ ball (0 : ℝ) r :=
    { toFun := fun t => ⟨r * t, by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
        exact mul_lt_of_lt_one_right hr (abs_lt.2 t.2)⟩
      invFun := fun t => ⟨t / r, abs_lt.1 (by
        rw [abs_div, abs_of_pos hr, div_lt_one hr]
        exact mem_ball_zero_iff.1 t.2)⟩
      left_inv := fun t => Subtype.ext (mul_div_cancel_left₀ _ hr.ne')
      right_inv := fun t => Subtype.ext (mul_div_cancel₀ _ hr.ne') }
  have hW : IsOpen {x | x ∈ O ∧ (0 : ℝ) ≤ 1 ∧ (f x).im ∈ ball (0 : ℝ) r} := by
    convert hO.inter ((isOpen_ball (x := (0 : ℝ)) (ε := r)).preimage hf.contMDiff_im.continuous)
      using 1
    exact Set.ext fun x => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, zero_le_one, h.2⟩⟩
  refine ⟨fun p => (e.symm (p.1, s p.2)).1, r, hr,
    hW.isOpenEmbedding_subtypeVal.comp
      (((Homeomorph.refl _).prodCongr s).trans e.symm).isOpenEmbedding, fun x => ?_, fun p => ?_⟩
  · let y : {y | y ∈ O ∧ (0 : ℝ) ≤ 1 ∧ (f y).im ∈ ball (0 : ℝ) r} :=
      ⟨x, hSO x.2, zero_le_one, by simp [show f x = 1 from x.2, hr]⟩
    show (e.symm (x, s ⟨0, by simp⟩)).1 = (x : M)
    rw [show ((x, s ⟨0, by simp⟩) : _ × ball (0 : ℝ) r) = e y from Prod.ext
      (Subtype.ext (he1 y x.2).symm) (Subtype.ext (by
        rw [he2]; simp [s, y, show f x = 1 from x.2])), e.symm_apply_apply]
  · refine ⟨hOre (e.symm (p.1, s p.2)).2.1, ?_⟩
    have h := he2 (e.symm (p.1, s p.2))
    rw [e.apply_symm_apply] at h
    exact h.symm

/-- A sheet is two-sided. -/
theorem isTwoSided (hf : IsCircleSheet f) : IsTwoSided {x | f x = 1} :=
  let ⟨e, _, _, he, he0, _⟩ := hf.exists_box
  ⟨e, he, he0⟩

variable [ConnectedSpace M]

omit [CompactSpace M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem _root_.Canon.Sutured.pathConnectedSpace_of_chartedSpace : PathConnectedSpace M :=
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  pathConnectedSpace_iff_connectedSpace.2 inferInstance

omit [CompactSpace M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A sheet with a point and with connected complement makes the degree surjective. -/
theorem surjective_circleDegreeHom (hf : IsCircleSheet f) (hne : {x | f x = 1}.Nonempty)
    (hns : IsConnected {x | f x = 1}ᶜ) (x₀ : M) :
    Surjective (circleDegreeHom hf.toCircle x₀) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have := pathConnectedSpace_of_chartedSpace (M := M)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, b, γ, L, hL, h0, h1⟩ := exists_crossing_of_mfderiv_ne_zero
    (E := EuclideanSpace ℝ (Fin 3)) hf.toCircle (hf.toCircle_eq_one_iff.2 hx) (hf.regular x hx)
  refine surjective_circleDegreeHom_of_crossing _ ?_ γ L hL h0 h1 x₀
  rwa [show {x | hf.toCircle x ≠ 1} = {x | f x = 1}ᶜ from
    Set.ext fun x => hf.toCircle_eq_one_iff.not]

omit [CompactSpace M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A sheet with a point and with connected complement has no lift. -/
theorem not_hasLift (hf : IsCircleSheet f) (hne : {x | f x = 1}.Nonempty)
    (hns : IsConnected {x | f x = 1}ᶜ) : ¬ HasLift f := by
  rintro ⟨v, hv⟩
  obtain ⟨x₀⟩ : Nonempty M := hne.to_type
  obtain ⟨a, ha⟩ := hf.surjective_circleDegreeHom hne hns x₀ (Multiplicative.ofAdd 1)
  rw [circleDegreeHom_eq_one_of_lift _ v (fun y => Circle.ext (hv y))] at ha
  exact zero_ne_one (α := ℤ) (congrArg Multiplicative.toAdd ha)

/-- A connected sheet without lift has connected complement. -/
theorem isConnected_compl (hf : IsCircleSheet f) (hl : ¬ HasLift f)
    (hc : IsConnected {x | f x = 1}) : IsConnected {x | f x = 1}ᶜ := by
  obtain ⟨e, r, hr, he, he0, hef⟩ := hf.exists_box
  have : ConnectedSpace ↥{x | f x = 1} := isConnected_iff_connectedSpace.1 hc
  have hS : ∀ p, f (e p) = 1 ↔ (p.2 : ℝ) = 0 := fun p => by
    refine ⟨fun h => ?_, fun h => eq_one_of_im_eq_zero (hf.norm_eq_one _) (hef p).1
      (by rw [(hef p).2, h, mul_zero])⟩
    simpa [h, hr.ne'] using (hef p).2.symm
  let side : Set (Ioo (-1 : ℝ) 1) → Set M := fun T => e '' (univ ×ˢ T)
  have hside : ∀ T : Set (Ioo (-1 : ℝ) 1), IsConnected T → (∀ t ∈ T, (t : ℝ) ≠ 0) →
      IsConnected (side T) ∧ side T ⊆ {x | f x = 1}ᶜ := fun T hT h0 => by
    refine ⟨(isConnected_univ.prod hT).image _ he.continuous.continuousOn, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact fun h => h0 _ hp.2 ((hS p).1 h)
  have hpos : IsConnected {t : Ioo (-1 : ℝ) 1 | 0 < (t : ℝ)} :=
    ⟨⟨⟨1 / 2, by norm_num⟩, by norm_num⟩, IsInducing.subtypeVal.isPreconnected_image.1 (by
      rw [show Subtype.val '' {t : Ioo (-1 : ℝ) 1 | 0 < (t : ℝ)} = Ioo (0 : ℝ) 1 from Set.ext
        fun t => ⟨fun ⟨u, hu, h⟩ => h ▸ ⟨hu, u.2.2⟩,
          fun h => ⟨⟨t, by linarith [h.1], h.2⟩, h.1, rfl⟩⟩]
      exact isPreconnected_Ioo)⟩
  have hneg : IsConnected {t : Ioo (-1 : ℝ) 1 | (t : ℝ) < 0} :=
    ⟨⟨⟨-(1 / 2), by norm_num⟩, by norm_num⟩, IsInducing.subtypeVal.isPreconnected_image.1 (by
      rw [show Subtype.val '' {t : Ioo (-1 : ℝ) 1 | (t : ℝ) < 0} = Ioo (-1 : ℝ) 0 from Set.ext
        fun t => ⟨fun ⟨u, hu, h⟩ => h ▸ ⟨u.2.1, hu⟩,
          fun h => ⟨⟨t, h.1, by linarith [h.2]⟩, h.2, rfl⟩⟩]
      exact isPreconnected_Ioo)⟩
  obtain ⟨hPc, hPS⟩ := hside _ hpos fun t ht => ht.ne'
  obtain ⟨hNc, hNS⟩ := hside _ hneg fun t ht => ht.ne
  refine ⟨hPc.nonempty.mono hPS, fun U V hU hV hcov hUne hVne => ?_⟩
  by_contra hd
  -- the two parts are open and disjoint
  set U' := U ∩ {x | f x = 1}ᶜ
  set V' := V ∩ {x | f x = 1}ᶜ
  have hU' : IsOpen U' := hU.inter hf.isClosed_sheet.isOpen_compl
  have hV' : IsOpen V' := hV.inter hf.isClosed_sheet.isOpen_compl
  have hdis : Disjoint U' V' := disjoint_left.2 fun x hx hx' => hd ⟨x, hx.2, hx.1, hx'.1⟩
  have hcov' : {x | f x = 1}ᶜ ⊆ U' ∪ V' := fun x hx =>
    (hcov hx).elim (fun h => .inl ⟨h, hx⟩) fun h => .inr ⟨h, hx⟩
  have hUne' : U'.Nonempty := let ⟨x, h1, h2⟩ := hUne; ⟨x, h2, h1⟩
  have hVne' : V'.Nonempty := let ⟨x, h1, h2⟩ := hVne; ⟨x, h2, h1⟩
  have hinto : ∀ {T : Set M}, IsPreconnected T → T ⊆ {x | f x = 1}ᶜ → T ⊆ U' ∨ T ⊆ V' :=
    fun hT hTS => hT.subset_or_subset hU' hV' hdis (hTS.trans hcov')
  -- the part without a side would be closed and open
  have hclopen : ∀ {A B : Set M}, IsOpen A → IsOpen B → Disjoint A B →
      {x | f x = 1}ᶜ ⊆ A ∪ B → A ⊆ {x | f x = 1}ᶜ → A.Nonempty →
      side {t | 0 < (t : ℝ)} ⊆ B → side {t | (t : ℝ) < 0} ⊆ B → False := by
    intro A B hA hB hAB hcov hAS hne hP hN
    have hclosed : IsClosed A := by
      refine isClosed_of_closure_subset fun x hx => ?_
      by_cases hxS : f x = 1
      · obtain ⟨y, hy, hyA⟩ := mem_closure_iff.1 hx _ he.isOpen_range
          ⟨(⟨x, hxS⟩, ⟨0, by simp⟩), he0 _⟩
        obtain ⟨p, rfl⟩ := hy
        exfalso
        rcases lt_trichotomy (p.2 : ℝ) 0 with h | h | h
        · exact disjoint_left.1 hAB hyA (hN ⟨p, ⟨mem_univ _, h⟩, rfl⟩)
        · exact hAS hyA ((hS p).2 h)
        · exact disjoint_left.1 hAB hyA (hP ⟨p, ⟨mem_univ _, h⟩, rfl⟩)
      · refine (hcov hxS).resolve_right fun hxB => ?_
        obtain ⟨y, hyB, hyA⟩ := mem_closure_iff.1 hx B hB hxB
        exact disjoint_left.1 hAB hyA hyB
    obtain ⟨x, hx⟩ := hc.nonempty
    exact hAS ((IsClopen.eq_univ ⟨hclosed, hA⟩ hne).symm.subset (mem_univ x)) hx
  -- the sides lie apart, so the turn has a lift
  have hlift : ∀ {A B : Set M}, IsOpen A → IsOpen B → Disjoint A B →
      {x | f x = 1}ᶜ ⊆ A ∪ B → A ⊆ {x | f x = 1}ᶜ → B ⊆ {x | f x = 1}ᶜ →
      side {t | 0 < (t : ℝ)} ⊆ A → side {t | (t : ℝ) < 0} ⊆ B → HasLift f := by
    intro A B hA hB hAB hcov hAS hBS hP hN
    classical
    let v : M → ℝ := fun x => if x ∈ A then 2 * π * sheetTurn (f x) else
      if x ∈ B then 2 * π * sheetTurn (f x) - 2 * π else 0
    have hturn : ∀ x, f x ≠ 1 → ContinuousAt (fun y => 2 * π * sheetTurn (f y)) x := fun x hx =>
      continuousAt_const.mul ((contDiffAt_sheetTurn
        (re_lt_one (hf.norm_eq_one x) hx).ne).continuousAt.comp
          hf.contMDiff.continuous.continuousAt)
    have hv : Continuous v := continuous_iff_continuousAt.2 fun x => by
      by_cases hxA : x ∈ A
      · refine (hturn x (hAS hxA)).congr ?_
        filter_upwards [hA.mem_nhds hxA] with y hy
        simp [v, hy]
      by_cases hxB : x ∈ B
      · refine ((hturn x (hBS hxB)).sub (continuousAt_const (y := 2 * π))).congr ?_
        filter_upwards [hB.mem_nhds hxB] with y hy
        simp [v, hy, disjoint_right.1 hAB hy]
      have hxS : f x = 1 := by_contra fun h => (hcov h).elim hxA hxB
      have hre : (f x).re ≠ 0 := by simp [hxS]
      have hs : ContinuousAt (fun y => 2 * π * signedTurn (f y)) x :=
        continuousAt_const.mul ((contDiffAt_signedTurn hre).continuousAt.comp
          hf.contMDiff.continuous.continuousAt)
      refine hs.congr ?_
      filter_upwards [he.isOpen_range.mem_nhds ⟨(⟨x, hxS⟩, ⟨0, by simp⟩), he0 _⟩] with y hy
      obtain ⟨p, rfl⟩ := hy
      rcases lt_trichotomy (p.2 : ℝ) 0 with h | h | h
      · have hB' := hN ⟨p, ⟨mem_univ _, h⟩, rfl⟩
        have him : (f (e p)).im < 0 := by rw [(hef p).2]; exact mul_neg_of_pos_of_neg hr h
        simp only [v, hB', disjoint_right.1 hAB hB', if_true, if_false]
        rw [sheetTurn_eq_signedTurn (hf.norm_eq_one _) (hBS hB') (hef p).1, if_pos him]
        ring
      · have h1 := (hS p).2 h
        have hnA : e p ∉ A := fun hh => hAS hh h1
        have hnB : e p ∉ B := fun hh => hBS hh h1
        simp [v, hnA, hnB, h1, signedTurn_one]
      · have hA' := hP ⟨p, ⟨mem_univ _, h⟩, rfl⟩
        have him : ¬ (f (e p)).im < 0 := by rw [(hef p).2]; nlinarith
        simp only [v, hA', if_true]
        rw [sheetTurn_eq_signedTurn (hf.norm_eq_one _) (hAS hA') (hef p).1, if_neg him, add_zero]
    refine ⟨⟨v, hv⟩, fun x => ?_⟩
    show (Circle.exp (v x) : ℂ) = f x
    by_cases hxS : f x = 1
    · simp [v, hxS, show x ∉ A from fun h => hAS h hxS, show x ∉ B from fun h => hBS h hxS]
    rcases hcov hxS with h | h
    · simp only [v, h, if_true]
      exact exp_sheetTurn (hf.norm_eq_one x) hxS
    · simp only [v, h, disjoint_right.1 hAB h, if_true, if_false]
      rw [Circle.exp_sub, Circle.exp_two_pi, div_one]
      exact exp_sheetTurn (hf.norm_eq_one x) hxS
  rcases hinto hPc.isPreconnected hPS with hP | hP <;>
    rcases hinto hNc.isPreconnected hNS with hN | hN
  · exact hclopen hV' hU' hdis.symm (by rwa [union_comm]) inter_subset_right hVne' hP hN
  · exact hl (hlift hU' hV' hdis hcov' inter_subset_right inter_subset_right hP hN)
  · exact hl (hlift hV' hU' hdis.symm (by rwa [union_comm]) inter_subset_right inter_subset_right
      hP hN)
  · exact hclopen hU' hV' hdis hcov' inter_subset_right hUne' hP hN

omit [ConnectedSpace M] in
/-- A connected sheet is a closed surface of some genus. -/
theorem exists_genus (hN : IsOrientableManifold 3 M) (hf : IsCircleSheet f)
    (hc : IsConnected {x | f x = 1}) :
    ∃ g : ℕ, IsSurfaceOfType g 0 {x | f x = 1} ∧
      HasEulerChar ↥{x | f x = 1} (2 - 2 * (g : ℤ)) := by
  have hO : IsOpen {y | 0 < (f y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hf.contMDiff.continuous)
  have hreg : ∀ x ∈ {x | f x = 1}, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f y).im) x ≠ 0 := hf.regular
  obtain ⟨-, hB⟩ := isTopologicalManifoldWithBoundary_levelPart (isCompactSide_one (M := M))
    hf.contMDiff_im hO hf.sheet_eq hf.isCompact_sheet hreg fun _ _ h => absurd h one_ne_zero
  have hor := isOrientableManifold_levelPart hN (isCompactSide_one (M := M))
    hf.contMDiff_im hO hf.sheet_eq hf.isCompact_sheet hreg (fun _ _ h => absurd h one_ne_zero)
    hc.nonempty
  have : ConnectedSpace ↥{x | f x = 1} := isConnected_iff_connectedSpace.1 hc
  have : CompactSpace ↥{x | f x = 1} := isCompact_iff_compactSpace.1 hf.isCompact_sheet
  have hint : manifoldInterior 2 ↥{x | f x = 1} = univ :=
    manifoldBoundary_eq_empty_iff.1 (hB.trans (by simp))
  obtain ⟨g, hχ, hπ⟩ := hor.exists_surfaceGroup hint
  have : IsEmpty (manifoldBoundary 2 ↥{x | f x = 1}) :=
    isEmpty_coe_sort.2 (manifoldBoundary_eq_empty_iff.2 hint)
  have : IsEmpty (ConnectedComponents (manifoldBoundary 2 ↥{x | f x = 1})) :=
    ConnectedComponents.surjective_coe.forall.2 (fun y => isEmptyElim y) |> isEmpty_iff.2
  exact ⟨g, ⟨hor, inferInstance, inferInstance, ⟨Equiv.equivOfIsEmpty _ _⟩, fun x => by
    obtain ⟨d⟩ := hπ x
    exact nonempty_abelianized_of_surfaceGroup d⟩, hχ⟩

/-- A connected sheet without lift in an irreducible manifold is no sphere. -/
theorem isEmpty_homeomorph_sphere (hirr : IsIrreducible M) (hf : IsCircleSheet f)
    (hl : ¬ HasLift f) (hc : IsConnected {x | f x = 1}) :
    IsEmpty (↥{x | f x = 1} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun h => hl ?_⟩
  obtain ⟨e⟩ := (hirr.2 _ ⟨h⟩ hf.isTwoSided).nonempty_homeomorph_closedBall
    manifoldInterior_eq_univ_of_chartedSpace (hf.isConnected_compl hl hc)
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : SimplyConnectedSpace M := e.symm.toHomotopyEquiv.simplyConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  obtain ⟨v, ⟨-, hv⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts hf.toCircle
    x₀ 0 (by rw [Circle.exp_zero, hf.toCircle_eq_one_iff.2 hx₀])
  exact ⟨v, fun x => congrArg Subtype.val (congrFun hv x)⟩

/-- In zero surgery on a knot a sheet without lift is, or is the conjugate of, one with connected
complement turned by a smooth function. -/
theorem exists_turn_eq {K : Knot} (hM : IsZeroSurgery K.1.sphereImage M) (hφ : IsCircleSheet φ)
    (hRne : {x | φ x = 1}.Nonempty) (hRns : IsConnected {x | φ x = 1}ᶜ) (hf : IsCircleSheet f)
    (hl : ¬ HasLift f) (hc : IsConnected {x | f x = 1}) :
    ∃ u : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧ IsCircleSheet (turn φ u) ∧
      {x | turn φ u x = 1} = {x | f x = 1} ∧ (Crosses φ f → Crosses φ (turn φ u)) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have := pathConnectedSpace_of_chartedSpace (M := M)
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  obtain ⟨sgn, h, hsgn, hh⟩ := hM.exists_exp_mul_eq_zpow (x₀ := x₀) hφ.toCircle hf.toCircle
    (hφ.surjective_circleDegreeHom hRne hRns x₀)
    (hf.surjective_circleDegreeHom hc.nonempty (hf.isConnected_compl hl hc) x₀)
  -- the turned map, which is the sheet or its conjugate
  obtain ⟨f', hf', heq, hset, hcr⟩ : ∃ f' : M → ℂ, IsCircleSheet f' ∧
      (∀ x, ((hf.toCircle x ^ sgn : Circle) : ℂ) = f' x) ∧
      {x | f' x = 1} = {x | f x = 1} ∧ (Crosses φ f → Crosses φ f') := by
    rcases hsgn with rfl | rfl
    · exact ⟨f, hf, fun x => by simp [coe_toCircle], rfl, id⟩
    · refine ⟨_, hf.conj, fun x => by rw [zpow_neg_one, Circle.coe_inv_eq_conj, coe_toCircle],
        Set.ext fun x => ⟨fun hx => by simpa using congrArg (starRingEnd ℂ) hx,
          fun hx => by simp [show f x = 1 from hx]⟩, fun hX x hxφ hxf => ?_⟩
      have hx : f x = 1 := by simpa using congrArg (starRingEnd ℂ) hxf
      have hd := ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
        (ContinuousLinearEquiv.neg ℝ)).hasFDerivAt.hasMFDerivAt.comp x
        ((hφ.contMDiff_im.prodMk_space hf.contMDiff_im).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [show (fun y => ((φ y).im, ((starRingEnd ℂ) (f y)).im)) =
          ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)) ∘
            fun y => ((φ y).im, (f y).im) from funext fun y => by simp, hd.mfderiv]
      intro w
      let neg₂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℝ))
      obtain ⟨v, hv⟩ := hX x hxφ hx (neg₂.symm w)
      exact ⟨v, (congrArg neg₂ hv).trans (neg₂.apply_symm_apply w)⟩
  have hh' : ∀ x, (Circle.exp (h x) : ℂ) * φ x = f' x := fun x => by
    rw [← heq, ← hh, Circle.coe_mul, coe_toCircle]
  have hexp : ∀ x, (Circle.exp (h x) : ℂ) = f' x * (starRingEnd ℂ) (φ x) := fun x => by
    rw [← hh', mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ.norm_eq_one]
    simp
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := CircleCover.contMDiff_lift h.continuous
    ((contDiff_mul.contMDiff).comp (hf'.contMDiff.prodMk_space hφ.conj.contMDiff)) hexp
  have hturn : turn φ (fun x => h x / (2 * π)) = f' := funext fun x => by
    rw [turn, mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_comm, hh']
  refine ⟨fun x => h x / (2 * π), ?_, ?_⟩
  · exact (contDiff_id.div_const (2 * π)).contMDiff.comp hs
  · rw [hturn]
    exact ⟨hf', hset, hcr⟩

omit [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A closed part of a sheet whose rest is closed is the level one of a sheet, and so is the rest,
and the two lifts would give one of the whole. -/
theorem exists_split (hf : IsCircleSheet f) {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) (hu : A ∪ B = {x | f x = 1}) :
    ∃ fA fB : M → ℂ, IsCircleSheet fA ∧ IsCircleSheet fB ∧ {x | fA x = 1} = A ∧
      {x | fB x = 1} = B ∧ (HasLift fA → HasLift fB → HasLift f) ∧
      ∀ φ : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ → Crosses φ f → Crosses φ fA ∧ Crosses φ fB := by
  classical
  have hAS : ∀ x ∈ A, f x = 1 := fun x hx => hu.subset (Or.inl hx)
  have hBS : ∀ x ∈ B, f x = 1 := fun x hx => hu.subset (Or.inr hx)
  obtain ⟨O, hO, hAO, hOcl⟩ := normal_exists_closure_subset hA
    ((isOpen_lt continuous_const (Complex.continuous_re.comp hf.contMDiff.continuous)).inter
      hB.isOpen_compl)
    fun x hx => ⟨show 0 < (f x).re by simp [hAS x hx], disjoint_left.1 hd hx⟩
  obtain ⟨O', hO', hAO', hO'cl⟩ := normal_exists_closure_subset hA hO hAO
  have hre : ∀ x ∈ O, 0 < (f x).re := fun x hx => (hOcl (subset_closure hx)).1
  let s : M → ℝ := fun x => signedTurn (f x)
  have hs : ∀ x, 0 < (f x).re → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ s x := fun x hx =>
    (contDiffAt_signedTurn hx.ne').contMDiffAt.comp x (hf.contMDiff x)
  have hs0 : ∀ x ∈ O, s x = 0 ↔ x ∈ A := fun x hx => by
    refine ⟨fun h => ?_, fun h => by simp [s, hAS x h, signedTurn_one]⟩
    have h1 : f x = 1 := by
      rw [← exp_signedTurn (hf.norm_eq_one x) (hre x hx), show signedTurn (f x) = 0 from h]
      simp
    exact (hu.symm.subset h1).resolve_right (hOcl (subset_closure hx)).2
  -- away from the part the turn is not small
  obtain ⟨c, hc0, hc⟩ : ∃ c > (0 : ℝ), ∀ x ∈ O \ O', 1 ≤ |c * s x| := by
    rcases (closure O \ O').eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx =>
        absurd ⟨subset_closure hx.1, hx.2⟩ (eq_empty_iff_forall_notMem.1 h x)⟩
    obtain ⟨x₀, hx₀, hmin⟩ := (isClosed_closure.sdiff hO').isCompact.exists_isMinOn h
      (f := fun x => |s x|) fun x hx =>
        ((hs x (hOcl hx.1).1).continuousAt.abs).continuousWithinAt
    have hpos : s x₀ ≠ 0 := fun h0 => by
      have h1 : f x₀ = 1 := by
        rw [← exp_signedTurn (hf.norm_eq_one x₀) (hOcl hx₀.1).1,
          show signedTurn (f x₀) = 0 from h0]
        simp
      exact hx₀.2 (hAO' ((hu.symm.subset h1).resolve_right (hOcl hx₀.1).2))
    refine ⟨|s x₀|⁻¹, inv_pos.2 (abs_pos.2 hpos), fun x hx => ?_⟩
    rw [abs_mul, abs_of_pos (inv_pos.2 (abs_pos.2 hpos)),
      ← inv_mul_cancel₀ (abs_ne_zero.2 hpos)]
    exact mul_le_mul_of_nonneg_left (hmin ⟨subset_closure hx.1, hx.2⟩) (by positivity)
  let G : M → ℝ := fun x => stepProfile (c * s x)
  let fA : M → ℂ := fun x => if x ∈ O then (Circle.exp (2 * π * G x) : ℂ) else -1
  have hGm : ∀ x, 0 < (f x).re → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ G x := fun x hx =>
    ((contDiff_stepProfile.comp (contDiff_const.mul contDiff_id)).contDiffAt).contMDiffAt.comp x
      (hs x hx)
  have hexp : ContDiff ℝ ∞ fun t : ℝ => (Circle.exp (2 * π * t) : ℂ) := by
    simp only [Circle.coe_exp]
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  have hout : ∀ x, x ∉ closure O' → fA x = -1 := fun x hx => by
    by_cases hxO : x ∈ O
    · have h1 := hc x ⟨hxO, fun h => hx (subset_closure h)⟩
      simp only [fA, hxO, if_true, G, stepProfile_of_one_le h1]
      generalize c * s x = t at h1 ⊢
      have ht : t ≠ 0 := fun h0 => by norm_num [h0] at h1
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h] at h1 ⊢
        rw [show 2 * π * (t / (2 * t)) = π by field_simp]
        simp [Circle.coe_exp]
      · rw [abs_of_neg h, show 2 * π * (t / (2 * -t)) = -π by field_simp]
        simp [Circle.coe_exp]
    · simp [fA, hxO]
  have hAone : ∀ x, fA x = 1 ↔ x ∈ A := fun x => by
    by_cases hxO : x ∈ O
    · simp only [fA, hxO, if_true, Circle.coe_eq_one]
      refine ⟨fun h => (hs0 x hxO).1 ?_, fun h => by
        simp [G, (hs0 x hxO).2 h, stepProfile_eq_zero_iff.2 rfl]⟩
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h
      have hG : G x = k := mul_left_cancel₀ two_pi_pos.ne' (by linear_combination hk)
      have hb := abs_le.1 (abs_stepProfile_le (c * s x))
      have hk0 : k = 0 := by
        have h1 : (k : ℝ) < 1 := by linarith [show G x = stepProfile (c * s x) from rfl]
        have h2 : (-1 : ℝ) < k := by linarith [show G x = stepProfile (c * s x) from rfl]
        norm_cast at h1 h2
        omega
      rw [hk0, Int.cast_zero] at hG
      simpa [hc0.ne'] using stepProfile_eq_zero_iff.1 hG
    · have : x ∉ A := fun h => hxO (hAO h)
      norm_num [fA, hxO, this]
  have hAsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fA := fun x => by
    by_cases hxO : x ∈ O
    · refine (hexp.contDiffAt.contMDiffAt.comp x (hGm x (hre x hxO))).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hxO] with y hy
      simp [fA, hy]
    · refine (contMDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (fun h => hxO (hO'cl h))] with y hy
      exact hout y hy
  have hAnorm : ∀ x, ‖fA x‖ = 1 := fun x => by
    by_cases hxO : x ∈ O
    · rw [show fA x = _ from if_pos hxO]
      exact Circle.norm_coe _
    · simp [fA, hxO]
  -- near the part the imaginary part is a function of that of `f`
  let ψ : ℝ → ℝ := fun y => Real.sin (2 * π * stepProfile (c * (arcsin y / (2 * π))))
  have hψd : HasDerivAt ψ (c / 2) 0 := by
    have h1 : HasDerivAt (fun y => c * (arcsin y / (2 * π))) (c * (1 / (2 * π))) 0 := by
      simpa using ((hasDerivAt_arcsin (by norm_num) (by norm_num)).div_const (2 * π)).const_mul c
        (x := (0 : ℝ))
    have h2 := (HasDerivAt.comp (h₂ := stepProfile) (0 : ℝ)
      (by simpa using hasDerivAt_stepProfile_zero) h1).const_mul (2 * π)
    refine h2.sin.congr_deriv ?_
    have hπ := pi_ne_zero
    simp [stepProfile_eq_zero_iff.2 rfl]
    field_simp
  have hψ : ∀ x ∈ O, (fA x).im = ψ (f x).im := fun x hx => by
    simp only [fA, hx, if_true, G, s, ψ, signedTurn_eq_arcsin (hf.norm_eq_one x) (hre x hx),
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hAreg : ∀ x ∈ A, ∀ {g : M → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y, (fA y).im)) x =
        ((ContinuousLinearMap.id ℝ ℝ).prodMap
          (ContinuousLinearMap.toSpanSingleton ℝ (c / 2))).comp
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y, (f y).im)) x) := fun x hx g hg => by
    have heq : (fun y => (g y, (fA y).im)) =ᶠ[𝓝 x]
        (fun p : ℝ × ℝ => (p.1, ψ p.2)) ∘ fun y => (g y, (f y).im) := by
      filter_upwards [hO.mem_nhds (hAO hx)] with y hy
      simp [hψ y hy]
    have hp : HasFDerivAt (fun p : ℝ × ℝ => (p.1, ψ p.2))
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.toSpanSingleton ℝ (c / 2)))
        (g x, (f x).im) :=
      HasFDerivAt.prodMap (f := id) (g x, (f x).im) (hasFDerivAt_id _) (by
        simpa [hAS x hx] using hψd.hasFDerivAt)
    rw [heq.mfderiv_eq]
    exact (hp.hasMFDerivAt.comp x
      (hg.prodMk_space (hf.contMDiff_im.mdifferentiableAt (by simp))).hasMFDerivAt).mfderiv
  have hAsheet : IsCircleSheet fA := ⟨hAsm, hAnorm, fun x hx h0 => by
    have hxA := (hAone x).1 hx
    have heq : (fun y => (fA y).im) =ᶠ[𝓝 x] ψ ∘ fun y => (f y).im := by
      filter_upwards [hO.mem_nhds (hAO hxA)] with y hy
      exact hψ y hy
    have hψ' : HasFDerivAt ψ (ContinuousLinearMap.toSpanSingleton ℝ (c / 2)) (f x).im := by
      simpa [hAS x hxA] using hψd.hasFDerivAt
    rw [heq.mfderiv_eq, (hψ'.hasMFDerivAt.comp x
      (hf.contMDiff_im.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv] at h0
    refine hf.regular x (hAS x hxA) (ContinuousLinearMap.ext fun v => ?_)
    have h1 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f y).im) x v) * (c / 2) = 0 :=
      DFunLike.congr_fun h0 v
    exact (mul_eq_zero.1 h1).resolve_right (by positivity)⟩
  let fB : M → ℂ := fun x => -(f x * (starRingEnd ℂ) (fA x))
  have hBeq : ∀ x, x ∉ closure O' → fB x = f x := fun x hx => by simp [fB, hout x hx]
  have hBnear : ∀ x ∈ B, x ∉ closure O' := fun x hx h =>
    (hOcl (subset_closure (hO'cl h))).2 hx
  have hBone : ∀ x, fB x = 1 ↔ x ∈ B := fun x => by
    refine ⟨fun h => ?_, fun h => by rw [hBeq x (hBnear x h), hBS x h]⟩
    by_cases hxO : x ∈ O
    · exfalso
      have hx1 : fB x = (Circle.exp (2 * π * (s x - G x + 1 / 2)) : ℂ) := by
        rw [mul_add, mul_sub, Circle.exp_add, Circle.exp_sub, Circle.coe_mul, Circle.coe_div,
          show (Circle.exp (2 * π * s x) : ℂ) = f x from
            exp_signedTurn (hf.norm_eq_one x) (hre x hxO),
          show 2 * π * (1 / 2) = π by ring]
        rw [show (Circle.exp π : ℂ) = -1 by simp [Circle.coe_exp]]
        simp only [fB, fA, hxO, if_true, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
        ring
      rw [hx1, Circle.coe_eq_one, Circle.exp_eq_one] at h
      obtain ⟨k, hk⟩ := h
      have hk' : s x - G x + 1 / 2 = k := mul_left_cancel₀ two_pi_pos.ne' (by linear_combination hk)
      have hb := abs_le.1 (abs_stepProfile_le (c * s x))
      have hs4 := signedTurn_mem_Ioo (f x)
      have h01 : (0 : ℝ) < k ∧ (k : ℝ) < 1 := by
        rw [← hk']
        rcases lt_trichotomy (s x) 0 with h | h | h
        · have : ¬ 0 < G x := fun hh =>
            (mul_neg_of_pos_of_neg hc0 h).not_gt (stepProfile_pos_iff.1 hh)
          constructor <;> linarith [hs4.1, hb.1, show G x = stepProfile (c * s x) from rfl]
        · simp [G, h, stepProfile_eq_zero_iff.2 rfl]
          norm_num
        · have : 0 < G x := stepProfile_pos_iff.2 (mul_pos hc0 h)
          constructor <;> linarith [hs4.2, hb.2, show G x = stepProfile (c * s x) from rfl]
      obtain ⟨h2, h3⟩ := h01
      norm_cast at h2 h3
      omega
    · rw [hBeq x fun h' => hxO (hO'cl h')] at h
      exact (hu.symm.subset h).resolve_left fun hA => hxO (hAO hA)
  have hBev : ∀ x ∈ B, fB =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (hBnear x hx)] with y hy
    exact hBeq y hy
  have hBsheet : IsCircleSheet fB := by
    refine ⟨(contDiff_fst.mul contDiff_snd).neg.contMDiff.comp (hf.contMDiff.prodMk_space
      (Complex.conjCLE.toContinuousLinearMap.contDiff.contMDiff.comp hAsm)),
      fun x => by simp [fB, hAnorm, hf.norm_eq_one], fun x hx h0 => ?_⟩
    have hxB := (hBone x).1 hx
    exact hf.regular x (hBS x hxB)
      ((((hBev x hxB).fun_comp Complex.im).mfderiv_eq).symm.trans h0)
  refine ⟨fA, fB, hAsheet, hBsheet, Set.ext hAone, Set.ext hBone, ?_, fun φ hφ hX => ?_⟩
  · rintro ⟨v, hv⟩ ⟨w, hw⟩
    refine ⟨⟨fun x => v x + w x + π, by fun_prop⟩, fun x => ?_⟩
    show (Circle.exp (v x + w x + π) : ℂ) = f x
    rw [Circle.exp_add, Circle.exp_add, Circle.coe_mul, Circle.coe_mul, hv, hw]
    have h1 : fA x * (starRingEnd ℂ) (fA x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hAnorm]
      simp
    simp only [fB, Circle.coe_exp, Complex.exp_pi_mul_I]
    linear_combination (f x) * h1
  · refine ⟨fun x hxφ hxA => ?_, fun x hxφ hxB => ?_⟩
    · have hxA' := (hAone x).1 hxA
      rw [hAreg x hxA' (g := fun y => (φ y).im)
        ((Complex.imCLM.contDiff.contMDiff.comp hφ).mdifferentiableAt (by simp))]
      refine Surjective.comp (g := (ContinuousLinearMap.id ℝ ℝ).prodMap
        (ContinuousLinearMap.toSpanSingleton ℝ (c / 2))) (fun w => ?_) (hX x hxφ (hAS x hxA'))
      exact ⟨(w.1, w.2 / (c / 2)), Prod.ext rfl (div_mul_cancel₀ _ (by positivity))⟩
    · have hxB' := (hBone x).1 hxB
      have he : (fun y => ((φ y).im, (fB y).im)) =ᶠ[𝓝 x] fun y => ((φ y).im, (f y).im) :=
        (hBev x hxB').mono fun y hy => show ((φ y).im, (fB y).im) = ((φ y).im, (f y).im) by rw [hy]
      rw [he.mfderiv_eq]
      exact hX x hxφ (hBS x hxB')

omit [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A part of a sheet without lift carries a sheet without lift. -/
theorem exists_sheet_of_clopen (hf : IsCircleSheet f) (hl : ¬ HasLift f) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) (hu : A ∪ B = {x | f x = 1}) :
    ∃ f' : M → ℂ, IsCircleSheet f' ∧ ¬ HasLift f' ∧
      ({x | f' x = 1} = A ∨ {x | f' x = 1} = B) ∧ ∀ φ : M → ℂ,
        ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ → Crosses φ f → Crosses φ f' := by
  obtain ⟨fA, fB, hfA, hfB, hsA, hsB, hlift, hcr⟩ := hf.exists_split hA hB hd hu
  by_cases h : HasLift fA
  · exact ⟨fB, hfB, fun h' => hl (hlift h h'), .inr hsB, fun φ hφ hX => (hcr φ hφ hX).2⟩
  · exact ⟨fA, hfA, h, .inl hsA, fun φ hφ hX => (hcr φ hφ hX).1⟩

end IsCircleSheet

end Canon.Sutured

end
