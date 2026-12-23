/-
The banded loop of the annulus with a stick to a univalent vertex.
-/
import Canon.Lemmas.Skein.RingGraph
import Canon.Skein.StripGraph

/-!
# A loop with a stick

A strip goes radially outwards from the right half ring of the annulus, narrowing as it goes, to
a triangular disc at its tip.  With the two half rings this is a banded graph with a loop, a
trivalent vertex and a univalent one, onto which the annulus retracts.

## Main results

* `Skein.StickGraph.graph`: the banded graph.
* `Skein.StickGraph.isDeformationRetract_support`: the annulus retracts by deformation onto it.
-/

open scoped Manifold ContDiff
open Set Skein.RingGraph

noncomputable section

namespace Skein.StickGraph

/-- The stick in the parameters of the right half ring: at `(t, s)` the angle `1/2 + s (2 - t)/16`
and the radial parameter `1 + t`. -/
def stickParam (q : ℝ × ℝ) : ℝ × ℝ := (1 / 2 + q.2 * (2 - q.1) / 16, 1 + q.1)

/-- The stick in the annulus. -/
def stick (q : ℝ × ℝ) : region := half true (stickParam q)

/-- The triangle at the tip of the stick, in the parameters of the right half ring. -/
def tipSet : Set (EuclideanSpace ℝ (Fin 2)) := {x | 2 ≤ x 1 ∧ x 1 + 16 * |x 0 - 1 / 2| ≤ 3}

/-- The disc at the tip of the stick. -/
def tip : Set region := (fun x => half true (x 0, x 1)) '' tipSet

/-- The rectangle of the parameters of a strip. -/
abbrev rect : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1

/-- The first parameter of a point of the stick is between `3/8` and `5/8`. -/
theorem stickParam_mem {q : ℝ × ℝ} (hq : q ∈ rect) :
    (stickParam q).1 ∈ Icc (3 / 8 : ℝ) (5 / 8) ∧ (stickParam q).2 ∈ Icc (1 : ℝ) 2 ∧
      (stickParam q).2 + 16 * |(stickParam q).1 - 1 / 2| ≤ 3 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hq
  have ha : |q.2 * (2 - q.1) / 16| ≤ (2 - q.1) / 16 := by
    rw [abs_le]; constructor <;> nlinarith
  simp only [stickParam, mem_Icc, add_sub_cancel_left]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith [abs_le.1 ha |>.1, abs_le.1 ha |>.2]

/-- The first parameter of a point of the tip is between `7/16` and `9/16`. -/
theorem tipSet_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ tipSet) :
    x 0 ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
  obtain ⟨h₁, h₂⟩ := hx
  constructor <;> linarith [abs_le.1 (show |x 0 - 1 / 2| ≤ 1 / 8 by linarith) |>.1,
    abs_le.1 (show |x 0 - 1 / 2| ≤ 1 / 8 by linarith) |>.2]

/-- The parameters are determined by the point. -/
theorem param_eq {b b' : Bool} {q q' : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1)
    (hq' : q'.1 ∈ Icc (0 : ℝ) 1) (h : half b q = half b' q') : q = q' :=
  (half_eq_half hq hq' h).1

/-- The interval of angles of the stick lies in that of a half ring. -/
theorem mem_unit {t : ℝ} (ht : t ∈ Icc (3 / 8 : ℝ) (5 / 8)) : t ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The stick is smooth. -/
theorem contMDiff_stick : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ stick :=
  (contMDiff_half true).comp
    (show ContDiff ℝ ∞ stickParam by unfold stickParam; fun_prop).contMDiff

/-- The stick is immersed. -/
theorem mfderivWithin_stick_injective :
    ∀ q ∈ rect, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) stick rect q) := by
  intro q hq
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) rect q :=
    ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num)) q hq).uniqueMDiffWithinAt
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) stick q :=
    (contMDiff_stick q).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : region → _) (stick q) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  rw [mfderivWithin_eq_mfderiv hu hd]
  refine Function.Injective.of_comp (f := mfderiv (𝓡 2) (𝓡 2) (Subtype.val : region → _) _) ?_
  rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp q hval hd]
  show Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (halfPlane true ∘ stickParam) q)
  rw [mfderiv_eq_fderiv]
  have hp : HasFDerivAt stickParam
      ((((2 - q.1) / 16) • ContinuousLinearMap.snd ℝ ℝ ℝ -
        (q.2 / 16) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
    refine HasFDerivAt.prodMk ?_ (hasFDerivAt_fst.const_add 1)
    convert! (((hasFDerivAt_snd (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul
      ((hasFDerivAt_fst (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_sub 2)).mul_const
        (1 / 16)).const_add (1 / 2) using 1
    · ext p; simp [div_eq_mul_inv]
    · ext <;> simp <;> ring
  rw [fderiv_comp q ((contMDiff_halfPlane true).contDiff.differentiable (by simp) _)
    hp.differentiableAt, hp.fderiv]
  refine (fderiv_halfPlane_injective true (stickParam q)).comp ?_
  intro (u : ℝ × ℝ) (v : ℝ × ℝ) huv
  have h₁ : (2 - q.1) / 16 * u.2 - q.2 / 16 * u.1 = (2 - q.1) / 16 * v.2 - q.2 / 16 * v.1 :=
    congrArg Prod.fst huv
  have h₂ : u.1 = v.1 := congrArg Prod.snd huv
  rw [h₂] at h₁
  exact Prod.ext h₂ (mul_left_cancel₀ (show (2 - q.1) / 16 ≠ 0 by linarith [hq.1.2]) (by linarith))

/-- The parameters of the stick are determined by the point. -/
theorem stick_injOn {q q' : ℝ × ℝ} (hq : q ∈ rect) (hq' : q' ∈ rect) (h : stick q = stick q') :
    q = q' := by
  have h' := param_eq (mem_unit (stickParam_mem hq).1) (mem_unit (stickParam_mem hq').1) h
  simp only [stickParam, Prod.mk.injEq, add_right_inj] at h'
  refine Prod.ext h'.2 ?_
  have h1 := h'.1
  rw [h'.2] at h1
  exact mul_right_cancel₀ (show 2 - q'.1 ≠ 0 by linarith [hq'.1.2]) (by linarith)

/-- The tip is a closed disc. -/
theorem tip_homeomorph :
    Nonempty (tip ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 := PiLp.continuous_apply 2 _ 1
  have hsub : tipSet ⊆ LadderGraph.box (3 / 8) (5 / 8) 2 3 := fun x hx =>
    ⟨tipSet_mem hx, hx.1, by linarith [hx.2, abs_nonneg (x 0 - 1 / 2)]⟩
  have hclosed : IsClosed tipSet :=
    (isClosed_le continuous_const hc1).inter
      (isClosed_le (hc1.add (continuous_const.mul (hc0.sub continuous_const).abs)) continuous_const)
  have hcomp : IsCompact tipSet :=
    (LadderGraph.isCompact_box _ _ _ _).of_isClosed_subset hclosed hsub
  have hconv : Convex ℝ tipSet := by
    intro x hx y hy a b ha hb hab
    simp only [tipSet, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨by nlinarith, ?_⟩
    have h := abs_add_le (a * (x 0 - 1 / 2)) (b * (y 0 - 1 / 2))
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h
    rw [show a * x 0 + b * y 0 - 1 / 2 = a * (x 0 - 1 / 2) + b * (y 0 - 1 / 2) by
      linear_combination (1 / 2 : ℝ) * hab]
    nlinarith
  have hint : (interior tipSet).Nonempty := by
    refine ⟨!₂[1 / 2, 9 / 4], mem_interior.2
      ⟨{x | 2 < x 1 ∧ x 1 + 16 * |x 0 - 1 / 2| < 3}, fun x hx => ⟨hx.1.le, hx.2.le⟩,
        (isOpen_lt continuous_const hc1).inter (isOpen_lt (hc1.add (continuous_const.mul
          (hc0.sub continuous_const).abs)) continuous_const), ?_⟩⟩
    norm_num
  obtain ⟨e, -, hcl, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint hcomp.isBounded
  rw [hclosed.closure_eq] at hcl
  have : CompactSpace tipSet := isCompact_iff_compactSpace.1 hcomp
  have hinj : InjOn (fun x : EuclideanSpace ℝ (Fin 2) => half true (x 0, x 1)) tipSet :=
    fun x hx y hy h => by
      obtain ⟨h₀, h₁⟩ := Prod.mk.inj (param_eq (mem_unit (tipSet_mem hx))
        (mem_unit (tipSet_mem hy)) h)
      ext i; fin_cases i <;> assumption
  let f : tipSet ≃ₜ tip := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn _ _ hinj)
    ((((contMDiff_half true).continuous.comp (hc0.prodMk hc1)).comp
      continuous_subtype_val).subtype_mk _)
  exact ⟨f.symm.trans ((e.image _).trans (Homeomorph.setCongr hcl))⟩

/-- The ends of the loop and of the stick. -/
def ends : Fin 2 → Bool → Fin 2
  | 0, _ => 0
  | 1, b => if b then 1 else 0

/-- The discs: the right half ring and the tip. -/
def disc : Fin 2 → Set region
  | 0 => half true '' rect
  | 1 => tip

/-- The strips: the left half ring and the stick. -/
def strip : Fin 2 → ℝ × ℝ → region
  | 0 => half false
  | 1 => stick

/-- The left half ring and the stick are apart. -/
theorem half_ne_stick {q q' : ℝ × ℝ} (hq : q ∈ rect) (hq' : q' ∈ rect) :
    half false q ≠ stick q' := fun h => by
  have hp := stickParam_mem hq'
  obtain ⟨-, he⟩ := half_eq_half hq.1 (mem_unit hp.1) h
  have hq1 : q.1 = (stickParam q').1 :=
    congrArg Prod.fst (param_eq hq.1 (mem_unit hp.1) h)
  rcases he (by simp) with h0 | h0 <;> linarith [hp.1.1, hp.1.2]

/-- The stick meets the right half ring in its beginning. -/
theorem stick_inter_half : stick '' rect ∩ half true '' rect =
    {x | ∃ s ∈ Icc (-1 : ℝ) 1, stick (0, s) = x} := by
  ext x
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, q', hq', h⟩
    have he := param_eq hq'.1 (mem_unit (stickParam_mem hq).1) h
    have : q.1 = 0 := le_antisymm (by
      have := congrArg Prod.snd he
      simp only [stickParam] at this
      linarith [hq'.2.2]) hq.1.1
    exact ⟨q.2, hq.2, by rw [← this]⟩
  · rintro ⟨s, hs, rfl⟩
    have hq : ((0 : ℝ), s) ∈ rect := ⟨by norm_num, hs⟩
    refine ⟨mem_image_of_mem _ hq, stickParam (0, s), ⟨mem_unit (stickParam_mem hq).1, ?_⟩, rfl⟩
    simp [stickParam]

/-- The stick meets the tip in its end. -/
theorem stick_inter_tip : stick '' rect ∩ tip =
    {x | ∃ s ∈ Icc (-1 : ℝ) 1, stick (1, s) = x} := by
  ext x
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, y, hy, h⟩
    have he := param_eq (q := (y 0, y 1)) (mem_unit (tipSet_mem hy))
      (mem_unit (stickParam_mem hq).1) h
    have : q.1 = 1 := le_antisymm hq.1.2 (by
      have := congrArg Prod.snd he
      simp only [stickParam] at this
      linarith [hy.1])
    exact ⟨q.2, hq.2, by rw [← this]⟩
  · rintro ⟨s, hs, rfl⟩
    have hq : ((1 : ℝ), s) ∈ rect := ⟨by norm_num, hs⟩
    refine ⟨mem_image_of_mem _ hq, !₂[(stickParam (1, s)).1, (stickParam (1, s)).2],
      ⟨?_, ?_⟩, ?_⟩
    · norm_num [stickParam]
    · simpa using (stickParam_mem hq).2.2
    · simp [stick]

/-- The loop with a stick: the vertex `0` is trivalent and the vertex `1` univalent. -/
def graph : StripGraph region 2 2 where
  ends := ends
  disc := disc
  strip := strip
  valence_le := by decide
  disc_homeomorph v := by
    fin_cases v
    · exact nonempty_homeomorph_image_half true
    · exact tip_homeomorph
  disjoint_disc v w h := by
    have key : Disjoint (half true '' rect) tip := by
      refine disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ ⟨y, hy, he⟩
      have := congrArg Prod.snd (param_eq (q := (y 0, y 1)) (mem_unit (tipSet_mem hy)) hq.1 he)
      dsimp at this
      linarith [hy.1, hq.2.2]
    fin_cases v <;> fin_cases w <;>
      first | exact absurd rfl h | exact key | exact key.symm
  contMDiffOn_strip e := by
    fin_cases e
    · exact (contMDiff_half false).contMDiffOn
    · exact contMDiff_stick.contMDiffOn
  mfderivWithin_strip_injective e := by
    fin_cases e
    · exact mfderivWithin_half_injective false
    · exact mfderivWithin_stick_injective
  strip_injective e e' q hq q' hq' h := by
    fin_cases e <;> fin_cases e'
    · exact ⟨rfl, param_eq hq.1 hq'.1 h⟩
    · exact absurd h (half_ne_stick hq hq')
    · exact absurd h.symm (half_ne_stick hq' hq)
    · exact ⟨rfl, stick_injOn hq hq' h⟩
  strip_inter_disc e v := by
    fin_cases e <;> fin_cases v
    · refine image_half_inter.trans ?_
      simp [ends, strip]
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨q, hq, rfl⟩, y, hy, he⟩
        have he' : half true (y 0, y 1) = half false q := he
        have := congrArg Prod.snd (param_eq (mem_unit (tipSet_mem hy)) hq.1 he')
        dsimp at this
        linarith [hy.1, hq.2.2]
      · rintro x ⟨b, hb, -⟩
        simp [ends] at hb
    · refine stick_inter_half.trans ?_
      simp [ends, strip]
    · refine stick_inter_tip.trans ?_
      simp [ends, strip]

/-- How far the graph reaches outwards over a point of the annulus, in the radial parameter
beyond the ring: nothing away from the stick, and up to `2` over its middle. -/
def reach (x : region) : ℝ :=
  max 0 (min (2 - 16 * |Real.arccos (x.1 1 / ‖x.1‖) / Real.pi - 1 / 2|) (4 * x.1 0 / ‖x.1‖))

/-- The reach over a point given by parameters of the stick or the tip. -/
theorem reach_half {τ σ : ℝ} (hτ : τ ∈ Icc (3 / 8 : ℝ) (5 / 8)) :
    reach (half true (τ, σ)) = 2 - 16 * |τ - 1 / 2| := by
  have hπ := Real.pi_pos
  have hr : radius σ ≠ 0 := (zero_lt_one.trans (radius_mem_Ioo σ).1).ne'
  have hsin : 1 / 2 ≤ Real.sin (Real.pi * τ) := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs, ← Real.cos_pi_div_three]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_le]
    constructor <;> nlinarith [hτ.1, hτ.2]
  have ha : |τ - 1 / 2| ≤ 1 / 8 := abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  show max 0 (min (2 - 16 * |Real.arccos (halfPlane true (τ, σ) 1 / ‖halfPlane true (τ, σ)‖) /
    Real.pi - 1 / 2|) (4 * halfPlane true (τ, σ) 0 / ‖halfPlane true (τ, σ)‖)) = _
  rw [norm_halfPlane, halfPlane_apply_zero, halfPlane_apply_one, mul_div_cancel_left₀ _ hr,
    Real.arccos_cos (mul_nonneg hπ.le (by linarith [hτ.1])) (by nlinarith [hτ.2]),
    mul_div_cancel_left₀ _ hπ.ne', show sign true = 1 from rfl, one_mul,
    mul_div_assoc, mul_div_cancel_left₀ _ hr, min_eq_left (by linarith [abs_nonneg (τ - 1 / 2)]),
    max_eq_right (by linarith)]

/-- The graph consists of the points between the radius `3/2` and the reach. -/
theorem support_graph : graph.support =
    {x : region | ‖x.1‖ ∈ Icc (3 / 2 : ℝ) (radius (1 + reach x))} := by
  have hr0 : ∀ x, 0 ≤ reach x := fun x => le_max_left _ _
  have h52 : radius 1 = 5 / 2 := by
    rw [radius, Real.arctan_one]; field_simp; ring
  have hring : ∀ x : region, ‖x.1‖ ∈ Icc (3 / 2 : ℝ) (5 / 2) →
      ‖x.1‖ ∈ Icc (3 / 2 : ℝ) (radius (1 + reach x)) := fun x hx =>
    ⟨hx.1, hx.2.trans (h52 ▸ radius_strictMono.monotone (by linarith [hr0 x]))⟩
  have htab : ∀ τ σ : ℝ, τ ∈ Icc (3 / 8 : ℝ) (5 / 8) → 1 ≤ σ → σ + 16 * |τ - 1 / 2| ≤ 3 →
      ‖(half true (τ, σ)).1‖ ∈ Icc (3 / 2 : ℝ) (radius (1 + reach (half true (τ, σ)))) := by
    intro τ σ hτ hσ h
    rw [reach_half hτ, show ‖(half true (τ, σ)).1‖ = radius σ from norm_halfPlane true (τ, σ)]
    exact ⟨by linarith [h52 ▸ radius_strictMono.monotone hσ],
      radius_strictMono.monotone (by linarith)⟩
  ext x
  constructor
  · rintro (h | h)
    · obtain ⟨v, hv⟩ := mem_iUnion.1 h
      fin_cases v
      · exact hring x (image_union.subset (Or.inl hv))
      · obtain ⟨y, hy, rfl⟩ := hv
        exact htab _ _ (tipSet_mem hy) (by linarith [hy.1]) hy.2
    · obtain ⟨e, he⟩ := mem_iUnion.1 h
      fin_cases e
      · exact hring x (image_union.subset (Or.inr he))
      · obtain ⟨q, hq, rfl⟩ := he
        exact htab _ _ (stickParam_mem hq).1 (stickParam_mem hq).2.1.1 (stickParam_mem hq).2.2
  · rintro ⟨hlo, hhi⟩
    by_cases hx : ‖x.1‖ ≤ 5 / 2
    · rcases image_union.superset (show x ∈ {x : region | ‖x.1‖ ∈ Icc (3 / 2 : ℝ) (5 / 2)} from
        ⟨hlo, hx⟩) with h | h
      · exact Or.inl (mem_iUnion.2 ⟨0, h⟩)
      · exact Or.inr (mem_iUnion.2 ⟨0, h⟩)
    push Not at hx
    have hπ := Real.pi_pos
    have hpos : 0 < ‖x.1‖ := zero_lt_one.trans x.2.1
    have hreach : 0 < reach x := by
      rcases (hr0 x).eq_or_lt with h | h
      · rw [← h, add_zero, h52] at hhi; linarith
      · exact h
    obtain ⟨hang, hright⟩ := lt_min_iff.1 ((lt_max_iff.1 hreach).resolve_left (lt_irrefl 0))
    have h0 : 0 ≤ x.1 0 := by
      have := (div_pos_iff.1 hright).resolve_right (fun h => hpos.le.not_gt h.2)
      linarith [this.1]
    set σ := Real.tan (Real.pi / 2 * (‖x.1‖ - 2)) with hσdef
    have hrad : radius σ = ‖x.1‖ := by
      rw [radius, hσdef, Real.arctan_tan (by nlinarith) (by nlinarith [x.2.2])]
      field_simp; ring
    set τ := Real.arccos (x.1 1 / ‖x.1‖) / Real.pi with hτdef
    have hτ : τ ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
      constructor <;> linarith [abs_le.1 (show |τ - 1 / 2| ≤ 1 / 8 by linarith) |>.1,
        abs_le.1 (show |τ - 1 / 2| ≤ 1 / 8 by linarith) |>.2]
    have hsum : (x.1 0) ^ 2 + (x.1 1) ^ 2 = ‖x.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    have hc : -1 ≤ x.1 1 / ‖x.1‖ ∧ x.1 1 / ‖x.1‖ ≤ 1 := by
      constructor
      · rw [le_div_iff₀ hpos]; nlinarith [sq_nonneg (x.1 0)]
      · rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg (x.1 0)]
    have hxeq : half true (τ, σ) = x := by
      apply Subtype.ext
      show halfPlane true (τ, σ) = x.1
      have hπτ : Real.pi * τ = Real.arccos (x.1 1 / ‖x.1‖) := mul_div_cancel₀ _ hπ.ne'
      ext i
      fin_cases i
      · show halfPlane true (τ, σ) 0 = x.1 0
        rw [halfPlane_apply_zero, hrad, show sign true = 1 from rfl, one_mul, hπτ, Real.sin_arccos]
        rw [show 1 - (x.1 1 / ‖x.1‖) ^ 2 = (x.1 0 / ‖x.1‖) ^ 2 by field_simp; linarith,
          Real.sqrt_sq (div_nonneg h0 hpos.le), mul_div_cancel₀ _ hpos.ne']
      · show halfPlane true (τ, σ) 1 = x.1 1
        rw [halfPlane_apply_one, hrad, hπτ, Real.cos_arccos hc.1 hc.2, mul_div_cancel₀ _ hpos.ne']
    have hσ1 : 1 ≤ σ := radius_strictMono.le_iff_le.1 (by rw [hrad, h52]; exact hx.le)
    have hσ3 : σ + 16 * |τ - 1 / 2| ≤ 3 := by
      have hle := radius_strictMono.le_iff_le.1 (hrad.symm ▸ hhi : radius σ ≤ _)
      rw [← hxeq, reach_half hτ] at hle
      linarith
    rw [← hxeq]
    rcases le_total 2 σ with h2 | h2
    · refine Or.inl (mem_iUnion.2 ⟨1, !₂[τ, σ], ⟨?_, ?_⟩, ?_⟩) <;> simp [h2] <;> linarith
    · have hd : 0 < 3 - σ := by linarith
      refine Or.inr (mem_iUnion.2 ⟨1, (σ - 1, 16 * (τ - 1 / 2) / (3 - σ)), ⟨⟨by linarith,
        by linarith⟩, ?_⟩, ?_⟩)
      · rw [mem_Icc, ← abs_le, abs_div, abs_mul, abs_of_pos hd, div_le_one hd]
        norm_num at hσ3 ⊢
        linarith
      · show half true (stickParam _) = _
        congr 1
        refine Prod.ext ?_ ?_
        · simp only [stickParam]; field_simp; ring
        · simp [stickParam]

/-- The annulus retracts by deformation onto the loop with the stick: along the radii. -/
theorem isDeformationRetract_support : Topology.IsDeformationRetract graph.support := by
  rw [support_graph]
  have hpos : ∀ x : region, 0 < ‖x.1‖ := fun x => zero_lt_one.trans x.2.1
  have hreach : Continuous reach := by
    have h0 : Continuous fun x : region => x.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    have h1 : Continuous fun x : region => x.1 1 :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    have hn : Continuous fun x : region => ‖x.1‖ := continuous_norm.comp continuous_subtype_val
    exact continuous_const.max (((continuous_const.sub (continuous_const.mul
      (((Real.continuous_arccos.comp (h1.div hn fun x => (hpos x).ne')).div_const _).sub
        continuous_const).abs))).min ((continuous_const.mul h0).div hn fun x => (hpos x).ne'))
  let top : region → ℝ := fun x => radius (1 + reach x)
  have htop : Continuous top := by
    show Continuous fun x => radius (1 + reach x)
    unfold radius
    fun_prop
  have h52 : radius 1 = 5 / 2 := by
    rw [radius, Real.arctan_one]; field_simp; ring
  have htop' : ∀ x, top x ∈ Ico (5 / 2 : ℝ) 3 := fun x =>
    ⟨h52 ▸ radius_strictMono.monotone (le_add_of_nonneg_right (le_max_left _ _)),
      (radius_mem_Ioo _).2⟩
  let cl : region → ℝ := fun x => max (3 / 2) (min (top x) ‖x.1‖)
  have hcl : ∀ x, cl x ∈ Icc (3 / 2 : ℝ) (top x) := fun x =>
    ⟨le_max_left _ _, max_le (by linarith [(htop' x).1]) (min_le_left _ _)⟩
  let ρ : unitInterval × region → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * ‖p.2.1‖ + (p.1 : ℝ) * cl p.2
  have hρ : ∀ p, ρ p ∈ Ioo (1 : ℝ) 3 := fun p =>
    convex_Ioo (1 : ℝ) 3 p.2.2
      ⟨by linarith [(hcl p.2).1], by linarith [(hcl p.2).2, (htop' p.2).2]⟩
      (by linarith [p.1.2.2]) p.1.2.1 (by ring)
  let f : unitInterval × region → EuclideanSpace ℝ (Fin 2) := fun p => (ρ p / ‖p.2.1‖) • p.2.1
  have hnorm : ∀ p, ‖f p‖ = ρ p := fun p => by
    simp only [f, norm_smul, norm_div, Real.norm_eq_abs, abs_norm]
    rw [abs_of_pos (zero_lt_one.trans (hρ p).1), div_mul_cancel₀ _ (hpos p.2).ne']
  have hρc : Continuous ρ := by
    show Continuous fun p : unitInterval × region =>
      (1 - (p.1 : ℝ)) * ‖p.2.1‖ + (p.1 : ℝ) * max (3 / 2) (min (top p.2) ‖p.2.1‖)
    fun_prop
  have hfc : Continuous f := (hρc.div (by fun_prop) fun p => (hpos p.2).ne').smul (by fun_prop)
  let H : C(unitInterval × region, region) :=
    ⟨fun p => ⟨f p, show 1 < ‖f p‖ ∧ ‖f p‖ < 3 by rw [hnorm]; exact hρ p⟩, hfc.subtype_mk _⟩
  -- the reach depends on the direction only
  have hdir : ∀ p, reach (H p) = reach p.2 := fun p => by
    have hc : 0 < ρ p / ‖p.2.1‖ := div_pos (zero_lt_one.trans (hρ p).1) (hpos p.2)
    show max 0 (min (2 - 16 * |Real.arccos (f p 1 / ‖f p‖) / Real.pi - 1 / 2|)
      (4 * f p 0 / ‖f p‖)) = _
    simp only [f, norm_smul, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc]
    rw [mul_div_mul_left _ _ hc.ne', mul_left_comm, mul_div_mul_left _ _ hc.ne']
    rfl
  refine ⟨H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)), fun x => ?_,
    ⟨{ toContinuousMap := H, map_zero_left := fun x => ?_, map_one_left := fun x => rfl,
       prop' := fun t x hx => ?_ }⟩⟩
  · show ‖f (1, x)‖ ∈ Icc (3 / 2 : ℝ) (radius (1 + reach (H (1, x))))
    rw [hnorm, hdir]; simpa [ρ] using hcl x
  · apply Subtype.ext
    show f (0, x) = x.1
    simp [f, ρ, (hpos x).ne']
  · apply Subtype.ext
    have hc : cl x = ‖x.1‖ := by
      show max _ _ = _
      rw [min_eq_right hx.2, max_eq_right hx.1]
    show f (t, x) = x.1
    simp only [f, ρ, hc]
    rw [show (1 - (t : ℝ)) * ‖x.1‖ + (t : ℝ) * ‖x.1‖ = ‖x.1‖ by ring,
      div_self (hpos x).ne', one_smul]

end Skein.StickGraph
