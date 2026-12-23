import Canon.Other.Proofs.Lemmas.Knot.Virtual.BigonPush
import Canon.Other.Proofs.Lemmas.Knot.Virtual.ClearPiece
import Canon.Other.Proofs.Lemmas.Knot.Virtual.CrossedStrip
import Canon.Other.Proofs.Lemmas.Knot.Virtual.FaceSides
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction

/-!
# Retracting a bigon whose far corners share a region

The upper side of a bigon moves across it and runs along the other side of the lower one. If the
regions at the two far corners of the bigon are one, then the strip between the two sides winds
round that region afterwards, so the moved link is not cellular.

## Main definitions

* `Canon.SurfaceLink.IsTopBigon`: a bigon with an upper and a lower side.

## Main result

* `Canon.SurfaceLink.IsTopBigon.exists_isIsotopic_not_isCellular`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

/-- The path below a segment of length `lb` that replaces a path of length `la` above it: it
leaves the first crossing line, runs at height `-e` and returns along the second one. -/
def bigonDetour (la lb e w : ℝ) : ℝ × ℝ :=
  (lb * Real.smoothTransition ((w + e) / (la + 2 * e)),
    -e + (1 - Real.smoothTransition ((w + 2 * e) / e)) * (w + e) +
      Real.smoothTransition ((w - la - e) / e) * (la - w + e))

section Detour

variable {la lb e w : ℝ} (he : 0 < e) (hla : 0 < la)

/-- The detour is smooth. -/
theorem contDiff_bigonDetour (la lb e : ℝ) : ContDiff ℝ ∞ (bigonDetour la lb e) := by
  unfold bigonDetour
  fun_prop

include he hla

/-- The detour starts on the first line. -/
theorem bigonDetour_of_le (h : w ≤ -2 * e) : bigonDetour la lb e w = (0, w) := by
  rw [bigonDetour, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)]
  ext <;> simp

/-- The detour ends on the second line. -/
theorem bigonDetour_of_ge (h : la + 2 * e ≤ w) : bigonDetour la lb e w = (lb, la - w) := by
  rw [bigonDetour, Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div he).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div he).2 (by linarith))]
  ext <;> simp

omit hla in
/-- Between the lines the detour runs at its height. -/
theorem bigonDetour_snd (h : w ∈ Icc (-e) (la + e)) : (bigonDetour la lb e w).2 = -e := by
  simp only [bigonDetour]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div he).2 (by linarith [h.1])),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [h.2]) he.le)]
  ring

/-- The detour stays in a band below the segment. -/
theorem bigonDetour_mem (hlb : 0 ≤ lb) (h : w ∈ Icc (-3 * e) (la + 3 * e)) :
    bigonDetour la lb e w ∈ Icc 0 lb ×ˢ Icc (-3 * e) (-e) := by
  have hu : ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  refine ⟨⟨mul_nonneg hlb (hu _).1, mul_le_of_le_one_right hlb (hu _).2⟩, ?_⟩
  rcases le_total w (-e) with hw | hw
  · simp only [bigonDetour]
    rw [Real.smoothTransition.zero_of_nonpos (x := (w - la - e) / e)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)]
    obtain ⟨h₁, h₂⟩ := hu ((w + 2 * e) / e)
    constructor <;> nlinarith [h.1]
  rcases le_total w (la + e) with hw' | hw'
  · rw [bigonDetour_snd he ⟨hw, hw'⟩]
    constructor <;> linarith
  · simp only [bigonDetour]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div he).2 (by linarith))]
    obtain ⟨h₁, h₂⟩ := hu ((w - la - e) / e)
    constructor <;> nlinarith [h.2]

/-- The detour passes every point of the segment at its height. -/
theorem exists_bigonDetour_eq {u : ℝ} (hu : u ∈ Icc 0 lb) :
    ∃ w ∈ Icc (-e) (la + e), bigonDetour la lb e w = (u, -e) := by
  have h₀ : (bigonDetour la lb e (-e)).1 = 0 := by simp [bigonDetour]
  have h₁ : (bigonDetour la lb e (la + e)).1 = lb := by
    simp only [bigonDetour]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), mul_one]
  obtain ⟨w, hw, hwu⟩ := intermediate_value_Icc (f := fun w => (bigonDetour la lb e w).1)
    (by linarith : -e ≤ la + e) (continuous_fst.comp (contDiff_bigonDetour la lb e).continuous
      ).continuousOn (show u ∈ Icc _ _ by simpa only [h₀, h₁] using hu)
  exact ⟨w, hw, Prod.ext hwu (bigonDetour_snd he hw)⟩

end Detour

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2} (L : SurfaceLink S)

/-- A bigon whose upper side runs forwards from `(i, s)` for a parameter length `la` and whose
lower side runs from `p` in the direction `δ` for a parameter length `lb`: the sides have common
ends and no double points inside, and the two corners have opposite signs. -/
structure IsTopBigon (i : Fin L.numComponents) (s la : ℝ) (p : Fin L.numComponents × ℝ)
    (δ lb : ℝ) : Prop where
  upper_pos : 0 < la
  lower_pos : 0 < lb
  dir : δ = 1 ∨ δ = -1
  shadow_start : L.shadow p.1 p.2 = L.shadow i s
  shadow_finish : L.shadow p.1 (p.2 + δ * lb) = L.shadow i (s + la)
  height_start : L.height p.1 p.2 < L.height i s
  height_finish : L.height p.1 (p.2 + δ * lb) < L.height i (s + la)
  shadow_ne : L.shadow i s ≠ L.shadow i (s + la)
  free_upper : ∀ w ∈ Ioo 0 la, ¬L.IsDoublePoint (i, s + w)
  free_lower : ∀ u ∈ Ioo 0 lb, ¬L.IsDoublePoint (p.1, p.2 + δ * u)
  sign : IsPositiveFrame (S.orientation.orient (L.shadow p.1 p.2))
      (planeFrame (L.shadowVelocity p.1 p.2) (L.shadowVelocity i s)) ↔
    ¬IsPositiveFrame (S.orientation.orient (L.shadow p.1 (p.2 + δ * lb)))
      (planeFrame (L.shadowVelocity p.1 (p.2 + δ * lb)) (L.shadowVelocity i (s + la)))

variable {L} {i : Fin L.numComponents} {s la : ℝ} {p : Fin L.numComponents × ℝ} {δ lb : ℝ}

namespace IsTopBigon

variable (hb : L.IsTopBigon i s la p δ lb)

include hb

/-- Both ends of both sides are double points of two different parameters. -/
theorem not_sameParam : ¬SameParam p (i, s) ∧ ¬SameParam (p.1, p.2 + δ * lb) (i, s + la) := by
  constructor <;> rintro ⟨hi, k, hk⟩ <;> simp only at hi hk <;> subst hi
  · exact hb.height_start.ne (by rw [hk, L.height_add_int])
  · exact hb.height_finish.ne (by rw [hk, L.height_add_int])

/-- The ends of the sides are double points. -/
theorem isDoublePoint : L.IsDoublePoint (i, s) ∧ L.IsDoublePoint (i, s + la) ∧
    L.IsDoublePoint p ∧ L.IsDoublePoint (p.1, p.2 + δ * lb) :=
  ⟨L.isDoublePoint_of_shadow_eq hb.shadow_start hb.not_sameParam.1,
    L.isDoublePoint_of_shadow_eq (q := (p.1, p.2 + δ * lb)) hb.shadow_finish hb.not_sameParam.2,
    L.isDoublePoint_of_shadow_eq (q := (i, s)) hb.shadow_start.symm
      fun h => hb.not_sameParam.1 h.symm,
    L.isDoublePoint_of_shadow_eq (q := (i, s + la)) hb.shadow_finish.symm
      fun h => hb.not_sameParam.2 h.symm⟩

/-- The upper side is shorter than a turn and the lower one no longer. -/
theorem lengths : la < 1 ∧ lb ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy la 1 with h | h | h
    · exact h
    · exact absurd (by rw [h]; simpa using (L.shadow_add_int i s 1).symm) hb.shadow_ne
    · exact absurd (L.isDoublePoint_congr (p := (i, s)) (p' := (i, s + 1)) ⟨rfl, 1, by simp⟩
        hb.isDoublePoint.1) (hb.free_upper 1 ⟨one_pos, h⟩)
  · by_contra! h
    refine hb.free_lower 1 ⟨one_pos, h⟩ ?_
    rcases hb.dir with rfl | rfl
    · exact L.isDoublePoint_congr (p := p) ⟨rfl, 1, by simp⟩ hb.isDoublePoint.2.2.1
    · exact L.isDoublePoint_congr (p := p) ⟨rfl, -1, by simp⟩ hb.isDoublePoint.2.2.1

/-- The bigon has a strip along its lower side, and on a cellular link the two sides are
homotopic in every set that holds them and the regions. -/
theorem exists_isBigonStrip (hL : L.IsGeneric) (hc : L.IsCellular) :
    ∃ c r, L.IsBigonStrip i s la p.1 p.2 δ lb c r ∧
      ∀ W : Set S.carrier, L.shadowImageᶜ ⊆ W → (∀ w ∈ Icc 0 la, L.shadow i (s + w) ∈ W) →
        (∀ u ∈ Icc 0 lb, c (u, 0) ∈ W) →
        IntervalHomotopic W 0 1 (fun x => L.shadow i (s + la * x)) fun x => c (lb * x, 0) :=
  hL.exists_isBigonStrip hc hb.upper_pos hb.lengths.1.le hb.lower_pos hb.lengths.2 hb.dir
    hb.shadow_start hb.shadow_finish hb.not_sameParam.1 hb.not_sameParam.2 hb.shadow_ne
    hb.free_upper hb.free_lower hb.sign

end IsTopBigon

/-- The two sides of a bigon share no parameter. -/
theorem IsTopBigon.not_sameParam_inner (hb : L.IsTopBigon i s la p δ lb) {u w : ℝ}
    (hu : u ∈ Ioo 0 lb) (hw : w ∈ Ioo 0 la) : ¬SameParam (p.1, p.2 + δ * u) (i, s + w) := by
  rintro ⟨hi, k, hk⟩
  simp only at hi hk
  obtain ⟨d₁, d₂, d₃, d₄⟩ := hb.isDoublePoint
  have hl : ∀ {x y : ℝ}, y ∈ Ioo 0 lb → s + x = p.2 + δ * y + k → ¬L.IsDoublePoint (i, s + x) :=
    fun {x y} hy e hd => hb.free_lower y hy
      (L.isDoublePoint_congr (p := (i, s + x)) ⟨hi.symm, -k, by simp [e]⟩ hd)
  have h₁ : u - δ * w ∉ Ioo 0 lb := fun hy => by
    refine hl (x := 0) hy ?_ (by simpa using d₁)
    rcases hb.dir with rfl | rfl <;> linarith
  have h₂ : u + δ * (la - w) ∉ Ioo 0 lb := fun hy => by
    refine hl (x := la) hy ?_ d₂
    rcases hb.dir with rfl | rfl <;> linarith
  have hu' : ∀ {x y : ℝ}, x ∈ Ioo 0 la → s + x = p.2 + δ * y + k →
      ¬L.IsDoublePoint (p.1, p.2 + δ * y) :=
    fun {x y} hx e hd => hb.free_upper x hx
      (L.isDoublePoint_congr (p := (p.1, p.2 + δ * y)) (p' := (i, s + x)) ⟨hi, k, e⟩ hd)
  have h₃ : w - δ * u ∉ Ioo 0 la := fun hx => by
    refine hu' (y := 0) hx ?_ (by simpa using d₃)
    rcases hb.dir with rfl | rfl <;> linarith
  have h₄ : w + δ * (lb - u) ∉ Ioo 0 la := fun hx => by
    refine hu' (y := lb) hx ?_ d₄
    rcases hb.dir with rfl | rfl <;> linarith
  simp only [mem_Ioo, not_and, not_lt] at h₁ h₂ h₃ h₄
  rcases hb.dir with rfl | rfl
  · have he : u = w := by
      rcases lt_trichotomy u w with h | h | h
      · linarith [h₃ (by linarith), hu.1, hw.2]
      · exact h
      · linarith [h₁ (by linarith), hw.1, hu.2]
    exact hb.not_sameParam.1 ⟨hi, k, by simp only; linarith⟩
  · have e₁ : lb ≤ u + w := by linarith [h₁ (by linarith [hu.1, hw.1])]
    have e₂ : u + w ≤ la := by
      by_contra! h
      linarith [h₂ (by linarith), hu.2, hw.2]
    have e₃ : la ≤ u + w := by linarith [h₃ (by linarith [hu.1, hw.1])]
    exact hb.shadow_ne (hb.shadow_start.symm.trans
      (L.shadow_eq_of_sameParam (p := p) (q := (i, s + la)) ⟨hi, k, by simp only; linarith⟩))

namespace IsBigonStrip

variable {c : ℝ × ℝ → S.carrier} {r : ℝ} (h : L.IsBigonStrip i s la p.1 p.2 δ lb c r)

include h

/-- The strip carries open sets to open sets. -/
theorem isOpen_image {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUr : U ⊆ edgeRect lb r) :
    IsOpen (c '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [← (map_nhds_and_contMDiffAt_invFunOn (isOpen_edgeRect lb r) h.smoothOn h.injOn
    (hUr hz) (h.bijective z (hUr hz))).1]
  exact image_mem_map (hU.mem_nhds hz)

/-- The lower side beyond its first end has no double point in the strip. -/
theorem not_isDoublePoint_before {u : ℝ} (hu : u ∈ Ioo (-r) 0) :
    ¬L.IsDoublePoint (p.1, p.2 + δ * u) := by
  rintro ⟨q, -, hne, hq⟩
  have hu' : u ∈ Ioo (-r) (lb + r) :=
    ⟨hu.1, by linarith [hu.2, h.two_mul_lt, h.pos]⟩
  rcases h.eq_shadow (u, 0) (mem_edgeRect.2 ⟨hu', neg_lt_zero.2 h.pos, h.pos⟩) q
    (hq.trans (h.axis u hu').symm) with ⟨-, hs⟩ | e | e
  · exact hne hs
  · simp only at e
    linarith [e.1, hu.2]
  · simp only at e
    linarith [e.1, hu.2, h.two_mul_lt, h.pos]

/-- The strip has the sign of the first crossing when the lower side runs forwards, the other one
otherwise. -/
theorem isPositiveMapAt_iff (hδ : δ = 1 ∨ δ = -1) {z : ℝ × ℝ} (hz : z ∈ edgeRect lb r) :
    IsPositiveMapAt c z ↔ (IsPositiveFrame (S.orientation.orient (L.shadow p.1 p.2))
      (planeFrame (L.shadowVelocity p.1 p.2) (L.shadowVelocity i s)) ↔ 0 < δ) := by
  have hlb : 0 < lb + r := by linarith [h.two_mul_lt, h.pos]
  have h0 : (0 : ℝ × ℝ) ∈ edgeRect lb r :=
    mem_edgeRect.2 ⟨⟨neg_lt_zero.2 h.pos, hlb⟩, neg_lt_zero.2 h.pos, h.pos⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c (0, 0) :=
    (h.smoothOn.contMDiffAt ((isOpen_edgeRect lb r).mem_nhds h0)).mdifferentiableAt (by simp)
  rw [isPositiveMapAt_iff_of_isPreconnected (isOpen_edgeRect lb r) h.smoothOn subset_rfl
    (convex_edgeRect lb r).isPreconnected h.bijective hz h0]
  set D := differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c (0, 0)
  have hδ' : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hz₀ : (δ * (p.2 - p.2), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) := by simp
  have hp : L.shadowVelocity p.1 p.2 = D (δ, 0) := by
    have hl : HasDerivAt (fun x : ℝ => ((δ * (x - p.2), 0) : ℝ × ℝ)) (δ * 1, (0 : ℝ)) p.2 :=
      (((hasDerivAt_id' _).sub_const p.2).const_mul δ).prodMk (hasDerivAt_const _ _)
    have := Canon.curveVelocity_comp_plane (f := c)
      (γ := fun x : ℝ => ((δ * (x - p.2), 0) : ℝ × ℝ)) (by rw [hz₀]; exact hd) hl
    rw [shadowVelocity, curveVelocity_congr_of_eventuallyEq (γ' := c ∘ fun x : ℝ =>
      ((δ * (x - p.2), 0) : ℝ × ℝ)) ?_, this, hz₀, mul_one]
    filter_upwards [(show Continuous fun x : ℝ => δ * (x - p.2) by fun_prop).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show δ * (p.2 - p.2) ∈ Ioo (-r) (lb + r) by
        simpa using And.intro h.pos hlb))] with x hx
    rw [comp_apply, h.axis _ hx, ← mul_assoc, hδ', one_mul, add_sub_cancel]
  have hi : L.shadowVelocity i s = D (0, 1) := by
    have hl : HasDerivAt (fun x : ℝ => ((0, x - s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).sub_const s)
    have := Canon.curveVelocity_comp_plane (f := c) (γ := fun x : ℝ => ((0, x - s) : ℝ × ℝ))
      (by simpa using hd) hl
    rw [shadowVelocity, curveVelocity_congr_of_eventuallyEq (γ' := c ∘ fun x : ℝ =>
      ((0, x - s) : ℝ × ℝ)) ?_, this, sub_self]
    filter_upwards [Ioo_mem_nhds (show s - r < s by linarith [h.pos])
      (show s < s + r by linarith [h.pos])] with x hx
    rw [comp_apply, h.left _ (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩), add_sub_cancel]
  have hz0 : c 0 = L.shadow p.1 p.2 := by
    have := h.axis 0 ⟨neg_lt_zero.2 h.pos, hlb⟩
    simpa [Prod.mk_zero_zero] using this
  have hD : ∀ a b : ℝ, D (a, b) = a • D (1, 0) + b • D (0, 1) := fun a b => by
    rw [← map_smul, ← map_smul, ← map_add]; simp
  have hcomb := isPositiveFrame_planeFrame_combination
    (o := S.orientation.orient (L.shadow p.1 p.2))
    (linearIndependent_differential (h.bijective _ h0)) (a := δ) (b := 0) (c := 0) (d := 1)
    (by rcases hδ with rfl | rfl <;> norm_num)
  rw [zero_smul, zero_smul, add_zero, zero_add, one_smul] at hcomb
  rw [hp, hi, hD δ 0, zero_smul, add_zero]
  simp only [D, Prod.mk_zero_zero]
  rw [hcomb]
  unfold IsPositiveMapAt
  rw [hz0]
  rcases hδ with rfl | rfl <;> norm_num [D, Prod.mk_zero_zero]

/-- A point below the lower strip beyond one of its ends is in the region on the side away from
the bigon at every parameter of the lower side beyond that end. -/
theorem mem_sideRegion (hδ' : δ = 1 ∨ δ = -1) {left : Bool}
    (hleft : left = true ↔ ¬IsPositiveFrame (S.orientation.orient (L.shadow p.1 p.2))
      (planeFrame (L.shadowVelocity p.1 p.2) (L.shadowVelocity i s)))
    {J : Set ℝ} (hJ : Convex ℝ J) (hJr : J ⊆ Ioo (-r) (lb + r)) (h0 : (0 : ℝ) ∉ J)
    (hlb : lb ∉ J) {u u' v : ℝ} (hu : u ∈ J) (hu' : u' ∈ J) (hv : v ∈ Ioo (-r) 0) :
    c (u, v) ∈ L.sideRegion p.1 (p.2 + δ * u') left := by
  have hsub : J ×ˢ Ioo (-r) 0 ⊆ edgeRect lb r :=
    Set.prod_mono hJr (Ioo_subset_Ioo le_rfl h.pos.le)
  have hoff : MapsTo c (J ×ˢ Ioo (-r) 0) L.shadowImageᶜ := fun z hz hmem => by
    obtain ⟨j, t, he⟩ : ∃ j t, L.shadow j t = c z := by simpa [shadowImage] using hmem
    rcases h.eq_shadow z (hsub hz) (j, t) he with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    exacts [hz.2.2.ne e, h0 (e ▸ hz.1), hlb (e ▸ hz.1)]
  have hu0 : (u', (0 : ℝ)) ∈ edgeRect lb r :=
    mem_edgeRect.2 ⟨hJr hu', neg_lt_zero.2 h.pos, h.pos⟩
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c (u', 0) :=
    (h.smoothOn.contMDiffAt ((isOpen_edgeRect _ _).mem_nhds hu0)).mdifferentiableAt (by simp)
  set D := differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c (u', 0)
  have hax : c (u', 0) = L.shadow p.1 (p.2 + δ * u') := h.axis u' (hJr hu')
  have hlin : HasDerivAt (fun x : ℝ => ((u', -x) : ℝ × ℝ)) ((0 : ℝ), (-1 : ℝ)) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' (0 : ℝ)).neg
  refine ⟨hoff ⟨hu, hv⟩, fun x => c (u', -x), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact MDifferentiableAt.comp (f := fun x : ℝ => ((u', -x) : ℝ × ℝ)) (0 : ℝ)
      (by simpa using hcd) hlin.differentiableAt.mdifferentiableAt
  · simpa using hax
  · have hδ : δ * δ = 1 := by
      rcases hδ' with rfl | rfl <;> norm_num
    have hv₁ : (curveVelocity (𝓡 2) (fun x => c (u', -x)) 0 : EuclideanSpace ℝ (Fin 2)) =
        D (0, -1) := by
      have := Canon.curveVelocity_comp_plane (f := c)
        (γ := fun x : ℝ => ((u', -x) : ℝ × ℝ)) (t := 0)
        (by simpa using hcd) hlin
      simpa [D, Function.comp_def] using this
    have hv₂ : L.shadowVelocity p.1 (p.2 + δ * u') = D (δ, 0) := by
      have hl : HasDerivAt (fun x : ℝ => ((δ * (x - p.2), 0) : ℝ × ℝ)) (δ * 1, (0 : ℝ))
          (p.2 + δ * u') :=
        (((hasDerivAt_id' _).sub_const p.2).const_mul δ).prodMk (hasDerivAt_const _ _)
      have hval : (δ * (p.2 + δ * u' - p.2), (0 : ℝ)) = (u', (0 : ℝ)) := by
        rw [add_sub_cancel_left, ← mul_assoc, hδ, one_mul]
      have := Canon.curveVelocity_comp_plane (f := c)
        (γ := fun x : ℝ => ((δ * (x - p.2), 0) : ℝ × ℝ))
        (by rw [hval]; exact hcd) hl
      rw [shadowVelocity, curveVelocity_congr_of_eventuallyEq (γ' := c ∘ fun x : ℝ =>
        ((δ * (x - p.2), 0) : ℝ × ℝ)) ?_, this, hval, mul_one]
      filter_upwards [(show Continuous fun x : ℝ => δ * (x - p.2) by
        fun_prop).continuousAt.eventually (isOpen_Ioo.mem_nhds
          (show δ * (p.2 + δ * u' - p.2) ∈ Ioo (-r) (lb + r) by
            rw [add_sub_cancel_left, ← mul_assoc, hδ, one_mul]; exact hJr hu'))] with x hx
      rw [comp_apply, h.axis _ hx, ← mul_assoc, hδ, one_mul, add_sub_cancel]
    have hind := linearIndependent_differential (h.bijective _ hu0)
    have hcomb := fun a b a' b' (hne : a * b' - b * a' ≠ (0 : ℝ)) =>
      isPositiveFrame_planeFrame_combination (o := S.orientation.orient (c (u', 0))) hind
        (a := a) (b := b) (c := a') (d := b') hne
    have hD : ∀ a b : ℝ, D (a, b) = a • D (1, 0) + b • D (0, 1) := fun a b => by
      rw [← map_smul, ← map_smul, ← map_add]; simp
    rw [hv₁, hv₂, ← hax, hD δ 0, hD 0 (-1)]
    have hsign := h.isPositiveMapAt_iff hδ' hu0
    unfold IsPositiveMapAt at hsign
    cases left
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_not] at hleft ⊢
      rw [hcomb 0 (-1) δ 0 (by rcases hδ' with rfl | rfl <;> norm_num), hsign]
      rcases hδ' with rfl | rfl <;> norm_num [hleft]
    · simp only [↓reduceIte, true_iff] at hleft ⊢
      rw [hcomb δ 0 0 (-1) (by rcases hδ' with rfl | rfl <;> norm_num), hsign]
      rcases hδ' with rfl | rfl <;> norm_num [hleft]
  · filter_upwards [Ioo_mem_nhdsGT h.pos] with x hx
    exact ((hJ.prod (convex_Ioo (-r) 0)).isPreconnected.image _
      (h.smoothOn.continuousOn.mono hsub)).subset_connectedComponentIn
        (mem_image_of_mem _ ⟨hu, hv⟩) hoff.image_subset
        (mem_image_of_mem _ ⟨hu', by linarith [hx.2], by linarith [hx.1]⟩)

/-- When the regions beside the two extensions of the lower side agree, a path off the projection
joins the two far corners. -/
theorem joinedIn_far (hδ : δ = 1 ∨ δ = -1) (hL : L.IsGeneric) {left : Bool}
    (hleft : left = true ↔ ¬IsPositiveFrame (S.orientation.orient (L.shadow p.1 p.2))
      (planeFrame (L.shadowVelocity p.1 p.2) (L.shadowVelocity i s)))
    (hfar : L.edgeRegion p.1 p.2 (decide (δ < 0)) left =
      L.edgeRegion p.1 (p.2 + δ * lb) (decide (0 < δ)) left) {η : ℝ} (hη0 : 0 < η) (hη : η < r) :
    JoinedIn L.shadowImageᶜ (c (-η, -η)) (c (lb + η, -η)) := by
  have hlb : 0 < lb := by linarith [h.two_mul_lt, h.pos]
  have hv : -η ∈ Ioo (-r) 0 := ⟨by linarith, by linarith⟩
  have hJ : Ioo (-r) 0 ⊆ Ioo (-r) (lb + r) :=
    Ioo_subset_Ioo le_rfl (by linarith [h.pos])
  have hJ' : Ioo lb (lb + r) ⊆ Ioo (-r) (lb + r) :=
    Ioo_subset_Ioo (by linarith [h.pos]) le_rfl
  have hback : ∀ x : ℝ, p.2 + δ * (δ * (x - p.2)) = x := fun x => by
    rcases hδ with rfl | rfl <;> ring
  have hev₀ : ∀ᶠ x in (if decide (δ < 0) then 𝓝[>] p.2 else 𝓝[<] p.2),
      δ * (x - p.2) ∈ Ioo (-r) 0 := by
    rcases hδ with rfl | rfl
    · simp only [show ¬(1 : ℝ) < 0 by norm_num, decide_false, Bool.false_eq_true, ↓reduceIte]
      filter_upwards [Ioo_mem_nhdsLT (show p.2 - r < p.2 by linarith [h.pos])] with x hx
      constructor <;> linarith [hx.1, hx.2]
    · simp only [show (-1 : ℝ) < 0 by norm_num, decide_true, ↓reduceIte]
      filter_upwards [Ioo_mem_nhdsGT (show p.2 < p.2 + r by linarith [h.pos])] with x hx
      constructor <;> linarith [hx.1, hx.2]
  have hev₁ : ∀ᶠ x in (if decide (0 < δ) then 𝓝[>] (p.2 + δ * lb) else 𝓝[<] (p.2 + δ * lb)),
      δ * (x - p.2) ∈ Ioo lb (lb + r) := by
    rcases hδ with rfl | rfl
    · simp only [show (0 : ℝ) < 1 by norm_num, decide_true, ↓reduceIte]
      filter_upwards [Ioo_mem_nhdsGT (show p.2 + 1 * lb < p.2 + 1 * lb + r by
        linarith [h.pos])] with x hx
      constructor <;> linarith [hx.1, hx.2]
    · simp only [show ¬(0 : ℝ) < -1 by norm_num, decide_false, Bool.false_eq_true, ↓reduceIte]
      filter_upwards [Ioo_mem_nhdsLT (show p.2 + -1 * lb - r < p.2 + -1 * lb by
        linarith [h.pos])] with x hx
      constructor <;> linarith [hx.1, hx.2]
  have h₀ : c (-η, -η) ∈ L.edgeRegion p.1 p.2 (decide (δ < 0)) left := by
    refine hev₀.mono fun x hx => ?_
    rw [← hback x]
    exact h.mem_sideRegion hδ hleft (convex_Ioo _ _) hJ (by simp) (fun e => by linarith [e.2])
      (u := -η) hv hx hv
  have h₁ : c (lb + η, -η) ∈ L.edgeRegion p.1 p.2 (decide (δ < 0)) left := by
    rw [hfar]
    refine hev₁.mono fun x hx => ?_
    rw [← hback x]
    exact h.mem_sideRegion hδ hleft (convex_Ioo _ _) hJ' (fun e => by linarith [e.1]) (by simp)
      (u := lb + η) ⟨by linarith, by linarith⟩ hx hv
  have hne : (if decide (δ < 0) then 𝓝[>] p.2 else 𝓝[<] p.2).NeBot := by
    split_ifs <;> infer_instance
  obtain ⟨x, hx₀, hx₁, hx⟩ := (h₀.and (h₁.and hev₀)).exists
  obtain ⟨ρ, hρ, y, hy, -, hreg⟩ := exists_sideRegion_near hL (i := p.1)
    (t := p.2 + δ * (δ * (x - p.2))) (h.not_isDoublePoint_before hx) left
  have hR := hreg 0 (by simpa using hρ)
  rw [add_zero, hback] at hR
  rw [hR] at hx₀ hx₁
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact ((L.isOpen_compl_shadowImage.connectedComponentIn.isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 hy)).joinedIn _ hx₀ _ hx₁).mono
    (connectedComponentIn_subset _ _)

end IsBigonStrip

/-- The detour replaces the upper side by an isotopy: afterwards the projection is the detour
and the rest of the old projection, and it still holds the lower side. -/
theorem IsBigonStrip.exists_isIsotopic_detour {c : ℝ × ℝ → S.carrier} {r e : ℝ}
    (h : L.IsBigonStrip i s la p.1 p.2 δ lb c r) (hb : L.IsTopBigon i s la p δ lb)
    (hbigon : ∀ W : Set S.carrier, L.shadowImageᶜ ⊆ W → (∀ w ∈ Icc 0 la, L.shadow i (s + w) ∈ W) →
      (∀ u ∈ Icc 0 lb, c (u, 0) ∈ W) →
      IntervalHomotopic W 0 1 (fun x => L.shadow i (s + la * x)) fun x => c (lb * x, 0))
    (hL : L.IsGeneric) (he : 0 < e) (he₂ : 24 * e ≤ r)
    (he₃ : 24 * e ≤ 1 - la) :
    ∃ M, L.IsIsotopic M ∧
      (∀ y ∈ M.shadowImage, y ∈ c '' (Icc 0 lb ×ˢ Icc (-3 * e) (-e)) ∨
        ∃ x : Fin L.numComponents × ℝ, L.shadow x.1 x.2 = y ∧
          ∀ t ∈ Icc (s - 3 * e) (s + la + 3 * e), ¬SameParam x (i, t)) ∧
      (∀ w ∈ Icc (-e) (la + e), c (bigonDetour la lb e w) ∈ M.shadowImage) ∧
      ∀ u ∈ Ioo 0 lb, c (u, 0) ∈ M.shadowImage := by
  have hr := h.pos
  have hla := hb.upper_pos
  have hlb := hb.lower_pos
  have h2b := h.two_mul_lt
  set K : Set (ℝ × ℝ) := Icc 0 lb ×ˢ Icc (-3 * e) 0
  set N : Set (ℝ × ℝ) := Icc 0 lb ×ˢ Icc (-3 * e) (-e)
  have hNK : N ⊆ K := Set.prod_mono le_rfl (Icc_subset_Icc le_rfl (by linarith))
  have hKr : K ⊆ edgeRect lb r := fun z ⟨h₁, h₂⟩ => mem_edgeRect.2
    ⟨⟨by linarith [h₁.1], by linarith [h₁.2]⟩, by linarith [h₂.1], by linarith [h₂.2]⟩
  have habs : ∀ {x : ℝ}, -r < x → x < r → |x| < r := fun h₁ h₂ => abs_lt.2 ⟨h₁, h₂⟩
  -- the new piece
  set Q : ℝ → S.carrier := fun t => c (bigonDetour la lb e (t - s))
  set a := s - 3 * e with ha_def
  set b := s + la + 3 * e with hb_def
  have hQc : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) (𝓡 2) ∞ Q t := fun t ht =>
    (h.smoothOn.contMDiffAt ((isOpen_edgeRect lb r).mem_nhds (hKr (hNK
      (bigonDetour_mem (w := t - s) he hla hlb.le
        ⟨by linarith [ht.1], by linarith [ht.2]⟩))))).comp t
      ((contDiff_bigonDetour la lb e).comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt
  have hQa : Q =ᶠ[𝓝 a] L.shadow i := by
    filter_upwards [Ioo_mem_nhds (show a - e < a by linarith) (show a < a + e by linarith)]
      with t ht
    simp only [Q, bigonDetour_of_le he hla (show t - s ≤ -2 * e by linarith [ht.2])]
    rw [h.left _ (habs (by linarith [ht.1]) (by linarith [ht.2])), add_sub_cancel]
  have hQb : Q =ᶠ[𝓝 b] L.shadow i := by
    filter_upwards [Ioo_mem_nhds (show b - e < b by linarith) (show b < b + e by linarith)]
      with t ht
    simp only [Q, bigonDetour_of_ge he hla (show la + 2 * e ≤ t - s by linarith [ht.1])]
    rw [h.right _ (habs (by linarith [ht.2]) (by linarith [ht.1]))]
    congr 1
    ring
  obtain ⟨P', hP', hper, hout, hgerm⟩ := exists_periodic_piece (L.contMDiff_shadow i)
    (fun t => by simpa using L.shadow_add_int i t 1) (show a < b by linarith)
    (show b < a + 1 by linarith) hQc hQa hQb
  have hPQ : ∀ t ∈ Icc a b, P' t = Q t := fun t ht => (hgerm t ht).eq_of_nhds
  -- the homotopy
  set A := s - 5 * e with hA_def
  set a' := s - 4 * e with ha'_def
  set b' := s + la + 4 * e with hb'_def
  set B := s + la + 5 * e with hB_def
  set W : Set S.carrier := (L.shadow i '' (Icc A a' ∪ Icc b' B))ᶜ
  have hW : L.shadowImageᶜ ⊆ W := compl_subset_compl.2 <| by
    rintro _ ⟨t, -, rfl⟩
    exact mem_iUnion.2 ⟨i, mem_range_self t⟩
  have hnotint : ∀ {x y : ℝ}, x ≠ y → |y - x| < 1 → ¬SameParam (i, x) (i, y) := by
    rintro x y h₁ h₂ ⟨-, k, hk⟩
    simp only at hk
    rw [hk, add_sub_cancel_left, ← Int.cast_abs] at h₂
    norm_cast at h₂
    rw [Int.abs_lt_one_iff.1 h₂, Int.cast_zero, add_zero] at hk
    exact h₁ hk.symm
  have hends : ∀ t ∈ Icc A B, L.IsDoublePoint (i, t) → t = s ∨ t = s + la := fun t ht hd => by
    by_contra! hne
    rcases lt_or_ge t s with hts | hts
    · exact h.not_isDoublePoint_left (v := t - s) (sub_ne_zero.2 hne.1)
        (habs (by linarith [ht.1]) (by linarith)) (by rwa [add_sub_cancel])
    rcases lt_or_ge t (s + la) with htl | htl
    · exact hb.free_upper (t - s) ⟨sub_pos.2 (hts.lt_of_ne' hne.1), by linarith⟩
        (by rwa [add_sub_cancel])
    · exact h.not_isDoublePoint_right (v := s + la - t) (sub_ne_zero.2 hne.2.symm)
        (habs (by linarith [ht.2]) (by linarith)) (by rwa [sub_sub_cancel])
  have hαW : ∀ t ∈ Icc a b, L.shadow i t ∈ W := by
    rintro t ht ⟨u, hu, hue⟩
    have hu' : u ∈ Icc A B := by
      rcases hu with hu | hu <;> constructor <;> linarith [hu.1, hu.2]
    have hut : u ≠ t := by
      rcases hu with hu | hu <;> intro e' <;> linarith [hu.1, hu.2, ht.1, ht.2]
    have hd : L.IsDoublePoint (i, u) := L.isDoublePoint_of_shadow_eq (q := (i, t)) hue.symm
      (hnotint hut.symm (abs_lt.2 ⟨by linarith [hu'.1, ht.2], by linarith [hu'.2, ht.1]⟩))
    rcases hends u hu' hd with rfl | rfl <;> rcases hu with hu | hu <;> linarith [hu.1, hu.2]
  have hcW : MapsTo c K W := by
    rintro z hz ⟨u, hu, hue⟩
    have hline : ∀ {x v : ℝ}, x ∈ Icc 0 lb → v ∈ Icc (-5 * e) (-4 * e) → c (x, v) = c z →
        False := fun {x v} hx hv he' => by
      have := h.injOn (mem_edgeRect.2 ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
        by linarith [hv.1], by linarith [hv.2]⟩) (hKr hz) he'
      rw [← this] at hz
      linarith [hz.2.1, hv.2]
    rcases hu with hu | hu
    · refine hline (x := 0) (v := u - s) ⟨le_rfl, hlb.le⟩
        ⟨by linarith [hu.1], by linarith [hu.2]⟩ ?_
      rw [h.left _ (habs (by linarith [hu.1]) (by linarith [hu.2])), add_sub_cancel, hue]
    · refine hline (x := lb) (v := la - (u - s)) ⟨hlb.le, le_rfl⟩
        ⟨by linarith [hu.2], by linarith [hu.1]⟩ ?_
      rw [h.right _ (habs (by linarith [hu.2]) (by linarith [hu.1])),
        show s + la - (la - (u - s)) = u by ring, hue]
  have hrz := hb.upper_pos
  obtain ⟨Φ, hΦ, hΦW, hΦt, hΦe⟩ :=
    (h.intervalHomotopic_push hla (η := 3 * e) (by linarith) (by linarith)
      (fun z hz => hcW ⟨hz.1, by simpa [neg_mul] using hz.2⟩)
      (hbigon W hW (fun w hw => hαW _ ⟨by linarith [hw.1], by linarith [hw.2]⟩)
        fun u hu => hcW ⟨hu, by linarith, le_rfl⟩)
      hαW (z := fun t => bigonDetour la lb e (t - s))
      ((contDiff_bigonDetour la lb e).continuous.comp (continuous_sub_right s)).continuousOn
      (fun t ht => by
        have := hNK (bigonDetour_mem (w := t - s) he hla hlb.le
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        exact ⟨this.1, by simpa [neg_mul] using this.2⟩)
      (by rw [bigonDetour_of_le he hla (by linarith), sub_sub_cancel_left])
      (by rw [bigonDetour_of_ge he hla (by linarith)]; ext <;> ring)).congr (by linarith)
      (fun _ _ => rfl) (fun t ht => (hPQ t ht).symm)
  -- the isotopy
  have habove : ∀ t ∈ Icc a b, ∀ q : Fin L.numComponents × ℝ, L.shadow i t = L.shadow q.1 q.2 →
      (q.1 = i → ∀ k : ℤ, q.2 + k ∉ Icc A B) → L.height q.1 q.2 < L.height i t := by
    intro t ht q hq hout'
    have hne : ¬SameParam q (i, t) := fun ⟨hi, k, hk⟩ =>
      hout' hi k (by
        simp only at hk
        rw [← hk]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hmate : ∀ {x : Fin L.numComponents × ℝ}, SameParam q x →
        L.height q.1 q.2 = L.height x.1 x.2 := fun {x} ⟨hi, k, hk⟩ => by
      obtain ⟨x₁, x₂⟩ := x
      simp only at hi hk
      subst hi
      rw [hk, L.height_add_int]
    rcases hends t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (L.isDoublePoint_of_shadow_eq (q := q) hq.symm hne) with rfl | rfl
    · rcases hL.sameParam_or_of_shadow_eq hb.shadow_start hb.not_sameParam.1
        (hq.symm.trans hb.shadow_start.symm) with e | e
      exacts [(hmate e).trans_lt hb.height_start, (hne e).elim]
    · rcases hL.sameParam_or_of_shadow_eq (p := (p.1, p.2 + δ * lb)) (q := (i, s + la))
        hb.shadow_finish hb.not_sameParam.2 (hq.symm.trans hb.shadow_finish.symm) with e | e
      exacts [(hmate e).trans_lt hb.height_finish, (hne e).elim]
  have hself : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → L.shadow i x = L.shadow i y →
      if true then L.height i x < L.height i y else L.height i y < L.height i x := by
    intro x hx y hy hxy he'
    have hns := hnotint hxy.ne (abs_lt.2 ⟨by linarith, by linarith [hx.1, hy.2]⟩)
    exfalso
    rcases hends x ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (L.isDoublePoint_of_shadow_eq (q := (i, y)) he'.symm fun h' => hns h'.symm) with
        rfl | rfl <;>
      rcases hends y ⟨by linarith [hy.1], by linarith [hy.2]⟩
        (L.isDoublePoint_of_shadow_eq (q := (i, _)) he' hns) with rfl | rfl
    exacts [hxy.false, hb.shadow_ne he', by linarith, hxy.false]
  obtain ⟨g, hg, hiso, hproj, -⟩ := hL.exists_isIsotopic_of_topPiece i (A := A) (a' := a') (a := a)
    (b := b) (b' := b') (B := B) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) true (fun t ht hd => by
      rcases hends t ht hd with rfl | rfl <;> constructor <;> linarith)
    habove hself hP' hper hout Φ hΦ (fun p' hp' u hu he' => hΦW hp' ⟨u, hu, he'⟩)
    (fun t ht => (hΦt t ht).1) (fun t ht => (hΦt t ht).2) (fun x hx => (hΦe x hx).1)
    (fun x hx => (hΦe x hx).2)
  set M : SurfaceLink S := ⟨L.numComponents, g, hg⟩
  have hnew : ∀ y ∈ M.shadowImage, y ∈ c '' N ∨
      ∃ x : Fin L.numComponents × ℝ, L.shadow x.1 x.2 = y ∧
        ∀ t ∈ Icc a b, ¬SameParam x (i, t) := by
    intro y hy
    obtain ⟨j, t, rfl⟩ : ∃ (j : Fin L.numComponents) (t : ℝ), (g j t).1 = y := by
      simpa [shadowImage, shadow, M] using hy
    rw [hproj]
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      obtain ⟨k, hk⟩ : ∃ k : ℤ, t + k ∈ Ico a (a + 1) := ⟨-⌊t - a⌋, by
        simp only [Int.cast_neg]
        constructor <;> linarith [Int.floor_le (t - a), Int.lt_floor_add_one (t - a)]⟩
      have hPk : P' (t + k) = P' t := by simpa using (hper.int_mul k) t
      rw [← hPk]
      rcases le_or_gt (t + k) b with htb | htb
      · refine .inl ⟨_, bigonDetour_mem he hla hlb.le
          ⟨by linarith [hk.1], by linarith⟩, (hPQ _ ⟨hk.1, htb⟩).symm⟩
      · refine .inr ⟨(j, t + k), (hout _ ⟨htb.le, hk.2.le⟩).symm, ?_⟩
        rintro t' ht' ⟨-, m, hm⟩
        simp only at hm
        have : (m : ℝ) < 1 ∧ -1 < (m : ℝ) := ⟨by linarith [hk.1, ht'.2], by linarith [hk.2, ht'.1]⟩
        norm_cast at this
        obtain rfl : m = 0 := by omega
        simp only [Int.cast_zero, add_zero] at hm
        linarith [ht'.2]
    · rw [Function.update_of_ne hj]
      exact .inr ⟨(j, t), rfl, fun t' _ ⟨hji, _⟩ => hj hji⟩
  refine ⟨M, hiso, hnew, fun w hw => ?_, fun u hu' => ?_⟩
  · refine mem_iUnion.2 ⟨i, s + w, ?_⟩
    show (g i (s + w)).1 = _
    rw [hproj, Function.update_self, hPQ _ ⟨by linarith [hw.1], by linarith [hw.2]⟩]
    simp only [Q, add_sub_cancel_left]
  · refine mem_iUnion.2 ⟨p.1, p.2 + δ * u, ?_⟩
    show (g p.1 (p.2 + δ * u)).1 = _
    rw [hproj, h.axis u ⟨by linarith [hu'.1], by linarith [hu'.2]⟩]
    rcases eq_or_ne p.1 i with hpi | hpi
    · rw [hpi, Function.update_self]
      set t := p.2 + δ * u
      obtain ⟨k, hk⟩ : ∃ k : ℤ, t + k ∈ Ico a (a + 1) := ⟨-⌊t - a⌋, by
        simp only [Int.cast_neg]
        constructor <;> linarith [Int.floor_le (t - a), Int.lt_floor_add_one (t - a)]⟩
      rw [show P' t = P' (t + k) by simpa using ((hper.int_mul k) t).symm,
        ← L.shadow_add_int i t k]
      refine hout _ ⟨le_of_not_gt fun htb => ?_, hk.2.le⟩
      have hsp : SameParam (p.1, p.2 + δ * u) (i, t + k) := ⟨hpi, k, rfl⟩
      have hnd := hb.free_lower u hu'
      have hsub : (u, (0 : ℝ)) ∈ edgeRect lb r :=
        mem_edgeRect.2 ⟨⟨by linarith [hu'.1], by linarith [hu'.2]⟩, neg_lt_zero.2 hr, hr⟩
      have hsh : c (u, 0) = L.shadow i (t + k) := by
        rw [h.axis u ⟨by linarith [hu'.1], by linarith [hu'.2]⟩]
        exact L.shadow_eq_of_sameParam hsp
      rcases lt_trichotomy (t + k) s with h₁ | h₁ | h₁
      · have := h.injOn hsub (show ((0 : ℝ), t + k - s) ∈ edgeRect lb r from
          ⟨⟨neg_lt_zero.2 hr, by linarith⟩, by linarith [hk.1], by linarith⟩) (by
          rw [hsh, h.left _ (habs (by linarith [hk.1]) (by linarith)), add_sub_cancel])
        exact hu'.1.ne' (Prod.ext_iff.1 this).1
      · exact hnd (L.isDoublePoint_congr hsp.symm (h₁ ▸ hb.isDoublePoint.1))
      rcases lt_trichotomy (t + k) (s + la) with h₂ | h₂ | h₂
      · exact hb.not_sameParam_inner hu' (w := t + k - s) ⟨by linarith, by linarith⟩
          (by rwa [add_sub_cancel])
      · exact hnd (L.isDoublePoint_congr hsp.symm (h₂ ▸ hb.isDoublePoint.2.1))
      · have := h.injOn hsub (show (lb, la - (t + k - s)) ∈ edgeRect lb r from
          ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩) (by
          rw [hsh, h.right _ (habs (by linarith) (by linarith)),
            show s + la - (la - (t + k - s)) = t + k by ring])
        exact hu'.2.ne (Prod.ext_iff.1 this).1
    · exact (Function.update_of_ne hpi _ _).symm ▸ rfl

/-- A bigon whose far corners share a region can be retracted to a link that is not cellular. -/
theorem IsTopBigon.exists_isIsotopic_not_isCellular (hb : L.IsTopBigon i s la p δ lb)
    (hL : L.IsGeneric) (hc : L.IsCellular) {left : Bool}
    (hleft : left = true ↔ ¬IsPositiveFrame (S.orientation.orient (L.shadow p.1 p.2))
      (planeFrame (L.shadowVelocity p.1 p.2) (L.shadowVelocity i s)))
    (hfar : L.edgeRegion p.1 p.2 (decide (δ < 0)) left =
      L.edgeRegion p.1 (p.2 + δ * lb) (decide (0 < δ)) left) :
    ∃ M, L.IsIsotopic M ∧ ¬M.IsCellular := by
  obtain ⟨c, r, h, hbigon⟩ := hb.exists_isBigonStrip hL hc
  have hr := h.pos
  have hla := hb.upper_pos
  have hlb := hb.lower_pos
  have hla1 := hb.lengths.1
  have h2b := h.two_mul_lt
  set η := r / 2 with hη
  obtain ⟨γ, hγ⟩ := h.joinedIn_far hb.dir hL hleft hfar (η := η) (by linarith) (by linarith)
  set T : Set S.carrier := range γ with hTdef
  have hT : IsCompact T := isCompact_range γ.continuous
  obtain ⟨r₁, hr₁, hr₁T⟩ := exists_edgeRect_subset hlb.le
    (h.smoothOn.continuousOn.isOpen_inter_preimage (isOpen_edgeRect lb r)
      hT.isClosed.isOpen_compl) fun u hu => ⟨mem_edgeRect.2
        ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, neg_lt_zero.2 hr, hr⟩, by
      rintro ⟨τ, hτ⟩
      refine hγ τ (hτ ▸ ?_)
      show c (u, 0) ∈ L.shadowImage
      rw [h.axis u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
      exact mem_iUnion.2 ⟨p.1, mem_range_self _⟩⟩
  set e := min (min r₁ η) (1 - la) / 24 with he_def
  have he : 0 < e := by
    rw [he_def]
    have : 0 < min (min r₁ η) (1 - la) := lt_min (lt_min hr₁ (by linarith)) (by linarith)
    linarith
  have he₁ : 24 * e ≤ r₁ ∧ 24 * e ≤ η ∧ 24 * e ≤ 1 - la := by
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [min_le_left (min r₁ η) (1 - la), min_le_right (min r₁ η) (1 - la),
        min_le_left r₁ η, min_le_right r₁ η]
  obtain ⟨he₁, he₂, he₃⟩ := he₁
  obtain ⟨M, hiso, hnew, hdetour, haxis⟩ :=
    h.exists_isIsotopic_detour hb hbigon hL he (by linarith) he₃
  refine ⟨M, hiso, ?_⟩
  -- regions of the strips
  set K : Set (ℝ × ℝ) := Icc 0 lb ×ˢ Icc (-3 * e) 0
  set N : Set (ℝ × ℝ) := Icc 0 lb ×ˢ Icc (-3 * e) (-e)
  have hNK : N ⊆ K := Set.prod_mono le_rfl (Icc_subset_Icc le_rfl (by linarith))
  have hKr : K ⊆ edgeRect lb r := fun z ⟨h₁, h₂⟩ => mem_edgeRect.2
    ⟨⟨by linarith [h₁.1], by linarith [h₁.2]⟩, by linarith [h₂.1], by linarith [h₂.2]⟩
  have hKT : ∀ z ∈ K, c z ∉ T := fun z hz => (hr₁T (mem_edgeRect.2
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1],
      by linarith [hz.2.2]⟩ : z ∈ edgeRect lb r₁)).2
  have habs : ∀ {x : ℝ}, -r < x → x < r → |x| < r := fun h₁ h₂ => abs_lt.2 ⟨h₁, h₂⟩
  have hoff : ∀ z ∈ edgeRect lb r, z ∉ N → z.2 ≠ 0 →
      (z.1 ≠ 0 ∧ z.1 ≠ lb ∨ |z.2| ≤ 3 * e) → c z ∉ M.shadowImage := by
    intro z hz hzN hz2 hcase hy
    rcases hnew _ hy with ⟨z', hz', he'⟩ | ⟨x, hx, hxout⟩
    · exact hzN (h.injOn (hKr (hNK hz')) hz he' ▸ hz')
    · obtain ⟨u, v⟩ := z
      simp only at hz2 hcase
      rcases h.eq_shadow _ hz x hx with ⟨e0, -⟩ | ⟨e0, hs⟩ | ⟨e0, hs⟩
      · exact hz2 e0
      · obtain rfl : u = 0 := e0
        have hv := hcase.resolve_left (by simp)
        exact hxout (s + v) ⟨by linarith [(abs_le.1 hv).1], by linarith [(abs_le.1 hv).2]⟩ hs
      · obtain rfl : u = lb := e0
        have hv := hcase.resolve_left (by simp)
        exact hxout (s + la - v) ⟨by linarith [(abs_le.1 hv).2],
          by linarith [(abs_le.1 hv).1]⟩ hs
  -- the strip between the two sides
  set a₁ := lb / 3 with ha₁
  set b₁ := 2 * lb / 3 with hb₁
  set m := -e / 2 with hm_def
  have hbox : Icc a₁ b₁ ×ˢ Icc (-e) 0 ⊆ edgeRect lb r := fun z ⟨h₁, h₂⟩ => mem_edgeRect.2
    ⟨⟨by linarith [h₁.1], by linarith [h₁.2]⟩, by linarith [h₂.1], by linarith [h₂.2]⟩
  have hrim : ∀ u ∈ Icc a₁ b₁, c (u, -e) ∈ M.shadowImage ∧ c (u, 0) ∈ M.shadowImage :=
    fun u hu => by
    obtain ⟨w, hw, hwe⟩ := exists_bigonDetour_eq (lb := lb) he hla
      (u := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨hwe ▸ hdetour w hw, haxis u ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  have hrimoff : ∀ z ∈ Icc a₁ b₁ ×ˢ Ioo (-e) 0, c z ∉ M.shadowImage := fun z ⟨h₁, h₂⟩ =>
    hoff z (hbox ⟨h₁, Ioo_subset_Icc_self h₂⟩) (fun hN => by linarith [hN.2.2, h₂.1]) h₂.2.ne
      (.inl ⟨by linarith [h₁.1], by linarith [h₁.2]⟩)
  -- the way round
  set hor : Set S.carrier := c '' (Icc (-η) a₁ ×ˢ {m})
  set hor' : Set S.carrier := c '' (Icc b₁ (lb + η) ×ˢ {m})
  set ver : Set S.carrier := c '' ({-η} ×ˢ Icc (-η) m)
  set ver' : Set S.carrier := c '' ({lb + η} ×ˢ Icc (-η) m)
  have hpre : ∀ {U V : Set ℝ}, IsPreconnected U → IsPreconnected V → U ×ˢ V ⊆ edgeRect lb r →
      IsPreconnected (c '' (U ×ˢ V)) := fun hU hV hUV =>
    (hU.prod hV).image _ (h.smoothOn.continuousOn.mono hUV)
  have hmm : -η ≤ m ∧ m < 0 := ⟨by linarith, by linarith⟩
  have hHr : Icc (-η) (lb + η) ×ˢ Icc (-η) m ⊆ edgeRect lb r := fun z ⟨h₁, h₂⟩ => mem_edgeRect.2
    ⟨⟨by linarith [h₁.1], by linarith [h₁.2]⟩, by linarith [h₂.1], by linarith [h₂.2]⟩
  have hR : Icc (-η) a₁ ⊆ Icc (-η) (lb + η) ∧ Icc b₁ (lb + η) ⊆ Icc (-η) (lb + η) :=
    ⟨Icc_subset_Icc le_rfl (by linarith), Icc_subset_Icc (by linarith) le_rfl⟩
  have hmI : ({m} : Set ℝ) ⊆ Icc (-η) m := singleton_subset_iff.2 ⟨hmm.1, le_rfl⟩
  have hηI : ({-η} : Set ℝ) ⊆ Icc (-η) (lb + η) :=
    singleton_subset_iff.2 ⟨le_rfl, by linarith⟩
  have hηI' : ({lb + η} : Set ℝ) ⊆ Icc (-η) (lb + η) :=
    singleton_subset_iff.2 ⟨by linarith, le_rfl⟩
  set C : Set S.carrier := hor ∪ ver ∪ T ∪ ver' ∪ hor'
  have hC : IsPreconnected C := by
    refine ((((hpre isPreconnected_Icc isPreconnected_singleton ?_).union' ?_
      (hpre isPreconnected_singleton isPreconnected_Icc ?_)).union' ?_
      (isPreconnected_range γ.continuous)).union' ?_
      (hpre isPreconnected_singleton isPreconnected_Icc ?_)).union' ?_
      (hpre isPreconnected_Icc isPreconnected_singleton ?_)
    · exact (Set.prod_mono hR.1 hmI).trans hHr
    · exact ⟨c (-η, m), ⟨(-η, m), ⟨⟨le_rfl, by linarith⟩, rfl⟩, rfl⟩,
        ⟨(-η, m), ⟨rfl, hmm.1, le_rfl⟩, rfl⟩⟩
    · exact (Set.prod_mono hηI le_rfl).trans hHr
    · exact ⟨c (-η, -η), .inr ⟨(-η, -η), ⟨rfl, le_rfl, hmm.1⟩, rfl⟩, 0, γ.source⟩
    · exact ⟨c (lb + η, -η), .inr ⟨1, γ.target⟩,
        ⟨(lb + η, -η), ⟨rfl, le_rfl, hmm.1⟩, rfl⟩⟩
    · exact (Set.prod_mono hηI' le_rfl).trans hHr
    · exact ⟨c (lb + η, m), .inr ⟨(lb + η, m), ⟨rfl, hmm.1, le_rfl⟩, rfl⟩,
        ⟨(lb + η, m), ⟨⟨by linarith, le_rfl⟩, rfl⟩, rfl⟩⟩
    · exact (Set.prod_mono hR.2 hmI).trans hHr
  -- points of the way round off the piece and off the strip
  have hgood : ∀ y ∈ C, y ∉ M.shadowImage ∧ y ∉ c '' (Ioo a₁ b₁ ×ˢ Icc (-e) 0) := by
    intro y hy
    have hseg : ∀ z ∈ Icc (-η) (lb + η) ×ˢ Icc (-η) m,
        (z.2 = m ∧ z.1 ∉ Ioo a₁ b₁ ∨ z.1 = -η ∨ z.1 = lb + η) →
        c z ∉ M.shadowImage ∧ c z ∉ c '' (Ioo a₁ b₁ ×ˢ Icc (-e) 0) := by
      intro z hz hcase
      refine ⟨hoff z (hHr hz) ?_ (hz.2.2.trans_lt hmm.2).ne ?_, fun ⟨z', hz', he'⟩ => ?_⟩
      · intro hN
        rcases hcase with ⟨h₁, -⟩ | h₁ | h₁
        · linarith [hN.2.2]
        · linarith [hN.1.1]
        · linarith [hN.1.2]
      · rcases hcase with ⟨h₁, -⟩ | h₁ | h₁
        · exact .inr (by rw [h₁, abs_le]; constructor <;> linarith)
        · exact .inl ⟨by linarith, by linarith⟩
        · exact .inl ⟨by linarith, by linarith⟩
      · have := h.injOn (hbox ⟨Ioo_subset_Icc_self hz'.1, hz'.2⟩) (hHr hz) he'
        rw [← this] at hcase
        rcases hcase with ⟨-, h₁⟩ | h₁ | h₁
        · exact h₁ hz'.1
        · linarith [hz'.1.1]
        · linarith [hz'.1.2]
    rcases hy with (((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | hy) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · exact hseg z ⟨hR.1 hz.1, hmI hz.2⟩ (.inl ⟨hz.2, fun h' => by linarith [hz.1.2, h'.1]⟩)
    · exact hseg z ⟨hηI hz.1, hz.2⟩ (.inr (.inl hz.1))
    · refine ⟨fun hM => ?_, fun ⟨z, hz, he'⟩ => hKT z ?_ (he' ▸ hy)⟩
      · rcases hnew y hM with ⟨z, hz, he'⟩ | ⟨x, hx, -⟩
        · exact hKT z (hNK hz) (he' ▸ hy)
        · obtain ⟨τ, rfl⟩ := hy
          exact hγ τ (mem_iUnion.2 ⟨x.1, x.2, hx⟩)
      · exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], hz.2.2⟩
    · exact hseg z ⟨hηI' hz.1, hz.2⟩ (.inr (.inr hz.1))
    · exact hseg z ⟨hR.2 hz.1, hmI hz.2⟩ (.inl ⟨hz.2, fun h' => by linarith [hz.1.1, h'.2]⟩)
  exact M.not_isCellular_of_crossedStrip (c := c) (a := a₁) (b := b₁) (d := -e) (e := 0) (m := m)
    (by linarith) ⟨by linarith, hmm.2⟩ (h.smoothOn.continuousOn.mono hbox)
    (h.injOn.mono hbox)
    (h.isOpen_image (isOpen_Ioo.prod isOpen_Ioo)
      ((Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hbox))
    hrim hrimoff hC (Set.disjoint_left.2 fun y hy => (hgood y hy).1)
    (Set.disjoint_left.2 fun y hy => (hgood y hy).2)
    (.inl (.inl (.inl (.inl ⟨(a₁, m), ⟨⟨by linarith, le_rfl⟩, rfl⟩, rfl⟩))))
    (.inr ⟨(b₁, m), ⟨⟨le_rfl, by linarith⟩, rfl⟩, rfl⟩)

end SurfaceLink

end Canon
