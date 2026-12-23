import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.CapSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.GeneralPosition

/-!
# Sheets after surgery along a piece

When a sheet is the level of `H` in an open set, the surgery of `H` along a piece gives a turn of
the sheet: it agrees with the old one off the core of the zone, has Euler characteristic two more
and each of its components reaches one of the two caps.

## Main definitions

* `Canon.Sutured.CapFrame`, `Canon.Sutured.CapFrame.newSheet`

## Main results

* `Canon.Sutured.CapFrame.exists_hasEulerChar`
* `Canon.Sutured.CapFrame.exists_mem_caps`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A turned map is unchanged where the turn is zero. -/
theorem turn_eq_self {f : N → ℂ} {v : N → ℝ} {x : N} (hv : v x = 0) : turn f v x = f x := by
  simp [turn, hv]

/-- A sheet that in the open set `U` is the zero level of `H`, which is its angle up to the sign
`ε`, and the piece `D` of the level `G = 0` there along which it is to be cut. -/
structure CapFrame (f : N → ℂ) (U : Set N) (G H : N → ℝ) (D : Set N) (c ε : ℝ) : Prop where
  isCircleSheet : IsCircleSheet f
  isOpen : IsOpen U
  contMDiff_fst : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G
  contMDiff_snd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H
  isCompact : IsCompact D
  eq : D = {x | x ∈ U ∧ G x = 0 ∧ 0 ≤ H x}
  height_mem : c ∈ Ioo (0 : ℝ) 1
  sign : ε = 1 ∨ ε = -1
  mem_Ioo : ∀ x ∈ U, H x ∈ Ioo (-1 : ℝ) 1
  angle : ∀ x ∈ U, f x = (Circle.exp (2 * π * (ε * H x)) : ℂ)

namespace CapFrame

variable {f : N → ℂ} {U D : Set N} {G H : N → ℝ} {c ε : ℝ}

/-- The sheet after the surgery. -/
def newSheet (_h : CapFrame f U G H D c ε) (S : CapSurgery U G H D c) : N → ℂ :=
  turn f fun x => ε * (S.newFun x - H x)

variable (h : CapFrame f U G H D c ε) (S : CapSurgery U G H D c)
include h

theorem ne_zero_sign : ε ≠ 0 := by rcases h.sign with rfl | rfl <;> norm_num

theorem newSheet_eq_of_notMem {x : N} (hx : x ∉ S.support) : h.newSheet S x = f x :=
  turn_eq_self (by simp [S.eqOn hx])

theorem eventuallyEq_newSheet [T2Space N] {x : N} (hx : x ∉ S.support) :
    h.newSheet S =ᶠ[𝓝 x] f :=
  eventually_of_mem (S.isCompact_support.isClosed.isOpen_compl.mem_nhds hx)
    fun _ hy => h.newSheet_eq_of_notMem S hy

theorem newFun_mem_Ioo {x : N} (hx : x ∈ U) : S.newFun x ∈ Ioo (-1 : ℝ) 1 :=
  S.mapsTo (Ioo (-1) 1) (convex_Ioo _ _)
    ⟨by linarith [h.height_mem.2], by linarith [h.height_mem.1]⟩ h.mem_Ioo hx

theorem angle_new {x : N} (hx : x ∈ U) :
    h.newSheet S x = (Circle.exp (2 * π * (ε * S.newFun x)) : ℂ) := by
  show f x * _ = _
  rw [h.angle x hx, ← Circle.coe_mul, ← Circle.exp_add]
  ring_nf

private theorem exp_eq_one_iff {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (Circle.exp (2 * π * (ε * t)) : ℂ) = 1 ↔ t = 0 := by
  refine ⟨fun he => ?_, fun h0 => by simp [h0]⟩
  obtain ⟨n, hn⟩ := (exp_two_pi_eq_iff (s := ε * t) (t := 0)).1 (by
    rw [mul_zero, Circle.exp_zero]; exact Circle.coe_eq_one.1 he)
  have hn2 : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := by
    rcases h.sign with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]
  have hn0 : n = 0 := by
    have : (-1 : ℤ) < n := by exact_mod_cast hn2.1
    have : n < (1 : ℤ) := by exact_mod_cast hn2.2
    omega
  rw [hn0, Int.cast_zero, add_zero] at hn
  exact (mul_eq_zero.1 hn).resolve_left h.ne_zero_sign

theorem eq_one_iff {x : N} (hx : x ∈ U) : f x = 1 ↔ H x = 0 := by
  rw [h.angle x hx, h.exp_eq_one_iff (h.mem_Ioo x hx)]

theorem newSheet_eq_one_iff {x : N} (hx : x ∈ U) : h.newSheet S x = 1 ↔ S.newFun x = 0 := by
  rw [h.angle_new S hx, h.exp_eq_one_iff (h.newFun_mem_Ioo S hx)]

/-- The new sheet misses the level `G = 0` in `U`. -/
theorem newSheet_ne_one {x : N} (hx : x ∈ U) (hG : G x = 0) : h.newSheet S x ≠ 1 := fun he =>
  S.ne_zero x hx hG ((h.newSheet_eq_one_iff S hx).1 he)

/-- Off the core of the zone the sheets are equal. -/
theorem newSheet_eq_one_iff_of_notMem {x : N} (hx : ¬ (x ∈ S.zone ∧ |G x| < S.width)) :
    h.newSheet S x = 1 ↔ f x = 1 := by
  by_cases hU : x ∈ U
  · rw [h.newSheet_eq_one_iff S hU, h.eq_one_iff hU, S.eq_zero_iff x hx]
  · rw [h.newSheet_eq_of_notMem S fun hs => hU (S.support_subset hs)]

/-- In `U` the derivative of the imaginary part at the sheet. -/
theorem mfderiv_im {x : N} (hx : x ∈ U) {f' : N → ℂ} {H' : N → ℝ}
    (hH : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) H' x)
    (ha : ∀ y ∈ U, f' y = (Circle.exp (2 * π * (ε * H' y)) : ℂ)) (h0 : H' x = 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f' y).im) x v) =
      2 * π * (ε * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H' x v)) := by
  have hm := (hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) ε x).mul hH.hasMFDerivAt
  rw [mfderiv_im_of_angle (θ := fun y => ε * H' y) (n := 0) hm.mdifferentiableAt
    (eventually_of_mem (h.isOpen.mem_nhds hx) ha) (by simp [h0]) v]
  rw [show (fun y => ε * H' y) = (fun _ => ε) * H' from rfl, hm.mfderiv]
  show 2 * π * (ε * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H' x v) + H' x * 0) = _
  rw [mul_zero, add_zero]

theorem isCircleSheet_newSheet [T2Space N] : IsCircleSheet (h.newSheet S) := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => ε * (S.newFun x - H x) :=
    contMDiff_const.mul (S.contMDiff.sub h.contMDiff_snd)
  refine ⟨contMDiff_turn h.isCircleSheet.contMDiff hv, norm_turn h.isCircleSheet.norm_eq_one _,
    fun x hx => ?_⟩
  by_cases hxs : x ∈ S.support
  · have hU := S.support_subset hxs
    have hH' := (h.newSheet_eq_one_iff S hU).1 hx
    have hreg : H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0 := fun h0 hd => by
      refine h.isCircleSheet.regular x ((h.eq_one_iff hU).2 h0) (ContinuousLinearMap.ext
        fun (v : EuclideanSpace ℝ (Fin 3)) => ?_)
      have := h.mfderiv_im hU ((h.contMDiff_snd x).mdifferentiableAt hd0) h.angle h0 v
      rw [hd] at this
      exact this.trans (by show 2 * π * (ε * 0) = 0; ring)
    intro hd
    refine S.regular x hU hH' hreg (ContinuousLinearMap.ext
      fun (v : EuclideanSpace ℝ (Fin 3)) => ?_)
    have := h.mfderiv_im hU ((S.contMDiff x).mdifferentiableAt hd0)
      (fun y hy => h.angle_new S hy) hH' v
    rw [hd] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left two_pi_pos.ne')).resolve_left
      h.ne_zero_sign
  · have he := h.eventuallyEq_newSheet S hxs
    rw [show (fun y => (h.newSheet S y).im) = Complex.im ∘ h.newSheet S from rfl,
      (he.fun_comp Complex.im).mfderiv_eq]
    exact h.isCircleSheet.regular x (he.self_of_nhds ▸ hx)

omit h in
/-- The two caps, copies of the piece. -/
theorem isCompact_capPlus [IsManifold (𝓡 3) ∞ N] (hD : IsCompact D) :
    IsCompact {x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ S.width ∧ 0 < G x} ∧
      IsCompact {x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ S.width ∧ G x < 0} := by
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := And.intro S.capPlus S.capMinus
  have := isCompact_iff_compactSpace.1 hD
  exact ⟨isCompact_iff_compactSpace.2 a.symm.compactSpace,
    isCompact_iff_compactSpace.2 b.symm.compactSpace⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

/-- A function that is negative on the collar and the caps and positive on the rest of the two
sheets, with edge transversal to both. -/
theorem exists_separator :
    ∃ s : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s ∧ ∀ x, f x = 1 ∨ h.newSheet S x = 1 →
      (s x ≤ 0 ↔ x ∈ S.zone ∧ |G x| ≤ S.width) ∧
      (0 ≤ s x ↔ ¬ (x ∈ S.zone ∧ |G x| < S.width)) ∧
      (s x = 0 → (f x = 1 → Surjective
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((f y).im, s y)) x)) ∧
        (h.newSheet S x = 1 → Surjective
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((h.newSheet S y).im, s y)) x))) := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set C : Set N := {x | x ∈ S.zone ∧ H x = 0 ∧ |G x| ≤ S.width} ∪
    {x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ S.width}
  have hC : IsCompact C := S.isCompact_collar.union S.isCompact_caps
  have hCz : C ⊆ S.zone := fun x hx => hx.elim (·.1) (·.1)
  obtain ⟨L, hL, hCL, hLz⟩ := exists_compact_between hC S.isOpen_zone hCz
  obtain ⟨ρ, hρ1, hρ0, hρI⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤) hC.isClosed hCL
  set w := S.width
  refine ⟨fun x => ρ x * (G x ^ 2 - w ^ 2) + (1 - ρ x),
    (ρ.contMDiff.mul ((h.contMDiff_fst.mul h.contMDiff_fst).congr
      (fun x => pow_two (G x)) |>.sub contMDiff_const)).add
      (contMDiff_const.sub ρ.contMDiff), fun x hx => ?_⟩
  have hin : x ∈ S.zone → |G x| ≤ w → x ∈ C := fun hz hw =>
    hx.imp (fun h1 => ⟨hz, (h.eq_one_iff (S.zone_subset hz)).1 h1, hw⟩)
      fun h1 => ⟨hz, (h.newSheet_eq_one_iff S (S.zone_subset hz)).1 h1, hw⟩
  have hout : ¬ (x ∈ S.zone ∧ |G x| ≤ w) → 0 < ρ x * (G x ^ 2 - w ^ 2) + (1 - ρ x) := fun hn => by
    by_cases hz : x ∈ S.zone
    · have : w ^ 2 < G x ^ 2 := by
        rw [← sq_abs (G x)]
        exact pow_lt_pow_left₀ (not_le.1 fun hw => hn ⟨hz, hw⟩) S.width_pos.le two_ne_zero
      rcases eq_or_lt_of_le (hρI x).2 with h1 | h1
      · rw [h1]; linarith
      · nlinarith [(hρI x).1]
    · rw [hρ0 x fun hxL => hz (hLz hxL)]
      norm_num
  have hsq : ∀ y : N, |G y| ≤ w ↔ G y ^ 2 ≤ w ^ 2 := fun y => by
    rw [← sq_abs (G y), pow_le_pow_iff_left₀ (abs_nonneg _) S.width_pos.le two_ne_zero]
  refine ⟨⟨fun hs => by_contra fun hn => by linarith [hout hn], fun ⟨hz, hw⟩ => ?_⟩,
    ⟨fun hs ⟨hz, hw⟩ => ?_, fun hn => ?_⟩, fun hs0 => ?_⟩
  · show ρ x * _ + _ ≤ 0
    rw [hρ1.self_of_nhdsSet _ (hin hz hw)]
    linarith [(hsq x).1 hw]
  · have h2 : G x ^ 2 < w ^ 2 := by
      rw [← sq_abs (G x)]
      exact pow_lt_pow_left₀ hw (abs_nonneg _) two_ne_zero
    change 0 ≤ ρ x * (G x ^ 2 - w ^ 2) + (1 - ρ x) at hs
    rw [hρ1.self_of_nhdsSet _ (hin hz hw.le)] at hs
    linarith
  · by_cases hle : x ∈ S.zone ∧ |G x| ≤ w
    · have heq : |G x| = w := le_antisymm hle.2 (not_lt.1 fun hlt => hn ⟨hle.1, hlt⟩)
      show 0 ≤ ρ x * _ + _
      rw [hρ1.self_of_nhdsSet _ (hin hle.1 hle.2), ← sq_abs (G x), heq]
      linarith
    · exact (hout hle).le
  change ρ x * (G x ^ 2 - w ^ 2) + (1 - ρ x) = 0 at hs0
  obtain ⟨hz, hw⟩ : x ∈ S.zone ∧ |G x| ≤ w := by_contra fun hn => (hout hn).ne' hs0
  have heq : |G x| = w := by
    refine le_antisymm hw (le_of_not_gt fun hlt => ?_)
    have h2 : G x ^ 2 < w ^ 2 := by
      rw [← sq_abs (G x)]
      exact pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
    rw [hρ1.self_of_nhdsSet _ (hin hz hw)] at hs0
    linarith
  have hev : (fun y => ρ y * (G y ^ 2 - w ^ 2) + (1 - ρ y)) =ᶠ[𝓝 x]
      fun y => G y ^ 2 - w ^ 2 :=
    (hρ1.filter_mono (nhds_le_nhdsSet (hin hz hw))).mono fun y hy => by simp [hy]
  have hsG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => G y ^ 2 - w ^ 2) x :=
    ((((h.contMDiff_fst.mul h.contMDiff_fst).congr (fun x => pow_two (G x))).sub
      contMDiff_const) x).mdifferentiableAt hd0
  have hconv : ∀ {f' : N → ℂ} {H' : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f' →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H' → (∀ y ∈ U, f' y = (Circle.exp (2 * π * (ε * H' y)) : ℂ)) →
      H' x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y ^ 2 - w ^ 2, H' y)) x) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => ((f' y).im, ρ y * (G y ^ 2 - w ^ 2) + (1 - ρ y))) x) := by
    intro f' H' hf' hH' ha h0 ht q
    obtain ⟨v, hv⟩ :=
      ht (((show ℝ × ℝ from q).2, (show ℝ × ℝ from q).1 / (2 * π * ε)) : ℝ × ℝ)
    have hHd := (hH' x).mdifferentiableAt hd0
    have h1 := (mfderiv_pair_apply hsG hHd v).symm.trans hv
    have hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f' y).im) x :=
      (Complex.imCLM.contMDiff.comp hf').mdifferentiableAt hd0
    refine ⟨v, (mfderiv_pair_apply hi (hsG.congr_of_eventuallyEq hev) v).trans
      (Prod.ext ?_ ?_)⟩
    · show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f' y).im) x v) = _
      rw [h.mfderiv_im (S.zone_subset hz) hHd ha h0 v,
        show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H' x v) = _ from congrArg Prod.snd h1]
      have := h.ne_zero_sign
      field_simp
    · show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) _ x v) = _
      rw [hev.mfderiv_eq]
      exact congrArg Prod.fst h1
  obtain ⟨ht1, ht2⟩ := S.transverse x hz heq (hx.imp (h.eq_one_iff (S.zone_subset hz)).1
    (h.newSheet_eq_one_iff S (S.zone_subset hz)).1)
  exact ⟨fun h1 => hconv h.isCircleSheet.contMDiff h.contMDiff_snd h.angle
      ((h.eq_one_iff (S.zone_subset hz)).1 h1) ht1,
    fun h1 => hconv (h.isCircleSheet_newSheet S).contMDiff S.contMDiff
      (fun y hy => h.angle_new S hy) ((h.newSheet_eq_one_iff S (S.zone_subset hz)).1 h1) ht2⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The part of the two sheets off the core. -/
theorem rest_eq : {x | f x = 1} \ {x | x ∈ S.zone ∧ |G x| < S.width} =
    {x | h.newSheet S x = 1} \ {x | x ∈ S.zone ∧ |G x| < S.width} := by
  ext x
  exact ⟨fun hx => ⟨(h.newSheet_eq_one_iff_of_notMem S hx.2).2 hx.1, hx.2⟩,
    fun hx => ⟨(h.newSheet_eq_one_iff_of_notMem S hx.2).1 hx.1, hx.2⟩⟩

/-- The Euler characteristic grows by two for a disc. -/
theorem exists_hasEulerChar (hN : IsOrientableManifold 3 N) (hχD : HasEulerChar D 1) :
    ∃ χ, HasEulerChar ↥{x | f x = 1} χ ∧
      HasEulerChar ↥({x | f x = 1} \ {x | x ∈ S.zone ∧ |G x| < S.width}) χ ∧
      HasEulerChar ↥{x | h.newSheet S x = 1} (χ + 2) := by
  obtain ⟨s, hs, hsp⟩ := h.exists_separator S
  set f' := h.newSheet S
  set Q₀ : Set N := {x | f x = 1} \ {x | x ∈ S.zone ∧ |G x| < S.width}
  have hf' := h.isCircleSheet_newSheet S
  obtain ⟨k, hk, -⟩ := h.isCircleSheet.exists_isLevelPart hs fun x hx h0 =>
    ((hsp x (Or.inl hx)).2.2 h0).1 hx
  have hQ₀ : Q₀ = {x | f x = 1} ∩ {x | 0 ≤ s x} := by
    ext x
    exact ⟨fun hx => ⟨hx.1, ((hsp x (Or.inl hx.1)).2.1).2 hx.2⟩,
      fun hx => ⟨hx.1, ((hsp x (Or.inl hx.1)).2.1).1 hx.2⟩⟩
  obtain ⟨-, χ, hχ, -⟩ := exists_hasEulerChar_levelPart hN hk.isCompactSide hk.contMDiff hk.isOpen
    hk.eq hk.isCompact hk.regular hk.transverse
  rw [← hQ₀] at hχ
  have hclosed : IsClosed Q₀ := hQ₀ ▸ hk.isCompact.isClosed
  have hsplit : ∀ (F : N → ℂ) (Z : Set N), IsCircleSheet F → (∀ x, F x = 1 → f x = 1 ∨ f' x = 1) →
      IsClosed Z → Z = {x | F x = 1} ∩ {x | x ∈ S.zone ∧ |G x| ≤ S.width} →
      ({x | F x = 1} \ {x | x ∈ S.zone ∧ |G x| < S.width} = Q₀) →
      (∀ x, F x = 1 → s x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((F y).im, s y)) x)) →
      IsLevelSplit {x | F x = 1} Z Q₀ {x | 0 < (F x).re} (fun y => (F y).im) s := by
    intro F Z hF hmem hZ hZe hQe htr
    refine ⟨isOpen_lt continuous_const (Complex.continuous_re.comp hF.contMDiff.continuous),
      Complex.imCLM.contMDiff.comp hF.contMDiff, hs,
      (isClosed_eq hF.contMDiff.continuous continuous_const).isCompact, hZ, hclosed, ?_,
      fun x hx => ?_, fun x hx => ?_, fun x hx hT => ?_, fun x hx hT => ?_, fun x hx => ?_⟩
    · rw [hZe, ← hQe]
      ext x
      simp only [mem_union, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
      refine ⟨fun h => h.elim (·.1) (·.1), fun h => ?_⟩
      by_cases hc : x ∈ S.zone ∧ |G x| < S.width
      · exact Or.inl ⟨h, hc.1, hc.2.le⟩
      · exact Or.inr ⟨h, hc⟩
    · have h1 : F x = 1 := (hQe.symm.subset hx.2).1
      show 0 < (F x).re
      rw [h1]
      exact one_pos
    · refine ⟨fun (h1 : F x = 1) => by simp [h1], fun hi => ?_⟩
      have hsq := Complex.normSq_apply (F x)
      rw [Complex.normSq_eq_norm_sq, hF.norm_eq_one, hi] at hsq
      exact Complex.ext (by simp; nlinarith [show 0 < (F x).re from hx]) (by simpa using hi)
    · rw [hZe, (hsp x (hmem x hT)).1]
      exact ⟨fun h => h.2, fun h => ⟨hT, h⟩⟩
    · rw [← hQe, (hsp x (hmem x hT)).2.1]
      exact ⟨fun h => h.2, fun h => ⟨hT, h⟩⟩
    · have h1 : F x = 1 := (hQe.symm.subset hx.2).1
      have hs0 : s x = 0 := le_antisymm ((hsp x (hmem x h1)).1.2 (hZe.subset hx.1).2)
        ((hsp x (hmem x h1)).2.1.2 (hQe.symm.subset hx.2).2)
      exact surjective_mfderiv_swap_pair ((hs x).mdifferentiableAt (by simp))
        ((Complex.imCLM.contMDiff.comp hF.contMDiff).mdifferentiableAt (by simp)) (htr x h1 hs0)
  refine ⟨χ, ?_, hχ, ?_⟩
  · have hZe : {x | x ∈ S.zone ∧ H x = 0 ∧ |G x| ≤ S.width} =
        {x | f x = 1} ∩ {x | x ∈ S.zone ∧ |G x| ≤ S.width} := by
      ext x
      exact ⟨fun hx => ⟨(h.eq_one_iff (S.zone_subset hx.1)).2 hx.2.1, hx.1, hx.2.2⟩,
        fun hx => ⟨hx.2.1, (h.eq_one_iff (S.zone_subset hx.2.1)).1 hx.1, hx.2.2⟩⟩
    have hc0 := S.hasEulerChar_collar (-S.width) S.width le_rfl (by linarith [S.width_pos]) le_rfl
    rw [show {x | x ∈ S.zone ∧ H x = 0 ∧ G x ∈ Icc (-S.width) S.width} =
      {x | x ∈ S.zone ∧ H x = 0 ∧ |G x| ≤ S.width} by ext x; simp [abs_le]] at hc0
    simpa using (hsplit f _ h.isCircleSheet (fun x hx => Or.inl hx) S.isCompact_collar.isClosed
      hZe rfl fun x hx h0 => ((hsp x (Or.inl hx)).2.2 h0).1 hx).hasEulerChar hc0 hχ
  · have hZe : {x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ S.width} =
        {x | f' x = 1} ∩ {x | x ∈ S.zone ∧ |G x| ≤ S.width} := by
      ext x
      exact ⟨fun hx => ⟨(h.newSheet_eq_one_iff S (S.zone_subset hx.1)).2 hx.2.1, hx.1, hx.2.2⟩,
        fun hx => ⟨hx.2.1, (h.newSheet_eq_one_iff S (S.zone_subset hx.2.1)).1 hx.1, hx.2.2⟩⟩
    obtain ⟨hPc, hMc⟩ := isCompact_capPlus S h.isCompact
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := And.intro S.capPlus S.capMinus
    have h2 := IsLevelSplit.hasEulerChar_of_disjoint hPc hMc
      (disjoint_left.2 fun x hp hm => lt_asymm hp.2.2.2 hm.2.2.2)
      (hχD.of_homeomorph a.symm) (hχD.of_homeomorph b.symm)
    rw [show {x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ S.width ∧ 0 < G x} ∪
        {x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ S.width ∧ G x < 0} =
        {x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ S.width} from Set.ext fun x =>
      ⟨fun hx => hx.elim (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
        fun hx => (lt_or_gt_of_ne fun h0 => S.ne_zero x (S.zone_subset hx.1) h0 hx.2.1).symm.imp
          (fun hp => ⟨hx.1, hx.2.1, hx.2.2, hp⟩) fun hn => ⟨hx.1, hx.2.1, hx.2.2, hn⟩⟩] at h2
    have h3 := (hsplit f' _ hf' (fun x hx => Or.inr hx) S.isCompact_caps.isClosed hZe
      (h.rest_eq S).symm fun x hx h0 => ((hsp x (Or.inr hx)).2.2 h0).2 hx).hasEulerChar h2 hχ
    rwa [show χ + 2 = 1 + 1 + χ by ring]

/-- A closed relatively open part of the new sheet that avoids the caps is empty when the old sheet
is connected and meets the level `G = 0` at the piece. -/
theorem exists_mem_caps (hc : IsConnected {x | f x = 1}) (hne : (D ∩ {x | H x = 0}).Nonempty)
    {x : N} (hx : h.newSheet S x = 1) :
    ∃ y ∈ connectedComponentIn {x | h.newSheet S x = 1} x,
      y ∈ S.zone ∧ S.newFun y = 0 ∧ |G y| ≤ S.width := by
  set f' := h.newSheet S
  have hf' := h.isCircleSheet_newSheet S
  obtain ⟨k, hk, -⟩ := hf'.exists_isLevelPart (s := fun _ => (1 : ℝ)) contMDiff_const
    fun _ _ h0 => absurd h0 one_ne_zero
  have huniv : {x | f' x = 1} ∩ {_x : N | (0 : ℝ) ≤ 1} = {x | f' x = 1} := by simp
  rw [huniv] at hk
  obtain ⟨hcl, V, hV, hKV⟩ := hk.exists_isOpen_component hx
  set K := connectedComponentIn {x | f' x = 1} x
  by_contra! hno
  have hKf' : K ⊆ {x | f' x = 1} := connectedComponentIn_subset _ _
  have hKout : ∀ y ∈ K, ¬ (y ∈ S.zone ∧ |G y| ≤ S.width) := fun y hy hz =>
    (hno y hy hz.1 ((h.newSheet_eq_one_iff S (S.zone_subset hz.1)).1 (hKf' hy))).not_ge hz.2
  have hKf : K ⊆ {x | f x = 1} := fun y hy =>
    (h.newSheet_eq_one_iff_of_notMem S fun hz => hKout y hy ⟨hz.1, hz.2.le⟩).1 (hKf' hy)
  set C₀ := {y | y ∈ S.zone ∧ H y = 0 ∧ |G y| ≤ S.width}
  have : PreconnectedSpace {x | f x = 1} := Subtype.preconnectedSpace hc.isPreconnected
  have hclop : IsClopen (Subtype.val ⁻¹' K : Set {x | f x = 1}) := by
    refine ⟨hcl.preimage continuous_subtype_val,
      isOpen_induced_iff.2 ⟨V \ C₀, hV.sdiff S.isCompact_collar.isClosed, ?_⟩⟩
    ext ⟨y, hy⟩
    simp only [mem_preimage, Set.mem_sdiff]
    refine ⟨fun ⟨hyV, hyC⟩ => hKV.symm.subset ⟨?_, hyV⟩, fun hyK =>
      ⟨(hKV.subset hyK).2, fun hyC => hKout y hyK ⟨hyC.1, hyC.2.2⟩⟩⟩
    refine (h.newSheet_eq_one_iff_of_notMem S fun hz => hyC ⟨hz.1, ?_, hz.2.le⟩).2 hy
    exact (h.eq_one_iff (S.zone_subset hz.1)).1 hy
  have huK := hclop.eq_univ ⟨⟨x, hKf (mem_connectedComponentIn hx)⟩, mem_connectedComponentIn hx⟩
  obtain ⟨p, hpD, hp0⟩ := hne
  obtain ⟨hpU, hpG, -⟩ := h.eq.subset hpD
  have hpz : p ∈ S.zone ∧ |G p| < S.width := by_contra fun hn =>
    S.ne_zero p hpU hpG ((S.eq_zero_iff p hn).2 hp0)
  exact hKout p (huK.symm.subset (mem_univ ⟨p, (h.eq_one_iff hpU).2 hp0⟩)) ⟨hpz.1, hpz.2.le⟩

end CapFrame

end Canon.Sutured

end
