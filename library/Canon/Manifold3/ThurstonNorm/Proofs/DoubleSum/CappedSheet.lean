/-
Sheets in a side after surgery along a piece.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Sheet
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.SideSurgery
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Weight
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.CappedSheet
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdFinite

/-!
# Sheets in a side after surgery along a piece

Let two sheets cross, and let the second be in an open set the zero level of a function `H`,
which is its angle up to sign. Surgery of the second along a connected piece of the first with
positive weight gives a sheet in the same class that crosses the first only off the open set and
has no larger Euler bound.

## Main definitions

* `Manifold3.DoubleSum.IsCapFrame`, `Manifold3.DoubleSum.cappedTurn`

## Main results

* `Manifold3.DoubleSum.IsCapFrame.isCrossing`
* `Manifold3.DoubleSum.IsCapFrame.eulerBound`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Near a zero of its angle a map has the angle as turn. -/
theorem nearTurn_eventuallyEq_angle {f : N → ℂ} {θ : N → ℝ} {x : N}
    (ha : ∀ᶠ y in 𝓝 x, f y = (Circle.exp (2 * π * θ y) : ℂ)) (hθ : ContinuousAt θ x)
    (h0 : θ x = 0) : (fun y => nearTurn (f y)) =ᶠ[𝓝 x] θ := by
  filter_upwards [ha, hθ.abs.eventually_lt_const (show |θ x| < 1 / 5 by rw [h0]; norm_num)]
    with y hy hlt
  have h1 : nearTurn 1 = 0 := by rw [nearTurn_eq (by norm_num), signedTurn_one]
  rw [hy, ← one_mul (Circle.exp (2 * π * θ y) : ℂ),
    nearTurn_mul_exp norm_one (by norm_num) (by rwa [h1, zero_add]), h1, zero_add]

/-- The first sheet cuts in the open set `U` the piece `P` off at the zeros of `H`, which there is
the angle of the second map up to the sign `ε`. -/
structure IsCapFrame (h : N → ℝ) (φ ψ : N → ℂ) (U : Set N) (H : N → ℝ) (ε : ℝ) (P : Set N) :
    Prop where
  isCrossing : IsCrossing h φ ψ
  isOpen : IsOpen U
  subset_tube : U ⊆ {x | 3 / 4 < (φ x).re}
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H
  sign : ε = 1 ∨ ε = -1
  mem_Ioo : ∀ x ∈ U, H x ∈ Ioo (-1 : ℝ) 1
  angle : ∀ x ∈ U, ψ x = (Circle.exp (2 * π * (ε * H x)) : ℂ)
  isCompact : IsCompact P
  eq : P = sheet h φ ∩ U ∩ {x | 0 ≤ H x}

/-- The exponent that carries the second map to the sheet after surgery. -/
def cappedTurn {h F H : N → ℝ} {U P : Set N} (ε : ℝ) (S : SideSurgery h F H U P) : N → ℝ :=
  fun x => ε * (S.newFun x - H x)

namespace IsCapFrame

variable {h : N → ℝ} {φ ψ : N → ℂ} {U P : Set N} {H : N → ℝ} {ε : ℝ}
  (fr : IsCapFrame h φ ψ U H ε P) (S : SideSurgery h (fun y => nearTurn (φ y)) H U P)
include fr

/-- The sign of the angle is nonzero. -/
theorem sign_ne_zero : ε ≠ 0 := by rcases fr.sign with rfl | rfl <;> norm_num

/-- An angle of absolute value less than one full turn gives `1` only if it is zero. -/
theorem exp_eq_one_iff {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (Circle.exp (2 * π * (ε * t)) : ℂ) = 1 ↔ t = 0 := by
  refine ⟨fun he => ?_, fun h0 => by simp [h0]⟩
  obtain ⟨n, hn⟩ := (exp_two_pi_eq_iff (s := ε * t) (t := 0)).1 (by
    rw [mul_zero, Circle.exp_zero]; exact Circle.coe_eq_one.1 he)
  have hn2 : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := by
    rcases fr.sign with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]
  have hn0 : n = 0 := by
    have : (-1 : ℤ) < n := by exact_mod_cast hn2.1
    have : n < (1 : ℤ) := by exact_mod_cast hn2.2
    omega
  rw [hn0, Int.cast_zero, add_zero] at hn
  exact (mul_eq_zero.1 hn).resolve_left fr.sign_ne_zero

/-- In the open set the second sheet is the zero level of `H`. -/
theorem eq_one_iff {x : N} (hx : x ∈ U) : ψ x = 1 ↔ H x = 0 := by
  rw [fr.angle x hx, fr.exp_eq_one_iff (fr.mem_Ioo x hx)]

/-- In the open set the angle of the new map is the signed new function. -/
theorem angle_new {x : N} (hx : x ∈ U) :
    turn ψ (cappedTurn ε S) x = (Circle.exp (2 * π * (ε * S.newFun x)) : ℂ) := by
  show ψ x * _ = _
  rw [fr.angle x hx, ← Circle.coe_mul, ← Circle.exp_add, cappedTurn]
  ring_nf

/-- In the open set the new sheet is the zero level of the new function. -/
theorem eq_one_iff_new {x : N} (hx : x ∈ U) : turn ψ (cappedTurn ε S) x = 1 ↔ S.newFun x = 0 := by
  rw [fr.angle_new S hx, fr.exp_eq_one_iff (S.mem_Ioo x hx)]

omit fr in
/-- Off the open set the map is locally unchanged. -/
theorem eventuallyEq_of_notMem [T2Space N] {x : N} (hx : x ∉ U) :
    turn ψ (cappedTurn ε S) =ᶠ[𝓝 x] ψ :=
  eventually_of_mem (S.isCompact_support.isClosed.isOpen_compl.mem_nhds
    fun hs => hx (S.support_subset hs)) fun y hy => turn_eq_self (by simp [cappedTurn, S.eqOn hy])

/-- Off the core the two sheets are equal. -/
theorem mem_sheet_iff {x : N} (hx : ¬ (x ∈ S.zone ∧ |nearTurn (φ x)| < S.width)) :
    x ∈ sheet h (turn ψ (cappedTurn ε S)) ↔ x ∈ sheet h ψ := by
  refine and_congr_right fun hh => ?_
  by_cases hU : x ∈ U
  · rw [fr.eq_one_iff_new S hU, fr.eq_one_iff hU, S.eq_zero_iff x hh hx]
  · rw [turn_eq_self (by simp [cappedTurn, S.eqOn fun hs => hU (S.support_subset hs)])]

/-- The differential of the turn where the angle is `ε` times a vanishing function. -/
theorem mvfderiv_nearTurn {f : N → ℂ} {G : N → ℝ} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (ha : ∀ y ∈ U, f y = (Circle.exp (2 * π * (ε * G y)) : ℂ)) {x : N} (hx : x ∈ U)
    (h0 : G x = 0) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => nearTurn (f y)) x v = ε * mvfderiv (𝓡 3) G x v := by
  have he := nearTurn_eventuallyEq_angle (θ := fun y => ε * G y)
    (eventually_of_mem (fr.isOpen.mem_nhds hx) ha)
    (continuous_const.mul hG.continuous).continuousAt (by rw [h0, mul_zero])
  have h1 : mvfderiv (𝓡 3) (fun y => nearTurn (f y)) x v = mvfderiv (𝓡 3) (fun y => ε * G y) x v :=
    DFunLike.congr_fun (he.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))) v
  exact h1.trans (mvfderiv_comp_real ((hasDerivAt_id _).const_mul ε |>.congr_deriv (by simp))
    ((hG x).mdifferentiableAt (by simp)) v)

/-- Along the piece the first sheet, the function and the side cut each other transversally. -/
theorem pair_piece {x : N} (hx : x ∈ P) (h0 : H x = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (nearTurn (φ y), H y)) x) ∧
      (h x = 0 → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((nearTurn (φ y), H y), h y)) x)) := by
  obtain ⟨⟨hxφ, hxU⟩, -⟩ := fr.eq.subset hx
  have hd : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x :=
    fun hg => (hg x).mdifferentiableAt (by simp)
  have h1 := hd fr.isCrossing.left.contMDiff_nearTurn
  have h2 := hd fr.isCrossing.right.contMDiff_nearTurn
  have hh := hd fr.isCrossing.left.isCompactSide.contMDiff
  have hx2 : x ∈ sheet h φ ∩ sheet h ψ := ⟨hxφ, hxφ.1, (fr.eq_one_iff hxU).2 h0⟩
  have hv := fr.mvfderiv_nearTurn fr.contMDiff fr.angle hxU h0
  refine ⟨(surjective_mfderiv_pair_iff h1 (hd fr.contMDiff)).2 fun a b => ?_, fun he =>
    (surjective_mfderiv_triple_iff h1 (hd fr.contMDiff) hh).2 fun a b c => ?_⟩
  · obtain ⟨v, v1, v2⟩ := (surjective_mfderiv_pair_iff h1 h2).1
      (fr.isCrossing.pair x hx2) a (ε * b)
    exact ⟨v, v1, mul_left_cancel₀ fr.sign_ne_zero ((hv v).symm.trans v2)⟩
  · obtain ⟨v, v1, v2, v3⟩ := (surjective_mfderiv_triple_iff h1 h2 hh).1
      (fr.isCrossing.triple x hx2 he) a (ε * b) c
    exact ⟨v, v1, mul_left_cancel₀ fr.sign_ne_zero ((hv v).symm.trans v2), v3⟩

/-- The surgery of the frame. -/
theorem nonempty_surgery [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] :
    Nonempty (SideSurgery h (fun y => nearTurn (φ y)) H U P) :=
  nonempty_sideSurgery fr.isCrossing.left.isLevelPart fr.contMDiff fr.isOpen fr.subset_tube
    fr.isCompact fr.eq fr.mem_Ioo (fun _ hx h0 => (fr.pair_piece hx h0).1)
    fun _ hx h0 => (fr.pair_piece hx h0).2

/-- The exponent of the surgery is smooth. -/
theorem contMDiff_cappedTurn : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (cappedTurn ε S) :=
  contMDiff_const.mul (S.contMDiff.sub fr.contMDiff)

variable [T2Space N]

/-- The sheet after surgery is a sheet in the side. -/
theorem isSideSheet : IsSideSheet h (turn ψ (cappedTurn ε S)) := by
  have hψ := fr.isCrossing.right
  set ψ' := turn ψ (cappedTurn ε S)
  have hψ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ' := contMDiff_turn hψ.contMDiff (fr.contMDiff_cappedTurn S)
  have hn' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => nearTurn (ψ' y) :=
    contDiff_nearTurn.contMDiff.comp hψ'
  have hh := fr.isCrossing.left.isCompactSide
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hcase : ∀ x ∈ sheet h ψ',
      (x ∈ sheet h ψ ∧ ∀ v, mvfderiv (𝓡 3) (fun y => nearTurn (ψ' y)) x v =
        mvfderiv (𝓡 3) (fun y => nearTurn (ψ y)) x v) ∨
      ∃ v, mvfderiv (𝓡 3) (fun y => nearTurn (ψ' y)) x v ≠ 0 ∧
        (h x = 0 → mvfderiv (𝓡 3) h x v = 0) := fun x hx => by
    by_cases hU : x ∈ U
    · have h0 := (fr.eq_one_iff_new S hU).1 hx.2
      have hv := fr.mvfderiv_nearTurn S.contMDiff (fun y hy => fr.angle_new S hy) hU h0
      rcases S.regular x hU hx.1 h0 with ⟨hH, hdH⟩ | ⟨v, hv1, hv2⟩
      · refine Or.inl ⟨⟨hx.1, (fr.eq_one_iff hU).2 hH⟩, fun v => ?_⟩
        rw [hv, hdH, fr.mvfderiv_nearTurn fr.contMDiff fr.angle hU hH]
      · exact Or.inr ⟨v, by rw [hv]; exact mul_ne_zero fr.sign_ne_zero hv1, hv2⟩
    · have he := eventuallyEq_of_notMem (ψ := ψ) (ε := ε) S hU
      exact Or.inl ⟨⟨hx.1, he.self_of_nhds ▸ hx.2⟩, fun v => DFunLike.congr_fun
        ((he.fun_comp nearTurn).mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))) v⟩
  refine ⟨hh, hψ', norm_turn hψ.norm_eq_one _, fun x hx => ?_, fun x hx he => ?_⟩
  · rcases hcase x hx with ⟨hx', hv⟩ | ⟨v, hv, -⟩
    · obtain ⟨v, hne⟩ := exists_vector_ne_zero (hψ.regular x hx')
      exact mfderiv_ne_zero_of_vector ((hv v).trans_ne hne)
    · exact mfderiv_ne_zero_of_vector hv
  · rcases hcase x hx with ⟨hx', hv⟩ | ⟨v, hv, hv0⟩
    · refine (surjective_mfderiv_pair_iff ((hn' x).mdifferentiableAt hd)
        ((hh.contMDiff x).mdifferentiableAt hd)).2 fun a b => ?_
      obtain ⟨v, v1, v2⟩ := exists_pair_vector ((hψ.contMDiff_nearTurn x).mdifferentiableAt hd)
        ((hh.contMDiff x).mdifferentiableAt hd) (hψ.transverse x hx' he) a b
      exact ⟨v, (hv v).trans v1, v2⟩
    · obtain ⟨w, hw⟩ := exists_vector_ne_zero (hh.regular x he)
      exact surjective_pair_of_vectors ((hn' x).mdifferentiableAt hd)
        ((hh.contMDiff x).mdifferentiableAt hd) hv (hv0 he) hw

/-- The new sheet crosses the first where the old one did off the open set, and nowhere else. -/
theorem inter_eq : sheet h φ ∩ sheet h (turn ψ (cappedTurn ε S)) =
    (sheet h φ ∩ sheet h ψ) \ U := by
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    have hU : x ∉ U := fun hU => S.ne_zero x hU hx.1
      ((eq_one_iff_nearTurn (fr.isCrossing.left.norm_eq_one x)
        (by rw [hx.2, Complex.one_re]; norm_num)).1 hx.2) ((fr.eq_one_iff_new S hU).1 hx'.2)
    exact ⟨⟨hx, hx.1, (eventuallyEq_of_notMem (ψ := ψ) (ε := ε) S hU).self_of_nhds ▸ hx'.2⟩, hU⟩
  · rintro ⟨⟨hx, hx'⟩, hU⟩
    exact ⟨hx, hx.1, (eventuallyEq_of_notMem (ψ := ψ) (ε := ε) S hU).self_of_nhds.trans hx'.2⟩

/-- The sheet after surgery crosses the first. -/
theorem isCrossing_new : IsCrossing h φ (turn ψ (cappedTurn ε S)) := by
  have hev : ∀ x ∈ sheet h φ ∩ sheet h (turn ψ (cappedTurn ε S)),
      x ∈ sheet h φ ∩ sheet h ψ ∧
        (fun y => nearTurn (turn ψ (cappedTurn ε S) y)) =ᶠ[𝓝 x] fun y => nearTurn (ψ y) :=
    fun x hx => by
      rw [fr.inter_eq S] at hx
      exact ⟨hx.1, (eventuallyEq_of_notMem (ψ := ψ) (ε := ε) S hx.2).fun_comp nearTurn⟩
  refine ⟨fr.isCrossing.left, fr.isSideSheet S, fun x hx => ?_, fun x hx he => ?_⟩
  · obtain ⟨hx', h1⟩ := hev x hx
    have h2 : (fun y => (nearTurn (φ y), nearTurn (turn ψ (cappedTurn ε S) y))) =ᶠ[𝓝 x]
        fun y => (nearTurn (φ y), nearTurn (ψ y)) := h1.mono fun y hy => Prod.ext rfl hy
    rw [h2.mfderiv_eq]
    exact fr.isCrossing.pair x hx'
  · obtain ⟨hx', h1⟩ := hev x hx
    have h2 : (fun y => ((nearTurn (φ y), nearTurn (turn ψ (cappedTurn ε S) y)), h y)) =ᶠ[𝓝 x]
        fun y => ((nearTurn (φ y), nearTurn (ψ y)), h y) :=
      h1.mono fun y hy => Prod.ext (Prod.ext rfl hy) rfl
    rw [h2.mfderiv_eq]
    exact fr.isCrossing.triple x hx' he

variable [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

/-- The Euler bound does not grow. -/
theorem eulerBound (hN : IsOrientableManifold 3 N) (hconn : IsPreconnected P)
    (hne : (P ∩ {x | H x = 0}).Nonempty) {w : ℤ} (hw : HasWeight H P w) (hpos : 0 < w)
    (hedge : w = 1 → ∃ x ∈ P, H x = 0 ∧ h x = 0) {b : ℕ} (hb : EulerBound (sheet h ψ) b) :
    EulerBound (sheet h (turn ψ (cappedTurn ε S))) b := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨a, c, ha, hc, rfl⟩ := hw
  let F : N → ℝ := fun y => nearTurn (φ y)
  set T := sheet h ψ
  set ψ' := turn ψ (cappedTurn ε S)
  set T' := sheet h ψ'
  have hψ := fr.isCrossing.right
  have hψ' := fr.isSideSheet S
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := fr.isCrossing.left.contMDiff_nearTurn
  have hh := fr.isCrossing.left.isCompactSide.contMDiff
  set δ := S.width
  have hδ : 0 < δ := S.width_pos
  set C : Set N := P ∩ {x | H x = 0}
  have hCc : IsCompact C :=
    fr.isCompact.inter_right (isClosed_eq fr.contMDiff.continuous continuous_const)
  have := isCompact_iff_compactSpace.1 hCc
  have := isCompact_iff_compactSpace.1 fr.isCompact
  -- the collar, its ends and the caps
  set col : Set ℝ → Set N := fun J => {x | x ∈ S.zone ∧ 0 ≤ h x ∧ H x = 0 ∧ F x ∈ J}
  have hcolc : ∀ J ⊆ Icc (-δ) δ, IsCompact J → IsCompact (col J) := fun J hJ hJc => by
    obtain ⟨e, -⟩ := S.collar J hJ
    have := isCompact_iff_compactSpace.1 hJc
    exact isCompact_iff_compactSpace.2 e.symm.compactSpace
  set cap : ℝ → Set N :=
    fun σ => {x | x ∈ S.zone ∧ 0 ≤ h x ∧ S.newFun x = 0 ∧ |F x| ≤ δ ∧ 0 < σ * F x}
  have hcap : ∀ σ : ℝ, |σ| = 1 → IsCompact (cap σ) ∧ IsPreconnected (cap σ) ∧
      (cap σ).Nonempty ∧ HasEulerChar (cap σ) a := fun σ hσ => by
    obtain ⟨e, -⟩ := S.cap σ hσ
    refine ⟨isCompact_iff_compactSpace.2 e.symm.compactSpace, ?_, ?_, ha.of_homeomorph e.symm⟩
    · have := isPreconnected_iff_preconnectedSpace.1 hconn
      have h1 := isPreconnected_range (f := fun p => ((e.symm p : cap σ) : N))
        (continuous_subtype_val.comp e.symm.continuous)
      rw [show (fun p => ((e.symm p : cap σ) : N)) = Subtype.val ∘ e.symm from rfl, range_comp,
        e.symm.range_coe, image_univ, Subtype.range_coe] at h1
      exact h1
    · obtain ⟨p, hp, -⟩ := hne
      exact ⟨_, (e.symm ⟨p, hp⟩).2⟩
  have hT : ∀ {x}, x ∈ S.zone → 0 ≤ h x → (x ∈ T ↔ H x = 0) ∧ (x ∈ T' ↔ S.newFun x = 0) :=
    fun {x} hz hx => ⟨⟨fun h1 => (fr.eq_one_iff (S.zone_subset hz)).1 h1.2,
      fun h1 => ⟨hx, (fr.eq_one_iff (S.zone_subset hz)).2 h1⟩⟩,
      ⟨fun h1 => (fr.eq_one_iff_new S (S.zone_subset hz)).1 h1.2,
        fun h1 => ⟨hx, (fr.eq_one_iff_new S (S.zone_subset hz)).2 h1⟩⟩⟩
  have hcapT : ∀ σ, cap σ ⊆ T' := fun σ x hx => (hT hx.1 hx.2.1).2.2 hx.2.2.1
  have hF0 : ∀ x ∈ S.zone, 0 ≤ h x → S.newFun x = 0 → F x ≠ 0 := fun x hz hx h0 e =>
    S.ne_zero x (S.zone_subset hz) hx e h0
  have hcapmem : ∀ x ∈ S.zone, 0 ≤ h x → S.newFun x = 0 → |F x| ≤ δ →
      x ∈ cap 1 ∪ cap (-1) := fun x hz hx h0 hle => by
    rcases lt_or_gt_of_ne (hF0 x hz hx h0) with hn | hp
    · exact Or.inr ⟨hz, hx, h0, hle, by linarith⟩
    · exact Or.inl ⟨hz, hx, h0, hle, by linarith⟩
  set caps := cap 1 ∪ cap (-1)
  have hcapsc : IsCompact caps := (hcap 1 abs_one).1.union (hcap (-1) (by simp)).1
  have hcolC := hcolc (Icc (-δ) δ) subset_rfl isCompact_Icc
  -- a function that tells the core from the rest on the two sheets
  set Ccomp := col (Icc (-δ) δ) ∪ caps
  have hCz : Ccomp ⊆ S.zone := fun x hx => hx.elim (·.1) (·.elim (·.1) (·.1))
  obtain ⟨Lc, hLc, hCL, hLz⟩ := exists_compact_between (hcolC.union hcapsc) S.isOpen_zone hCz
  obtain ⟨ρ, hρ1, hρ0, hρI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤)
    (hcolC.union hcapsc).isClosed hCL
  set s : N → ℝ := fun x => ρ x * (F x ^ 2 - δ ^ 2) + (1 - ρ x)
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s :=
    (ρ.contMDiff.mul (((hF.mul hF).congr fun x => pow_two (F x)).sub contMDiff_const)).add
      (contMDiff_const.sub ρ.contMDiff)
  have hin : ∀ x, x ∈ T ∨ x ∈ T' → x ∈ S.zone → |F x| ≤ δ → x ∈ Ccomp := fun x hx hz hle =>
    hx.elim (fun h1 => Or.inl ⟨hz, h1.1, (hT hz h1.1).1.1 h1, abs_le.1 hle⟩)
      fun h1 => Or.inr (hcapmem x hz h1.1 ((hT hz h1.1).2.1 h1) hle)
  have hsp : ∀ x, x ∈ T ∨ x ∈ T' →
      (s x ≤ 0 ↔ x ∈ S.zone ∧ |F x| ≤ δ) ∧ (0 ≤ s x ↔ ¬ (x ∈ S.zone ∧ |F x| < δ)) := by
    intro x hx
    have hsq : ∀ {t : ℝ}, |t| ≤ δ → t ^ 2 ≤ δ ^ 2 := fun {t} ht => by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hout : ¬ (x ∈ S.zone ∧ |F x| ≤ δ) → 0 < s x := fun hn => by
      by_cases hz : x ∈ S.zone
      · have : δ ^ 2 < F x ^ 2 := by
          rw [← sq_abs (F x)]
          exact pow_lt_pow_left₀ (not_le.1 fun h' => hn ⟨hz, h'⟩) hδ.le two_ne_zero
        rcases eq_or_lt_of_le (hρI x).2 with h1 | h1
        · show 0 < ρ x * _ + _; rw [h1]; linarith
        · show 0 < ρ x * _ + _; nlinarith [(hρI x).1]
      · show 0 < ρ x * _ + _
        rw [hρ0 x fun hxL => hz (hLz hxL)]
        norm_num
    have hone : x ∈ S.zone → |F x| ≤ δ → s x = F x ^ 2 - δ ^ 2 := fun hz hle => by
      show ρ x * _ + _ = _
      rw [hρ1.self_of_nhdsSet _ (hin x hx hz hle)]
      ring
    refine ⟨⟨fun h1 => by_contra fun hn => (hout hn).not_ge h1, fun ⟨hz, hle⟩ => ?_⟩,
      ⟨fun h1 ⟨hz, hlt⟩ => ?_, fun hn => ?_⟩⟩
    · rw [hone hz hle]; linarith [hsq hle]
    · rw [hone hz hlt.le] at h1
      have : F x ^ 2 < δ ^ 2 := by
        rw [← sq_abs (F x)]; exact pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
      linarith
    · by_cases hle : x ∈ S.zone ∧ |F x| ≤ δ
      · have heq : |F x| = δ := le_antisymm hle.2 (not_lt.1 fun hlt => hn ⟨hle.1, hlt⟩)
        rw [hone hle.1 hle.2, ← sq_abs (F x), heq, sub_self]
      · exact (hout hle).le
  have hs0 : ∀ x, x ∈ T ∨ x ∈ T' → s x = 0 → x ∈ S.zone ∧ |F x| = δ := fun x hx h0 =>
    ⟨((hsp x hx).1.1 h0.le).1, le_antisymm ((hsp x hx).1.1 h0.le).2
      (not_lt.1 fun hlt => (hsp x hx).2.1 h0.ge ⟨((hsp x hx).1.1 h0.le).1, hlt⟩)⟩
  -- at the ends the separator cuts both sheets transversally
  have hcut : ∀ {f : N → ℂ}, IsSideSheet h f → (∀ x ∈ sheet h f, x ∈ T ∨ x ∈ T') →
      (∀ x ∈ S.zone, 0 ≤ h x → |F x| = δ → x ∈ sheet h f → H x = 0 ∧
        ∀ v, mvfderiv (𝓡 3) (fun y => nearTurn (f y)) x v = ε * mvfderiv (𝓡 3) H x v) →
      ∀ {Z : Set N} {W : Set N}, IsClosed Z → IsOpen W → Z = sheet h f ∩ W →
        IsCut Z ({x | 3 / 4 < (f x).re} ∩ W) h (fun y => nearTurn (f y)) s := by
    intro f hf hmem hd Z W hZ hW hZe
    have key : ∀ x ∈ Z, s x = 0 → ∃ hz : x ∈ S.zone, |F x| = δ ∧ x ∈ sheet h f ∧ F x ≠ 0 ∧
        ∀ v, mvfderiv (𝓡 3) s x v = 2 * F x * mvfderiv (𝓡 3) F x v := fun x hx h0 => by
      have hxf : x ∈ sheet h f := (hZe.subset hx).1
      obtain ⟨hz, heq⟩ := hs0 x (hmem x hxf) h0
      refine ⟨hz, heq, hxf, fun e => hδ.ne (by rw [← heq, e, abs_zero]), fun v => ?_⟩
      have hev : s =ᶠ[𝓝 x] fun y => F y ^ 2 - δ ^ 2 :=
        (hρ1.filter_mono (nhds_le_nhdsSet (hin x (hmem x hxf) hz heq.le))).mono fun y hy => by
          show ρ y * _ + _ = _
          rw [hy]; ring
      have h1 : mvfderiv (𝓡 3) s x v = mvfderiv (𝓡 3) (fun y => F y ^ 2 - δ ^ 2) x v :=
        DFunLike.congr_fun (hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))) v
      exact h1.trans (mvfderiv_comp_real (a := fun t => t ^ 2 - δ ^ 2)
        (by simpa using (hasDerivAt_pow 2 (F x)).sub_const (δ ^ 2))
        ((hF x).mdifferentiableAt hd0) v)
    refine ⟨hf.isLevelPart.restrict hZ hW hZe, hs, fun x hx h0 => ?_, fun x hx h0 he => ?_⟩
    · obtain ⟨hz, heq, hxf, hF', hsv⟩ := key x hx h0
      obtain ⟨hH, hdv⟩ := hd x hz hxf.1 heq hxf
      obtain ⟨-, -, hsur, -⟩ := S.transverse x hz hxf.1 heq (Or.inl hH)
      refine (surjective_mfderiv_pair_iff ((hf.contMDiff_nearTurn x).mdifferentiableAt hd0)
        ((hs x).mdifferentiableAt hd0)).2 fun p q => ?_
      obtain ⟨v, v1, v2⟩ := exists_pair_vector ((hF x).mdifferentiableAt hd0)
        ((fr.contMDiff x).mdifferentiableAt hd0) hsur (q / (2 * F x)) (p / ε)
      exact ⟨v, by rw [hdv, v2, mul_div_cancel₀ _ fr.sign_ne_zero],
        by rw [hsv, v1, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hF')]⟩
    · obtain ⟨hz, heq, hxf, hF', hsv⟩ := key x hx h0
      obtain ⟨hH, hdv⟩ := hd x hz hxf.1 heq hxf
      obtain ⟨-, -, -, hsur⟩ := S.transverse x hz hxf.1 heq (Or.inl hH)
      refine (surjective_mfderiv_triple_iff ((hf.contMDiff_nearTurn x).mdifferentiableAt hd0)
        ((hs x).mdifferentiableAt hd0) ((hh x).mdifferentiableAt hd0)).2 fun p q r => ?_
      obtain ⟨v, v1, v2, v3⟩ := exists_triple_vector ((hF x).mdifferentiableAt hd0)
        ((fr.contMDiff x).mdifferentiableAt hd0) ((hh x).mdifferentiableAt hd0) (hsur he)
        (q / (2 * F x)) (p / ε) r
      exact ⟨v, by rw [hdv, v2, mul_div_cancel₀ _ fr.sign_ne_zero],
        by rw [hsv, v1, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hF')], v3⟩
  -- a part with both caps and the part of the old sheet that it comes from
  have key : ∀ W, IsOpen W → IsClosed (T' ∩ W) → caps ⊆ W →
      ∃ χ, HasEulerChar ↥(T' ∩ W) χ ∧ -χ + (2 * a - c) ≤ b := by
    intro W hW hZ' hcW
    set Z' := T' ∩ W
    set Wz := W ∪ S.zone ∩ {x | |F x| < δ}
    have hWz : IsOpen Wz :=
      hW.union (S.isOpen_zone.inter (isOpen_lt hF.continuous.abs continuous_const))
    have hends : ∀ x ∈ col {-δ, δ}, x ∈ T ∧ x ∈ T' ∧ x ∈ caps ∧ s x = 0 := by
      rintro x ⟨hz, hx, h0, hJ⟩
      have heq : |F x| = δ := by
        rcases hJ with e | e <;> rw [e] <;> simp [hδ.le]
      have hn := (S.eq_zero_iff x hx fun h' => h'.2.ne heq).2 h0
      have hx' := (hT hz hx).2.2 hn
      exact ⟨(hT hz hx).1.2 h0, hx', hcapmem x hz hx hn heq.le, le_antisymm
        ((hsp x (Or.inr hx')).1.2 ⟨hz, heq.le⟩) ((hsp x (Or.inr hx')).2.2 fun h' => h'.2.ne heq)⟩
    have hZeq : T ∩ Wz = (Z' ∩ {x | 0 ≤ s x}) ∪ col (Icc (-δ) δ) := by
      ext x
      constructor
      · rintro ⟨hxT, hxW⟩
        by_cases hcore : x ∈ S.zone ∧ |F x| < δ
        · exact Or.inr ⟨hcore.1, hxT.1, (hT hcore.1 hxT.1).1.1 hxT, abs_le.1 hcore.2.le⟩
        · exact Or.inl ⟨⟨(fr.mem_sheet_iff S hcore).2 hxT, hxW.resolve_right hcore⟩,
            (hsp x (Or.inl hxT)).2.2 hcore⟩
      · rintro (⟨⟨hxT', hxW⟩, hs'⟩ | ⟨hz, hx, h0, hle⟩)
        · exact ⟨(fr.mem_sheet_iff S ((hsp x (Or.inr hxT')).2.1 hs')).1 hxT', Or.inl hxW⟩
        · refine ⟨(hT hz hx).1.2 h0, ?_⟩
          rcases (abs_le.2 hle).eq_or_lt with e | e
          · refine Or.inl (hcW (hends x ⟨hz, hx, h0, ?_⟩).2.2.1)
            rcases le_total 0 (F x) with hF' | hF'
            · exact Or.inr (by rwa [abs_of_nonneg hF'] at e)
            · exact Or.inl (by rw [abs_of_nonpos hF'] at e; linarith)
          · exact Or.inr ⟨hz, e⟩
    have hZc : IsClosed (T ∩ Wz) := by
      rw [hZeq]
      exact (hZ'.inter (isClosed_le continuous_const hs.continuous)).union hcolC.isClosed
    have hcT := hcut hψ (fun x hx => Or.inl hx) (fun x hz hx heq hxf => ⟨(hT hz hx).1.1 hxf,
      fr.mvfderiv_nearTurn fr.contMDiff fr.angle (S.zone_subset hz) ((hT hz hx).1.1 hxf)⟩)
      hZc hWz rfl
    have hcT' := hcut hψ' (fun x hx => Or.inr hx) (fun x hz hx heq hxf => by
      have hn := (hT hz hx).2.1 hxf
      obtain ⟨hH, hdv, -, -⟩ := S.transverse x hz hx heq (Or.inr hn)
      exact ⟨hH, fun v => by
        rw [fr.mvfderiv_nearTurn S.contMDiff (fun y hy => fr.angle_new S hy) (S.zone_subset hz) hn,
          hdv]⟩) hZ' hW rfl
    have hcol : IsCompact (col (Icc (-δ) δ)) := hcolC
    obtain ⟨bd, κ, hκ, hκr⟩ := hcT'.exists_band
    obtain ⟨-, q, -, hq, -, -, -⟩ := hcT'.exists_weight_doubled bd hκ hκr hN
      (P := Z' ∩ {x | 0 ≤ s x}) (hZ'.inter (isClosed_le continuous_const hs.continuous))
      isOpen_univ (inter_univ _).symm
    have e1 : (T ∩ Wz) ∩ {x | 0 ≤ s x} = Z' ∩ {x | 0 ≤ s x} := by
      rw [hZeq]
      ext x
      refine ⟨?_, fun hx => ⟨Or.inl hx, hx.2⟩⟩
      rintro ⟨h' | ⟨hz, hx, h0, hle⟩, hs'⟩
      · exact h'
      have hxT : x ∈ T := (hT hz hx).1.2 h0
      have hcore := (hsp x (Or.inl hxT)).2.1 hs'
      have he := hends x ⟨hz, hx, h0, ?_⟩
      · exact ⟨⟨he.2.1, hcW he.2.2.1⟩, hs'⟩
      have e : |F x| = δ := le_antisymm (abs_le.2 hle) (not_lt.1 fun hlt => hcore ⟨hz, hlt⟩)
      rcases le_total 0 (F x) with hF' | hF'
      · exact Or.inr (by rwa [abs_of_nonneg hF'] at e)
      · exact Or.inl (by rw [abs_of_nonpos hF'] at e; linarith)
    have e2 : (T ∩ Wz) ∩ {x | s x ≤ 0} = col (Icc (-δ) δ) := by
      ext x
      refine ⟨fun ⟨hx, hs'⟩ => ?_, fun hx => ⟨hZeq.superset (Or.inr hx), ?_⟩⟩
      · obtain ⟨hz, hle⟩ := (hsp x (Or.inl hx.1)).1.1 hs'
        exact ⟨hz, hx.1.1, (hT hz hx.1.1).1.1 hx.1, abs_le.1 hle⟩
      · exact (hsp x (Or.inl ((hT hx.1 hx.2.1).1.2 hx.2.2.1))).1.2 ⟨hx.1, abs_le.2 hx.2.2.2⟩
    have e3 : Z' ∩ {x | s x ≤ 0} = caps := by
      ext x
      refine ⟨fun ⟨hx, hs'⟩ => ?_, fun hx => ?_⟩
      · obtain ⟨hz, hle⟩ := (hsp x (Or.inr hx.1)).1.1 hs'
        exact hcapmem x hz hx.1.1 ((hT hz hx.1.1).2.1 hx.1) hle
      · have hxT : x ∈ T' := hx.elim (fun h' => hcapT _ h') fun h' => hcapT _ h'
        exact ⟨⟨hxT, hcW hx⟩, (hsp x (Or.inr hxT)).1.2
          (hx.elim (fun h' => ⟨h'.1, h'.2.2.2.1⟩) fun h' => ⟨h'.1, h'.2.2.2.1⟩)⟩
    have hJ : ({-δ, δ} : Set ℝ) ⊆ Icc (-δ) δ := by
      intro t ht
      rcases ht with rfl | rfl <;> constructor <;> linarith
    have e4 : (T ∩ Wz) ∩ {x | s x = 0} = col {-δ, δ} ∧ Z' ∩ {x | s x = 0} = col {-δ, δ} := by
      have hin' : ∀ x, x ∈ T ∨ x ∈ T' → s x = 0 → x ∈ col {-δ, δ} := fun x hx h0 => by
        obtain ⟨hz, heq⟩ := hs0 x hx h0
        have hx' : 0 ≤ h x := hx.elim (·.1) (·.1)
        refine ⟨hz, hx', hx.elim (fun h' => (hT hz hx').1.1 h') fun h' =>
          (S.transverse x hz hx' heq (Or.inr ((hT hz hx').2.1 h'))).1, ?_⟩
        rcases le_total 0 (F x) with hF' | hF'
        · exact Or.inr (by rwa [abs_of_nonneg hF'] at heq)
        · exact Or.inl (by rw [abs_of_nonpos hF'] at heq; linarith)
      constructor <;> ext x
      · exact ⟨fun hx => hin' x (Or.inl hx.1.1) hx.2, fun hx =>
          ⟨⟨(hends x hx).1, Or.inl (hcW (hends x hx).2.2.1)⟩, (hends x hx).2.2.2⟩⟩
      · exact ⟨fun hx => hin' x (Or.inr hx.1.1) hx.2, fun hx =>
          ⟨⟨(hends x hx).2.1, hcW (hends x hx).2.2.1⟩, (hends x hx).2.2.2⟩⟩
    -- the three Euler characteristics
    obtain ⟨eI, -⟩ := S.collar (Icc (-δ) δ) subset_rfl
    have : ContractibleSpace (Icc (-δ) δ) :=
      (convex_Icc _ _).contractibleSpace (nonempty_Icc.2 (by linarith))
    have hχI : HasEulerChar (col (Icc (-δ) δ)) c :=
      (hc.prod_contractible (Y := Icc (-δ) δ)).of_homeomorph eI.symm
    obtain ⟨eJ, -⟩ := S.collar {-δ, δ} hJ
    have hcard : Nat.card ({-δ, δ} : Set ℝ) = 2 := by
      rw [Nat.card_coe_set_eq, ncard_pair (by linarith)]
    have hχJ : HasEulerChar (col {-δ, δ}) (2 * c) := by
      have := (hc.prod_finite ({-δ, δ} : Set ℝ)).of_homeomorph eJ.symm
      rwa [hcard, Nat.cast_two] at this
    have hχcaps : HasEulerChar caps (a + a) :=
      hasEulerChar_union_of_disjoint (hcap 1 abs_one).1 (hcap (-1) (by simp)).1
        (disjoint_left.2 fun x h1 h2 => by linarith [h1.2.2.2.2, h2.2.2.2.2])
        (hcap 1 abs_one).2.2.2 (hcap (-1) (by simp)).2.2.2
    have hχT' := hasEulerChar_of_cut hcT'.isLevelPart hs (fun x hx => hcT'.pair x hx)
      (fun x hx => hcT'.triple x hx) (hχcaps.of_homeomorph (Homeomorph.setCongr e3.symm)) hq
      (hχJ.of_homeomorph (Homeomorph.setCongr e4.2.symm))
    have hχT := hasEulerChar_of_cut hcT.isLevelPart hs (fun x hx => hcT.pair x hx)
      (fun x hx => hcT.triple x hx) (hχI.of_homeomorph (Homeomorph.setCongr e2.symm))
      (hq.of_homeomorph (Homeomorph.setCongr e1.symm))
      (hχJ.of_homeomorph (Homeomorph.setCongr e4.1.symm))
    obtain ⟨χ, hχ, hle⟩ := hb _ hZc ⟨Wz, hWz, rfl⟩
    rw [hχ.unique hχT] at hle
    exact ⟨_, hχT', by linarith⟩
  -- a general part: add the component of the other cap
  intro Z' hZ' hWex
  obtain ⟨W, hW, rfl⟩ := hWex
  have hsplit : ∀ σ : ℝ, |σ| = 1 → cap σ ⊆ W ∨ Disjoint (cap σ) W := fun σ hσ => by
    refine or_iff_not_imp_right.2 fun hnd => ?_
    obtain ⟨x, hx, hxW⟩ := not_disjoint_iff.1 hnd
    intro y hy
    by_contra hyW
    obtain ⟨z, hz, hzW, hzc⟩ := (hcap σ hσ).2.1 W (T' ∩ W)ᶜ hW hZ'.isOpen_compl
      (fun z hz => (em (z ∈ W)).imp id fun hn h' => hn h'.2) ⟨x, hx, hxW⟩
      ⟨y, hy, fun h' => hyW h'.2⟩
    exact hzc ⟨hcapT σ hz, hzW⟩
  by_cases hnone : Disjoint caps W
  · -- the part lies in the old sheet
    have he : T' ∩ W = T ∩ (W \ Ccomp) := by
      ext x
      constructor
      · rintro ⟨hx, hxW⟩
        have hcore : ¬ (x ∈ S.zone ∧ |F x| < δ) := fun ⟨hz, hlt⟩ =>
          disjoint_left.1 hnone (hcapmem x hz hx.1 ((hT hz hx.1).2.1 hx) hlt.le) hxW
        refine ⟨(fr.mem_sheet_iff S hcore).1 hx, hxW, ?_⟩
        rintro (⟨hz, -, -, hle⟩ | hc')
        · exact disjoint_left.1 hnone
            (hcapmem x hz hx.1 ((hT hz hx.1).2.1 hx) (abs_le.2 hle)) hxW
        · exact disjoint_left.1 hnone hc' hxW
      · rintro ⟨hx, hxW, hxC⟩
        exact ⟨(fr.mem_sheet_iff S fun ⟨hz, hlt⟩ => hxC (hin x (Or.inl hx) hz hlt.le)).2 hx, hxW⟩
    obtain ⟨χ, hχ, hle⟩ := hb _ (he ▸ hZ') ⟨_, hW.sdiff (hcolC.union hcapsc).isClosed, rfl⟩
    exact ⟨χ, hχ.of_homeomorph (Homeomorph.setCongr he.symm), hle⟩
  by_cases hall : caps ⊆ W
  · obtain ⟨χ, hχ, hle⟩ := key W hW hZ' hall
    exact ⟨χ, hχ, by omega⟩
  obtain ⟨σ, hσ, hσW, hσ'W⟩ : ∃ σ : ℝ, |σ| = 1 ∧ cap (-σ) ⊆ W ∧ Disjoint (cap σ) W := by
    rcases hsplit 1 abs_one with h1 | h1 <;> rcases hsplit (-1) (by simp) with h2 | h2
    · exact absurd (union_subset h1 h2) hall
    · exact ⟨-1, by simp, by rwa [neg_neg], h2⟩
    · exact ⟨1, abs_one, h2, h1⟩
    · exact absurd (disjoint_union_left.2 ⟨h1, h2⟩) hnone
  obtain ⟨x₀, hx₀⟩ := (hcap σ hσ).2.2.1
  have hx₀T : x₀ ∈ T' := hcapT σ hx₀
  obtain ⟨hC₂cl, U₂, hU₂, hC₂e⟩ := hψ'.isLevelPart.exists_isOpen_component hx₀T
  set C₂ := connectedComponentIn T' x₀
  have hC₂d : Disjoint (T' ∩ W) C₂ := by
    refine disjoint_left.2 fun y hy hyC => ?_
    obtain ⟨z, hz, hzW, hzc⟩ := isPreconnected_connectedComponentIn W (T' ∩ W)ᶜ hW
      hZ'.isOpen_compl (fun z _ => (em (z ∈ W)).imp id fun hn h' => hn h'.2) ⟨y, hyC, hy.2⟩
      ⟨x₀, mem_connectedComponentIn hx₀T, fun h' => disjoint_left.1 hσ'W hx₀ h'.2⟩
    exact hzc ⟨connectedComponentIn_subset _ _ hz, hzW⟩
  have hU₂all : caps ⊆ W ∪ U₂ := by
    have hσC : cap σ ⊆ U₂ := fun y hy => (hC₂e.subset
      ((hcap σ hσ).2.1.subset_connectedComponentIn hx₀ (hcapT σ) hy)).2
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
    · exact union_subset (hσC.trans subset_union_right) (hσW.trans subset_union_left)
    · rw [neg_neg] at hσW
      exact union_subset (hσW.trans subset_union_left) (hσC.trans subset_union_right)
  have hsum : T' ∩ (W ∪ U₂) = (T' ∩ W) ∪ C₂ := by rw [inter_union_distrib_left, ← hC₂e]
  obtain ⟨χ, hχ, hle⟩ := key _ (hW.union hU₂) (by rw [hsum]; exact hZ'.union hC₂cl) hU₂all
  have hTc : IsCompact T' := hψ'.isCompact_sheet
  have hZ'' := hψ'.isLevelPart.restrict hZ' hW rfl
  obtain ⟨-, χ', hχ', -⟩ := exists_hasEulerChar_levelPart hN hZ''.isCompactSide hZ''.contMDiff
    hZ''.isOpen hZ''.eq hZ''.isCompact hZ''.regular hZ''.transverse
  have hL' := hψ'.isLevelPart
  obtain ⟨χ₂, hχ₂, h2, h1, -⟩ := exists_hasEulerChar_component_levelPart hN hL'.isCompactSide
    hL'.contMDiff hL'.isOpen hL'.eq hL'.isCompact hL'.regular hL'.transverse ⟨x₀, hx₀T⟩
  have hχC₂ : HasEulerChar C₂ χ₂ := hχ₂.of_homeomorph
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image hx₀T).symm))
  have htot := hasEulerChar_union_of_disjoint (hTc.of_isClosed_subset hZ' inter_subset_left)
    (hTc.of_isClosed_subset hC₂cl (connectedComponentIn_subset _ _)) hC₂d hχ' hχC₂
  have heq := hχ.unique (htot.of_homeomorph (Homeomorph.setCongr hsum.symm))
  refine ⟨χ', hχ', ?_⟩
  -- an odd weight comes with a cap that meets the edge
  suffices hχ2 : χ₂ ≤ 2 * a - c by omega
  by_cases hw1 : 2 * a - c = 1
  · rw [hw1]
    obtain ⟨p, hp, hp0, hpe⟩ := hedge hw1
    have hJσ : ({σ * δ} : Set ℝ) ⊆ Icc (-δ) δ := by
      rintro _ rfl
      refine abs_le.1 (le_of_eq ?_)
      rw [abs_mul, hσ, one_mul, abs_of_pos hδ]
    obtain ⟨e, hee⟩ := S.collar {σ * δ} hJσ
    set q := e.symm (⟨p, hp, hp0⟩, ⟨σ * δ, rfl⟩) with hqdef
    obtain ⟨hz, hx, h0, hFq : F q.1 = σ * δ⟩ := q.2
    have habsq : |F q.1| = δ := by rw [hFq, abs_mul, hσ, one_mul, abs_of_pos hδ]
    have hqcap : q.1 ∈ cap σ := by
      refine ⟨hz, hx, (S.eq_zero_iff _ hx fun h' => h'.2.ne habsq).2 h0, habsq.le, ?_⟩
      rw [hFq, ← mul_assoc, ← abs_mul_abs_self σ, hσ, one_mul, one_mul]
      exact hδ
    have hqC : q.1 ∈ C₂ := (hcap σ hσ).2.1.subset_connectedComponentIn hx₀ (hcapT σ) hqcap
    refine h1 ⟨⟨q.1, hcapT σ hqcap⟩, ?_, ?_⟩
    · obtain ⟨y, hy, hye⟩ := (connectedComponentIn_eq_image hx₀T).subset hqC
      rwa [show (⟨q.1, hcapT σ hqcap⟩ : T') = y from Subtype.ext hye.symm]
    · refine (hee q).2 ?_
      rw [hqdef, e.apply_symm_apply]
      exact hpe
  · omega

end IsCapFrame

end Manifold3.DoubleSum

end
