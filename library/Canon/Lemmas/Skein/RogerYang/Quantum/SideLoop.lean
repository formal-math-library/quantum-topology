/-
A loop around a puncture beside the end of an arc.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.SideLoop.Pictures
import Canon.Lemmas.Skein.RogerYang.Quantum.CrossingExists

/-!
# A loop beside one end

A loop around the line over a puncture, next in height to the end of an arc, is `q + q⁻¹` times
the link without it, modulo the crossing relations: the loop is isotopic to a standing circle
which the strand crosses once, and both smoothings of that crossing are the strand wound once
around the puncture, which unwinds.

## Main statement

* `Skein.RogerYang.Quantum.single_sideLoop_sub_mem`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten RibbonSurgery KRel

/-! ### The ring and the circle -/

/-- The part of the standard ball at the heights of the ring beside the strand of height `e`. -/
def sideSlab (e : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q ∈ standardBall ∧ |q 2 + e| ≤ 1 / 4}

/-- The flat ring turned by the amount `τ` into the standing circle. -/
def sideRing (e τ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  westPolarPoint ((1 - τ) * (3 / 2 + p.2 / 2) + τ / 2) (2 * Real.pi * p.1) (-e + τ * p.2 / 4)

theorem contDiff_sideRing (e : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => sideRing e q.1 q.2 := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 := contDiff_fst
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have hr := (((contDiff_const (c := (1 : ℝ))).sub h0).mul
    ((contDiff_const (c := (3 / 2 : ℝ))).add (h2.div_const 2))).add (h0.div_const 2)
  have hb := (contDiff_const (c := 2 * Real.pi)).mul h1
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k
  · simpa [sideRing] using (hr.mul hb.cos).neg
  · simpa [sideRing] using (hr.mul hb.sin).neg
  · simpa [sideRing] using (contDiff_const (c := -e)).add ((h0.mul h2).div_const 4)

theorem sideRing_radius_mem {τ t : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (ht : |t| ≤ 1) :
    (1 - τ) * (3 / 2 + t / 2) + τ / 2 ∈ Icc (1 / 2 : ℝ) 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  constructor <;> nlinarith [hτ.1, hτ.2]

theorem isLoopBand_sideRing {e τ : ℝ} (he : |e| = 1) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsLoopBand (sideSlab e) (sideRing e τ) := by
  obtain ⟨e1, e2⟩ := abs_le.1 he.le
  have hcd : ContDiff ℝ ∞ (sideRing e τ) :=
    (contDiff_sideRing e).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨hcd, fun x t => ?_, fun x t ht => ?_, fun x t x' t' ht ht' h => ?_, fun x t ht => ?_,
    fun x t ht => ?_⟩
  · simp only [sideRing]
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      westPolarPoint_add_int_mul]
  · have hr := sideRing_radius_mem hτ ht
    have hz : |τ * t / 4| ≤ 1 / 4 := by
      rw [abs_div, abs_mul, abs_of_nonneg hτ.1, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have := mul_le_one₀ hτ.2 (abs_nonneg t) ht
      linarith
    obtain ⟨z1, z2⟩ := abs_le.1 hz
    have hm : sideRing e τ (x, t) ∈ standardBall :=
      westPolarPoint_mem_standardBall ⟨by linarith [hr.1], by linarith [hr.2]⟩
        (abs_le.2 ⟨by linarith, by linarith⟩)
    exact ⟨⟨hm, by simpa [sideRing] using hz⟩, hm⟩
  · obtain ⟨hr, hz, hk⟩ := westPolarPoint_eq (by linarith [(sideRing_radius_mem hτ ht).1])
      (by linarith [(sideRing_radius_mem hτ ht').1]) h
    have htt : t = t' := by
      simp only at hr hz
      rcases eq_or_ne τ 0 with rfl | h0
      · linarith
      · exact mul_left_cancel₀ h0 (by linarith)
    refine ⟨htt, ?_⟩
    obtain ⟨k, hk⟩ := hk.resolve_left fun h0 => by linarith [(sideRing_radius_mem hτ ht).1]
    exact ⟨k, mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      (by simp only at hk; linarith)⟩
  · set r := (1 - τ) * (3 / 2 + t / 2) + τ / 2 with hr
    set β := 2 * Real.pi * x
    have hd : HasFDerivAt (sideRing e τ) (fderiv ℝ (sideRing e τ) (x, t)) (x, t) :=
      (hcd.differentiable (by simp) _).hasFDerivAt
    have hrd := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (x, t))).const_mul
      (2 : ℝ)⁻¹ |>.const_add (3 / 2 : ℝ) |>.const_mul (1 - τ)).add_const (τ / 2)
    have hbd := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (x, t))).const_mul
      (2 * Real.pi)
    have hzd := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (x, t))).const_mul
      (τ / 4)).const_add (-e)
    have g0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp (x, t) hd).unique
      ((hrd.mul hbd.cos).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [sideRing, div_eq_inv_mul]))
    have g1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp (x, t) hd).unique
      ((hrd.mul hbd.sin).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [sideRing, div_eq_inv_mul]))
    have g2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp (x, t) hd).unique
      (hzd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [sideRing]; ring))
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h0 := DFunLike.congr_fun g0 w
    have h1 := DFunLike.congr_fun g1 w
    have h2 := DFunLike.congr_fun g2 w
    simp [hw] at h0 h1 h2
    have hcs := Real.sin_sq_add_cos_sq β
    have k0 : (1 - τ) / 2 * w.2 = 0 := by
      linear_combination Real.cos β * h0 + Real.sin β * h1 - (1 - τ) / 2 * w.2 * hcs
    have k1 : r * (2 * Real.pi) * w.1 = 0 := by
      linear_combination -Real.sin β * h0 + Real.cos β * h1 - r * (2 * Real.pi) * w.1 * hcs
    have hr0 : 0 < r := by linarith [(sideRing_radius_mem hτ ht).1]
    have hw1 : w.1 = 0 := (mul_eq_zero.1 k1).resolve_left (by positivity)
    refine Prod.ext hw1 ?_
    show w.2 = 0
    rcases h2 with h2 | h2
    · subst h2
      linarith
    · exact h2
  · rw [sideRing, westPolarPoint_axis_iff]
    linarith [(sideRing_radius_mem hτ ht).1]

theorem image_sideRing_zero (e : ℝ) :
    sideRing e 0 '' (univ ×ˢ Icc (-1 : ℝ) 1) = sideLoop e := by
  ext q
  constructor
  · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
    have h := sq_westPolarPoint (3 / 2 + t / 2) (2 * Real.pi * x) (-e)
    simp only [sideRing, sub_zero, one_mul, zero_div, add_zero, zero_mul]
    refine ⟨rfl, ?_, ?_⟩ <;> rw [← sq, ← sq, h] <;> nlinarith [ht.1, ht.2]
  · rintro ⟨hz, h1, h2⟩
    set z : ℂ := ⟨-q 0, -q 1⟩
    have hsq : ‖z‖ * ‖z‖ = q 0 * q 0 + q 1 * q 1 := by
      rw [← sq, Complex.sq_norm, Complex.normSq_mk]
      ring
    have hn1 : 1 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
    have hn2 : ‖z‖ ≤ 2 := by nlinarith [norm_nonneg z]
    refine ⟨(z.arg / (2 * Real.pi), 2 * (‖z‖ - 3 / 2)),
      ⟨trivial, by linarith, by linarith⟩, ?_⟩
    have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simp only [sideRing, sub_zero, one_mul, zero_div, add_zero, zero_mul,
      mul_div_cancel₀ _ hπ, show (3 / 2 : ℝ) + 2 * (‖z‖ - 3 / 2) / 2 = ‖z‖ by ring]
    ext k
    fin_cases k
    · simp [Complex.norm_mul_cos_arg, z]
    · simp [Complex.norm_mul_sin_arg, z]
    · simpa using hz.symm

theorem image_sideRing_one (e : ℝ) :
    sideRing e 1 '' (univ ×ˢ Icc (-1 : ℝ) 1) =
      (fun p : ℝ × ℝ => westPolarPoint (1 / 2) p.1 (-e + p.2 / 4)) ''
        (univ ×ˢ Icc (-1 : ℝ) 1) := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  ext q
  constructor <;> rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
  · exact ⟨(2 * Real.pi * x, t), ⟨trivial, ht⟩, by simp [sideRing]⟩
  · exact ⟨(x / (2 * Real.pi), t), ⟨trivial, ht⟩, by simp [sideRing, mul_div_cancel₀ _ hπ]⟩

/-! ### The straightening -/

theorem contDiff_sideBand {U : ℝ → ℝ} (hU : IsWindParam U) (σ e : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => sideBand σ e U q.1 q.2 := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 := contDiff_fst
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have h1' := hU.1.1.comp h1
  have hs := (contDiff_const (c := (1 : ℝ))).sub h0
  have hr := (hs.mul ((contDiff_const (c := (1 / 2 : ℝ))).add
    ((contDiff_windAcross.comp h1').div_const 20))).add (h0.mul h1.neg)
  have hb := hs.mul (((contDiff_windAlong σ).comp h1').div_const 20)
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k
  · simpa [sideBand, sideRadius, Function.comp_def] using (hr.mul hb.cos).neg
  · simpa [sideBand, sideRadius, Function.comp_def] using (hr.mul hb.sin).neg
  · simpa [sideBand, Function.comp_def] using
      ((hs.mul ((contDiff_windHeight σ e).comp h1')).add
        (h0.mul (contDiff_const (c := e)))).add (h2.div_const 4)

theorem image_sideBand_one {U : ℝ → ℝ} {σ e : ℝ} (he : |e| = 1) :
    sideBand σ e U 1 '' (Icc (-3 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1) = sideStrand e ∩ standardBall := by
  rw [sideStrand_inter_standardBall he]
  exact image_congr fun p _ => by simp [sideBand, sideRadius]

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- In an axis ball the winding strand unwinds. -/
theorem IsEndIn.mk_sideBand_zero {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} {j : Fin m} {e c₀ σ : ℝ} {U : ℝ → ℝ}
    (H : IsEndIn o V v φ standardBall c a j e c₀) (he : |e| = 1) (hσ : |σ| = 1)
    (hU : IsWindParam U) {L L₀ : Link V} (hL : L.1 = bandSystemSet c a)
    (hL₀ : L₀.1 = (bandSystemSet c a \ φ '' standardBall) ∪
      φ '' (sideBand σ e U 0 '' (Icc (-3 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1))) :
    LinkClass.mk L₀ = LinkClass.mk L := by
  set W : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u => sideBand σ e U (Real.smoothTransition u) with hWdef
  have hW : ∀ u, IsEndBand standardBall e (W u) := fun u =>
    hU.isEndBand_sideBand hσ he ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  choose a' ha' hset _ using fun u => H.exists_isLinkParam_endBand (hW u)
  have h := H.mk_eq_of_bands (W := W)
    ((contDiff_sideBand hU σ e).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)) hW
    (fun u => ⟨_, n, m, c, a' u, ha' u, rfl⟩) hset
  refine (congrArg LinkClass.mk (Subtype.ext ?_)).trans
    (h.trans (congrArg LinkClass.mk (Subtype.ext ?_)))
  · refine hL₀.trans ((hset 0).trans ?_).symm
    simp [W, Real.smoothTransition.zero]
  · refine (hset 1).trans (Eq.trans ?_ hL.symm)
    simp only [W, Real.smoothTransition.one, image_sideBand_one he]
    rw [← H.inter_ball, union_comm, inter_union_sdiff]

variable [SigmaCompactSpace Sbar] {R : Type*} [CommRing R] (s : Rˣ) {L L' : Link V} {N : ℕ}

/-- **A loop next in height to the end of an arc.**  If in an axis ball the link `L` is one
strand which ends on the axis at the height `e = ±1`, and `L'` is `L` with the flat ring around
the axis at the height `-e` added, then `L' = (q + q⁻¹) L` modulo the crossing relations among
links with fewer than `N` arcs, for `N` above the number of arcs of `L`. -/
theorem single_sideLoop_sub_mem (hV : V.Finite) (hφ : IsAxisBall o V v φ) {e : ℝ}
    (he : e = 1 ∨ e = -1)
    (hL : L.1 ∩ φ '' standardBall = φ '' (sideStrand e ∩ standardBall))
    (hL' : L'.1 = L.1 ∪ φ '' sideLoop e) (hN : HasArcsBelow N L) :
    Finsupp.single (LinkClass.mk L') 1 -
        (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R)) • Finsupp.single (LinkClass.mk L) 1 ∈
      Submodule.span R (crossingRelatorsBelow o R s N) := by
  classical
  have hea : |e| = 1 := by rcases he with rfl | rfl <;> simp
  obtain ⟨n, m, c, a₀, hm, hP₀, hL₀⟩ := hN
  -- the strand in the squashed ball
  set χ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ := fun p => φ (squashShift 1 0 p) with hχdef
  have hχ : IsAxisBall o V v χ := hφ.comp_squash
  have hsb : ∀ p ∈ standardBall, squashShift 1 0 p ∈ standardBall := fun p hp =>
    squashShift_mem_standardBall (by simpa using hp 2)
  have hslab : {q : EuclideanSpace ℝ (Fin 3) | q ∈ standardBall ∧ |q 2 - e| < 1 / 2} ⊆
      standardBall := fun q hq => hq.1
  obtain ⟨a₁, j, η, c₀, hP₁, hset₁, hc₀, hgerm, -⟩ :=
    exists_isEndGerm hφ.isOrientedBall hφ.injective hφ.mem_iff hφ.strictMono_axis hP₀
      (h := e) (by rw [hea]; norm_num) (by
        rw [← hL₀, ← inter_eq_right.2 (image_mono (f := φ) hslab), ← inter_assoc, hL,
          ← image_inter hφ.injective, inter_assoc, inter_eq_right.2 hslab]
        rfl)
  set r : Fin m → Bool := update (fun _ => false) j η with hrdef
  set a : Fin m → ℝ × ℝ → Sbar × ℝ := fun i => a₁ i ∘ endFlip (r i) with hadef
  have hP : IsLinkParam V c a := hP₁.comp_endFlip r
  have hLset : L.1 = bandSystemSet c a := by
    rw [bandSystemSet_comp_endFlip, hset₁, hL₀]
  have hgerm' : IsEndGerm χ e c₀ (a j) := by simpa [hadef, hrdef] using hgerm
  have hχL : L.1 ∩ χ '' standardBall = χ '' (sideStrand e ∩ standardBall) := by
    have hst : ∀ p, squashShift 1 0 p ∈ sideStrand e ↔ p ∈ sideStrand e := fun p => by
      simp [sideStrand, squashLine_eq_zero_iff, squashLine_nonpos_iff]
    apply Subset.antisymm
    · rintro _ ⟨hx, p, hp, rfl⟩
      obtain ⟨q, ⟨hq, -⟩, hqe⟩ := hL.subset ⟨hx, mem_image_of_mem φ (hsb p hp)⟩
      exact mem_image_of_mem χ ⟨(hst p).1 (hφ.injective hqe ▸ hq), hp⟩
    · rintro _ ⟨p, ⟨hp, hpb⟩, rfl⟩
      exact ⟨(hL.symm.subset (mem_image_of_mem φ ⟨(hst p).2 hp, hsb p hpb⟩)).1,
        mem_image_of_mem χ hpb⟩
  have H : IsEndIn o V v χ standardBall c a j e c₀ :=
    ⟨hP, hχ.isOrientedBall, fun p _ => hχ.mem_iff p, fun z _ => hχ.fst_axis z,
      hχ.strictMono_axis.strictMonoOn _, hLset ▸ hχL, by rw [hea]; norm_num, hc₀, hgerm'⟩
  -- the ring becomes the standing circle
  have hax : ∀ p ∈ sideSlab e, (φ p).1 ∈ V → p 0 = 0 ∧ p 1 = 0 := fun p _ => (hφ.mem_iff p).1
  have hd : Disjoint (bandSystemSet c a) (φ '' sideSlab e) := by
    rw [← hLset, disjoint_left]
    rintro _ hx ⟨p, hp, rfl⟩
    obtain ⟨q, ⟨⟨-, -, hq⟩, -⟩, hqe⟩ := hL.subset ⟨hx, mem_image_of_mem φ hp.1⟩
    rw [hφ.injective hqe] at hq
    have h1 := abs_le.1 hq
    have h2 := abs_le.1 hp.2
    rcases he with rfl | rfl <;> linarith
  have hring : ∀ u, IsLoopBand (sideSlab e) (sideRing e (Real.smoothTransition u)) := fun u =>
    isLoopBand_sideRing hea ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hloop := fun u => exists_isLinkParam_loop hP hφ.isOrientedBall hax hd (hring u)
  set Lτ : ℝ → Link V := fun u => ⟨_, _, _, _, _, (hloop u).1, rfl⟩ with hLτdef
  have hmk := mk_eq_of_loops hP hφ.isOrientedBall hax hd
    (ℓ := fun u => sideRing e (Real.smoothTransition u))
    ((contDiff_sideRing e).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)) hring Lτ
    fun u => (hloop u).2
  have hLτ0 : Lτ 0 = L' := Subtype.ext <| (hloop 0).2.trans <| by
    rw [hL', hLset, Real.smoothTransition.zero, image_sideRing_zero]
  rw [hLτ0] at hmk
  set Lp : Link V := Lτ 1 with hLpdef
  set C : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun p : ℝ × ℝ => westPolarPoint (1 / 2) p.1 (-e + p.2 / 4)) '' (univ ×ˢ Icc (-1 : ℝ) 1)
    with hCdef
  have hCid : ∀ p ∈ C, squashShift 1 0 p = p := by
    rintro _ ⟨p, -, rfl⟩
    obtain ⟨h0, h1⟩ := abs_westPolarPoint_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) p.1 (-e + p.2 / 4)
    exact squashShift_of_le (h0.trans (by norm_num)) (h1.trans (by norm_num))
  have hLp : Lp.1 = L.1 ∪ χ '' C := by
    refine (hloop 1).2.trans ?_
    rw [Real.smoothTransition.one, image_sideRing_one, ← hLset]
    exact congrArg _ (image_congr fun p hp => congrArg φ (hCid p hp).symm)
  have hCball : C ⊆ standardBall := by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    obtain ⟨e1, e2⟩ := abs_le.1 hea.le
    exact westPolarPoint_mem_standardBall ⟨by norm_num, by norm_num⟩
      (abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩)
  -- the crossing
  set T := crossingMap e '' standardBall with hTdef
  have hT : T ⊆ standardBall := image_subset_iff.2 fun p _ => crossingMap_mem_standardBall e p
  have hpic : L.1 ∩ χ '' standardBall ∪ χ '' C = χ '' sidePicture e := by
    rw [hχL, sideStrand_inter_standardBall hea, sidePicture, image_union]
  have hLpT : Lp.1 ∩ χ '' T = χ '' (sidePicture e ∩ T) := by
    rw [image_inter hχ.injective, ← hpic, hLp, union_inter_distrib_right,
      union_inter_distrib_right, inter_assoc, inter_eq_right.2 (image_mono hT)]
  have hLpTc : Lp.1 \ χ '' T = (bandSystemSet c a \ χ '' standardBall) ∪
      χ '' (sidePicture e \ T) := by
    have hsdiff : L.1 = (L.1 \ χ '' standardBall) ∪ L.1 ∩ χ '' standardBall := by
      rw [union_comm, inter_union_sdiff]
    rw [hLp, image_sdiff hχ.injective, ← hpic, hsdiff, union_assoc, ← hsdiff, ← hLset,
      union_sdiff_distrib]
    congr 1
    exact (disjoint_sdiff_left.mono_right (image_mono hT)).sdiff_eq_left
  set ψ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ := fun p => χ (crossingMap e (crossingTurn e p))
    with hψdef
  have hturn : crossingTurn e '' standardBall = standardBall := by
    rcases he with rfl | rfl
    · simp [show crossingTurn 1 = id from funext fun p => if_pos rfl]
    · rw [show crossingTurn (-1) = quarterTurn from funext fun p => if_neg (by norm_num),
        image_quarterTurn_standardBall]
  have hψimg : ∀ S, ψ '' S = χ '' (crossingMap e '' (crossingTurn e '' S)) := fun S => by
    rw [hψdef, image_image, image_image]
  have hψball : ψ '' standardBall = χ '' T := by rw [hψimg, hturn]
  have hψ : IsOrientedBall (thickenedOrientation o) ψ := by
    have h1 : IsOrientedBall (thickenedOrientation o) fun p => χ (crossingMap e p) :=
      ⟨hχ.isOrientedBall.1.comp (contDiff_crossingMap e).contMDiff,
        fun x => Manifold.Orientation.PreservesAt.comp (f := crossingMap e) (g := χ)
          (hχ.isOrientedBall.2.1 (crossingMap e x)) (preserves_crossingMap e x)
          (hχ.isOrientedBall.1.mdifferentiableAt (by simp))
          ((contDiff_crossingMap e).contMDiff.mdifferentiableAt (by simp)),
        fun p hp q hq h => injOn_crossingMap e hp hq (hχ.injective h)⟩
    rcases he with rfl | rfl
    · simpa [hψdef, crossingTurn] using h1
    · have hne : ¬(-1 : ℝ) = 1 := by norm_num
      simpa [hψdef, crossingTurn, hne, Function.comp_def] using h1.comp_quarterTurn
  have hoff : ∀ p ∈ standardBall, (ψ p).1 ∉ V := fun p _ h =>
    crossingMap_ne_axis e _ ((hχ.mem_iff _).1 h)
  have hball : Lp.1 ∩ ψ '' standardBall = ψ '' (ribbonCrossing ∩ standardBall) := by
    rw [hψball, hLpT, hψimg, crossingTurn_image_crossing he,
      ← sidePicture_inter_crossingBox hea]
  set c' : Fin (n + 1) → ℝ × ℝ → Sbar × ℝ :=
    Fin.append c fun _ : Fin 1 => φ ∘ sideRing e (Real.smoothTransition 1) with hc'def
  set a' : Fin (m + 0) → ℝ × ℝ → Sbar × ℝ :=
    Fin.append a fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ) with ha'def
  -- the values along the strand and along the circle
  have hstrand : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ w ∈ Icc (-1 : ℝ) 1,
      1 - c₀ / 2 - c₀ / 20 * t ∈ Icc (0 : ℝ) 1 ∧
        a' (Fin.castAdd 0 j) (1 - c₀ / 2 - c₀ / 20 * t, w) =
          χ (crossingMap e (crossingStrip e true (t, w))) := by
    intro t ht w hw
    refine ⟨⟨by nlinarith [hc₀.1, hc₀.2, ht.2], by nlinarith [hc₀.1, ht.1]⟩, ?_⟩
    simp only [ha'def, Fin.append_left, crossingStrip, if_true]
    rw [crossingMap_radial hea (abs_le.2 ht) (abs_le.2 hw), westPolarPoint_zero,
      ← hgerm' (-(1 / 2 + t / 20)) ⟨by linarith [ht.2], by linarith [ht.1]⟩ w hw]
    congr 2
    ring
  have hcircle : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ w ∈ Icc (-1 : ℝ) 1,
      c' (Fin.natAdd n 0) (0 + 1 / (40 * Real.pi) * t, w) =
        χ (crossingMap e (crossingStrip e false (t, w))) := by
    intro t ht w hw
    simp only [hc'def, Fin.append_right, crossingStrip, Bool.false_eq_true, if_false]
    rw [crossingMap_circle hea (abs_le.2 hw), hχdef]
    show φ _ = φ _
    rw [hCid _ (by rw [hCdef]; exact ⟨(t / 20, w), ⟨trivial, hw⟩, rfl⟩), Real.smoothTransition.one]
    simp only [sideRing]
    congr 2 <;> first | (field_simp; ring) | ring
  have htri : ∃ LA LB : Link V,
      LA.1 = Lp.1 \ ψ '' standardBall ∪ ψ '' (ribbonASmoothing ∩ standardBall) ∧
      LB.1 = Lp.1 \ ψ '' standardBall ∪ ψ '' (ribbonBSmoothing ∩ standardBall) ∧
      IsCrossingTriple o Lp LA LB := by
    have hπ : (1 : ℝ) / (40 * Real.pi) ≠ 0 := by positivity
    rcases he with rfl | rfl
    · refine exists_isCrossingTriple hV (hloop 1).1 rfl hψ hoff
        (ko := Sum.inr (Fin.castAdd 0 j)) (ku := Sum.inl (Fin.natAdd n 0)) (so := 1 - c₀ / 2)
        (co := -(c₀ / 20)) (su := 0) (cu := 1 / (40 * Real.pi)) (e := 1)
        (by have := hc₀.1; simp; linarith) hπ (by simp) (fun t ht w hw => ?_)
        (fun t ht w hw => ⟨trivial, ?_⟩) hball
      · obtain ⟨h1, h2⟩ := hstrand t ht w hw
        rw [neg_mul, ← sub_eq_add_neg, one_mul]
        refine ⟨h1, h2.trans ?_⟩
        simp [hψdef, crossingTurn, crossingStrip, overRibbon]
      · rw [one_mul]
        refine (hcircle t ht w hw).trans ?_
        simp [hψdef, crossingTurn, crossingStrip, underRibbon]
    · have hne : ¬(-1 : ℝ) = 1 := by norm_num
      refine exists_isCrossingTriple hV (hloop 1).1 rfl hψ hoff
        (ko := Sum.inl (Fin.natAdd n 0)) (ku := Sum.inr (Fin.castAdd 0 j)) (so := 0)
        (co := 1 / (40 * Real.pi)) (su := 1 - c₀ / 2) (cu := c₀ / 20) (e := 1)
        hπ (by have := hc₀.1; positivity) (by simp) (fun t ht w hw => ⟨trivial, ?_⟩)
        (fun t ht w hw => ?_) hball
      · rw [one_mul]
        refine (hcircle t ht w hw).trans ?_
        simp [hψdef, crossingTurn, hne, crossingStrip, overRibbon, quarterTurn_apply]
      · obtain ⟨h1, h2⟩ := hstrand (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ w hw
        rw [mul_neg, sub_neg_eq_add] at h1 h2
        rw [one_mul]
        refine ⟨h1, h2.trans ?_⟩
        simp [hψdef, crossingTurn, hne, crossingStrip, underRibbon, quarterTurn_apply, hill_neg]
  obtain ⟨LA, LB, hA, hB, htriple⟩ := htri
  -- both smoothings unwind
  obtain ⟨U, hU⟩ := exists_isWindParam
  have hsmooth : ∀ σ : ℝ, |σ| = 1 → ∀ (P : Set (EuclideanSpace ℝ (Fin 3))) (K : Link V),
      crossingTurn e '' (P ∩ standardBall) =
        windTurn σ true '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          windTurn σ false '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) →
      K.1 = Lp.1 \ ψ '' standardBall ∪ ψ '' (P ∩ standardBall) →
      LinkClass.mk K = LinkClass.mk L := by
    intro σ hσ P K hP' hK
    refine H.mk_sideBand_zero hea hσ hU hLset ?_
    rw [hK, hψball, hψimg, hP', hLpTc, union_assoc, ← image_union,
      image_sideBand_zero hU hσ hea]
  obtain ⟨hAs, hBs⟩ := crossingTurn_image_smoothings he
  have hA' := hsmooth (-e) (by rwa [abs_neg]) _ LA hAs hA
  have hB' := hsmooth e hea _ LB hBs hB
  refine Submodule.subset_span ⟨Lp, LA, LB, htriple, ⟨_, _, _, _, hm, (hloop 1).1, rfl⟩, ?_⟩
  rw [hA', hB', hmk, add_smul, sub_sub]

end Skein.RogerYang.Quantum
