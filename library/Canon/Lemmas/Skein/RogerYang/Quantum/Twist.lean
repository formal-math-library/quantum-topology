/-
The resolutions of two strands do not change under a full turn of one of them.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.CrossingExists
import Canon.Lemmas.Skein.RogerYang.Quantum.Twist.Loops
import Canon.Lemmas.Skein.RogerYang.Quantum.Twist.Pictures
import Canon.Lemmas.Skein.RogerYang.Quantum.Twist.Scaled

/-!
# The congruence of a full turn

When the upper of two strands which end at a puncture makes a full turn around it, each of the
two resolutions gets one crossing.  Its smoothings are the round resolutions and one loop, around
the puncture or not, so by the relations the two turned resolutions combine to the combination of
the two resolutions.

## Main statement

* `Skein.RogerYang.Quantum.resolution_twist`.
-/

open scoped Manifold ContDiff Topology
open Set Function Real

noncomputable section

namespace Skein.RogerYang.Quantum

open Merge RibbonSurgery

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
  {a : Fin m → ℝ × ℝ → Sbar × ℝ} {j₁ j₂ : Fin m} {c₁ c₂ : ℝ}
  {W W' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-! ### Bands in a fixed ball -/

/-- The first band of an isotopy is an inner band. -/
theorem BandsIsotopic.isInnerBand_left (h : BandsIsotopic W W') : IsInnerBand standardBall W := by
  obtain ⟨F, -, hF, h0, -⟩ := h
  exact h0 ▸ hF 0

/-- The join of the two strands by an inner band is a link. -/
theorem exists_link_joinSet (h : IsStrandPair o V v φ c a j₁ j₂ c₁ c₂)
    (hW : IsInnerBand standardBall W) :
    ∃ L : Link V, L.1 = joinSet φ (bandSystemSet c a) W := by
  obtain ⟨n', m', c', a', hP, -, hset, -⟩ := h.exists_isLinkParam_band hW
  exact ⟨⟨_, n', m', c', a', hP, hset.symm⟩, rfl⟩

/-- Joins by isotopic bands have one class. -/
theorem mk_eq_of_isotopic (h : IsStrandPair o V v φ c a j₁ j₂ c₁ c₂) (hb : BandsIsotopic W W')
    {L L' : Link V} (hL : L.1 = joinSet φ (bandSystemSet c a) W)
    (hL' : L'.1 = joinSet φ (bandSystemSet c a) W') :
    LinkClass.mk L = LinkClass.mk L' := by
  obtain ⟨F, hF, hFu, h0, h1⟩ := hb
  obtain ⟨X, hX, -⟩ := exists_isWindowScale h.left_mem.1 h.right_mem.1
  choose M hM using fun u => exists_link_joinSet h (hFu u)
  have hfam : IsPairFamily o V v (fun _ => φ) standardBall (fun _ => c) (fun _ => a) j₁ j₂
      (fun _ => c₁) (fun _ => c₂) (fun _ => X) :=
    ⟨h.isLinkParam.isSmoothBandDeformation_const, h.isOrientedBall.1.comp contDiff_snd.contMDiff,
      continuous_const, continuous_const, hX.isIncrDiffeo.1.comp contDiff_snd, fun _ => h,
      fun _ => hX⟩
  have h01 := hfam.mk_eq_of_bands hF hFu M hM
  rwa [show M 0 = L from Subtype.ext (by rw [hM 0, h0, hL]),
    show M 1 = L' from Subtype.ext (by rw [hM 1, h1, hL'])] at h01

omit [T2Space Sbar] in
/-- The part over the punctures of a join does not depend on the band. -/
theorem joinSet_inter_fibres (hφ : IsAxisBall o V v φ) (X : Set (Sbar × ℝ))
    (hW : IsInnerBand standardBall W) :
    joinSet φ X W ∩ {p | p.1 ∈ V} = (X \ φ '' standardBall) ∩ {p | p.1 ∈ V} := by
  rw [joinSet, union_inter_distrib_right, union_eq_left]
  rintro _ ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, hV⟩
  exact absurd ((hφ.mem_iff _).1 hV) (hW.ne_axis p hp)

theorem hasArcsBelow_joinSet (hφ : IsAxisBall o V v φ) {X : Set (Sbar × ℝ)} {N : ℕ}
    (hW : IsInnerBand standardBall W) (hW' : IsInnerBand standardBall W') {L L' : Link V}
    (hL : L.1 = joinSet φ X W) (hL' : L'.1 = joinSet φ X W') (hN : HasArcsBelow N L) :
    HasArcsBelow N L' :=
  hN.of_inter (by rw [hL, hL', joinSet_inter_fibres hφ X hW, joinSet_inter_fibres hφ X hW'])

/-- A part of the band of a join replaced inside the ball. -/
theorem joinSet_replace {α : Type*} {f : EuclideanSpace ℝ (Fin 3) → α} (hf : Injective f)
    (X : Set α) (B P : Set (EuclideanSpace ℝ (Fin 3))) (hB : B ⊆ standardBall) :
    joinSet f X W \ f '' B ∪ f '' P = X \ f '' standardBall ∪
      f '' (W '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) \ B ∪ P) := by
  rw [joinSet, union_sdiff_distrib, ← image_sdiff hf, image_union, ← union_assoc]
  congr 2
  exact sdiff_eq_left.2 (disjoint_left.2 fun _ hx hx' => hx.2 (image_mono hB hx'))

/-- **The crossing of a turned resolution.** -/
theorem exists_turned_crossing [SigmaCompactSpace Sbar] (hV : V.Finite)
    (h : IsStrandPair o V v φ c a j₁ j₂ c₁ c₂)
    (hφ : IsAxisBall o V v φ) {e : ℝ} (he : |e| = 1) {L : Link V}
    (hL : L.1 = joinSet φ (bandSystemSet c a) (turnedBand e)) :
    ∃ LA LB : Link V, IsCrossingTriple o L LA LB ∧
      LA.1 = joinSet φ (bandSystemSet c a) outerBand ∪
        φ '' (innerLoop e '' (univ ×ˢ Icc (-1 : ℝ) 1)) ∧
      LB.1 = joinSet φ (bandSystemSet c a) (bendBand e) := by
  have hinj := hφ.injective
  obtain ⟨hψ, hoff⟩ := isOrientedBall_comp_crossChart hφ
  obtain ⟨n', m', c', a', hP, -, hset, hstrip⟩ :=
    h.exists_isLinkParam_band (isInnerBand_turnedBand he)
  have hc := crossScale_pos
  have hsmall : ∀ t ∈ Icc (-3 : ℝ) 3, crossScale * t ∈ Icc (-(3 / 64)) (3 / 64 : ℝ) := fun t ht => by
    rw [crossScale]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨ko, so, co, hco, hover⟩ := hstrip φ (fun p => crossChart (overRibbon p)) 1 abs_one
    (Or.inr (Or.inl ⟨-(1 / 2), -crossScale, neg_ne_zero.2 hc.ne', fun t ht s hs =>
      ⟨abs_le.2 ⟨by linarith [(hsmall t ht).2], by linarith [(hsmall t ht).1]⟩, by
        rw [one_mul, crossChart_over he ht hs,
          show -(1 / 2) + -crossScale * t = -(1 / 2 + crossScale * t) by ring]⟩⟩))
  obtain ⟨ku, su, cu, hcu, hunder⟩ := hstrip φ (fun p => crossChart (underRibbon p)) 1 abs_one
    (Or.inr (Or.inl ⟨1 / 2, -crossScale, neg_ne_zero.2 hc.ne', fun t ht s hs =>
      ⟨abs_le.2 ⟨by linarith [(hsmall t ht).2], by linarith [(hsmall t ht).1]⟩, by
        rw [one_mul, crossChart_under e ht hs,
          show 1 / 2 + -crossScale * t = 1 / 2 - crossScale * t by ring]⟩⟩))
  have hΓ : crossChart '' standardBall ⊆ standardBall := by
    rintro _ ⟨p, -, rfl⟩
    exact crossChart_mem_standardBall p
  have hball : L.1 ∩ (φ ∘ crossChart) '' standardBall =
      (φ ∘ crossChart) '' (ribbonCrossing ∩ standardBall) := by
    rw [hL, image_comp, image_comp, joinSet, union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.1 (disjoint_sdiff_left.mono_right (image_mono hΓ)), empty_union,
      ← image_inter hinj, turned_inter_crossChart he]
  obtain ⟨LA, LB, hA, hB, hT⟩ := exists_isCrossingTriple hV hP (hL.trans hset.symm) hψ
    (fun p _ => hoff p) hco hcu abs_one hover hunder hball
  refine ⟨LA, LB, hT, ?_, ?_⟩
  · rw [hA, hL, image_comp, image_comp, joinSet_replace hinj _ _ _ hΓ, turned_picture_A he,
      image_union, ← union_assoc]
    rfl
  · rw [hB, hL, image_comp, image_comp, joinSet_replace hinj _ _ _ hΓ, turned_picture_B he]
    rfl

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The outer band keeps outside the tube of the loop. -/
theorem disjoint_outer_loopRegion (hφ : Injective φ) (X : Set (Sbar × ℝ)) :
    Disjoint (joinSet φ X outerBand) (φ '' (loopRegion ∩ standardBall)) := by
  rw [disjoint_left]
  rintro x (⟨-, hn⟩ | ⟨_, ⟨p, -, rfl⟩, rfl⟩) ⟨q, ⟨hq, hqB⟩, e⟩
  · exact hn ⟨q, hqB, e⟩
  · rw [hφ e, loopRegion, mem_ofPred_eq, outerBand, polarAt_sq] at hq
    have := le_outerRadius p.1
    have := crossScale_pos
    have h' := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / 2 - crossScale / 2 by rw [crossScale]; norm_num)
      (show 1 / 2 - crossScale / 2 ≤ outerRadius p.1 by linarith) 2
    linarith

/-- The join by the outer band has the class of the round resolution of the side `1`. -/
theorem exists_link_outer (h : IsStrandPair o V v φ c a j₁ j₂ c₁ c₂) {Lp : Link V}
    (hLp : Lp.1 = joinSet φ (bandSystemSet c a) (roundBand 1)) :
    ∃ L : Link V, L.1 = joinSet φ (bandSystemSet c a) outerBand ∧
      LinkClass.mk L = LinkClass.mk Lp := by
  obtain ⟨W, h1, h2⟩ := outerBand_to_roundBand
  obtain ⟨L, hL⟩ := exists_link_joinSet h h1.isInnerBand_left
  obtain ⟨M, hM⟩ := exists_link_joinSet h h2.isInnerBand_left
  exact ⟨L, hL, (mk_eq_of_isotopic h h1 hL hM).trans (mk_eq_of_isotopic h h2 hM hLp)⟩

/-- The twisted band of a resolution has the class of the turned band. -/
theorem mk_twisted_eq_turned (h : IsStrandPair o V v φ c a j₁ j₂ c₁ c₂) {e : ℝ} (he : |e| = 1)
    {L L' : Link V} (hL : L.1 = joinSet φ (bandSystemSet c a) (twistBand (halfBand e)))
    (hL' : L'.1 = joinSet φ (bandSystemSet c a) (turnedBand e)) :
    LinkClass.mk L = LinkClass.mk L' := by
  obtain ⟨W, h1, h2⟩ := bandsIsotopic_turnedBand he
  obtain ⟨M, hM⟩ := exists_link_joinSet h h1.isInnerBand_left
  obtain ⟨M', hM'⟩ := exists_link_joinSet h h2.isInnerBand_left
  exact ((mk_eq_of_isotopic h (bandsIsotopic_twistBand_roundBand he) hL hM).trans
    (mk_eq_of_isotopic h h1 hM hM')).trans (mk_eq_of_isotopic h h2 hM' hL')

theorem halfBand_mid {e : ℝ} (he : |e| = 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    halfBand e p 0 ^ 2 + halfBand e p 1 ^ 2 ≤ (3 / 2) ^ 2 := by
  have h0 := hill_nonneg (2 * p.1)
  have h1 := hill_le_one (2 * p.1)
  have he2 : e ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
  simp only [halfBand]
  simp [mul_pow, he2]
  nlinarith [hp.1.1, hp.1.2]

omit [T2Space Sbar] in
/-- The joins by the half band and by its twist in a ball and in its squash. -/
theorem joinSet_squash (hφ : IsAxisBall o V v φ) {X : Set (Sbar × ℝ)}
    (hset : X ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall)) {e : ℝ}
    (he : |e| = 1) :
    joinSet φ X (halfBand e) = joinSet (fun p => φ (squashShift 1 0 p)) X (halfBand e) ∧
      joinSet φ X (twistBand (halfBand e)) =
        joinSet (fun p => φ (squashShift 1 0 p)) X (twistBand (halfBand e)) := by
  have hmid : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 ^ 2 + q 1 ^ 2 ≤ (3 / 2) ^ 2 →
      |q 0| ≤ 3 / 2 ∧ |q 1| ≤ 3 / 2 := fun q hq =>
    ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  refine ⟨join_squash_eq hφ.injective hset (bandsIsotopic_roundBand he).isInnerBand_left fun p hp =>
      hmid _ (halfBand_mid he hp),
    join_squash_eq hφ.injective hset
      (bandsIsotopic_twistBand_roundBand he).isInnerBand_left fun p hp => hmid _ ?_⟩
  rw [twistBand_eqOn (halfBand_out e) ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩]
  have := halfBand_mid he hp
  simp [twist]
  nlinarith [sin_sq_add_cos_sq (twistAngle (halfBand e p 2))]

variable (R : Type*) [CommRing R] (s : Rˣ) (u : V → Rˣ)

/-- **The resolutions of two strands and of their full turn differ by relations.** -/
theorem resolution_twist [SigmaCompactSpace Sbar] (hV : V.Finite) {Lp Ll Lr Ll' Lr' : Link V}
    (hd : IsAxisTriple o v φ Lp Ll Lr) (hd' : IsAxisTriple o v (φ ∘ twist 1) Lp Ll' Lr') {N : ℕ}
    (hN : HasArcsBelow N Ll) :
    resolution s Ll Lr - resolution s Ll' Lr' ∈
      Submodule.span R (relatorsBelow o R s u N) := by
  have hφ := hd.isAxisBall
  obtain ⟨el, er⟩ := hd.eq_joinSet
  obtain ⟨el', er'⟩ := hd'.eq_joinSet
  have hp1 : |(1 : ℝ)| = 1 := abs_one
  have hm1 : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  -- to the narrowed ball
  rw [joinSet_scaled hφ.injective hd.inter_strands hp1] at el
  rw [joinSet_scaled hφ.injective hd.inter_strands hm1] at er
  rw [joinSet_scaled_twist hφ.injective hd.inter_strands hd'.inter_strands hp1] at el'
  rw [joinSet_scaled_twist hφ.injective hd.inter_strands hd'.inter_strands hm1] at er'
  have hφ₂ := hφ.comp_squashShift two_pos
  have hset₂ := inter_scaled hφ.injective hd.inter_strands
  obtain ⟨n, m, c, a, j₁, j₂, c₁, c₂, hX, h⟩ := exists_isStrandPair_squash hφ₂ hset₂
  have hφ₃ := hφ₂.comp_squash
  rw [(joinSet_squash hφ₂ hset₂ hp1).1, hX] at el
  rw [(joinSet_squash hφ₂ hset₂ hm1).1, hX] at er
  rw [(joinSet_squash hφ₂ hset₂ hp1).2, hX] at el'
  rw [(joinSet_squash hφ₂ hset₂ hm1).2, hX] at er'
  -- the round resolutions and the turned ones
  obtain ⟨Kp, hKp⟩ := exists_link_joinSet h (isInnerBand_roundBand hp1)
  obtain ⟨Km, hKm⟩ := exists_link_joinSet h (isInnerBand_roundBand hm1)
  have hl := mk_eq_of_isotopic h (bandsIsotopic_roundBand hp1) el hKp
  have hr := mk_eq_of_isotopic h (bandsIsotopic_roundBand hm1) er hKm
  obtain ⟨Tp, hTp⟩ := exists_link_joinSet h (isInnerBand_turnedBand hp1)
  obtain ⟨Tm, hTm⟩ := exists_link_joinSet h (isInnerBand_turnedBand hm1)
  have hl' := mk_twisted_eq_turned h hp1 el' hTp
  have hr' := mk_twisted_eq_turned h hm1 er' hTm
  -- the outer link
  obtain ⟨O, hO, hOK⟩ := exists_link_outer h hKp
  obtain ⟨W₀, ho₀, -⟩ := outerBand_to_roundBand
  have ho := ho₀.isInnerBand_left
  have hhalf := (bandsIsotopic_roundBand hp1).isInnerBand_left
  have hNTp := hasArcsBelow_joinSet hφ₃ hhalf (isInnerBand_turnedBand hp1) el hTp hN
  have hNTm := hasArcsBelow_joinSet hφ₃ hhalf (isInnerBand_turnedBand hm1) el hTm hN
  have hNO := hasArcsBelow_joinSet hφ₃ hhalf ho el hO hN
  obtain ⟨n₀, m₀, c₀, a₀, hP₀, hO₀⟩ := O.2
  have hdisj : Disjoint O.1 (_ '' (loopRegion ∩ standardBall)) :=
    hO ▸ disjoint_outer_loopRegion hφ₃.injective (bandSystemSet c a)
  -- the two crossings
  obtain ⟨Ap, Bp, hTriP, hAp, hBp⟩ := exists_turned_crossing hV h hφ₃ hp1 hTp
  obtain ⟨Am, Bm, hTriM, hAm, hBm⟩ := exists_turned_crossing hV h hφ₃ hm1 hTm
  rw [← hO] at hAp hAm
  obtain ⟨Up, hUp, hAUp⟩ := exists_punctureLoopUnion hφ₃ hP₀ hO₀ hdisj Ap hAp
  obtain ⟨Um, hUm, hAUm⟩ := exists_trivialLoopUnion hφ₃ hP₀ hO₀ hdisj Am hAm
  have hbp : LinkClass.mk Bp = LinkClass.mk Km :=
    mk_eq_of_isotopic h (bandsIsotopic_bendBand hp1) hBp hKm
  have hbm : LinkClass.mk Bm = LinkClass.mk Kp :=
    mk_eq_of_isotopic h (bandsIsotopic_bendBand hm1) hBm (by rwa [neg_neg])
  have hv : v ∈ V := by
    have := (hφ.mem_iff !₂[0, 0, 0]).2 ⟨by simp, by simp⟩
    rwa [hφ.fst_axis] at this
  -- the four relations
  set X : Link V → LinkClass V →₀ R := fun L => Finsupp.single (LinkClass.mk L) 1 with hXd
  have r₁ : X Tp - ((s ^ 2 : Rˣ) : R) • X Ap - ((s⁻¹ ^ 2 : Rˣ) : R) • X Bp ∈
      relatorsBelow o R s u N :=
    Or.inl (Or.inl (Or.inl ⟨Tp, Ap, Bp, hTriP, hNTp, rfl⟩))
  have r₂ : X Tm - ((s ^ 2 : Rˣ) : R) • X Am - ((s⁻¹ ^ 2 : Rˣ) : R) • X Bm ∈
      relatorsBelow o R s u N :=
    Or.inl (Or.inl (Or.inl ⟨Tm, Am, Bm, hTriM, hNTm, rfl⟩))
  have r₃ : X Up - (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R)) • X O ∈ relatorsBelow o R s u N :=
    Or.inr ⟨⟨v, hv⟩, O, Up, hUp, hNO, rfl⟩
  have r₄ : X Um + (((s ^ 4 : Rˣ) : R) + ((s⁻¹ ^ 4 : Rˣ) : R)) • X O ∈ relatorsBelow o R s u N :=
    Or.inl (Or.inr ⟨O, Um, hUm, hNO, rfl⟩)
  -- the combination
  have hmem := Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.smul_mem _ (-(s : R)) (Submodule.subset_span r₁))
      (Submodule.smul_mem _ (-((s⁻¹ : Rˣ) : R)) (Submodule.subset_span r₂)))
    (Submodule.add_mem _
      (Submodule.smul_mem _ (-((s : R) * ((s ^ 2 : Rˣ) : R))) (Submodule.subset_span r₃))
      (Submodule.smul_mem _ (-(((s⁻¹ : Rˣ) : R) * ((s ^ 2 : Rˣ) : R)))
        (Submodule.subset_span r₄)))
  convert hmem using 1
  simp only [resolution, hXd, hl, hr, hl', hr', hAUp, hAUm, hbp, hbm, hOK, Units.val_pow_eq_pow_val]
  have h1 : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := by simp
  match_scalars
  all_goals first
    | ring1
    | linear_combination (((s⁻¹ : Rˣ) : R) ^ 3 * ((s : R) * ((s⁻¹ : Rˣ) : R) + 1) -
        (s : R) * ((s : R) * ((s⁻¹ : Rˣ) : R) + 1) + (s : R) ^ 5) * h1
    | linear_combination -((s⁻¹ : Rˣ) : R) * h1

end Skein.RogerYang.Quantum
