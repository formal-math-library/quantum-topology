/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Bridge.ArmTurn
import Canon.Lemmas.Skein.Bridge.Obj
import Canon.Lemmas.Skein.Bridge.Rel
import Canon.Lemmas.Skein.CoreComplement.Relations
import Canon.Lemmas.Skein.Fibred.Implant
import Canon.Lemmas.Skein.Wall.AmbientBridge
import Canon.Lemmas.Skein.Wall.TripleParam

/-!
# Parts of the passage from ribbons to flat bands

Lemmas for the converse of the passage from the skein relation of flat bands to that of ribbons
(`Skein.IsSkeinTriple.exists_isSkeinTriple_ofLink`): the two flat strips and the two partly
turned strips as turns of the standing ribbons, the diffeotopy of the turns inside a ball, and
the thin bands of three families of bands whose transversals in a ball are standing segments.

## Main statements

* `Skein.RibbonCurl.bandIsotopic_of_ofLink`: over a surface without boundary, isotopic tangles
  of framed links come from isotopic framed links.
* `Skein.Bridge.exists_armTurn_diffeotopy`: turns in a ball extend to an interior diffeotopy.
* `Skein.Bridge.exists_standingBands`: a skein triple of tangles without ends on bands with
  standing transversals in the ball.
* `Skein.Bridge.bandSet_thinBand_inter_ball`, `Skein.Bridge.bandSet_thinBand_standing`: their
  thin bands.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

open KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [IsManifold I ∞ S] in
/-- Over a surface without boundary an isotopy between the tangles of two framed links is an
isotopy of bands. -/
theorem RibbonCurl.bandIsotopic_of_ofLink [BoundarylessManifold I S] {X : Set S} {L : Type*}
    {K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : (ofLink X L K).IsotopicB (ofLink X L K')) : K.BandIsotopic K' := by
  obtain ⟨n, m, c, a, σ, hsm, hfam, h0, h1⟩ := h
  obtain rfl := (hfam 0 ⟨le_rfl, zero_le_one⟩).eq_zero_of_boundaryless
  exact ⟨n, c, hsm.1, fun u hu => (hfam u hu).1.1,
    (congrArg Prod.fst h0).trans (bandSystemSet_fin_zero_right _ _),
    (congrArg Prod.fst h1).trans (bandSystemSet_fin_zero_right _ _)⟩

namespace Bridge

/-- A point of space is determined by its three coordinates. -/
private theorem ext_coords {p q : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h2 : p 2 = q 2) : p = q := by
  ext k
  fin_cases k
  exacts [h0, h1, h2]

/-- An angle function of a turn: it is smooth, `π / 2` on `[-3, 3]` and `0` from `±4` on. -/
theorem exists_turnAngle : ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ (∀ x, |x| ≤ 3 → a x = Real.pi / 2) ∧
    ∀ x, 4 ≤ |x| → a x = 0 := by
  refine ⟨fun x => Real.pi / 2 * Real.smoothTransition ((16 - x * x) / 7),
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.mul contDiff_id)).div_const _)), fun x hx => ?_,
    fun x hx => ?_⟩
  · simp only
    rw [Real.smoothTransition.one_of_one_le, mul_one]
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [abs_mul_abs_self x, abs_nonneg x]
  · simp only
    rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [abs_mul_abs_self x]) (by norm_num)

/-- The upper ribbon turned by `ε (π / 2 - ρ)` is the turned strip of the angle `ρ`. -/
theorem armTurn_overRibbon_eq_turnedOver {A B : ℝ → ℝ} {ε x s : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hA : A x = ε * (Real.pi / 2 - angle x)) (hs : |s| ≤ 1) :
    armTurn A B (overRibbon (x, s)) = turnedOver ε (x, s) := by
  rw [armTurn_overRibbon A B x hs, hA]
  rcases hε with rfl | rfl <;> refine ext_coords ?_ ?_ ?_ <;>
    simp [turnedOver, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]

/-- The lower ribbon turned by `ε (π / 2 - ρ)` is the turned strip of the angle `ρ`. -/
theorem armTurn_underRibbon_eq_turnedUnder {A B : ℝ → ℝ} {ε y s : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hB : B y = ε * (Real.pi / 2 - angle y)) (hs : |s| ≤ 1) :
    armTurn A B (underRibbon (y, s)) = turnedUnder ε (y, s) := by
  rw [armTurn_underRibbon A B y hs, hB]
  rcases hε with rfl | rfl <;> refine ext_coords ?_ ?_ ?_ <;>
    simp [turnedUnder, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]

/-- The upper ribbon turned by a quarter turn is the flat strip. -/
theorem armTurn_overRibbon_eq_overStrip {A B : ℝ → ℝ} {ε x s : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hA : A x = ε * (Real.pi / 2)) (hs : |s| ≤ 1) :
    armTurn A B (overRibbon (x, s)) = overStrip (x, ε * s) := by
  rw [armTurn_overRibbon A B x hs, hA]
  rcases hε with rfl | rfl <;> refine ext_coords ?_ ?_ ?_ <;> simp [overStrip, neg_div]

/-- The lower ribbon turned by a quarter turn is the flat strip. -/
theorem armTurn_underRibbon_eq_underStrip {A B : ℝ → ℝ} {ε y s : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hB : B y = ε * (Real.pi / 2)) (hs : |s| ≤ 1) :
    armTurn A B (underRibbon (y, s)) = underStrip (y, ε * s) := by
  rw [armTurn_underRibbon A B y hs, hB]
  rcases hε with rfl | rfl <;> refine ext_coords ?_ ?_ ?_ <;> simp [underStrip, neg_div]

/-- Quarter turns carry the crossing of ribbons to the flat crossing. -/
theorem image_armTurn_ribbonCrossing {A B : ℝ → ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hA : ∀ x, |x| ≤ 3 → A x = 1 * (Real.pi / 2)) (hB : ∀ y, |y| ≤ 3 → B y = ε * (Real.pi / 2)) :
    armTurn A B '' (ribbonCrossing ∩ standardBall) = crossingTangle ∩ standardBall := by
  rw [ribbonCrossing_inter_standardBall, crossingTangle_inter_standardBall, image_union]
  have hε' : ∀ s ∈ Icc (-1 : ℝ) 1, ε * s ∈ Icc (-1 : ℝ) 1 := fun s hs => by
    rcases hε with rfl | rfl <;> constructor <;> linarith [hs.1, hs.2]
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  congr 1
  · rw [image_image]
    refine image_congr fun q hq => ?_
    rw [armTurn_overRibbon_eq_overStrip (Or.inl rfl) (hA _ (abs_le.2 hq.1)) (abs_le.2 hq.2),
      one_mul]
  · rw [image_image]
    ext p
    constructor
    · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
      exact ⟨(y, ε * s), ⟨hy, hε' s hs⟩,
        (armTurn_underRibbon_eq_underStrip hε (hB _ (abs_le.2 hy)) (abs_le.2 hs)).symm⟩
    · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
      refine ⟨(y, ε * s), ⟨hy, hε' s hs⟩, ?_⟩
      show armTurn A B (underRibbon (y, ε * s)) = _
      rw [armTurn_underRibbon_eq_underStrip hε (hB _ (abs_le.2 hy)) (abs_le.2 (hε' s hs)),
        ← mul_assoc, hεε, one_mul]

section Ball

variable [FiniteDimensional ℝ E] [T2Space S] {o : Manifold.Orientation I S} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- **The diffeotopy of a turn inside a ball.** -/
theorem exists_armTurn_diffeotopy (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hinj : Injective φ) {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hA0 : ∀ x, 4 ≤ |x| → A x = 0) (hB0 : ∀ y, 4 ≤ |y| → B y = 0) :
    ∃ Φ : ℝ → S × ℝ → S × ℝ, IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Φ ∧
      (∀ p, Φ 1 (φ p) = φ (armTurn A B p)) ∧ (∀ x ∉ range φ, Φ 1 x = x) ∧
      ∀ x, Φ 1 x ∈ φ '' standardBall ↔ x ∈ φ '' standardBall := by
  have hloc := isLocalDiffeomorph_of_preserves hφ.1 hφ.2.1
  have hq : ∀ p ∈ (univ : Set (EuclideanSpace ℝ (Fin 3))), IsLocalDiffeomorphAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ∞ φ p := fun p _ => hloc p
  let Φ : ℝ → S × ℝ → S × ℝ := fun v =>
    Manifold.implantOn φ univ fun z => armTurn (fun x => v * A x) (fun y => v * B y) z
  have happ : ∀ p, Φ 1 (φ p) = φ (armTurn A B p) := fun p => by
    simp only [Φ]
    simp only [Manifold.implantOn_apply hinj.injOn _ (mem_univ p), one_mul]
  have hout : ∀ x ∉ range φ, Φ 1 x = x := fun x hx =>
    Manifold.implantOn_of_notMem _ (by rwa [image_univ])
  let h : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => armTurn (fun x => q.1 * A x) (fun y => q.1 * B y) q.2
  have hid : ∀ v, ∀ z ∉ centredCube 4, h (v, z) = z := fun v z hz =>
    armTurn_eq_self_of_notMem (fun x hx => by simp [hA0 x hx]) (fun y hy => by simp [hB0 y hy]) hz
  have h0 : ∀ z, h (0, z) = z := fun z => by
    show armTurn (fun x => (0 : ℝ) * A x) (fun y => (0 : ℝ) * B y) z = z
    rw [armTurn, turnUpper_eq_self (A := fun x => (0 : ℝ) * A x) (Or.inl (zero_mul _)),
      turnLower_eq_self (B := fun y => (0 : ℝ) * B y) (Or.inl (zero_mul _))]
  have hloc' : ∀ v ∈ Icc (0 : ℝ) 1, ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun z => h (v, z)) z := fun v _ z =>
    isLocalDiffeomorphAt_armTurn (contDiff_const.mul hA) (contDiff_const.mul hB) z
  have hi : ∀ v ∈ Icc (0 : ℝ) 1, Injective fun z => h (v, z) := fun v _ =>
    injective_armTurn (fun x => v * A x) (fun y => v * B y)
  have hD : IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Φ :=
    isInteriorDiffeotopy_implantOn (h := h) isOpen_univ hq hinj.injOn
      (isCompact_centredCube (r := 4) (by norm_num)) (subset_univ _)
      (contDiff_armTurn_family hA hB) hid (fun v z _ => mem_univ _) h0 hi hloc'
  refine ⟨Φ, hD, happ, hout, fun x => ?_⟩
  by_cases hx : x ∈ range φ
  · obtain ⟨p, rfl⟩ := hx
    rw [happ, hinj.mem_set_image, hinj.mem_set_image, armTurn_mem_standardBall_iff]
  · rw [hout x hx]

/-- **A skein triple of tangles without ends, on bands with standing transversals.**  The three
members are swept out by families of bands which coincide, transversal by transversal, over the
core points off the ball, and whose transversals over the core points in the ball are standing
segments run through upwards; the two ribbons of the crossing are lengthwise pieces of the bands
of the first. -/
theorem exists_standingBands [BoundarylessManifold I S]
    {Kp KA KB : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : StatedTangle.IsSkeinTriple o (RibbonCurl.ofLink (I.boundary S) ℤˣ Kp)
      (RibbonCurl.ofLink (I.boundary S) ℤˣ KA) (RibbonCurl.ofLink (I.boundary S) ℤˣ KB)) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → S × ℝ, IsOrientedBall (thickenedOrientation o) φ ∧
      Injective φ ∧ (Kp : Set (S × ℝ)) ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall) ∧
      (KA : Set (S × ℝ)) ∩ φ '' standardBall = φ '' (ribbonASmoothing ∩ standardBall) ∧
      (KB : Set (S × ℝ)) ∩ φ '' standardBall = φ '' (ribbonBSmoothing ∩ standardBall) ∧
      ∃ (n : Fin 3 → ℕ) (d : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ),
        (∀ k, IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (d k)) ∧ (Kp : Set (S × ℝ)) = bandSet (d 0) ∧
        (KA : Set (S × ℝ)) = bandSet (d 1) ∧ (KB : Set (S × ℝ)) = bandSet (d 2) ∧
        (∀ k i s t, |t| ≤ 1 → d k i (s, t) ∈ φ '' standardBall →
          ∀ t', |t'| ≤ 1 → d k i (s, t') ∈ φ '' standardBall) ∧
        (∀ k l i s, d k i (s, 0) ∉ φ '' standardBall →
          ∃ j τ, ∀ t, |t| ≤ 1 → d l j (τ, t) = d k i (s, t)) ∧
        (∀ k i s, d k i (s, 0) ∈ φ '' standardBall → ∃ q ∈ standardBall, (k ≠ 0 → q 2 = 0) ∧
          ∀ t, |t| ≤ 1 → d k i (s, t) = φ !₂[q 0, q 1, q 2 + t / 4]) ∧
        ∃ (i₁ i₂ : Fin (n 0)) (t₁ c₁ t₂ c₂ : ℝ), c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
          (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
            d 0 i₁ (t₁ + c₁ * x, s) = φ (overRibbon (x, s))) ∧
          ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
            d 0 i₂ (t₂ + c₂ * y, s) = φ (underRibbon (y, s)) := by
  obtain ⟨φ₀, hφ₀, ⟨n', m', c', a', hpar', hset', hov', hun'⟩, hp, hA, hB, houtA, houtB,
    heA, heB⟩ := h
  obtain ⟨φ, hφ, hinj, heq⟩ := hφ₀.exists_injective
  have him : ∀ C : Set (EuclideanSpace ℝ (Fin 3)),
      φ '' (C ∩ standardBall) = φ₀ '' (C ∩ standardBall) :=
    fun C => image_congr fun x hx => heq x hx.2
  have himb : φ '' standardBall = φ₀ '' standardBall := image_congr heq
  have hsd : ∀ {ρ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)},
      (∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, ρ q ∈ standardBall) →
      (IsCrossStrip c' φ₀ ρ ∨ IsArcCrossStrip a' φ₀ ρ) →
      (IsCrossStrip c' φ ρ ∨ IsArcCrossStrip a' φ ρ) := by
    intro ρ hρ h
    obtain ⟨k, s₀, v, e, hv, he, h⟩ := RibbonSurgery.exists_strip_of_isCrossStrip h
    exact RibbonSurgery.isCrossStrip_or_of_strip hv he fun x hx s hs =>
      ⟨(h x hx s hs).1, (h x hx s hs).2.trans
        (congrArg _ rfl |>.trans (heq _ (hρ _ ⟨hx, hs⟩)).symm)⟩
  rw [← him, ← himb] at hp hA hB
  rw [← himb] at houtA houtB
  obtain ⟨n, m, c, a, σ, hc, hTp, hTA, hTB, hov, hun, htr, hrun, e, he, hst⟩ :=
    StatedTangle.exists_param_runsAlong_standing_of_isSkeinTriple hφ
      ⟨n', m', c', a', hpar', hset',
        hsd (fun q hq => overRibbon_mem_standardBall hq) hov',
        hsd (fun q hq => underRibbon_mem_standardBall hq) hun'⟩ hp hA hB houtA houtB heA heB
  have hm : ∀ k, m k = 0 := fun k => (hc k).eq_zero_of_boundaryless
  have harc : ∀ k, bandSystemSet (c k) (a k) = bandSet (c k) := fun k => by
    refine union_eq_left.2 ?_
    intro x hx
    obtain ⟨j, -⟩ := mem_iUnion.1 hx
    exact (Fin.cast (hm k) j).elim0
  have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  have habs : ∀ {t : ℝ}, |t| ≤ 1 → |e * t| ≤ 1 := fun ht => by rwa [abs_mul, he, one_mul]
  let d : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ := fun k i q => c k i (q.1, e * q.2)
  have hd : ∀ k, IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (d k) := by
    intro k
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hc k).1.1
    refine ⟨fun i => (h1 i).comp (ContDiff.contMDiff (by fun_prop)), fun i s t => h2 i s _,
      fun i s t ht => injective_mfderiv_comp_of_injective (g := fun q : ℝ × ℝ => (q.1, e * q.2))
        (h1 i) (s, t) (by fun_prop) (h3 i s _ (habs ht)) ?_,
      fun i j s t s' t' ht ht' hh => ?_, fun i s t ht => h5 i s _ (habs ht)⟩
    · have hg : HasFDerivAt (fun q : ℝ × ℝ => (q.1, e * q.2))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul e)
      rw [hg.fderiv]
      intro u v huv
      simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at huv
      exact Prod.ext huv.1 (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hee) huv.2)
    · obtain ⟨hij, htt, hk⟩ := h4 i j s _ s' _ (habs ht) (habs ht') hh
      exact ⟨hij, mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hee) htt, hk⟩
  have hset : ∀ k, bandSet (d k) = bandSet (c k) := fun k => by
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, e * t, habs ht, rfl⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      refine ⟨i, s, e * t, habs ht, ?_⟩
      show c k i (s, e * (e * t)) = _
      rw [← mul_assoc, hee, one_mul]
  have hcore : ∀ k i s, KRel.core (c k) (a k) (Sum.inl i) s = d k i (s, 0) := fun k i s => by
    rw [RibbonSurgery.core_eq_elim]
    show c k i (s, 0) = c k i (s, e * 0)
    rw [mul_zero]
  have hst' : ∀ k i s, d k i (s, 0) ∈ φ '' standardBall → ∃ q ∈ standardBall, (k ≠ 0 → q 2 = 0) ∧
      ∀ t, |t| ≤ 1 → d k i (s, t) = φ !₂[q 0, q 1, q 2 + t / 4] := by
    intro k i s hmem
    obtain ⟨q, hq, hq2, hqt⟩ := hst k (Sum.inl i) s (mem_univ _) (by rwa [hcore])
    refine ⟨q, hq, hq2, fun t ht => ?_⟩
    have := hqt (e * t) (abs_le.1 (habs ht))
    rw [show e * (e * t) = t by rw [← mul_assoc, hee, one_mul]] at this
    exact this
  have hK : ∀ (k : Fin 3) (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      RibbonCurl.ofLink (I.boundary S) ℤˣ K = StatedTangle.ofParam (hc k) (σ k) →
      (K : Set (S × ℝ)) = bandSet (d k) := fun k K hh => by
    rw [hset, ← harc]
    exact congrArg (fun T => T.1.1) hh
  -- a strip of the first member is run through upwards
  have hstrip : ∀ ρ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ x s, ρ (x, s) = !₂[ρ (x, 0) 0, ρ (x, 0) 1, ρ (x, 0) 2 + s / 4]) →
      (∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, ρ q ∈ standardBall) →
      (IsCrossStrip (c 0) φ ρ ∨ IsArcCrossStrip (a 0) φ ρ) →
      ∃ (i : Fin (n 0)) (t₀ v : ℝ), v ≠ 0 ∧ ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        d 0 i (t₀ + v * x, s) = φ (ρ (x, s)) := by
    intro ρ hρ hρB hcs
    rcases hcs with ⟨i, t₀, v, e', hv, he', hh⟩ | ⟨j, -⟩
    · refine ⟨i, t₀, v, hv, fun x hx s hs => ?_⟩
      have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hx0 : d 0 i (t₀ + v * x, 0) = φ (ρ (x, 0)) := by
        show c 0 i (_, e * 0) = _
        rw [mul_zero, ← hh x hx 0 h0, mul_zero]
      obtain ⟨q, hq, -, hqt⟩ := hst' 0 i _ (hx0 ▸ mem_image_of_mem φ (hρB _ ⟨hx, h0⟩))
      have hq0 : ρ (x, 0) = q := by
        have hh0 := hx0.symm.trans (hqt 0 (by norm_num))
        refine hinj (hh0.trans (congrArg φ (ext_coords ?_ ?_ ?_))) <;> simp
      rw [hqt s (abs_le.2 hs), hρ x s, hq0]
    · exact (Fin.cast (hm 0) j).elim0
  obtain ⟨i₁, t₁, c₁, hc₁, h₁⟩ := hstrip overRibbon
    (fun x s => ext_coords (by simp [overRibbon]) (by simp [overRibbon]) (by simp [overRibbon]))
    (fun q hq => overRibbon_mem_standardBall hq) hov
  obtain ⟨i₂, t₂, c₂, hc₂, h₂⟩ := hstrip underRibbon
    (fun x s => ext_coords (by simp [underRibbon]) (by simp [underRibbon]) (by simp [underRibbon]))
    (fun q hq => underRibbon_mem_standardBall hq) hun
  refine ⟨φ, hφ, hinj, hp, hA, hB, n, d, hd, hK 0 Kp hTp, hK 1 KA hTA, hK 2 KB hTB,
    fun k i s t ht hmem t' ht' => htr k (Sum.inl i) s (mem_univ _) (e * t) (abs_le.1 (habs ht))
      hmem (e * t') (abs_le.1 (habs ht')), fun k l i s hmem => ?_, hst',
    i₁, i₂, t₁, c₁, t₂, c₂, hc₁, hc₂, h₁, h₂⟩
  obtain ⟨x', τ, -, w, -, hev⟩ := hrun k l (Sum.inl i) s (mem_univ _) (by rwa [hcore])
    (by rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact notMem_empty _)
  rcases x' with j | j
  · refine ⟨j, τ, fun t ht => ?_⟩
    have := hev.self_of_nhds (e * t) (abs_le.1 (habs ht))
    simpa [d] using this
  · exact (Fin.cast (hm l) j).elim0

omit [IsManifold I ∞ S] [FiniteDimensional ℝ E] [T2Space S] in
/-- **The thin bands of the first member in the ball.** -/
theorem bandSet_thinBand_inter_ball {n : ℕ} {d : Fin n → ℝ × ℝ → S × ℝ}
    (hd : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) d) {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      d i₁ (t₁ + c₁ * x, s) = φ (overRibbon (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      d i₂ (t₂ + c₂ * y, s) = φ (underRibbon (y, s)))
    (hball : bandSet d ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall))
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    bandSet (thinBand w d) ∩ φ '' standardBall = φ '' (thinCrossing w ∩ standardBall) := by
  have hwt : ∀ {t : ℝ}, |t| ≤ 1 → |w * t| ≤ w := fun ht => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le ht
  ext y
  constructor
  · rintro ⟨⟨i, s, t, ht, rfl⟩, hy⟩
    rw [thinBand_apply] at hy ⊢
    have hmem : d i (s, w * t) ∈ φ '' (ribbonCrossing ∩ standardBall) :=
      hball ▸ ⟨⟨i, s, w * t, (hwt ht).trans hw1, rfl⟩, hy⟩
    rw [ribbonCrossing_inter_standardBall, image_union] at hmem
    rcases hmem with ⟨_, ⟨⟨x, τ⟩, ⟨hx, hτ⟩, rfl⟩, he⟩ | ⟨_, ⟨⟨x, τ⟩, ⟨hx, hτ⟩, rfl⟩, he⟩
    · obtain ⟨-, rfl, -⟩ := hd.2.2.2.1 _ _ _ _ _ _ (abs_le.2 hτ) ((hwt ht).trans hw1)
        ((hover x hx τ hτ).trans he)
      refine ⟨overRibbon (x, w * t), ⟨Or.inl ⟨overRibbon_apply_one _, ?_⟩,
        overRibbon_mem_standardBall ⟨hx, hτ⟩⟩, he⟩
      rw [overRibbon_apply_two, overRibbon_apply_zero, add_sub_cancel_left, abs_div,
        abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      linarith [hwt ht]
    · obtain ⟨-, rfl, -⟩ := hd.2.2.2.1 _ _ _ _ _ _ (abs_le.2 hτ) ((hwt ht).trans hw1)
        ((hunder x hx τ hτ).trans he)
      refine ⟨underRibbon (x, w * t), ⟨Or.inr ⟨underRibbon_apply_zero _, ?_⟩,
        underRibbon_mem_standardBall ⟨hx, hτ⟩⟩, he⟩
      rw [underRibbon_apply_two, underRibbon_apply_one, neg_add_cancel_comm, abs_div,
        abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      linarith [hwt ht]
  · rintro ⟨p, ⟨hp, hpB⟩, rfl⟩
    refine ⟨?_, mem_image_of_mem φ hpB⟩
    obtain ⟨h0, h1, -⟩ := (mem_standardBall_iff p).1 hpB
    have ht : ∀ u : ℝ, |u| ≤ w / 4 → |4 * u / w| ≤ 1 ∧ 4 * u ∈ Icc (-1 : ℝ) 1 ∧
        w * (4 * u / w) = 4 * u := fun u hu => by
      have := abs_le.1 hu
      refine ⟨abs_le.2 ⟨?_, ?_⟩, ⟨by linarith, by linarith⟩, by field_simp⟩
      · rw [le_div_iff₀ hw]; linarith
      · rw [div_le_iff₀ hw]; linarith
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp0, hp2⟩
    · obtain ⟨ht1, ht2, ht3⟩ := ht _ hp2
      refine ⟨i₁, t₁ + c₁ * p 0, _, ht1, ?_⟩
      rw [thinBand_apply, ht3, hover _ (abs_le.1 h0) _ ht2]
      refine congrArg φ (ext_coords ?_ ?_ ?_) <;> simp [overRibbon, hp1]
    · obtain ⟨ht1, ht2, ht3⟩ := ht _ hp2
      refine ⟨i₂, t₂ + c₂ * p 1, _, ht1, ?_⟩
      rw [thinBand_apply, ht3, hunder _ (abs_le.1 h1) _ ht2]
      refine congrArg φ (ext_coords ?_ ?_ ?_) <;> simp [underRibbon, hp0]

omit [TopologicalSpace S] [T2Space S] in
/-- **The thin bands of a smoothing.**  Off the ball they are the thin bands of the crossing,
in it the thin upright ribbons over the arcs. -/
theorem bandSet_thinBand_standing (hinj : Injective φ) {n₀ n₁ : ℕ}
    {d₀ : Fin n₀ → ℝ × ℝ → S × ℝ} {d₁ : Fin n₁ → ℝ × ℝ → S × ℝ}
    (htr₀ : ∀ i s t, |t| ≤ 1 → d₀ i (s, t) ∈ φ '' standardBall →
      ∀ t', |t'| ≤ 1 → d₀ i (s, t') ∈ φ '' standardBall)
    (htr₁ : ∀ i s t, |t| ≤ 1 → d₁ i (s, t) ∈ φ '' standardBall →
      ∀ t', |t'| ≤ 1 → d₁ i (s, t') ∈ φ '' standardBall)
    (hrun₀ : ∀ i s, d₀ i (s, 0) ∉ φ '' standardBall →
      ∃ j τ, ∀ t, |t| ≤ 1 → d₁ j (τ, t) = d₀ i (s, t))
    (hrun₁ : ∀ i s, d₁ i (s, 0) ∉ φ '' standardBall →
      ∃ j τ, ∀ t, |t| ≤ 1 → d₀ j (τ, t) = d₁ i (s, t))
    (hst : ∀ i s, d₁ i (s, 0) ∈ φ '' standardBall → ∃ q ∈ standardBall, q 2 = 0 ∧
      ∀ t, |t| ≤ 1 → d₁ i (s, t) = φ !₂[q 0, q 1, q 2 + t / 4])
    {P C : Set (EuclideanSpace ℝ (Fin 3))}
    (hPC : ∀ p, p ∈ P ↔ |p 2| ≤ 1 / 4 ∧ !₂[p 0, p 1, 0] ∈ C)
    (hball : bandSet d₁ ∩ φ '' standardBall = φ '' (P ∩ standardBall))
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    bandSet (thinBand w d₁) = (bandSet (thinBand w d₀) \ φ '' standardBall) ∪
      φ '' (thinRibbon w C ∩ standardBall) := by
  have hwt : ∀ {t : ℝ}, |t| ≤ 1 → |w * t| ≤ 1 := fun ht => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_one₀ hw1 (abs_nonneg _) ht
  have h00 : |(0 : ℝ)| ≤ 1 := by norm_num
  ext y
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    rw [thinBand_apply]
    by_cases hcore : d₁ i (s, 0) ∈ φ '' standardBall
    · obtain ⟨q, hq, hq2, hqt⟩ := hst i s hcore
      obtain ⟨p, ⟨hp, -⟩, hpe⟩ : d₁ i (s, 0) ∈ φ '' (P ∩ standardBall) :=
        hball ▸ ⟨⟨i, s, 0, h00, rfl⟩, hcore⟩
      have hpq : p = !₂[q 0, q 1, 0] := by
        rw [hinj (hpe.trans (hqt 0 h00)), hq2]
        simp
      refine Or.inr ⟨!₂[q 0, q 1, q 2 + w * t / 4], ⟨⟨?_, ?_⟩, ?_⟩, (hqt _ (hwt ht)).symm⟩
      · show |q 2 + w * t / 4| ≤ w / 4
        rw [hq2, zero_add, abs_div, abs_mul, abs_of_pos hw,
          abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
        have := mul_le_of_le_one_right hw.le ht
        linarith
      · have := ((hPC p).1 hp).2
        rw [hpq] at this
        simpa using this
      · rw [mem_standardBall_iff]
        obtain ⟨hq0, hq1, -⟩ := (mem_standardBall_iff q).1 hq
        refine ⟨hq0, hq1, ?_⟩
        show |q 2 + w * t / 4| ≤ 3
        rw [hq2, zero_add, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
        linarith [hwt ht]
    · refine Or.inl ⟨?_, fun hmem => hcore (htr₁ i s _ (hwt ht) hmem 0 h00)⟩
      obtain ⟨j, τ, hj⟩ := hrun₁ i s hcore
      exact ⟨j, τ, t, ht, by rw [thinBand_apply, hj _ (hwt ht)]⟩
  · rintro (⟨⟨i, s, t, ht, rfl⟩, hy⟩ | ⟨p, ⟨⟨hp2, hpC⟩, hpB⟩, rfl⟩)
    · rw [thinBand_apply] at hy ⊢
      obtain ⟨j, τ, hj⟩ := hrun₀ i s fun hmem => hy (htr₀ i s 0 h00 hmem _ (hwt ht))
      exact ⟨j, τ, t, ht, by rw [thinBand_apply, hj _ (hwt ht)]⟩
    · obtain ⟨hb0, hb1, -⟩ := (mem_standardBall_iff p).1 hpB
      have hq : (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ P ∩ standardBall := by
        refine ⟨(hPC _).2 ⟨?_, hpC⟩, (mem_standardBall_iff _).2 ⟨hb0, hb1, ?_⟩⟩ <;>
          show |(0 : ℝ)| ≤ _ <;> norm_num
      obtain ⟨⟨i, s, t, ht, hit⟩, hmem⟩ : φ !₂[p 0, p 1, 0] ∈ bandSet d₁ ∩ φ '' standardBall :=
        hball ▸ mem_image_of_mem φ hq
      obtain ⟨q', -, hq'2, hqt⟩ := hst i s (htr₁ i s t ht (by rw [hit]; exact hmem) 0 h00)
      have hpe := hinj ((hqt t ht).symm.trans hit)
      have e0 : q' 0 = p 0 := by simpa using congrArg (fun v => v 0) hpe
      have e1 : q' 1 = p 1 := by simpa using congrArg (fun v => v 1) hpe
      have hp2' := abs_le.1 hp2
      have ht' : |4 * p 2 / w| ≤ 1 := abs_le.2
        ⟨by rw [le_div_iff₀ hw]; linarith, by rw [div_le_iff₀ hw]; linarith⟩
      refine ⟨i, s, _, ht', ?_⟩
      rw [thinBand_apply, mul_div_cancel₀ _ hw.ne']
      rw [hqt _ (abs_le.2 ⟨by linarith, by linarith⟩)]
      refine congrArg φ (ext_coords ?_ ?_ ?_)
      · exact e0
      · exact e1
      · show q' 2 + 4 * p 2 / 4 = p 2
        rw [hq'2]
        ring

/-- A bijection keeping the ball and fixing the box carries the thin bands of a smoothing to the
thin bands of the turned crossing off the box and the upright ribbons in it. -/
theorem image_diff_union_eq {X : Type*} {Φ : X → X} (hΦ : Injective Φ)
    {K ball box R R' P' : Set X}
    (hbb : box ⊆ ball) (hbox : ∀ x ∈ box, Φ x = x)
    (hoff : R \ box = P' \ box) (hR' : R' = R ∩ box) (hP : K ∩ ball = P') :
    Φ '' ((K \ ball) ∪ R) = (Φ '' K \ box) ∪ R' := by
  have hbx : ∀ x, Φ x ∈ box ↔ x ∈ box := fun x =>
    ⟨fun h => by rwa [hΦ (hbox _ h)] at h, fun h => by rwa [hbox x h]⟩
  subst hR' hP
  ext y
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ⟨mem_image_of_mem Φ hx.1, fun h => hx.2 (hbb ((hbx x).1 h))⟩
    · by_cases h : x ∈ box
      · rw [hbox x h]
        exact Or.inr ⟨hx, h⟩
      · have : x ∈ (K ∩ ball) \ box := hoff ▸ ⟨hx, h⟩
        exact Or.inl ⟨mem_image_of_mem Φ this.1.1, fun h' => h ((hbx x).1 h')⟩
  · rintro (⟨⟨x, hx, rfl⟩, hy⟩ | ⟨hy, hyb⟩)
    · have hxb : x ∉ box := fun h => hy ((hbx x).2 h)
      by_cases h : x ∈ ball
      · have : x ∈ R \ box := hoff.symm ▸ ⟨⟨hx, h⟩, hxb⟩
        exact mem_image_of_mem Φ (Or.inr this.1)
      · exact mem_image_of_mem Φ (Or.inl ⟨hx, h⟩)
    · exact ⟨y, Or.inr hy, hbox y hyb⟩

end Ball

end Bridge

end Skein
