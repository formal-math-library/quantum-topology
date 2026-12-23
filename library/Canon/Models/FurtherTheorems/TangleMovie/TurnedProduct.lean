/-
A product with the interval is isotopic to the cobordism of a strand that is turned and turned back.
-/
import Canon.Models.FurtherTheorems.TangleMovie.BallCobordism
import Canon.Models.FurtherTheorems.TangleMovie.MotionSurface
import Canon.Models.FurtherTheorems.TangleMovie.Orientation
import Canon.Models.FurtherTheorems.TangleMovie.TwistMovie

/-!
# An isotopy of a product

A strand is turned in its plane and turned back between the times `1/4` and `3/4`.  The cobordism
that it sweeps out is isotopic to the product of the strand with the interval.

## Main results

* `FurtherTheorems.TangleMovie.TangleCobordism.isotopicB_ofMotion`: isotopies of swept surfaces.
* `FurtherTheorems.TangleMovie.isotopicB_turnedProduct`, `surface_turnedProduct_ne`: the product and
  the turned one are isotopic and have different surfaces.
-/

open Set
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.TangleMovie

/-- Two motions of a tangle sweep out isotopic cobordisms if an isotopy of the box times the
interval takes the curves of the first motion to those of the second. -/
theorem TangleCobordism.isotopicB_ofMotion {k l : ℕ} {T₀ T₁ : TangleB k l} {Φ Φ' : ℝ → TangleB k l}
    {δ δ' : ℝ} (h : IsMotion T₀ T₁ Φ δ) (h' : IsMotion T₀ T₁ Φ' δ')
    (ψ : ℝ → ((ℝ × ℝ × ℝ) × ℝ) ≃ₘ⟮𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ), 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ)⟯
      ((ℝ × ℝ × ℝ) × ℝ))
    (hψ : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ × ℝ) × ℝ) => ψ p.1 p.2) (h0 : ∀ p, ψ 0 p = p)
    (hfix : ∀ u, ∀ p ∉ TangleB.openBox T₀.width T₀.height ×ˢ Ioo 0 1, ψ u p = p)
    (hm : ∀ i s t, ψ 1 ((Φ t).curve i s, t) = ((Φ' t).curve i s, t)) :
    (ofMotion h).IsotopicB (ofMotion h') := by
  have himg : ψ 1 '' (ofMotion h).carrier = (ofMotion h').carrier := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 (show q.1 ∈ longCarrier (Φ q.2) from hq)
      rw [show q = ((Φ q.2).curve i s, q.2) from Prod.ext hs.symm rfl, hm]
      exact mem_iUnion.2 ⟨i, s, rfl⟩
    · intro hp
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 (show p.1 ∈ longCarrier (Φ' p.2) from hp)
      exact ⟨((Φ p.2).curve i s, p.2), mem_iUnion.2 ⟨i, s, rfl⟩, (hm i s p.2).trans
        (Prod.ext hs rfl)⟩
  have hpush {V φ} (hφ : Knot.IsPositiveChart (ofMotion h).carrier (ofMotion h).coframe V φ) :=
    FurtherTheorems.TangleMovieBall.isPositiveChart_image (Ψ := (ψ 1).toHomeomorph)
      (ψ 1).contMDiff.contDiff (ψ 1).symm.contMDiff.contDiff hφ
  refine ⟨ψ, hψ, h0, hfix, himg, fun V φ hφ => ?_⟩
  rw [← himg]
  refine isPositiveChart_of_orientsAlike (fun p hp => ?_) (hpush hφ)
  have hp' : p.1 ∈ longCarrier (Φ' p.2) := himg.subset hp
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 hp'
  have h1 := hpush (isPositiveChart_traceMap h.isSmoothFamily h.straight i s)
  have h2 := isPositiveChart_traceMap h'.isSmoothFamily h'.straight i s
  have h3 : (ψ 1).toHomeomorph ∘ traceMap Φ i = traceMap Φ' i := funext fun q => hm i q.1 q.2
  rw [h3] at h1
  exact ⟨_, _, h1, himg ▸ h2, (s, p.2), ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, Prod.ext hs rfl⟩

/-- The angle at the time `t` by which the strand is turned. -/
noncomputable def turnAngle (t : ℝ) : ℝ := kinkBump (4 * t - 2)

theorem turnAngle_of_ge {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : turnAngle t = 0 :=
  kinkBump_of_ge (by rcases h with h | h <;> nlinarith)

theorem contDiff_turnAngle : ContDiff ℝ ∞ turnAngle := contDiff_kinkBump.comp (by fun_prop)

/-- The strand is turned and turned back. -/
theorem isMotion_turn : IsMotion (twistTangle 0) (twistTangle 0)
    (fun t => twistTangle (turnAngle t)) (1 / 8) where
  pos := by norm_num
  isSmoothFamily := ⟨fun _ => rfl, fun _ => rfl, fun _ => ContDiff.comp
    (f := fun q : ℝ × ℝ => (turnAngle q.1, q.2)) contDiff_twistCurve
      ((contDiff_turnAngle.comp contDiff_fst).prodMk contDiff_snd), fun j => j.elim0⟩
  hasStraightEnds := hasStraightEnds_twistTangle 0
  before t ht := by rw [turnAngle_of_ge (Or.inl (by linarith))]
  after t ht := by rw [turnAngle_of_ge (Or.inr (by linarith))]
  ends t i s hs := by
    have h : s ≤ 1 / 8 ∨ 7 / 8 ≤ s := hs.imp le_of_lt fun h => by linarith
    exact (twistCurve_of_ge _ h).trans (twistCurve_of_ge _ h).symm

/-- The plane `y = const` is turned at the time `t` by the angle `u * kinkBump y * turnAngle t`. -/
noncomputable def turnMap (u : ℝ) (p : (ℝ × ℝ × ℝ) × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  (((twistMap (u * (kinkBump p.1.2.1 * turnAngle p.2)) (TangleB.proj p.1)).1, p.1.2.1,
    (twistMap (u * (kinkBump p.1.2.1 * turnAngle p.2)) (TangleB.proj p.1)).2), p.2)

theorem contDiff_turnMap :
    ContDiff ℝ ∞ fun q : ℝ × ((ℝ × ℝ × ℝ) × ℝ) => turnMap q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ((ℝ × ℝ × ℝ) × ℝ) => kinkBump q.2.1.2.1 :=
    contDiff_kinkBump.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ((ℝ × ℝ × ℝ) × ℝ) => turnAngle q.2.2 :=
    contDiff_turnAngle.comp (by fun_prop)
  have h3 := contDiff_twistMap.comp ((contDiff_fst.mul (h1.mul h2)).prodMk
    (show ContDiff ℝ ∞ fun q : ℝ × ((ℝ × ℝ × ℝ) × ℝ) => (q.2.1.1, q.2.1.2.2) by fun_prop))
  exact (h3.fst.prodMk (ContDiff.prodMk (by fun_prop) h3.snd)).prodMk (by fun_prop)

theorem turnMap_neg_turnMap (u : ℝ) (p : (ℝ × ℝ × ℝ) × ℝ) : turnMap (-u) (turnMap u p) = p := by
  have h := twistMap_neg_twistMap (u * (kinkBump p.1.2.1 * turnAngle p.2)) (TangleB.proj p.1)
  rw [← neg_mul] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext (Prod.ext h1 (Prod.ext rfl h2)) rfl

/-- The map `turnMap u` as a diffeomorphism. -/
noncomputable def turn (u : ℝ) : ((ℝ × ℝ × ℝ) × ℝ) ≃ₘ⟮𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ),
    𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ)⟯ ((ℝ × ℝ × ℝ) × ℝ) where
  toFun := turnMap u
  invFun := turnMap (-u)
  left_inv := turnMap_neg_turnMap u
  right_inv p := by simpa using turnMap_neg_turnMap (-u) p
  contMDiff_toFun := (contDiff_turnMap.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := (contDiff_turnMap.comp (contDiff_const.prodMk contDiff_id)).contMDiff

theorem turn_of_eq_zero {u : ℝ} {p : (ℝ × ℝ × ℝ) × ℝ}
    (h : u * (kinkBump p.1.2.1 * turnAngle p.2) = 0) : turn u p = p := by
  show turnMap u p = p
  have h0 := twist_zero (TangleB.proj p.1)
  rw [twist_apply, ← h] at h0
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
  exact Prod.ext (Prod.ext h1 (Prod.ext rfl h2)) rfl

/-- At the time `1/2` the strand is not where it is at the other times. -/
theorem surface_turnedProduct_ne :
    (TangleCobordism.product (hasStraightEnds_twistTangle 0)).surface ≠
      (TangleCobordism.ofMotion isMotion_turn).surface := by
  intro h
  refine carrier_twistTangle_ne (Set.ext fun x => ?_)
  have h1 : turnAngle (1 / 2) = 1 := by norm_num [turnAngle, kinkBump_zero]
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h3 := Set.ext_iff.1 h (x, 1 / 2)
  rw [TangleCobordism.product, TangleCobordism.mem_surface_ofMotion,
    TangleCobordism.mem_surface_ofMotion, and_iff_left h2, and_iff_left h2] at h3
  rw [h3, h1]

/-- The product of the strand with the interval is isotopic to the cobordism of the strand that is
turned and turned back. -/
theorem isotopicB_turnedProduct :
    (TangleCobordism.product (hasStraightEnds_twistTangle 0)).IsotopicB
      (TangleCobordism.ofMotion isMotion_turn) := by
  refine TangleCobordism.isotopicB_ofMotion _ _ turn contDiff_turnMap
    (fun p => turn_of_eq_zero (zero_mul _)) (fun u p hp => ?_) fun i s t => ?_
  · by_cases h : kinkBump p.1.2.1 * turnAngle p.2 = 0
    · exact turn_of_eq_zero (by rw [h, mul_zero])
    have h1 := sq_lt_one_of_kinkBump_ne_zero (left_ne_zero_of_mul h)
    have h2 := sq_lt_one_of_kinkBump_ne_zero (right_ne_zero_of_mul h)
    have h3 := twist_of_notMem (u * (kinkBump p.1.2.1 * turnAngle p.2)) (p := TangleB.proj p.1)
      fun h3 => hp ⟨⟨h3.1.1, h3.1.2, by nlinarith, by nlinarith, h3.2.1, h3.2.2⟩, by nlinarith,
        by nlinarith⟩
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
    exact Prod.ext (Prod.ext h4 (Prod.ext rfl h5)) rfl
  · rcases i with i | i
    · show turnMap 1 (twistCurve 0 s, t) = (twistCurve (turnAngle t) s, t)
      have h : twistMap (1 * (kinkBump 0 * turnAngle t)) (TangleB.proj (twistCurve 0 s)) =
          twist (turnAngle t) (1, s) := by
        rw [kinkBump_zero, one_mul, one_mul]
        exact twist_proj_twistCurve_zero _ s
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Prod.ext (Prod.ext h1 (Prod.ext rfl h2)) rfl
    · exact i.elim0

end FurtherTheorems.TangleMovie
