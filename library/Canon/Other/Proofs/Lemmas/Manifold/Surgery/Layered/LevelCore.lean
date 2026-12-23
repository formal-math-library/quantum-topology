import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurvedShift
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Knot.Linking.Loop
import Canon.Other.Proofs.Lemmas.Knot.Framing.RelativeTurns
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting

/-!
# A band's core at a level

The core of a band at a level is framed by the direction of the levels. The framing number is the
linking number with the core one level higher, and the framing of a layered link is turned once
against that framing, in a sense fixed by the sign and by the hand of the collar.

## Main results

* `LayerCollar.exists_hand`: over a connected surface positive bands have one hand in space;
* `LayerCollar.isTurnedBy_turn`;
* `LayerCollar.hasPushOffLinking_rise`.
-/

noncomputable section

open Set Function Filter Real Module
open scoped Manifold ContDiff Topology
open Canon.GaussIntegral

namespace Canon.LayerCollar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  (c : LayerCollar F) (b : SignedBand F) (z : ℝ)

/-- The core of a band at a level. -/
def levelCore (t : ℝ) : EuclideanSpace ℝ (Fin 3) := c.thickBand b z ((t, 0), 0)

/-- The direction of the levels along the core of a band at a level. -/
def rise (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (c.thickBand b z) ((t, 0), 0) ((0, 0), 1)

/-- The direction across the band along its core at a level. -/
def across (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (c.thickBand b z) ((t, 0), 0) ((0, 1), 0)

/-- The core at a level, in collar coordinates. -/
theorem levelCore_apply (t : ℝ) : c.levelCore b z t = c.toFun (b.core t, z) := by
  simp [levelCore, thickBand, SignedBand.core]

/-- The core at a level is smooth in time and level together. -/
theorem contDiff_levelCore :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => c.levelCore b p.1 p.2 := by
  have h : (fun p : ℝ × ℝ => c.levelCore b p.1 p.2) =
      fun p => c.thickBand b 0 ((p.2, 0), p.1) := by
    funext p
    simp [levelCore, thickBand]
  rw [h]
  exact (c.contDiff_thickBand b 0).comp
    ((contDiff_snd.prodMk contDiff_const).prodMk contDiff_fst)

/-- The core at a level has period one. -/
theorem periodic_levelCore : Periodic (c.levelCore b z) 1 := c.periodic_thickBand b z

/-- Cores at different levels, or of disjoint curves, are disjoint. -/
theorem levelCore_ne {b' : SignedBand F} {z' : ℝ} (h : z ≠ z' ∨ Disjoint b.core.range b'.core.range)
    (s t : ℝ) : c.levelCore b z s ≠ c.levelCore b' z' t := fun e => by
  simp only [levelCore_apply] at e
  obtain ⟨hp, hz⟩ := Prod.ext_iff.1 (c.injective e)
  exact h.elim (fun hne => hne hz) fun hd =>
    disjoint_left.1 hd ⟨s, rfl⟩ ⟨t, hp.symm⟩

/-- A core at a level meets itself only after whole periods. -/
theorem exists_int_of_levelCore_eq {s t : ℝ} (e : c.levelCore b z s = c.levelCore b z t) :
    ∃ k : ℤ, t = s + k := by
  simp only [levelCore_apply] at e
  exact b.core.injective_mod _ _ (Prod.ext_iff.1 (c.injective e)).1

/-- The differential of a thickened band along the core has period one. -/
theorem fderiv_thickBand_add_one (t : ℝ) :
    fderiv ℝ (c.thickBand b z) ((t + 1, 0), 0) = fderiv ℝ (c.thickBand b z) ((t, 0), 0) := by
  simpa using c.fderiv_thickBand_add_int b z ((t, 0), 0) 1

/-- The differential of a thickened band along the core is smooth. -/
theorem contDiff_fderiv_thickBand_apply (v : (ℝ × ℝ) × ℝ) :
    ContDiff ℝ ∞ fun t => fderiv ℝ (c.thickBand b z) ((t, 0), 0) v :=
  (((c.contDiff_thickBand b z).fderiv_right le_rfl).comp
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).clm_apply contDiff_const

/-- The direction of the levels frames a core. -/
theorem isFraming_rise : IsFraming (c.levelCore b z) (c.rise b z) := by
  refine ⟨c.contDiff_fderiv_thickBand_apply b z _, fun t => ?_, fun t r h => ?_⟩
  · simp only [rise, c.fderiv_thickBand_add_one]
  · rw [show deriv (c.levelCore b z) t = _ from (c.hasDerivAt_thickBand b z t).deriv, rise,
      ← map_smul] at h
    have := c.injective_fderiv_thickBand _ _ _ h
    simp at this

/-- The linking number of a core with the core one level higher is its framing number along the
levels. -/
theorem hasPushOffLinking_rise :
    HasPushOffLinking (c.levelCore b z) (c.rise b z)
      (loopLinking (c.levelCore b z) (c.levelCore b (z + 1))) := by
  set Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => c.levelCore b (z + q.1) q.2 with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ :=
    (c.contDiff_levelCore b).comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  have hw : ∀ t, fderiv ℝ Φ (0, t) (1, 0) = c.rise b z t := fun t => by
    have h1 : HasDerivAt (fun e : ℝ => Φ (e, t)) (c.rise b z t) 0 := by
      have he : (fun e : ℝ => Φ (e, t)) = fun e => c.thickBand b z ((t, 0), e) := by
        funext e
        simp [hΦdef, levelCore, thickBand]
      rw [he]
      exact ((c.contDiff_thickBand b z).differentiable (by simp)
        ((t, 0), 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) ((t : ℝ), (0 : ℝ))).prodMk (hasDerivAt_id (0 : ℝ)))
    have hd : HasFDerivAt Φ (fderiv ℝ Φ (0, t)) (0, t) :=
      (hΦ.differentiable (by simp) (0, t)).hasFDerivAt
    have h2 : HasDerivAt (fun e : ℝ => Φ (e, t)) (fderiv ℝ Φ (0, t) (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun e : ℝ => (e, t)) (0 : ℝ) hd
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
    exact h2.unique h1
  have hev := eventually_gaussLinkingIntegral_eq_of_family hΦ
    (fun e t => c.periodic_levelCore b _ t) (fun t => by simp [hΦdef]) hw (c.isFraming_rise b z)
    (fun s t => c.exists_int_of_levelCore_eq b z) (c.deriv_thickBand_ne_zero b z)
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hpos
  have hd : AreDisjointLoops (c.levelCore b z) fun t => Φ (ε, t) :=
    ⟨((c.contDiff_levelCore b).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
      (hΦ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
      c.periodic_levelCore b z, fun t => c.periodic_levelCore b _ t,
      c.levelCore_ne b z (b' := b) (z' := z + ε)
        (Or.inl fun e => (ne_of_gt (mem_Ioi.1 hpos)) (by linarith))⟩
  rw [← hε, ← linkingNumber_cast hd, ← loopLinking_eq_linkingNumber hd]
  refine congrArg Int.cast ?_
  have := loopLinking_eq_of_homotopy (Γ := fun _ => c.levelCore b z)
    (Δ := fun u t => c.levelCore b (z + ((1 - u) * ε + u)) t)
    ((c.contDiff_levelCore b).continuous.comp (continuous_const.prodMk continuous_snd))
    ((c.contDiff_levelCore b).continuous.comp
      ((Continuous.prodMk (by fun_prop) continuous_snd)))
    (fun _ => c.periodic_levelCore b z) (fun u => c.periodic_levelCore b _)
    (fun u hu => c.levelCore_ne b z (Or.inl fun e => by
      have h0 : (1 - u) * ε + u = 0 := by linarith
      rcases hu.1.eq_or_lt with rfl | hu0
      · simp at h0; exact (ne_of_gt (mem_Ioi.1 hpos)) h0
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (le_of_lt (show (0 : ℝ) < ε from hpos))]))
  simpa [hΦdef] using this

variable {c b z}

/-- Over a connected surface the positive bands thickened at any level all have one hand in
space. -/
theorem exists_hand [IsManifold (𝓡 2) ∞ F] [PreconnectedSpace F]
    (c : LayerCollar F) (o : ManifoldOrientation (𝓡 2) F) :
    ∃ σ : ℤˣ, ∀ b : SignedBand F, b.IsPositive o → ∀ z p,
      0 < ((σ : ℤ) : ℝ) * triple (fderiv ℝ (c.thickBand b z) p ((1, 0), 0))
        (fderiv ℝ (c.thickBand b z) p ((0, 1), 0)) (fderiv ℝ (c.thickBand b z) p ((0, 0), 1)) := by
  rcases isEmpty_or_nonempty F with hF | ⟨⟨x₀⟩⟩
  · exact ⟨1, fun b _ _ p => hF.elim (b.band p.1)⟩
  -- one orientation of space is met by every positive band
  obtain ⟨q, hq⟩ : ∃ q, ∀ b : SignedBand F, b.IsPositive o → ∀ z p,
      PreservesOrientation (fderiv ℝ (c.thickBand b z) p).toLinearMap
        (prodOrientation (prodOrientation realOrientation realOrientation) realOrientation) q := by
    set o' := o.prod ManifoldOrientation.real
    set o₃ := ManifoldOrientation.ofVectorSpace (euclideanOrientation 3)
    obtain ⟨q, hq⟩ : ∃ q, ∀ y, PreservesOrientation
        (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c.toFun y).toLinearMap (o'.orient y) q := by
      have hb := fun y => bijective_differential (c.isLocalDiffeomorph y) (by simp)
      have hs := fun y => (c.isLocalDiffeomorph.contMDiff y).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      rcases preservesOrientationAt_or_neg (o := o') (o' := o₃) (hb (x₀, 0)) with h | h
      · exact ⟨_, fun y => h.of_isPreconnected isPreconnected_univ (fun y _ => hs y)
          (fun y _ => hb y) (mem_univ _) (mem_univ y)⟩
      · exact ⟨_, fun y => h.of_isPreconnected isPreconnected_univ (fun y _ => hs y)
          (fun y _ => hb y) (mem_univ _) (mem_univ y)⟩
    refine ⟨q, fun b hb z p => ?_⟩
    have h1 := ((hb p.1).prodMap (preservesOrientation_id realOrientation)).comp
      (hq (b.band p.1, z + p.2))
    rw [show (fderiv ℝ (c.thickBand b z) p).toLinearMap =
      (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c.toFun (b.band p.1, z + p.2)).toLinearMap ∘ₗ
        (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band p.1).toLinearMap.prodMap LinearMap.id from
      LinearMap.ext fun v => c.fderiv_thickBand_apply b z p v]
    exact h1
  -- in coordinates of space, the sign of the determinant is fixed
  set e : Fin 3 → (ℝ × ℝ) × ℝ := ![((1, 0), 0), ((0, 1), 0), ((0, 0), 1)]
  set j : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (ℝ × ℝ) × ℝ :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.constr ℝ e with hj
  have hje : ∀ i, j (EuclideanSpace.single i 1) = e i := fun i => by
    rw [hj, show EuclideanSpace.single i (1 : ℝ) = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i by
      simp, Basis.constr_basis]
  have hjb : Bijective j := by
    have hsurj : Surjective j := fun v => ⟨v.1.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      v.1.2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      v.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), by simp [hje, e, Prod.ext_iff]⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hsurj, hsurj⟩
  obtain ⟨p₁, hp₁⟩ : ∃ p, PreservesOrientation j p
      (prodOrientation (prodOrientation realOrientation realOrientation) realOrientation) := by
    rcases preservesOrientation_or_neg hjb (euclideanOrientation 3)
      (prodOrientation (prodOrientation realOrientation realOrientation) realOrientation)
      with h | h
    · exact ⟨_, h⟩
    · exact ⟨-euclideanOrientation 3, by
        rw [← neg_neg (prodOrientation (prodOrientation realOrientation realOrientation)
          realOrientation)]
        exact preservesOrientation_neg_iff.2 h⟩
  have hdet : ∀ b : SignedBand F, b.IsPositive o → ∀ z p,
      PreservesOrientation ((fderiv ℝ (c.thickBand b z) p).toLinearMap ∘ₗ j) p₁ q ∧
      LinearMap.det ((fderiv ℝ (c.thickBand b z) p).toLinearMap ∘ₗ j) ≠ 0 ∧
      LinearMap.det ((fderiv ℝ (c.thickBand b z) p).toLinearMap ∘ₗ j) =
        triple (fderiv ℝ (c.thickBand b z) p ((1, 0), 0))
          (fderiv ℝ (c.thickBand b z) p ((0, 1), 0))
          (fderiv ℝ (c.thickBand b z) p ((0, 0), 1)) := by
    intro b hb z p
    refine ⟨hp₁.comp (hq b hb z p), fun h0 => ?_, ?_⟩
    · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
      exact hv0 (((c.injective_fderiv_thickBand b z p).comp hjb.1)
        ((LinearMap.mem_ker.1 hv).trans (by simp)))
    · have := triple_map (LinearMap.toContinuousLinearMap
        ((fderiv ℝ (c.thickBand b z) p).toLinearMap ∘ₗ j)) (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, hje] at this
      simp [ContinuousLinearMap.det, triple_def, e] at this
      simpa [triple_def] using this.symm
  by_cases hpq : p₁ = q
  · refine ⟨1, fun b hb z p => ?_⟩
    obtain ⟨h, -, h3⟩ := hdet b hb z p
    subst hpq
    rw [preservesOrientation_self_iff_det_pos] at h
    rw [← h3]
    simpa using h
  · refine ⟨-1, fun b hb z p => ?_⟩
    obtain ⟨h, h2, h3⟩ := hdet b hb z p
    rw [← h3]
    rcases h2.lt_or_gt with hn | hp
    · simpa using hn
    · exact absurd (((preservesOrientation_self_iff_det_pos _ p₁).2 hp).unique h) hpq

/-- The framing of a layered link runs once round the direction of the levels. -/
theorem isTurnedBy_turn {σ : ℤˣ} (hσ : ∀ t, 0 < ((σ : ℤ) : ℝ) *
      triple (fderiv ℝ (c.thickBand b z) ((t, 0), 0) ((1, 0), 0))
        (c.across b z t) (c.rise b z t)) :
    IsTurnedBy (c.levelCore b z) (c.rise b z) (-((b.sign * σ : ℤˣ) : ℤ))
      fun t => fderiv ℝ (c.thickBand b z) ((t, 0), 0) (turn b.sign t) := by
  refine ⟨fun t => ((-((b.sign * σ : ℤˣ) : ℤ) : ℤ) : ℝ) * (2 * π) * t - ((σ : ℤ) : ℝ) * (π / 2),
    fun t => -((σ : ℤ) : ℝ) • c.across b z t,
    (contDiff_const.mul contDiff_id).sub contDiff_const, fun t => by ring,
    (c.contDiff_fderiv_thickBand_apply b z _).const_smul (-((σ : ℤ) : ℝ)),
    fun t => by simp only [across, c.fderiv_thickBand_add_one], fun t => ?_, ?_⟩
  · rw [show deriv (c.levelCore b z) t = _ from (c.hasDerivAt_thickBand b z t).deriv]
    have := hσ t
    simp [triple_def] at this ⊢
    linarith
  · funext t
    have hturn : turn b.sign t = Real.cos (2 * π * t) • (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) +
        (-((b.sign : ℤ) : ℝ) * Real.sin (2 * π * t)) • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by
      simp [turn]
    simp only [hturn, map_add, map_smul]
    show _ = _ • c.rise b z t + _ • (_ • c.across b z t)
    rw [smul_smul]
    simp only [rise, across]
    rcases Int.units_eq_one_or b.sign with h | h <;> rcases Int.units_eq_one_or σ with h' | h' <;>
      simp [h, h', sub_eq_add_neg, cos_add, sin_add, add_comm]

end Canon.LayerCollar

end
