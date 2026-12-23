/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.IdealSquare
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Teichmuller.TwistCoordinate

/-!
# The orientation of a model by vectors

Horocycle vectors in the cyclic order of the cusps give a projection that preserves the order of
the faces, and every projection of the same point of the Teichmüller space that preserves it
differs from this one by a Möbius transformation and a homeomorphism isotopic to the identity.

## Main statements

* `Teichmuller.IsVectorModel.preservesFaceOrder`: the model preserves the order of the faces.
* `Teichmuller.IsVectorModel.exists_smul_of_preservesFaceOrder`: it is the only one up to motions.
-/

open UpperHalfPlane Topology Filter FareySet FareySet.IdealTriangulation
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

section Horoballs

variable {α : Type*} {l : Filter α} {f : α → ℍ}

/-- Small horoballs at a real point are near it. -/
theorem tendsto_coe_of_horoHeight {U : ℝ × ℝ} (hU : U.2 ≠ 0)
    (h : Tendsto (fun a => horoHeight (f a) U) l (𝓝 0)) :
    Tendsto (fun a => (f a : ℂ)) l (𝓝 ((U.1 / U.2 : ℝ) : ℂ)) := by
  have him : Tendsto (fun a => (f a).im) l (𝓝 0) := by
    refine squeeze_zero (fun a => (f a).im_pos.le) (fun a => ?_)
      (by simpa using h.div_const (U.2 ^ 2))
    rw [le_div_iff₀ (by positivity), horoHeight, le_div_iff₀ (f a).im_pos]
    nlinarith [sq_nonneg (U.1 - (f a).re * U.2)]
  have hre : Tendsto (fun a => (U.1 / U.2 - (f a).re) ^ 2) l (𝓝 0) := by
    refine squeeze_zero (fun a => sq_nonneg _) (fun a => ?_)
      (by simpa using (h.mul him).div_const (U.2 ^ 2))
    rw [horoHeight, div_mul_cancel₀ _ (f a).im_ne_zero, le_div_iff₀ (by positivity)]
    have e : (U.1 / U.2 - (f a).re) ^ 2 * U.2 ^ 2 = (U.1 - (f a).re * U.2) ^ 2 := by
      field_simp
    nlinarith [sq_nonneg ((f a).im * U.2)]
  have habs : Tendsto (fun a => |(f a).re - U.1 / U.2|) l (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hre
    rw [Real.sqrt_zero] at this
    exact this.congr fun a => by rw [Function.comp_apply, Real.sqrt_sq_eq_abs, abs_sub_comm]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun a => norm_nonneg _) (fun a => ?_) (by simpa using habs.add him)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  simp [abs_of_pos (f a).im_pos]

/-- Small horoballs at infinity are high. -/
theorem tendsto_im_atTop_of_horoHeight {U : ℝ × ℝ} (hU : U.1 ≠ 0) (hU' : U.2 = 0)
    (h : Tendsto (fun a => horoHeight (f a) U) l (𝓝 0)) :
    Tendsto (fun a => (f a).im) l atTop := by
  have hinv : Tendsto (fun a => ((f a).im)⁻¹) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, Eventually.of_forall fun a => inv_pos.2 (f a).im_pos⟩
    refine (by simpa using h.div_const (U.1 ^ 2) : Tendsto (fun a => horoHeight (f a) U / U.1 ^ 2)
      l (𝓝 0)).congr fun a => ?_
    rw [horoHeight, hU']
    field_simp [(f a).im_ne_zero]
    ring
  simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hinv

/-- Points near `r` and in the small horoballs of `U`: then `U` is the point `r`. -/
theorem eq_mul_of_tendsto_coe [l.NeBot] {U : ℝ × ℝ} {r : ℝ}
    (hf : Tendsto (fun a => (f a : ℂ)) l (𝓝 (r : ℂ)))
    (h : Tendsto (fun a => horoHeight (f a) U) l (𝓝 0)) : U.1 = r * U.2 := by
  have hre : Tendsto (fun a => (f a).re) l (𝓝 r) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp hf
  have him : Tendsto (fun a => (f a).im) l (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_im.tendsto _).comp hf
  have hs : Tendsto (fun a => (U.1 - (f a).re * U.2) ^ 2) l (𝓝 0) := by
    refine squeeze_zero (fun a => sq_nonneg _) (fun a => ?_) (by simpa using h.mul him)
    rw [horoHeight, div_mul_cancel₀ _ (f a).im_ne_zero]
    nlinarith [sq_nonneg ((f a).im * U.2)]
  have := tendsto_nhds_unique ((tendsto_const_nhds.sub (hre.mul_const U.2)).pow 2) hs
  linarith [(pow_eq_zero_iff two_ne_zero).1 this]

/-- High points in the small horoballs of `U`: then `U` is infinity. -/
theorem snd_eq_zero_of_tendsto_atTop [l.NeBot] {U : ℝ × ℝ}
    (hf : Tendsto (fun a => (f a).im) l atTop)
    (h : Tendsto (fun a => horoHeight (f a) U) l (𝓝 0)) : U.2 = 0 := by
  by_contra hU
  refine not_tendsto_nhds_of_tendsto_atTop
    (tendsto_atTop_mono (fun a => ?_) (hf.atTop_mul_const (sq_pos_iff.2 hU))) 0 h
  rw [horoHeight, le_div_iff₀ (f a).im_pos]
  nlinarith [sq_nonneg (U.1 - (f a).re * U.2)]

end Horoballs

/-- A limit along the points whose coordinate `k` tends to one is a limit at the vertex `k`. -/
theorem tendsto_cornerFilter {X : Type*} {l : Filter X} {L : Surface.idealTriangle → X} {k : Fin 3}
    (h : Tendsto L (comap (fun z : Surface.idealTriangle => (z : Fin 3 → ℝ) k) (𝓝 1)) l) :
    Tendsto L (cornerFilter k) l := by
  refine h.mono_left ?_
  rw [← tendsto_iff_comap]
  simpa [Function.comp_def] using ((continuous_apply k).tendsto (Pi.single k 1 : Fin 3 → ℝ)).comp
    tendsto_comap

/-- Three horoball limits in cyclic order are put at `0, ∞, -1` by a Möbius transformation. -/
theorem exists_standard_of_horoHeight {U V W : ℝ × ℝ} (h : 0 < vecDet3 U V W)
    {f : Surface.idealTriangle → ℍ} (h0 : Tendsto (fun y => horoHeight (f y) U) (cornerFilter 0) (𝓝 0))
    (h1 : Tendsto (fun y => horoHeight (f y) V) (cornerFilter 1) (𝓝 0))
    (h2 : Tendsto (fun y => horoHeight (f y) W) (cornerFilter 2) (𝓝 0)) :
    ∃ g : SL(2, ℝ), Tendsto (fun y => ((g • f y : ℍ) : ℂ)) (cornerFilter 0) (𝓝 0) ∧
      Tendsto (fun y => (g • f y).im) (cornerFilter 1) atTop ∧
      Tendsto (fun y => ((g • f y : ℍ) : ℂ)) (cornerFilter 2) (𝓝 (-1)) := by
  obtain ⟨hUV, hVW, hWU⟩ := vecDet3_ne_zero h
  set g := triNorm U V W h
  set s := (Real.sqrt (vecDet3 U V W))⁻¹
  have hs : s ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 h)
  have eU : mobVec g U = (0, s * vecDet W U * vecDet U V) := by
    simp only [g, s, mobVec, triNorm_zero_zero, triNorm_zero_one, triNorm_one_zero, triNorm_one_one,
      vecDet]
    ext <;> dsimp only <;> ring
  have eV : mobVec g V = (-(s * vecDet V W * vecDet U V), 0) := by
    simp only [g, s, mobVec, triNorm_zero_zero, triNorm_zero_one, triNorm_one_zero, triNorm_one_one,
      vecDet]
    ext <;> dsimp only <;> ring
  have eW : mobVec g W = (s * vecDet V W * vecDet W U, -(s * vecDet V W * vecDet W U)) := by
    simp only [g, s, mobVec, triNorm_zero_zero, triNorm_zero_one, triNorm_one_zero, triNorm_one_one,
      vecDet]
    ext <;> dsimp only <;> ring
  replace h0 : Tendsto (fun y => horoHeight (g • f y) (mobVec g U)) (cornerFilter 0) (𝓝 0) := by
    simpa only [horoHeight_smul] using h0
  replace h1 : Tendsto (fun y => horoHeight (g • f y) (mobVec g V)) (cornerFilter 1) (𝓝 0) := by
    simpa only [horoHeight_smul] using h1
  replace h2 : Tendsto (fun y => horoHeight (g • f y) (mobVec g W)) (cornerFilter 2) (𝓝 0) := by
    simpa only [horoHeight_smul] using h2
  rw [eU] at h0
  rw [eV] at h1
  rw [eW] at h2
  refine ⟨g, ?_, tendsto_im_atTop_of_horoHeight ?_ rfl h1, ?_⟩
  · have := tendsto_coe_of_horoHeight (f := fun y => g • f y)
      (mul_ne_zero (mul_ne_zero hs hWU) hUV) h0
    simpa using this
  · exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hs hVW) hUV)
  · have := tendsto_coe_of_horoHeight (f := fun y => g • f y)
      (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hs hVW) hWU)) h2
    simpa [div_neg, mul_ne_zero (mul_ne_zero hs hVW) hWU] using this

/-- Vectors whose horoballs are at `0, ∞, -1` are in cyclic order. -/
theorem vecDet3_pos_of_standard {U V W : ℝ × ℝ} (hUV : vecDet U V ≠ 0) (hVW : vecDet V W ≠ 0)
    {f : Surface.idealTriangle → ℍ} (h0 : Tendsto (fun y => horoHeight (f y) U) (cornerFilter 0) (𝓝 0))
    (h1 : Tendsto (fun y => horoHeight (f y) V) (cornerFilter 1) (𝓝 0))
    (h2 : Tendsto (fun y => horoHeight (f y) W) (cornerFilter 2) (𝓝 0)) {g : SL(2, ℝ)}
    (g0 : Tendsto (fun y => ((g • f y : ℍ) : ℂ)) (cornerFilter 0) (𝓝 0))
    (g1 : Tendsto (fun y => (g • f y).im) (cornerFilter 1) atTop)
    (g2 : Tendsto (fun y => ((g • f y : ℍ) : ℂ)) (cornerFilter 2) (𝓝 (-1))) : 0 < vecDet3 U V W := by
  have := idealVertex_neBot 0
  have := idealVertex_neBot 1
  have := idealVertex_neBot 2
  replace h0 : Tendsto (fun y => horoHeight (g • f y) (mobVec g U)) (cornerFilter 0) (𝓝 0) := by
    simpa only [horoHeight_smul] using h0
  replace h1 : Tendsto (fun y => horoHeight (g • f y) (mobVec g V)) (cornerFilter 1) (𝓝 0) := by
    simpa only [horoHeight_smul] using h1
  replace h2 : Tendsto (fun y => horoHeight (g • f y) (mobVec g W)) (cornerFilter 2) (𝓝 0) := by
    simpa only [horoHeight_smul] using h2
  have eU : (mobVec g U).1 = 0 := by
    have := eq_mul_of_tendsto_coe (f := fun y => g • f y) (r := 0) (by simpa using g0) h0
    simpa using this
  have eV : (mobVec g V).2 = 0 := snd_eq_zero_of_tendsto_atTop (f := fun y => g • f y) g1 h1
  have eW : (mobVec g W).1 = -(mobVec g W).2 := by
    have := eq_mul_of_tendsto_coe (f := fun y => g • f y) (r := -1) (by simpa using g2) h2
    simpa using this
  have e : vecDet3 U V W = vecDet3 (mobVec g U) (mobVec g V) (mobVec g W) := by
    simp only [vecDet3, vecDet_mobVec]
  rw [← vecDet_mobVec g] at hUV hVW
  rw [e]
  simp only [vecDet, eU, eV, eW, mul_zero, zero_mul, zero_sub, sub_zero, neg_ne_zero] at hUV hVW
  simp only [vecDet3, vecDet, eU, eV, eW, mul_zero, zero_mul, zero_sub, sub_zero]
  have hA := mul_ne_zero_iff.1 hUV
  have hB := mul_ne_zero_iff.1 hVW
  nlinarith [mul_self_pos.2 (mul_ne_zero (mul_ne_zero hA.1 hA.2) hB.2)]

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {T : IdealTriangulation G p cusp ι}
  {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
  {F K : Type*} {T₁ : Surface.IdealTriangulation S F K} {u : C → ℝ × ℝ} {Φ : E ≃ₜ ℍ}
  {x : DecoratedSpace j}

/-- **The model preserves the order of the faces.** -/
theorem IsVectorModel.preservesFaceOrder (hx : IsVectorModel T j u Φ x)
    (hu : ∀ a b c, sbtw a c b → 0 < vecDet3 (u a) (u c) (u b))
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    (ε : F → Fin n) (hε : ∀ f z, T₁.faceMap f z = T₀.faceMap (ε f) z) :
    PreservesFaceOrder T₁ (p ∘ Φ.symm) := by
  intro f J ⟨hJc, hJ⟩
  have := T.isFareyAction
  obtain ⟨v, a, b, hc, hπe⟩ := hπ.surj (ε f, 0)
  obtain ⟨L, hLc, hLp, l0, l1, l2⟩ := hL v a b hc
  rw [hπe] at hLp l0 l1 l2
  have : PreconnectedSpace Surface.idealTriangle :=
    isPreconnected_iff_preconnectedSpace.1 Surface.isConnected_idealTriangle.isPreconnected
  obtain ⟨y₀, hy₀⟩ := Surface.isConnected_idealTriangle.nonempty
  have hp := T.isQuotientCoveringMap
  obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1
    (show p (Φ.symm (J ⟨y₀, hy₀⟩)) = p (L ⟨y₀, hy₀⟩) by
      rw [show p (Φ.symm (J ⟨y₀, hy₀⟩)) = _ from hJ _, hε, hLp])
  have := hp.toContinuousConstSMul
  have hpg : ∀ (a : G) e, p (a • e) = p e := fun a e => hp.apply_eq_iff_mem_orbit.2 ⟨a, rfl⟩
  have hall : ∀ y, Φ.symm (J y) = γ • L y := congrFun <| hp.isCoveringMap.eq_of_comp_eq
    (Φ.symm.continuous.comp hJc) ((continuous_const_smul γ).comp hLc)
    (funext fun y => by
      simp only [Function.comp_apply, hpg, hLp]
      exact (hJ y).trans (hε f y)) ⟨y₀, hy₀⟩ hγ.symm
  have hlim : ∀ {k : Fin 3} {c : C}, Tendsto L (cornerFilter k) (cusp c) →
      Tendsto (fun y => horoHeight (J y) (u (γ • c))) (cornerFilter k) (𝓝 0) := fun {k c} h => by
    have h1 : Tendsto (fun y => Φ (γ • L y)) (cornerFilter k) (map Φ (cusp (γ • c))) := by
      rw [← T.map_smul_cusp γ c, map_map]
      exact tendsto_map.comp h
    rw [hx.map_cusp] at h1
    refine ((tendsto_comap_iff.1 h1).congr fun y => ?_)
    rw [Function.comp_apply, ← hall, Φ.apply_symm_apply]
  exact exists_standard_of_horoHeight (hu _ _ _ ((sbtw_smul_iff γ).2 hc.1))
    (hlim (tendsto_cornerFilter l0)) (hlim (tendsto_cornerFilter l1)) (hlim (tendsto_cornerFilter l2))

/-- **The projections that preserve the order of the faces.**  A projection of the point of a
model that preserves the order of the faces is the model, moved by a Möbius transformation and
by a homeomorphism isotopic to the identity. -/
theorem IsVectorModel.exists_smul_of_preservesFaceOrder {g k : ℕ}
    (hS : Surface.IsPuncturedSurface j g k) (hx : IsVectorModel T j u Φ x)
    (hu : ∀ a b c, sbtw a c b → 0 < vecDet3 (u a) (u c) (u b))
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    (ε : F ≃ Fin n) (hε : ∀ f z, T₁.faceMap f z = T₀.faceMap (ε f) z)
    {p' : ℍ → S} {hp' : IsFiniteAreaUniformization p'}
    (hmk : FiniteAreaSpace.mk p' hp' = x.forget) (hord : PreservesFaceOrder T₁ p') :
    ∃ (h : S ≃ₜ S) (M : SL(2, ℝ)), h.IsotopicB (Homeomorph.refl S) ∧
      ∀ z, p' z = h (p (Φ.symm (M • z))) := by
  obtain ⟨hq, hforget⟩ := hx.forget_eq
  obtain ⟨h, φ, hh, hφ⟩ := FiniteAreaSpace.mk_eq_mk_iff.1 (hforget.symm.trans hmk.symm)
  have hp'q : ∀ z, p' z = h (p (Φ.symm (φ.symm z))) := fun z => by
    have := congrFun hφ (φ.symm z)
    simpa using this.symm
  obtain ⟨M, hM | hM⟩ := exists_eq_smul_or_smul_mirror φ.symm.isometry
  · exact ⟨h, M, hh, fun z => by rw [hp'q, hM]⟩
  exfalso
  obtain ⟨a₀, b₀, c₀, -, -, -⟩ := T.exists_three
  obtain ⟨v₀, y₀, z₀, hc₀, -⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
    T.exists_crosses T.exists_three a₀
  obtain ⟨v, a, b, hc, hπe⟩ := hπ.surj ((π (v₀, y₀, z₀)).1, 0)
  set f := ε.symm (π (v₀, y₀, z₀)).1
  obtain ⟨L, hLc, hLp, l0, l1, l2⟩ := hL v a b hc
  rw [hπe] at hLp l0 l1 l2
  obtain ⟨Δ, hΔ⟩ := hq.1
  obtain ⟨Ψ, hΨ, -, hkeep⟩ := hΔ.exists_lift_of_isotopicB hS (isotopicB_symm_refl hh)
  set J : Surface.idealTriangle → ℍ := fun y => φ (Ψ (Φ (L y)))
  have hJ : IsFaceLift T₁ p' f J := by
    refine ⟨φ.continuous.comp (Ψ.continuous.comp (Φ.continuous.comp hLc)), fun y => ?_⟩
    have e := hΨ (Φ (L y))
    simp only [Function.comp_apply, Φ.symm_apply_apply] at e
    simp only [J, hp'q, IsometryEquiv.symm_apply_apply, e, hLp, h.apply_symm_apply, hε, f,
      Equiv.apply_symm_apply]
  obtain ⟨N, g0, g1, g2⟩ := hord f J hJ
  set U : C → ℝ × ℝ := fun c => (-(mobVec M⁻¹ (u c)).1, (mobVec M⁻¹ (u c)).2)
  have hJz : ∀ z, φ z = mirror (M⁻¹ • z) := fun z => by
    have := hM (φ z)
    rw [IsometryEquiv.symm_apply_apply] at this
    rw [inv_smul_eq_iff.2 this, mirror_mirror]
  have hlim : ∀ {k : Fin 3} {c : C}, Tendsto L (cornerFilter k) (cusp c) →
      Tendsto (fun y => horoHeight (J y) (U c)) (cornerFilter k) (𝓝 0) := fun {k c} hk => by
    have h1 : Tendsto (fun y => Φ (L y)) (cornerFilter k) (map Φ (cusp c)) := tendsto_map.comp hk
    rw [hx.map_cusp] at h1
    replace h1 := tendsto_comap_iff.1 h1
    obtain ⟨q, g₀, t, -, ht, hgu, hco, -⟩ := hx.exists_coordinate c
    have hh' : ∀ z : ℍ, horoHeight z (u c) = t ^ 2 / (g₀⁻¹ • z).im := fun z => by
      have e : horoHeight z (u c) = horoHeight z (mobVec g₀ (t, 0)) := by
        rcases hgu with h | h <;> rw [h]
        exact (horoHeight_neg _ _).symm
      rw [e, ← horoHeight_smul g₀⁻¹, ← mobVec_mul, inv_mul_cancel, mobVec_one]
      simp [horoHeight]
    have h2 : Tendsto (fun y => g₀⁻¹ • Φ (L y)) (cornerFilter k) atImInfty := by
      refine tendsto_comap_iff.2 ?_
      have : Tendsto (fun y => (g₀⁻¹ • Φ (L y)).im⁻¹) (cornerFilter k) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2
          ⟨?_, Eventually.of_forall fun y => inv_pos.2 (g₀⁻¹ • Φ (L y)).im_pos⟩
        refine (by simpa using h1.div_const (t ^ 2) :
          Tendsto (fun y => horoHeight (Φ (L y)) (u c) / t ^ 2) (cornerFilter k) (𝓝 0)).congr fun y => ?_
        rw [hh']
        field_simp
      simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp this
    have h3 := tendsto_smul_of_keeps (hkeep q.1 q.2 g₀ (hco.isCuspChart hΔ hS hq)) h2
    have h4 : Tendsto (fun y => horoHeight (Ψ (Φ (L y))) (u c)) (cornerFilter k) (𝓝 0) := by
      simp only [hh']
      exact tendsto_const_nhds.div_atTop ((tendsto_comap (f := UpperHalfPlane.im)).comp h3)
    refine h4.congr fun y => ?_
    simp only [J, U, hJz, horoHeight_mirror, horoHeight_smul]
  have hne : ∀ {a b : C}, vecDet (u a) (u b) ≠ 0 → vecDet (U a) (U b) ≠ 0 := fun {a b} h => by
    have e := vecDet_mobVec M⁻¹ (u a) (u b)
    simp only [U, vecDet] at e ⊢
    rw [show -(mobVec M⁻¹ (u a)).1 * (mobVec M⁻¹ (u b)).2 -
      (mobVec M⁻¹ (u a)).2 * -(mobVec M⁻¹ (u b)).1 = -vecDet (u a) (u b) by
        simp only [vecDet]; linarith]
    exact neg_ne_zero.2 h
  obtain ⟨hva, hab, -⟩ := vecDet3_ne_zero (hu v b a hc.1)
  have key := vecDet3_pos_of_standard (hne hva) (hne hab) (hlim (tendsto_cornerFilter l0))
    (hlim (tendsto_cornerFilter l1)) (hlim (tendsto_cornerFilter l2)) g0 g1 g2
  have e : vecDet3 (U v) (U a) (U b) = -vecDet3 (u v) (u a) (u b) := by
    conv_rhs => rw [vecDet3, ← vecDet_mobVec M⁻¹, ← vecDet_mobVec M⁻¹ (u a),
      ← vecDet_mobVec M⁻¹ (u b)]
    simp only [U, vecDet3, vecDet]
    ring
  linarith [hu v b a hc.1]

end Teichmuller
