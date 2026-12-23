import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ChainTubes
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.CoreSlide
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.TorusTurn
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingOfGluingMaps
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.InnerFilling

/-!
# The slam-dunk inside the solid torus

Surgery along the longitude of the core turned `c` times gives a solid torus again, in which a
meridian circle of the old core is the new core, its disc reversed. So surgery on the two of them,
the circle with slope `P μ + Q λ`, gives a solid torus whose meridian is the curve
`(c P - Q) μ + P λ` of the old boundary.

## Main definitions

* `Canon.slamGluing`: the gluing of the longitude turned `c` times.

## Main results

* `Canon.fillsToSlope_corePair`
-/

noncomputable section

open Set Topology Complex
open scoped ComplexConjugate

namespace Canon

open SolidTorus

/-- The gluing of the longitude turned `c` times: `(a, u) ↦ (u a⁻ᶜ, a)`. -/
def slamGluing (c : ℤ) : Torus ≃ₜ Torus where
  toFun t := (t.2 * t.1 ^ (-c), t.1)
  invFun t := (t.2, t.1 * t.2 ^ c)
  left_inv t := Prod.ext rfl (by simp [mul_assoc])
  right_inv t := Prod.ext (by simp [mul_assoc]) rfl
  continuous_toFun := (continuous_snd.mul (continuous_fst.zpow _)).prodMk continuous_fst
  continuous_invFun := continuous_snd.prodMk (continuous_fst.mul (continuous_snd.zpow _))

/-- On the boundary of the first tube the map is the homeomorphism of the torus. -/
theorem torusTurn_closedChainTube_boundaryMap (φ : Torus ≃ₜ Torus) (t : Torus) :
    torusTurn φ (closedChainTube 0 (boundaryMap t)) = closedChainTube 0 (boundaryMap (φ t)) := by
  have h : ((closedChainTube 0 (boundaryMap t)).2 : ℂ) = ((1 / 8 : ℝ) : ℂ) * t.2 := by
    simp only [closedChainTube_zero_snd, boundaryMap]
    push_cast
    ring
  have e : Circle.exp ((closedChainTube 0 (boundaryMap t)).2 : ℂ).arg = t.2 := by
    rw [h, exp_arg_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 8)]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show (φ (_, Circle.exp _)).1 = (φ t).1
    rw [e]
    rfl
  · show (‖((closedChainTube 0 (boundaryMap t)).2 : ℂ)‖ : ℂ) * (φ (_, Circle.exp _)).2 = _
    rw [e, h, norm_mul, Circle.norm_coe, Complex.norm_real]
    simp only [closedChainTube_zero_snd, closedChainTube_zero_fst, boundaryMap]
    norm_num
    ring

/-- After the surgery on the turned core the meridian circle is the moved core, reversed. -/
theorem torusTurn_slamGluing_closedMeridianTube (c : ℤ) (p : SolidTorus) :
    torusTurn (slamGluing c) (closedMeridianTube p) =
      coreSlide c (closedChainTube 0 (torusTurn conjSnd p)) := by
  have hw : ((closedChainTube 0 (torusTurn conjSnd p)).2 : ℂ) = conj (p.2 : ℂ) / 8 := by
    rw [closedChainTube_zero_snd, (torusTurn_conjSnd p).2]
  obtain ⟨hS1, hS2⟩ := coreSlide_of_le c (norm_closedChainTube_zero_le (torusTurn conjSnd p))
  rw [hw] at hS1 hS2
  set w : ℂ := 1 / 2 + conj (p.2 : ℂ) / 8
  have hw0 : w ≠ 0 := fun e => by
    have := norm_half_add_conj_ge ((mem_closedBall_zero_iff.1 p.2.2).trans one_le_two)
    rw [show (1 / 2 : ℂ) + conj (p.2 : ℂ) / 8 = 0 from e, norm_zero] at this
    norm_num at this
  have h2 : ((closedMeridianTube p).2 : ℂ) = (‖w‖ : ℂ) * p.1 := rfl
  have h1 : (closedMeridianTube p).1 = Circle.exp w.arg := rfl
  have e : Circle.exp ((closedMeridianTube p).2 : ℂ).arg = p.1 := by
    rw [h2, exp_arg_ofReal_mul (norm_pos_iff.2 hw0)]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [hS1]
    show (slamGluing c ((closedMeridianTube p).1, Circle.exp _)).1 = _
    rw [h1, e, closedChainTube_zero_fst, (torusTurn_conjSnd p).1]
    rfl
  · rw [hS2]
    show (‖((closedMeridianTube p).2 : ℂ)‖ : ℂ) *
      (slamGluing c ((closedMeridianTube p).1, Circle.exp _)).2 = _
    rw [h1, e, h2, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
    exact norm_mul_exp_arg w

/-- The slam-dunk: surgery on the turned core along its longitude and on a meridian circle of it
along `P μ + Q λ` gives the solid torus with meridian `(c P - Q) μ + P λ`. -/
theorem fillsToSlope_corePair {κ : Type*} [Unique κ] (c P Q : ℤ) (hPQ : IsCoprime P Q)
    (hPQ' : IsCoprime (c * P - Q) P) {T : Option κ → SolidTorus → SolidTorus}
    (hT : IsTubeFamily T) (hn : T none = closedMeridianTube)
    (hc : ∀ i, T (some i) = closedChainTube 0 ∘ solidTwist c) {t : Option κ → Slope}
    (htn : t none = Slope.ofCoprime P Q hPQ)
    (htc : ∀ i, t (some i) = Slope.ofCoprime 0 1 isCoprime_one_right) :
    FillsToSlope hT t (Slope.ofCoprime (c * P - Q) P hPQ') := by
  obtain ⟨α, β, hαβ⟩ : ∃ α β, α * (-P) + β * Q = 1 :=
    (hPQ.neg_left : ∃ a b, a * -P + b * Q = 1)
  set L : Torus ≃ₜ Torus := linearGluing (-P) Q α β hαβ with hL
  set B := slamGluing c with hB
  set S := (coreSlide c).symm with hS
  set R : SolidTorus → SolidTorus := torusTurn L.symm with hR
  have hLm : L '' meridian = range (torusCurve (-P) Q) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, by simp [hL, linearGluing, torusCurve, show y.1 = 1 from hy]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(1, z), rfl, by simp [hL, linearGluing, torusCurve]⟩
  -- the exterior lies off the two tubes
  have hcore : ∀ q : tubeExterior T, 1 / 8 ≤ ‖((q : SolidTorus).2 : ℂ)‖ := fun q => by
    by_contra hlt
    obtain ⟨p, hp, hpn⟩ := exists_closedChainTube_zero (not_le.1 hlt).le
    refine q.2 (mem_iUnion.2 ⟨some default, solidTwist (-c) p, ?_, ?_⟩)
    · show ‖((solidTwist (-c) p).2 : ℂ)‖ < 1
      rw [solidTwist_norm, hpn]
      linarith [not_le.1 hlt]
    · rw [hc, Function.comp_apply, ← hp]
      congr 1
      exact Prod.ext rfl (Subtype.ext (by simp [solidTwist, zpow_ne_zero]))
  have hq0 : ∀ q : tubeExterior T, ((q : SolidTorus).2 : ℂ) ≠ 0 := fun q =>
    norm_pos_iff.1 (by linarith [hcore q])
  have hmer : ∀ q : tubeExterior T, ∀ p : SolidTorus,
      (q : SolidTorus) = closedMeridianTube p → 1 ≤ ‖(p.2 : ℂ)‖ := fun q p e =>
    not_lt.1 fun hlt => q.2 (mem_iUnion.2 ⟨none, p, hlt, by rw [hn, e]⟩)
  have hlow : ∀ q : tubeExterior T, 1 / 8 ≤ ‖((S (torusTurn B q)).2 : ℂ)‖ := fun q => by
    by_contra hlt
    obtain ⟨p, hp, hpn⟩ := exists_closedChainTube_zero (not_le.1 hlt).le
    have hx : torusTurn B q = torusTurn B (closedMeridianTube (torusTurn conjSnd p)) := by
      rw [torusTurn_slamGluing_closedMeridianTube, torusTurn_conjSnd_conjSnd, hp, hS,
        Homeomorph.apply_symm_apply]
    have hne : ((closedMeridianTube (torusTurn conjSnd p)).2 : ℂ) ≠ 0 :=
      norm_pos_iff.1 (by
        linarith [three_eighths_le_norm_closedMeridianTube (torusTurn conjSnd p)])
    have h1 := hmer q _ (injOn_torusTurn B (hq0 q) hne hx)
    rw [norm_torusTurn] at h1
    linarith [not_le.1 hlt]
  have hj0 : ∀ q : tubeExterior T, ((S (torusTurn B q)).2 : ℂ) ≠ 0 := fun q =>
    norm_pos_iff.1 (by linarith [hlow q])
  have hcs : ∀ p : SolidTorus, 1 / 8 < ‖((S (closedChainTube 0 p)).2 : ℂ)‖ := fun p => by
    by_contra hle
    have h := three_eighths_le_norm_coreSlide c (not_lt.1 hle)
    rw [hS, Homeomorph.apply_symm_apply] at h
    linarith [norm_closedChainTube_zero_le p]
  have hc0 : ∀ p : SolidTorus, ((S (closedChainTube 0 p)).2 : ℂ) ≠ 0 := fun p =>
    norm_pos_iff.1 (by linarith [hcs p])
  set j : tubeExterior T → SolidTorus := fun q => R (S (torusTurn B q)) with hj
  set h : Option κ → SolidTorus → SolidTorus := fun o =>
    o.elim (closedChainTube 0) fun _ p => R (S (closedChainTube 0 p)) with hh
  have hSb : ∀ t, S (boundaryMap t) = boundaryMap t := fun t => by
    rw [hS, Homeomorph.symm_apply_eq, coreSlide_boundaryMap]
  have hshrink : Continuous (closedChainTube 0) := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    show Continuous fun p : SolidTorus => (p.2 : ℂ) / 8
    fun_prop
  have hRB : Continuous fun q : tubeExterior T => torusTurn B q :=
    continuous_torusTurn_comp continuous_subtype_val B hq0
  have hjc : Continuous j := continuous_torusTurn_comp (S.continuous.comp hRB) _ hj0
  have hji : Function.Injective j := fun q q' e => Subtype.ext
    (injOn_torusTurn B (hq0 q) (hq0 q') (S.injective (injOn_torusTurn _ (hj0 q) (hj0 q') e)))
  have : CompactSpace (tubeExterior T) :=
    isCompact_iff_compactSpace.1 hT.isClosed_tubeExterior.isCompact
  have hhc : ∀ o, Continuous (h o) := by
    rintro (_ | i)
    · exact hshrink
    · exact continuous_torusTurn_comp (S.continuous.comp hshrink) _ hc0
  have hhi : ∀ o, Function.Injective (h o) := by
    rintro (_ | i)
    · exact closedChainTube_zero_injective
    · exact fun p p' e => closedChainTube_zero_injective
        (S.injective (injOn_torusTurn _ (hc0 p) (hc0 p') e))
  have hnorm_none : ∀ p, ‖((h none p).2 : ℂ)‖ ≤ 1 / 8 := norm_closedChainTube_zero_le
  have hnorm_some : ∀ i p, 1 / 8 < ‖((h (some i) p).2 : ℂ)‖ := fun i p => by
    show _ < ‖((R (S (closedChainTube 0 p))).2 : ℂ)‖
    rw [hR, norm_torusTurn]
    exact hcs p
  let A : Torus ≃ₜ Torus := L.trans B.symm
  have hg : IsDehnFillingBy hT.boundaryTorus t j h := by
    refine isDehnFillingBy_of_gluingMaps
      (fun o => o.elim (L.trans conjSnd) fun _ => Homeomorph.prodComm Circle Circle)
      (fun o => ((hT.isTube o).isEmbedding.comp
        (continuous_boundaryMap.isClosedEmbedding boundaryMap_injective).isEmbedding).codRestrict
          _ _)
      (hjc.isClosedEmbedding hji) (fun o => (hhc o).isClosedEmbedding (hhi o)) ?_ ?_ ?_ ?_ ?_
    · rintro (_ | i) (_ | k) hne <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨p, rfl⟩ ⟨q, e⟩
      · exact hne rfl
      · linarith [hnorm_none p, e ▸ hnorm_some k q]
      · linarith [e ▸ hnorm_none q, hnorm_some i p]
      · exact hne (congrArg some (Subsingleton.elim i k))
    · intro x
      rcases le_or_gt ‖(x.2 : ℂ)‖ (1 / 8) with hx | hx
      · obtain ⟨p, hp, -⟩ := exists_closedChainTube_zero hx
        exact .inr ⟨none, p, hp⟩
      have hx0 : (x.2 : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith)
      set y := coreSlide c (torusTurn L x) with hy
      have hRy : R (S y) = x := by
        rw [hy, hS, Homeomorph.symm_apply_apply, hR,
          torusTurn_torusTurn L.symm_apply_apply hx0]
      rcases le_or_gt ‖(y.2 : ℂ)‖ (1 / 8) with hy' | hy'
      · obtain ⟨p, hp, -⟩ := exists_closedChainTube_zero hy'
        exact .inr ⟨some default, p, by
          show R (S (closedChainTube 0 p)) = x
          rw [hp, hRy]⟩
      have hy0 : (y.2 : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith)
      have hqm : torusTurn B.symm y ∈ tubeExterior T := by
        simp only [tubeExterior, mem_compl_iff, mem_iUnion, not_exists]
        rintro (_ | i) ⟨p, hp, e⟩
        · rw [hn] at e
          have h1 : torusTurn B (closedMeridianTube p) = y := by
            rw [e, torusTurn_torusTurn B.apply_symm_apply hy0]
          rw [hB, torusTurn_slamGluing_closedMeridianTube] at h1
          have h2 : torusTurn L x = closedChainTube 0 (torusTurn conjSnd p) :=
            (coreSlide c).injective (h1.trans hy).symm
          have h3 := norm_closedChainTube_zero_le (torusTurn conjSnd p)
          rw [← h2, norm_torusTurn] at h3
          linarith
        · rw [hc] at e
          have h3 := norm_closedChainTube_zero_le (solidTwist c p)
          rw [show closedChainTube 0 (solidTwist c p) = torusTurn B.symm y from e,
            norm_torusTurn] at h3
          linarith
      exact .inl ⟨⟨_, hqm⟩, by
        show R (S (torusTurn B (torusTurn B.symm y))) = x
        rw [torusTurn_torusTurn B.apply_symm_apply hy0, hRy]⟩
    · rintro (_ | i) x
      · show R (S (torusTurn B (T none (boundaryMap ((L.trans conjSnd) x))))) =
          closedChainTube 0 (boundaryMap x)
        rw [hn, hB, torusTurn_slamGluing_closedMeridianTube, hS, Homeomorph.symm_apply_apply,
          torusTurn_boundaryMap,
          show conjSnd ((L.trans conjSnd) x) = L x from Prod.ext rfl (inv_inv _),
          hR, torusTurn_closedChainTube_boundaryMap, L.symm_apply_apply]
      · show R (S (torusTurn B (T (some i) (boundaryMap (x.2, x.1))))) =
          R (S (closedChainTube 0 (boundaryMap x)))
        have h1 : solidTwist c (boundaryMap (x.2, x.1)) = boundaryMap (x.2, x.2 ^ c * x.1) :=
          Prod.ext rfl (Subtype.ext (by simp [solidTwist, boundaryMap]))
        rw [hc, Function.comp_apply, h1, torusTurn_closedChainTube_boundaryMap,
          show B (x.2, x.2 ^ c * x.1) = x from Prod.ext (by simp [hB, slamGluing]) rfl]
    · rintro (_ | i) a p e
      · have h1 : ‖((j a).2 : ℂ)‖ = ‖(p.2 : ℂ)‖ / 8 := by
          rw [e]
          show ‖((closedChainTube 0 p).2 : ℂ)‖ = _
          simp
        rw [hj, hR, norm_torusTurn] at h1
        exact ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2
          (le_antisymm (mem_closedBall_zero_iff.1 p.2.2) (by linarith [hlow a]))⟩), rfl⟩
      · have h1 : torusTurn B a = closedChainTube 0 p :=
          S.injective (injOn_torusTurn _ (hj0 a) (hc0 p) e)
        have h2 := congrArg (fun r : SolidTorus => ‖(r.2 : ℂ)‖) h1
        simp only [norm_torusTurn, closedChainTube_zero_snd, norm_div,
          Complex.norm_ofNat] at h2
        exact ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2
          (le_antisymm (mem_closedBall_zero_iff.1 p.2.2) (by linarith [hcore a]))⟩), rfl⟩
    · rintro (_ | i)
      · rw [htn]
        refine Slope.ofCoprime_isRepresentedBy _ ?_
        show (conjSnd ∘ L) '' meridian = _
        rw [image_comp, hLm, ← range_comp]
        exact congrArg range (funext fun z => by simp [conjSnd, torusCurve])
      · rw [htc]
        refine Slope.ofCoprime_isRepresentedBy _ ?_
        ext ⟨a, b⟩
        simp [torusCurve, meridian, eq_comm]
  refine ⟨j, h, A, hg, Slope.ofCoprime_isRepresentedBy _ ?_, ?_, fun x q hq => ?_⟩
  · show (B.symm ∘ L) '' meridian = _
    rw [image_comp, hLm, ← range_comp]
    ext x
    simp only [mem_range, Function.comp_apply, torusCurve, ContinuousMap.coe_mk,
      show ∀ t : Torus, B.symm t = (t.2, t.1 * t.2 ^ c) from fun _ => rfl]
    constructor <;>
      (rintro ⟨z, rfl⟩
       refine ⟨z⁻¹, Prod.ext ?_ ?_⟩ <;> simp only [inv_zpow', ← zpow_mul, ← zpow_add] <;> ring_nf)
  · rintro (_ | i) _ ⟨p, rfl⟩
    · rw [hn]; exact closedMeridianTube_mem_openPart p
    · rw [hc]; exact closedChainTube_mem_openPart 0 _
  · show R (S (torusTurn B q)) = boundaryMap x
    rw [hq, torusTurn_boundaryMap, show B (A x) = L x from B.apply_symm_apply _, hSb, hR,
      torusTurn_boundaryMap, L.symm_apply_apply]

end Canon

end
