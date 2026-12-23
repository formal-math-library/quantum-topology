import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.Invariance
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.SurfaceMap
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.Region
import Canon.Other.Proofs.Lemmas.Manifold.Casson.IntersectionUnique

/-!
# Meetings of isotoped and squeezed surface maps

Ambient isotopies compose along reparametrisations of time, and surface maps followed by squeezed
twists are surface maps. Class sums pass to invariant parts of the pairs and only see the second
map near its meetings. A solution of a gauge system in the closed gauge region is a meeting.

## Main results

* `Canon.CassonHeegaard.IsAmbientIsotopy.comp`
* `Canon.CassonHeegaard.HasClassSum.restrict`, `Canon.CassonHeegaard.HasClassSum.congr_right`
* `Canon.CassonHeegaard.eq_of_gaugeSystem_eq_one`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff commutatorElement

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- An ambient isotopy is a smooth family. -/
theorem IsAmbientIsotopy.isSmoothFamily
    {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} (hΦ : IsAmbientIsotopy Φ) :
    IsSmoothFamily Φ := by
  obtain ⟨F, G, hF, hG, hFG⟩ := hΦ.smooth
  exact isSmoothFamily_iff.2 ⟨F, hF, fun t x => (hFG t x).1⟩

/-- Ambient isotopies run at smoothly varying times compose. -/
theorem IsAmbientIsotopy.comp
    {Φ Ψ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    (hΨ : IsAmbientIsotopy Ψ) (hΦ : IsAmbientIsotopy Φ) {σ τ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hτ : ContDiff ℝ ∞ τ) (hσ0 : σ 0 = 0) (hτ0 : τ 0 = 0) :
    IsAmbientIsotopy fun t x => Ψ (τ t) (Φ (σ t) x) where
  smooth := by
    obtain ⟨F, G, hF, hG, hFG⟩ := hΦ.smooth
    obtain ⟨F', G', hF', hG', hFG'⟩ := hΨ.smooth
    exact ⟨fun t e => F' (τ t) (F (σ t) e), fun t e => G (σ t) (G' (τ t) e),
      hF'.comp ((hτ.comp contDiff_fst).prodMk
        (hF.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd))),
      hG.comp ((hσ.comp contDiff_fst).prodMk
        (hG'.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd))),
      fun t x => ⟨by beta_reduce; rw [(hFG _ x).1, (hFG' _ _).1],
        by beta_reduce; rw [(hFG' _ _).2, (hFG _ x).2]⟩⟩
  bijective t := (hΨ.bijective _).comp (hΦ.bijective _)
  zero x := by rw [hσ0, hτ0, hΦ.zero, hΨ.zero]
  relatorValue_map t x := by rw [hΨ.relatorValue_map, hΦ.relatorValue_map]
  map_conjugate t x k := by rw [hΦ.map_conjugate, hΨ.map_conjugate]
  compactSupport := by
    obtain ⟨C, hC, hCi, hfix⟩ := hΦ.compactSupport
    obtain ⟨C', hC', hCi', hfix'⟩ := hΨ.compactSupport
    refine ⟨C ∪ C', hC.union hC', fun x hx => hx.elim (hCi x) (hCi' x), fun t x hx => ?_⟩
    rw [hfix _ x fun h => hx (Or.inl h), hfix' _ x fun h => hx (Or.inr h)]

/-- A surface map followed by a squeezed twist is one. -/
theorem IsSurfaceMap.squeezedTwist {f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    (hf : IsSurfaceMap f) {d : ℝ} (hd : 0 < d ∧ d ≤ 1) (s : ℝ) :
    IsSurfaceMap fun u => squeezedTwist d hd s (f u) where
  smooth := IsSmoothFamily.squeezedTwist hf.smooth contDiff_const contDiff_const fun _ => hd
  map_conjugate k u := by rw [hf.map_conjugate, squeezedTwist_conjugate]
  mem u hu := ⟨(relatorValue_squeezedTwist s _).trans (hf.mem u hu).1,
    isIrreducibleTuple_squeezedTwist (hf.mem u hu).2⟩

/-- A smooth family of surface maps is an equivariant family. -/
theorem IsSmoothFamily.isEquivariantFamily
    {f : ℝ → SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} (hf : IsSmoothFamily f)
    (hs : ∀ t, IsSurfaceMap (f t)) : IsEquivariantFamily f where
  smooth := by
    obtain ⟨F, hF, hFf⟩ := isSmoothFamily_iff.1 hf
    exact ⟨F, hF, fun t u _ => hFf t u⟩
  mem t u hu := (hs t).mem u hu
  map_conjugate t u _ k := (hs t).map_conjugate k u

variable {f h h' : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
  {W W' : Set (SUTwoTuple (Fin g) × SUTwoTuple (Fin g))} {n : ℤ}

/-- Maps which agree near a tuple have the same differential there. -/
theorem differentialMatrix_congr {v : SUTwoTuple (Fin g)} (e : h =ᶠ[𝓝 v] h') :
    differentialMatrix h v = differentialMatrix h' v := by
  ext r c
  simp only [differentialMatrix, Matrix.of_apply]
  refine congrFun (velocity_congr ?_) r
  have hc : Continuous fun t : ℝ => Function.update v c.1 (v c.1 * oneParameter c.2 t) := by
    refine continuous_const.update c.1 (continuous_const.mul (continuous_induced_rng.2 ?_))
    show Continuous fun t : ℝ =>
      (Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin t : ℂ) • suTwoUnit c.2
    fun_prop
  exact (hc.tendsto' 0 v (by simp [oneParameter_zero])).eventually e

/-- The local sign only sees the second map near the meeting. -/
theorem HasLocalSign.congr_right {u v : SUTwoTuple (Fin g)} {s : ℤ}
    (H : HasLocalSign f h u v s) (e : h =ᶠ[𝓝 v] h') : HasLocalSign f h' u v s := by
  have e' : h v = h' v := e.eq_of_nhds
  have e'' := differentialMatrix_congr e
  simp only [HasLocalSign, IsTangentAt, e', e''] at H ⊢
  obtain ⟨hm, ⟨hf, ⟨F, hF, hFh⟩, hh⟩, hs⟩ := H
  exact ⟨hm, ⟨hf, ⟨F, hF, (hFh.and e).mono fun x hx => hx.1.trans (congrArg entries hx.2)⟩, hh⟩,
    hs⟩

/-- The class sum only sees the second map near its meetings. -/
theorem HasClassSum.congr_right (H : HasClassSum f h W n)
    (heq : ∀ u v, (u, v) ∈ W → (f u = h v ∨ f u = h' v) → h =ᶠ[𝓝 v] h') :
    HasClassSum f h' W n := by
  obtain ⟨R, s, hR, hcl, hn⟩ := H
  refine ⟨R, s, fun p hp => ⟨(hR p hp).1, (hR p hp).2.congr_right
    (heq p.1 p.2 (hR p hp).1 (Or.inl (hR p hp).2.1))⟩, fun u v huv e => hcl u v huv ?_, hn⟩
  exact e.trans (heq u v huv (Or.inr e)).eq_of_nhds.symm

/-- The classes in an invariant part. -/
theorem HasClassSum.restrict {R : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g))}
    {s : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → ℤ}
    (hR : ∀ p ∈ R, HasLocalSign f h p.1 p.2 (s p))
    (hcl : ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v → f u = h v →
      ∃! p, p ∈ R ∧ ∃ k, conjugate k p.1 = u ∧ conjugate k p.2 = v)
    (hW : ∀ p ∈ W, IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2)
    (hWc : ∀ p ∈ W, ∀ k, (conjugate k p.1, conjugate k p.2) ∈ W) [DecidablePred (· ∈ W)] :
    HasClassSum f h W (∑ p ∈ R with p ∈ W, s p) := by
  refine ⟨R.filter (· ∈ W), s, fun p hp => ⟨(Finset.mem_filter.1 hp).2,
    hR p (Finset.mem_filter.1 hp).1⟩, fun u v huv e => ?_, rfl⟩
  obtain ⟨p, ⟨hp, k, hk1, hk2⟩, huniq⟩ := hcl u v (hW _ huv).1 (hW _ huv).2 e
  refine ⟨p, ⟨Finset.mem_filter.2 ⟨hp, ?_⟩, k, hk1, hk2⟩, fun q ⟨hq, hqk⟩ =>
    huniq q ⟨(Finset.mem_filter.1 hq).1, hqk⟩⟩
  have h := hWc _ huv k⁻¹
  rwa [← hk1, ← hk2, conjugate_inv_conjugate, conjugate_inv_conjugate] at h

/-- A solution of a gauge system in the closed gauge region is a meeting with first handle in the
gauge. -/
theorem eq_of_gaugeSystem_eq_one {i₀ : Fin g} (hi₀ : (i₀ : ℕ) = 0) {d : ℝ} (hd : d ≤ 1)
    {F H : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    {z : SUTwoTuple (Fin g × Fin 2)} (hFr : relatorValue (F z) = 1)
    (hHr : relatorValue (H z) = 1) (hz : z ∈ closedGaugeRegion i₀ d F H)
    (e : gaugeSystem F H z = 1) :
    F z = H z ∧ InGauge (F z (i₀, 0)) (F z (i₀, 1)) := by
  have hother : ∀ j : Fin g × Fin 2, (j.1 : ℕ) ≠ 0 → (H z j)⁻¹ * F z j = 1 := fun j hj => by
    simpa [gaugeSystem, hj] using congrFun e j
  have hC := commutator_eq_of_gaugeSystem hi₀ hFr hHr hother
  have hC1 : ⁅F z (i₀, 0), F z (i₀, 1)⁆ ≠ 1 := halfTrace_commutator_ne_one hd hz.1
  have hF : InGauge (F z (i₀, 0)) (F z (i₀, 1)) :=
    inGauge_of_nonneg (by simpa [gaugeSystem, hi₀] using congrFun e (i₀, 0)) hz.2.1.1 hz.2.1.2 hC1
  have hH : InGauge (H z (i₀, 0)) (H z (i₀, 1)) :=
    inGauge_of_nonneg (by simpa [gaugeSystem, hi₀] using congrFun e (i₀, 1)) hz.2.2.1 hz.2.2.2
      (hC ▸ hC1)
  obtain ⟨ea, eb⟩ := hF.eq_of_commutator hH hC
  refine ⟨funext fun ⟨i, b⟩ => ?_, hF⟩
  by_cases hi : (i : ℕ) = 0
  · obtain rfl : i = i₀ := Fin.ext (hi.trans hi₀.symm)
    fin_cases b
    · exact ea
    · exact eb
  · exact (inv_mul_eq_one.1 (hother (i, b) hi)).symm

end Canon.CassonHeegaard

end
