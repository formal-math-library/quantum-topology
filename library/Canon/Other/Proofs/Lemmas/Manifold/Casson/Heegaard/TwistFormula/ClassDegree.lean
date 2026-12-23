import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.SurfaceMap
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TupleDegree
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.Centraliser
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.Region
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.SignBridge

/-!
# The sum of local signs as a degree in the gauge

The classes of meetings of two surface maps with half the trace of the commutator of the first
handle less than `d - 1` correspond to the solutions of their gauge system in the gauge region. If
there the handle map has the sign `σ`, the sum of the local signs of representatives of the classes
is `σ` times the degree of the gauge system.

## Main results

* `Canon.CassonHeegaard.sum_eq_mul_tupleDegree_gaugeSystem`
-/

noncomputable section

open Matrix Set Function
open scoped commutatorElement

namespace Canon.CassonHeegaard

variable {g : ℕ} {i₀ : Fin g}

/-- The local signs of representatives of the meetings near commutator `-1` add up to the sign of
the handle map times the degree of the gauge system. -/
theorem sum_eq_mul_tupleDegree_gaugeSystem (hi₀ : (i₀ : ℕ) = 0) {d : ℝ} (hd : d ≤ 1) {σ : ℤ}
    (hσ : ∀ x : SUTwoTuple (Fin g × Fin 2), InGauge (x (i₀, 0)) (x (i₀, 1)) →
      halfTrace ⁅x (i₀, 0), x (i₀, 1)⁆ < d - 1 → (differentialMatrix handleMap x).det ≠ 0 ∧
        (SignType.sign (differentialMatrix handleMap x).det : ℤ) = σ)
    {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} (hf : IsSurfaceMap f)
    (hh : IsSurfaceMap h) (hfr : ∀ u, relatorValue (f u) = 1) (hhr : ∀ v, relatorValue (h v) = 1)
    {R : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g))}
    {s : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → ℤ}
    (hR : ∀ p ∈ R, halfTrace ⁅f p.1 (i₀, 0), f p.1 (i₀, 1)⁆ < d - 1 ∧
      HasLocalSign f h p.1 p.2 (s p))
    (hcl : ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
      halfTrace ⁅f u (i₀, 0), f u (i₀, 1)⁆ < d - 1 → f u = h v →
      ∃! p, p ∈ R ∧ ∃ k, conjugate k p.1 = u ∧ conjugate k p.2 = v) :
    ∑ p ∈ R, s p = σ * tupleDegree (gaugeSystem (fun z => f (leftTuple z))
        fun z => h (rightTuple z))
      (gaugeRegion i₀ d (fun z => f (leftTuple z)) fun z => h (rightTuple z)) 1 := by
  classical
  have hirr : ∀ u, halfTrace ⁅f u (i₀, 0), f u (i₀, 1)⁆ < d - 1 →
      IsIrreducibleTuple u ∧ ¬Commute (f u (i₀, 0)) (f u (i₀, 1)) := fun u hu => by
    have hc : ¬Commute (f u (i₀, 0)) (f u (i₀, 1)) := fun e =>
      halfTrace_commutator_ne_one hd hu.le (commutatorElement_eq_one_iff_commute.2 e)
    exact ⟨(hf.isIrreducibleTuple_iff u).1 ((isIrreducibleTuple_iff _).2 ⟨_, _, hc⟩), hc⟩
  have hcomm : ∀ (k a b : SUTwoGroup),
      halfTrace ⁅k * a * k⁻¹, k * b * k⁻¹⁆ = halfTrace ⁅a, b⁆ := fun k a b => by
    rw [show ⁅k * a * k⁻¹, k * b * k⁻¹⁆ = k * ⁅a, b⁆ * k⁻¹ by
      simp only [commutatorElement_def]; group, halfTrace_conj]
  have hk : ∀ p : SUTwoTuple (Fin g) × SUTwoTuple (Fin g), ∃ k : SUTwoGroup,
      ¬Commute (f p.1 (i₀, 0)) (f p.1 (i₀, 1)) →
        InGauge (k * f p.1 (i₀, 0) * k⁻¹) (k * f p.1 (i₀, 1) * k⁻¹) := fun p => by
    by_cases hc : Commute (f p.1 (i₀, 0)) (f p.1 (i₀, 1))
    · exact ⟨1, fun h' => absurd hc h'⟩
    · obtain ⟨k, hk⟩ := exists_conj_inGauge hc
      exact ⟨k, fun _ => hk⟩
  choose k hk using hk
  let φ : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2) := fun p =>
    pairTuple (conjugate (k p) p.1) (conjugate (k p) p.2)
  set F := fun z : SUTwoTuple (Fin g × Fin 2) => f (leftTuple z)
  set H := fun z : SUTwoTuple (Fin g × Fin 2) => h (rightTuple z)
  have hmem : ∀ p ∈ R, φ p ∈ gaugeRegion i₀ d F H ∧ gaugeSystem F H (φ p) = 1 ∧
      f (conjugate (k p) p.1) = h (conjugate (k p) p.2) ∧
      InGauge (f (conjugate (k p) p.1) (i₀, 0)) (f (conjugate (k p) p.1) (i₀, 1)) ∧
      halfTrace ⁅f (conjugate (k p) p.1) (i₀, 0), f (conjugate (k p) p.1) (i₀, 1)⁆ < d - 1 := by
    intro p hp
    obtain ⟨hpd, hs⟩ := hR p hp
    have he : f (conjugate (k p) p.1) = h (conjugate (k p) p.2) := by
      rw [hf.map_conjugate, hh.map_conjugate, hs.1]
    have hG : InGauge (f (conjugate (k p) p.1) (i₀, 0)) (f (conjugate (k p) p.1) (i₀, 1)) := by
      rw [hf.map_conjugate]
      exact hk p (hirr _ hpd).2
    have hC : halfTrace ⁅f (conjugate (k p) p.1) (i₀, 0), f (conjugate (k p) p.1) (i₀, 1)⁆ <
        d - 1 := by
      rw [hf.map_conjugate]
      exact (hcomm _ _ _).trans_lt hpd
    refine ⟨⟨by simpa [F, φ] using hC, by simpa [F, φ] using hG.2,
      by simpa [H, φ, ← he] using hG.2⟩, funext fun ⟨i, b⟩ => ?_, he, hG, hC⟩
    by_cases hi : (i : ℕ) = 0
    · obtain rfl : i = i₀ := Fin.ext (hi.trans hi₀.symm)
      fin_cases b <;> simp [gaugeSystem, F, H, φ, hi, ← he, hG.1]
    · simp [gaugeSystem, F, H, φ, hi, he]
  have hconj : ∀ (l : SUTwoGroup) (x : SUTwoTuple (Fin g)),
      conjugate (negOne * l) x = conjugate l x := fun l x => funext fun j => by
    show negOne * l * x j * (negOne * l)⁻¹ = l * x j * l⁻¹
    rw [show negOne * l * x j * (negOne * l)⁻¹ = negOne * (l * x j * l⁻¹) * negOne⁻¹ by group,
      (commute_negOne _).eq, mul_inv_cancel_right]
  have honto : gaugeRegion i₀ d F H ∩ gaugeSystem F H ⁻¹' {1} = φ '' R := by
    refine Subset.antisymm (fun z ⟨hz, he⟩ => ?_) ?_
    · set u := leftTuple z
      set v := rightTuple z
      have hother : ∀ j : Fin g × Fin 2, (j.1 : ℕ) ≠ 0 → (h v j)⁻¹ * f u j = 1 := fun j hj => by
        simpa [gaugeSystem, F, H, hj] using congrFun he j
      have hF1 : InGauge (f u (i₀, 0)) (f u (i₀, 1)) :=
        ⟨by simpa [gaugeSystem, F, hi₀] using congrFun he (i₀, 0), hz.2.1⟩
      have hH1 : InGauge (h v (i₀, 0)) (h v (i₀, 1)) :=
        ⟨by simpa [gaugeSystem, H, hi₀] using congrFun he (i₀, 1), hz.2.2⟩
      obtain ⟨ea, eb⟩ := hF1.eq_of_commutator hH1
        (commutator_eq_of_gaugeSystem (F := F) (H := H) hi₀ (hfr u) (hhr v) hother)
      have huv : f u = h v := funext fun ⟨i, b⟩ => by
        by_cases hi : (i : ℕ) = 0
        · obtain rfl : i = i₀ := Fin.ext (hi.trans hi₀.symm)
          fin_cases b
          · exact ea
          · exact eb
        · exact (inv_mul_eq_one.1 (hother (i, b) hi)).symm
      have hu := (hirr u hz.1).1
      have hv : IsIrreducibleTuple v := (hh.isIrreducibleTuple_iff v).1
        (huv ▸ (hf.isIrreducibleTuple_iff u).2 hu)
      obtain ⟨p, ⟨hp, l, hl1, hl2⟩, -⟩ := hcl u v hu hv hz.1 huv
      refine ⟨p, hp, ?_⟩
      have hl : InGauge (l * f p.1 (i₀, 0) * l⁻¹) (l * f p.1 (i₀, 1) * l⁻¹) := by
        rw [← hl1, hf.map_conjugate] at hF1
        exact hF1
      show pairTuple _ _ = z
      rw [← pairTuple_leftTuple_rightTuple z]
      rcases eq_or_eq_negOne_mul_of_inGauge (hk p (hirr _ (hR p hp).1).2) hl with e | e
      · rw [← e, hl1, hl2]
      · rw [← hconj (k p) p.1, ← hconj (k p) p.2, ← e, hl1, hl2]
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(hmem p hp).1, (hmem p hp).2.1⟩
  have hinj : InjOn φ R := fun p hp q hq e => by
    have e1 : conjugate (k q) q.1 = conjugate (k p) p.1 := by
      simpa [φ] using congrArg leftTuple e.symm
    have e2 : conjugate (k q) q.2 = conjugate (k p) p.2 := by
      simpa [φ] using congrArg rightTuple e.symm
    obtain ⟨-, -, he, hG, hC⟩ := hmem p hp
    have hu := (hirr _ hC).1
    exact (hcl _ _ hu ((hh.isIrreducibleTuple_iff _).1 (he ▸ (hf.isIrreducibleTuple_iff _).2 hu))
      hC he).unique ⟨hp, k p, rfl, rfl⟩ ⟨hq, k q, e1, e2⟩
  have hsign : ∀ p ∈ R, (differentialMatrix (gaugeSystem F H) (φ p)).det ≠ 0 ∧
      s p = σ * SignType.sign (differentialMatrix (gaugeSystem F H) (φ p)).det := fun p hp => by
    obtain ⟨-, -, he, hG, hC⟩ := hmem p hp
    have hpv : IsIrreducibleTuple p.2 := (hh.isIrreducibleTuple_iff _).1
      ((hR p hp).2.1 ▸ (hf.isIrreducibleTuple_iff _).2 (hirr _ (hR p hp).1).1)
    obtain ⟨hdet, hsgn⟩ := hσ _ hG hC
    rw [he] at hG hdet hsgn
    have := ((hR p hp).2.conj (hf.isSignDefinedAt (hirr _ (hR p hp).1).1)
      (hh.isSignDefinedAt hpv) (k p)).eq_sign_gaugeSystem hf.smooth hh.smooth hi₀ hG hdet
    rw [hsgn] at this
    exact this
  have hF : IsSmoothFamily fun _ => F := hf.smooth.comp isSmoothFamily_leftTuple
  have hH : IsSmoothFamily fun _ => H := hh.smooth.comp isSmoothFamily_rightTuple
  have hG : IsSmoothFamily fun _ => gaugeSystem F H := hF.gaugeSystem hH
  have hW : IsOpen (gaugeRegion i₀ d F H) :=
    (isOpen_gaugeRegion (X := Unit) (F := fun _ => F) (H := fun _ => H)
      (hF.continuous.comp continuous_snd) (hH.continuous.comp continuous_snd)).preimage
      (continuous_const.prodMk continuous_id : Continuous fun z => ((), z))
  obtain ⟨-, hdeg⟩ := tupleDegree_eq_finsum hW hG
    (honto ▸ (R.finite_toSet.image φ).isCompact) fun z hz hz1 => by
      obtain ⟨p, hp, rfl⟩ := honto.subset ⟨hz, hz1⟩
      exact (hsign p hp).1
  rw [hdeg, honto, finsum_mem_image hinj, finsum_mem_coe_finset, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp => (hsign p hp).2

end Canon.CassonHeegaard

end
