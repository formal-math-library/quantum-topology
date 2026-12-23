import Canon.Other.Proofs.Lemmas.Analysis.SmallFamily
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Displacement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Shift

/-!
# Small members of families of shifts

In a smooth family of displacements with one compact support that vanish on both ends, all
members near the zero parameter are small shifts, and each small shift carries a cobordism with
its orientation to one isotopic to it relative to the ends.

## Main results

* `eventually_isSmallShift`;
* `LinkCobordism.exists_shifted`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff NNReal

namespace Canon

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Members of a compactly supported family near its zero parameter are small shifts. -/
theorem eventually_isSmallShift {X : A → SpaceTime → SpaceTime} (hX : ContDiff ℝ ∞ (uncurry X))
    (h0 : X 0 = 0) {K : Set SpaceTime} (hK : IsCompact K) (hsupp : ∀ a, ∀ q ∉ K, X a q = 0)
    (hends : ∀ a x, X a (x, 0) = 0 ∧ X a (x, 1) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 (0 : A), IsSmallShift ε (X a) := by
  have hsupp' : ∀ a, ∀ q ∉ K, fderiv ℝ (X a) q = 0 := fun a q hq => by
    have h : X a =ᶠ[𝓝 q] fun _ => 0 :=
      eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hq) fun r hr => hsupp a r hr
    rw [h.fderiv_eq]
    simp
  have hval : ∀ᶠ a in 𝓝 (0 : A), ∀ q ∈ K, ‖X a q‖ < ε :=
    hK.eventually_forall_of_forall_eventually fun q _ =>
      hX.continuous.norm.continuousAt.eventually_lt continuousAt_const (by simp [h0, hε])
  have h1 := eventually_nnnorm_fderiv_le hX h0 hK hsupp (ε := ⟨ε, hε.le⟩) hε
  have h2 := eventually_nnnorm_fderiv_le (X := fun a q => fderiv ℝ (X a) q)
    (hX.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd) |>.fderiv (m := ∞)
      contDiff_snd (by simp))
    (by funext q; simp [h0]) hK hsupp' (ε := ⟨ε, hε.le⟩) hε
  filter_upwards [hval, h1, h2] with a ha ha1 ha2
  refine ⟨hX.comp (contDiff_const.prodMk contDiff_id), fun x => (hends a x).1,
    fun x => (hends a x).2, fun q => ?_, fun q => ha1 q, fun q => ha2 q⟩
  by_cases hq : q ∈ K
  · exact (ha q hq).le
  · simp [hsupp a q hq, hε.le]

namespace LinkCobordism

variable {L₀ L₁ : Link}

/-- A small shift carries a cobordism and its frames to an isotopic one. -/
theorem exists_shifted (S : LinkCobordism L₀ L₁) {ε : ℝ} {v : SpaceTime → SpaceTime}
    (hv : IsSmallShift ε v) (hε : ε ≤ 1 / 2) :
    ∃ T : LinkCobordism L₀ L₁, S.IsIsotopicRelBoundary T ∧
      T.carrier = (fun q => q + v q) '' S.carrier ∧ ∀ p a b, S.IsPositiveFrame p a b →
        T.IsPositiveFrame (p + v p) (a + fderiv ℝ v p a) (b + fderiv ℝ v p b) := by
  obtain ⟨U, V, hU, hV, hVU, hUV, hU0, hU1, hmul⟩ := exists_displacement_isotopy hv.contDiff
    fun x => NNReal.coe_le_coe.1 ((hv.norm_fderiv_le x).trans (hε.trans_eq (by simp)))
  let F : ℝ → SpaceTime ≃ SpaceTime := fun s => ⟨U s, V s, hVU s, hUV s⟩
  have hends : ∀ s x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1) := fun s x => by
    obtain ⟨c, h⟩ := hmul s
    exact ⟨by simp [F, h, hv.apply_zero], by simp [F, h, hv.apply_one]⟩
  have hslab : ∀ s p, (F s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 :=
    mem_slab_iff_of_ends_fixed hU.continuous (fun s => (F s).injective) hU0 hends
  have hd := (contDiff_apply_one (F := F) hU).differentiable (by simp)
  have hd' := (contDiff_symm_apply_one (F := F) hV).differentiable (by simp)
  have hF : ⇑(F 1) = fun q => q + v q := funext hU1
  refine ⟨_, isIsotopicRelBoundary_map S F hU hV (Equiv.ext hU0) hends hslab, ?_,
    fun p a b h => ?_⟩
  · simp only [map, pushforward]
    rw [hF]
  · have hD : fderiv ℝ (F 1) p = ContinuousLinearMap.id ℝ SpaceTime + fderiv ℝ v p := by
      rw [hF]
      exact (hv.hasFDerivAt p).fderiv
    have e : ∀ c, c + fderiv ℝ v p c = fderiv ℝ (F 1) p c := fun c => by simp [hD]
    rw [e, e, show p + v p = F 1 p from (hU1 p).symm]
    simp only [map, pushforward, Equiv.symm_apply_apply, EndFixed.fderiv_symm_fderiv hd hd']
    exact h

end LinkCobordism

end Canon
