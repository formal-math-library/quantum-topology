/-
The monopoles on a long neck are the glued configurations, up to gauge.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Monopoles
import Canon.Lemmas.SeibergWitten.GaugeGroup.Monopole

/-!
# The monopoles on a long neck

Along a family of framed manifolds, for example with longer and longer necks, let finitely many
configurations, each for a field of its own, have residual tending to zero, as glued configurations
do, linearised operators inverted with one bound and one bound for the embedding in `L⁴`.  Let
bijections of configurations carry monopoles and gauge classes of one field to those of each of
these fields, as conjugations do.  If the monopoles in the small neighbourhoods are separated
modulo gauge of the one field and each of its monopoles is carried for some index to one gauge
equivalent to a nearby point of the slice, then in the end its monopoles modulo gauge are in
bijection with the configurations, each carried close to its own.

## Main results

* `SeibergWitten.Cylinder.eventually_exists_moduliList`: the bijection.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **Glueing is a bijection on moduli spaces.** -/
theorem eventually_exists_moduliList (hE : finrank ℝ E = 3) {α ι : Type*} [Finite ι] {l : Filter α}
    {e : α → Fin 3 → (x : M) → TangentSpace I x} {he : ∀ n, IsLocalFrameOn I E ∞ (e n) univ}
    {u : α → (x : M) → TangentSpace I x} {v : α → ι → (x : M) → TangentSpace I x}
    (hv : ∀ n i, ContMDiff I I.tangent ∞ (fun x => (⟨x, v n i x⟩ : TangentBundle I M)) ∧
      ∀ x, v n i x ≠ 0)
    {η : α → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ n, MemLp (fun x => (fun k => η n x ![e n (k + 1) x, e n (k + 2) x] : Fin 3 → ℝ)) 2
      (frameVolume (e n)))
    (hcl : ∀ n, IsWeaklyClosed (e n) (η n))
    {Q : ∀ n, ι → (Configuration (he n) ≃ Configuration (he n))}
    (hQm : ∀ n i m, IsMonopole (he n) (u n) (η n) m ↔ IsMonopole (he n) (v n i) (η n) (Q n i m))
    (hQg : ∀ n i m m', GaugeEquivalent (he n) (u n) m m' ↔
      GaugeEquivalent (he n) (v n i) (Q n i m) (Q n i m'))
    {c : ∀ n, ι → Configuration (he n)}
    {T : ∀ n, ι → (↥(frameSobolevJets V₈ (he n)) →L[ℝ] Lp TripleSpace 2 (frameVolume (e n)))}
    (hT : ∀ n i J, T n i J =ᵐ[frameVolume (e n)] fun y =>
      tripleEquiv (linearizationSymbol (he n) (v n i) y ((c n i).1 y).1.1 ((c n i).1 y).1.2 (J.1 y)))
    (hsurj : ∀ n i, Function.Surjective (T n i)) {c₀ S : ℝ} (hc₀ : 0 ≤ c₀) (hS0 : 0 ≤ S)
    (hinv : ∀ n i J, ‖J‖ ≤ c₀ * ‖T n i J‖)
    (hS : ∀ n (J : ↥(frameSobolevJets V₈ (he n))),
      eLpNorm (fun y => (J.1 y).1) 4 (frameVolume (e n)) ≤ ENNReal.ofReal (S * ‖J‖))
    (hres : ∀ i, Tendsto (fun n => eLpNorm (fun y => seibergWittenAt (he n) (v n i) (η n) y
      ((c n i).1 y)) 2 (frameVolume (e n))) l (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ᶠ n in l, ∀ i j (h k : Configuration (he n)), ‖h‖ ≤ δ → ‖k‖ ≤ δ →
      IsMonopole (he n) (v n i) (η n) (c n i + h) → IsMonopole (he n) (v n j) (η n) (c n j + k) →
      GaugeEquivalent (he n) (u n) ((Q n i).symm (c n i + h)) ((Q n j).symm (c n j + k)) → i = j)
    (hclose : ∀ r > 0, ∀ᶠ n in l, ∀ m, IsMonopole (he n) (u n) (η n) m → ∃ i, ∃ h, ‖h‖ ≤ r ∧
      IsInSlice (he n) (v n i) (c n i) h ∧
        GaugeEquivalent (he n) (v n i) (Q n i m) (c n i + h))
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in l, ∃ z : ι → Configuration (he n),
      (∀ i, ‖Q n i (z i) - c n i‖ ≤ r ∧ IsMonopole (he n) (u n) (η n) (z i) ∧
        IsInSlice (he n) (v n i) (c n i) (Q n i (z i) - c n i)) ∧
      ∀ m, IsMonopole (he n) (u n) (η n) m → ∃! i, GaugeEquivalent (he n) (u n) m (z i) := by
  set A := c₀ * (quadraticConstant * S ^ 2)
  set B := c₀ * (orbitConstant * S ^ 2)
  set ρ := min (min r δ) (1 / (4 * |A| + 2 * |B| + 1))
  have hρ : 0 < ρ := lt_min (lt_min hr hδ) (by positivity)
  have hρ' : ρ * (4 * |A| + 2 * |B| + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hsmall : 4 * (A * ρ) ≤ 1 := by
    nlinarith [le_abs_self A, abs_nonneg B, mul_le_mul_of_nonneg_right (le_abs_self A) hρ.le]
  have horb : B * ρ < 1 := by
    nlinarith [le_abs_self B, abs_nonneg A, mul_le_mul_of_nonneg_right (le_abs_self B) hρ.le]
  have hev : ∀ᶠ n in l, ∀ i, 2 * (c₀ * (‖pairToTripleSpace‖ * (eLpNorm (fun y =>
      seibergWittenAt (he n) (v n i) (η n) y ((c n i).1 y)) 2 (frameVolume (e n))).toReal)) ≤ ρ :=
    eventually_all.2 fun i => by
      have h := (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hres i)).const_mul
        ‖pairToTripleSpace‖).const_mul c₀ |>.const_mul 2
      rw [ENNReal.toReal_zero, mul_zero, mul_zero, mul_zero] at h
      exact h.eventually (ge_mem_nhds hρ)
  filter_upwards [hev, hsep, hclose ρ hρ] with n hn hsn hcn
  choose z hz huniq using fun i => existsUnique_isMonopole_near hE (he n) (hv n i) (hη n) (hcl n)
    (hT n i) (hsurj n i) hc₀ hρ.le (hinv n i) hS0 (hS n) hsmall horb (hn i)
  have hzr : ∀ i, ‖z i‖ ≤ r := fun i =>
    (hz i).1.trans ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨fun i => (Q n i).symm (c n i + z i), fun i => ?_, fun m hm => ?_⟩
  · simp only [Equiv.apply_symm_apply, add_sub_cancel_left]
    exact ⟨hzr i, (hQm n i _).2 (by rw [Equiv.apply_symm_apply]; exact (hz i).2.1), (hz i).2.2⟩
  · obtain ⟨i, h, hhr, hhs, hg⟩ := hcn m hm
    have hh : h = z i := huniq i h ⟨hhr, (hg.isMonopole_iff hE).1 ((hQm n i m).1 hm), hhs⟩
    subst hh
    have hgu : GaugeEquivalent (he n) (u n) m ((Q n i).symm (c n i + z i)) :=
      (hQg n i _ _).2 (by rwa [Equiv.apply_symm_apply])
    refine ⟨i, hgu, fun j hj => ?_⟩
    have hzδ : ∀ k, ‖z k‖ ≤ δ := fun k =>
      (hz k).1.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact hsn j i (z j) (z i) (hzδ j) (hzδ i) (hz j).2.1 (hz i).2.1 (hj.symm.trans hE hgu)

end SeibergWitten.Cylinder
