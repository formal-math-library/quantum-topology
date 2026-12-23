/-
The mass of a local limit on the classes of representations of a surface group.
-/
import Canon.Lemmas.WittenVolume.GeneratingPair
import Canon.Lemmas.WittenVolume.GroupOrbits
import Canon.Lemmas.WittenVolume.SummableDegrees

/-!
# The mass of a local limit on the classes of representations

If near every representation with central centraliser a multiple of a measure on the classes,
carried by these representations, is the local limit of the laws weighted by a central
approximate unit, then this multiple has the mass `∑ d ^ (2 - 2 g)` over the irreducible
representations of the group.

## Main statements

* `Goldman.mul_measure_univ_of_localLimit`: the mass.
-/

open Filter Topology MeasureTheory WittenVolume
open CharacterVariety (HomConj)
open scoped ENNReal

noncomputable section

namespace Goldman

variable {π : Type*} [Group π] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [SimplyConnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] [Finite (Subgroup.center G)]
  {g : ℕ} [MeasurableSpace (ConjOrbits (Fin g × Fin 2) G)]
  [BorelSpace (ConjOrbits (Fin g × Fin 2) G)]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
  {n : Type*} [Fintype n] [DecidableEq n] {ι : G →* Matrix n n ℂ}
  (hι : Continuous ι) (hinj : Function.Injective ι)
  (hns : ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥)

include hι hinj hns in
/-- **The mass of a local limit.** -/
theorem mul_measure_univ_of_localLimit (e : π ≃* SurfaceGroup g) (hg : 2 ≤ g)
    {J : Type*} {d : J → ℕ} {σ : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) ℂ}
    (hσ : IsIrrepSystem σ) {χ : ℕ → G → ℝ} (hχ : IsApproxUnit atTop μ χ)
    (hcen : ∀ k a z, χ k (a * z * a⁻¹) = χ k z) (K : ℝ≥0∞)
    (ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
      @Measure (HomConj π G) (borel (HomConj π G)))
    (hνU : ν (HomConj.mk '' centralLocus π G)ᶜ = 0)
    (hloc : ∀ φ ∈ centralLocus π G, ∃ O, IsOpen O ∧ conjOrbit (genTuple e φ) ∈ O ∧
      IsLocalLimit atTop (fun k => orbitLaw μ (χ k))
        (K • @Measure.map _ _ (@borel _ (homConjTopology π G)) _ (toOrbit e) ν) O) :
    K * ν Set.univ = ENNReal.ofReal (∑' j, (d j : ℝ) ^ 2 / (d j : ℝ) ^ (2 * g)) := by
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  have he := (isClosedEmbedding_toOrbit (G := G) e).measurableEmbedding
  set A : Set (Fin 2 → G) := {x | ∀ k, (∀ i, k * x i = x i * k) → k ∈ Subgroup.center G}
  set P : G × G → Fin 2 → G := fun p => ![p.1, p.2] with hP
  have hPc : Continuous P := continuous_pi fun i => by
    fin_cases i <;> simp [hP] <;> fun_prop
  set E : Set (G × G) := (P ⁻¹' A)ᶜ with hEdef
  have hE : IsClosed E :=
    ((isOpen_setOf_centralizer_le_center hns).preimage hPc).isClosed_compl
  have hnull : μ.prod μ E = 0 := by
    refine measure_mono_null ?_ (measure_commutant_pair_eq_zero hι hinj μ)
    intro p hp
    simp only [hEdef, A, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_forall] at hp
    obtain ⟨k, hk, hkc⟩ := hp
    simp only [Subgroup.mem_center_iff, not_forall] at hkc
    obtain ⟨h, hh⟩ := hkc
    exact ⟨ι k, by rw [← map_mul, ← map_mul]; exact congrArg ι (hk 0),
      by rw [← map_mul, ← map_mul]; exact congrArg ι (hk 1), h, fun he' => hh <| hinj <| by
        rw [map_mul, map_mul]; exact he'.symm⟩
  have hEinv : ∀ a : G, ∀ p ∈ E, (a * p.1 * a⁻¹, a * p.2 * a⁻¹) ∈ E := by
    intro a p hp hA
    refine hp fun k hk => ?_
    have h' := hA (a * k * a⁻¹) fun i => by
      fin_cases i
      · simpa [hP, mul_assoc] using congrArg (fun z => a * z * a⁻¹) (hk 0)
      · simpa [hP, mul_assoc] using congrArg (fun z => a * z * a⁻¹) (hk 1)
    simpa [mul_assoc] using Subgroup.Normal.conj_mem inferInstance _ h' a⁻¹
  set T : Set (Fin g × Fin 2 → G) :=
    {x | ∀ k, (∀ i, k * x i = x i * k) → k ∈ Subgroup.center G}
  set R := conjOrbit '' T with hRdef
  have hRo : IsOpen R := isOpenMap_conjOrbit _ (isOpen_setOf_centralizer_le_center hns)
  have hRmem : ∀ x, conjOrbit x ∈ R → x ∈ T := by
    rintro x ⟨y, hy, hyx⟩ k hk
    obtain ⟨a, rfl⟩ := Quotient.exact hyx
    have h' := hy (a⁻¹ * k * a) fun i => by
      have hi := hk i
      simpa [mul_assoc] using congrArg (fun z => a⁻¹ * z * a) hi
    simpa [mul_assoc] using Subgroup.Normal.conj_mem inferInstance _ h' a
  have hval := measure_univ_eq_of_orbit_limits μ ι hι hinj hσ
    (hσ.summable_inv_pow_degree hι hinj le_rfl) hg hχ hcen hE hnull hEinv hRo
    (fun x _ hx => ⟨x, fun k hk => not_not.1 hx k fun i => ?_, rfl⟩)
    (M := K • ν.map (toOrbit e)) ?_ ?_ ?_
  · rw [← hval, Measure.smul_apply, smul_eq_mul, he.map_apply, Set.preimage_univ]
  · fin_cases i
    exacts [hk _, hk _]
  · rw [Measure.smul_apply, smul_eq_mul, he.map_apply]
    refine mul_eq_zero_of_right _ (measure_mono_null ?_ hνU)
    rintro c hc ⟨φ, hφ, rfl⟩
    exact hc ⟨_, (mem_centralLocus_iff_genTuple e φ).1 hφ, rfl⟩
  · rw [Measure.smul_apply, smul_eq_mul, he.map_apply, ← range_toOrbit e,
      Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty, mul_zero]
  · intro x hx hxR
    obtain ⟨φ, rfl⟩ := exists_genTuple_eq e x hx
    exact hloc φ ((mem_centralLocus_iff_genTuple e φ).2 (hRmem _ hxR))

end Goldman
