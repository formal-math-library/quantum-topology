/-
The mass of a measure on the classes which has the symplectic density on the slices.
-/
import Canon.Lemmas.WittenVolume.GroupMass
import Canon.Lemmas.WittenVolume.SliceOrbitLimit
import Canon.Lemmas.WittenVolume.WittenZetaSum

/-!
# The mass of the Liouville measure from the slices

Let a measure on the classes of representations of a surface group be carried by those with
central centraliser and have on every slice the density of the slice divided by `(2 π) ^ d`.
Then its mass is `#Z · c ^ (2 - 2 g) · (2 π) ^ (-d) · ∑ (dim V) ^ (2 - 2 g)`, where `c` is the
constant of the Haar probability measure in exponential coordinates.

## Main statements

* `Goldman.measure_univ_eq_wittenZeta_of_slices`: the mass.
-/

open Filter Topology MeasureTheory NormedSpace Matrix WittenVolume
open CharacterVariety (HomConj)
open scoped ENNReal ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Goldman

variable {π : Type*} [Group π] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [SimplyConnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] [Finite (Subgroup.center G)]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
  {n : Type*} [Fintype n] [DecidableEq n] {ι : G →* Matrix n n ℂ}
  (hι : Continuous ι) (hinj : Function.Injective ι)
  (hns : ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥)
  {𝔤 : Submodule ℝ (Matrix n n ℂ)}
  (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
  {m : ℕ} (bs : Module.Basis (Fin m) ℝ 𝔤)
  {ec : (Fin m → ℝ) → G} (hec : ∀ w, ι (ec w) = exp (ofCoordCLM bs w))
  (hO : ∀ p, adMatrix h𝔤 bs p * (adMatrix h𝔤 bs p)ᵀ = 1)
  {U₀ : Set (Fin m → ℝ)} {c : ℝ≥0∞}

include hι hinj hns h𝔤 hec hO in
/-- **The mass from the slices.** -/
theorem measure_univ_eq_wittenZeta_of_slices (hU₀ : IsOpen U₀) (hU₀0 : (0 : Fin m → ℝ) ∈ U₀)
    (hU₀i : Set.InjOn ec U₀) (himg : IsOpen (ec '' U₀)) (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (hμ : μ.restrict (ec '' U₀) = c • Measure.map ec ((volume.restrict U₀).withDensity
      fun w => ENNReal.ofReal (coordDensity bs w)))
    {g d : ℕ} (e : π ≃* SurfaceGroup g) (hg : 2 ≤ g) (hd : d = (2 * g - 2) * m)
    (ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
      @Measure (HomConj π G) (borel (HomConj π G)))
    (hνU : ν (HomConj.mk '' centralLocus π G)ᶜ = 0)
    (hW : ∀ (x₀ : Fin g × Fin 2 → G) (S : Slice x₀ ec U₀ ι (Fin d))
      (ε : (Fin m ⊕ Fin d) ⊕ Fin m ≃ (Fin g × Fin 2) × Fin m),
      (∀ u ∈ S.Bu, ∃ H : Matrix ((Fin g × Fin 2) × Fin m) (Fin d) ℝ,
        SymplecticVolume.coboundary₁ (fun j => adMatrix h𝔤 bs (S.τ u 0 j)) * H = 0 ∧
        (∀ i k, fderiv ℝ (fun u' => ι (S.τ u' 0 i)) u (Pi.single k 1) =
          ofCoordCLM bs (fun c => H (i, c) k) * ι (S.τ u 0 i)) ∧
        S.jac bs ε (0, u, 0) = Real.sqrt |(Hᵀ * SymplecticVolume.cupMatrix
          (fun j => adMatrix h𝔤 bs (S.τ u 0 j)) * H).det|) →
      ∀ W ⊆ S.Bu, MeasurableSet W →
        ν (toOrbit e ⁻¹' ((fun u => conjOrbit (S.τ u 0)) '' W)) =
          (ENNReal.ofReal ((2 * Real.pi) ^ d))⁻¹ *
            ∫⁻ u in W, ENNReal.ofReal (S.jac bs ε (0, u, 0))) :
    ν Set.univ = (Nat.card (Subgroup.center G) : ℝ≥0∞) * c⁻¹ ^ (2 * g - 2) *
      (ENNReal.ofReal ((2 * Real.pi) ^ d))⁻¹ * Representation.wittenZeta G (2 * g - 2) := by
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  borelize (ConjOrbits (Fin g × Fin 2) G)
  have he := (isClosedEmbedding_toOrbit (G := G) e).measurableEmbedding
  have : FiniteDimensional ℝ (Matrix n n ℂ) := Module.Finite.trans ℂ _
  obtain ⟨J, D, σ, hσ⟩ := exists_irrepSystem G
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  obtain ⟨χ, hχ, hcen⟩ := exists_centralApproxUnit μ
  set Z : ℝ := (Nat.card (Subgroup.center G) : ℝ) with hZ
  have hZ0 : 0 < Z := by
    have : Nonempty (Subgroup.center G) := ⟨1⟩
    rw [hZ]
    exact Nat.cast_pos.2 Nat.card_pos
  have hc' : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
  set K : ℝ := c.toReal ^ (2 * g) / (Z * c.toReal ^ 2) * (2 * Real.pi) ^ d with hK
  have hK0 : 0 < K := by positivity
  have key := mul_measure_univ_of_localLimit μ hι hinj hns e hg hσ hχ hcen (ENNReal.ofReal K) ν
    hνU fun φ hφ => ?_
  · have hsum : Summable fun j => (D j : ℝ) ^ 2 / (D j : ℝ) ^ (2 * g) := by
      refine (hσ.summable_inv_pow_degree hι hinj (s := 2 * g - 2) (by omega)).congr fun j => ?_
      have hj : (D j : ℝ) ≠ 0 := by exact_mod_cast ((hσ.irrep j).pos).ne'
      rw [show 2 * g = 2 * g - 2 + 2 by omega, pow_add, Nat.add_sub_cancel]
      field_simp
    have hz : Representation.wittenZeta G (2 * g - 2) =
        ENNReal.ofReal (∑' j, (D j : ℝ) ^ 2 / (D j : ℝ) ^ (2 * g)) := by
      rw [hσ.wittenZeta_eq_tsum, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum]
      refine tsum_congr fun j => ?_
      have hj : (0 : ℝ) < D j := by exact_mod_cast (hσ.irrep j).pos
      rw [show (D j : ℝ) ^ 2 / (D j : ℝ) ^ (2 * g) = ((D j : ℝ)⁻¹) ^ (2 * g - 2) by
        rw [show 2 * g = 2 * g - 2 + 2 by omega, pow_add, Nat.add_sub_cancel, inv_pow]
        field_simp,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hj, ENNReal.ofReal_natCast]
    have hconst : (Nat.card (Subgroup.center G) : ℝ≥0∞) * c⁻¹ ^ (2 * g - 2) *
        (ENNReal.ofReal ((2 * Real.pi) ^ d))⁻¹ = (ENNReal.ofReal K)⁻¹ := by
      have h2 : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
      rw [← ENNReal.ofReal_inv_of_pos hK0, ← ENNReal.ofReal_natCast, ← hZ,
        ← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_inv_of_pos hc',
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_inv_of_pos h2,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hK, show 2 * g = 2 * g - 2 + 2 by omega, pow_add, Nat.add_sub_cancel, inv_pow]
      field_simp
    rw [hconst, hz, ← key, ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hK0)
      ENNReal.ofReal_ne_top, one_mul]
  set x₀ := genTuple e φ
  let ε : (Fin m ⊕ Fin d) ⊕ Fin m ≃ (Fin g × Fin 2) × Fin m :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, hd]
      obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
      rw [show 2 * (k + 1) - 2 = 2 * k by omega]
      ring)
  obtain ⟨S, hS⟩ := exists_slice hι hinj h𝔤 bs hec hO ε x₀ (relator_genTuple e φ)
    ((mem_centralLocus_iff_genTuple e φ).1 hφ) hU₀ hU₀0 hU₀i
  refine ⟨conjOrbit '' S.orbitSet, isOpenMap_conjOrbit _ S.isOpen_orbitSet,
    ⟨x₀, S.mem_orbitSet, rfl⟩, S.isLocalLimit_orbitLaw μ hι hinj h𝔤 bs hec ε hU₀ hU₀i himg hc0 hc
      hμ ?_ (fun W hWS hWm => ?_) hχ hcen⟩
  · rw [Measure.smul_apply, smul_eq_mul, he.map_apply, ← range_toOrbit e,
      Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty, mul_zero]
  · rw [Measure.smul_apply, smul_eq_mul, he.map_apply,
      hW x₀ S ε (fun u hu => hS u hu) W hWS hWm, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul hK0.le, hK, hZ]
    congr 1
    field_simp

end Goldman
