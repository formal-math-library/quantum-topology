/-
The mass of a measure on conjugation orbits that is the local limit of the commutator law.
-/
import Canon.Lemmas.WittenVolume.Concentration
import Canon.Lemmas.WittenVolume.Invariant
import Canon.Lemmas.WittenVolume.MassFromLocalLimits
import Canon.Lemmas.WittenVolume.Relator

/-!
# The mass of a local limit of the commutator law

The tuples in `G ^ (2 g)`, weighted by an approximate unit at their product of commutators, give
measures on the space of conjugation orbits.  A measure on this space that lives on the orbits
with product `1`, is their local limit there away from a negligible set, and vanishes on this
set has the mass `∑ d ^ (2 - 2 g)` over the irreducible representations.

## Main statements

* `WittenVolume.measurePreserving_uncurryPairs`: the pairs and the tuple have the same law.
* `WittenVolume.measure_univ_eq_of_orbit_limits`: the mass.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace WittenVolume

variable {G : Type*} [Group G] {g : ℕ}

/-- A family of pairs as a family indexed by pairs. -/
def uncurryPairs (z : Fin g → G × G) (p : Fin g × Fin 2) : G :=
  ![(z p.1).1, (z p.1).2] p.2

/-- The product of commutators of a family of pairs. -/
theorem relator_uncurryPairs (z : Fin g → G × G) :
    relator (uncurryPairs z) g = commutatorMap g z := by
  rw [relator, List.take_of_length_le (by simp), commutatorMap]
  rfl

omit [Group G] in
/-- The law of a family of pairs is the law of the tuple. -/
theorem measurePreserving_uncurryPairs [MeasurableSpace G] (μ : Measure G) [SigmaFinite μ] :
    MeasurePreserving uncurryPairs (pairMeasure μ g)
      (Measure.pi fun _ : Fin g × Fin 2 => μ) := by
  have hm : Measurable (uncurryPairs : (Fin g → G × G) → Fin g × Fin 2 → G) := by
    refine measurable_pi_lambda _ fun p => ?_
    obtain ⟨j, k⟩ := p
    fin_cases k
    · exact measurable_fst.comp (measurable_pi_apply j)
    · exact measurable_snd.comp (measurable_pi_apply j)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : uncurryPairs ⁻¹' Set.univ.pi s =
      Set.univ.pi fun j : Fin g => s (j, 0) ×ˢ s (j, 1) := by
    ext z
    simp [uncurryPairs, Fin.forall_fin_two, Prod.forall]
  rw [this, pairMeasure, Measure.pi_pi, Fintype.prod_prod_type]
  simp [Measure.prod_prod]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The product of commutators of a tuple is continuous. -/
theorem continuous_relator (k : ℕ) : Continuous fun x : Fin g × Fin 2 → G => relator x k := by
  induction k with
  | zero => simpa [relator] using continuous_const
  | succ k ih =>
    by_cases hk : k < g
    · have := fun x : Fin g × Fin 2 → G => relator_succ x ⟨k, hk⟩
      simp only [this, handle]
      fun_prop
    · have : ∀ x : Fin g × Fin 2 → G, relator x (k + 1) = relator x k := fun x => by
        simp only [relator]
        rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
      simpa only [this] using ih

omit [IsTopologicalGroup G] in
/-- The orbit map is continuous. -/
theorem continuous_conjOrbit {I : Type*} :
    Continuous (conjOrbit : (I → G) → ConjOrbits I G) :=
  continuous_quotient_mk'

variable [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant]

/-- The tuples weighted by `χ` at their product of commutators, on the orbit space. -/
def orbitLaw [MeasurableSpace (ConjOrbits (Fin g × Fin 2) G)] (χ : G → ℝ) :
    Measure (ConjOrbits (Fin g × Fin 2) G) :=
  ((Measure.pi fun _ : Fin g × Fin 2 => μ).withDensity
    fun x => ENNReal.ofReal (χ (relator x g))).map conjOrbit

variable [MeasurableSpace (ConjOrbits (Fin g × Fin 2) G)]
  [BorelSpace (ConjOrbits (Fin g × Fin 2) G)]

omit [T2Space G] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  [BorelSpace (ConjOrbits (Fin g × Fin 2) G)] in
/-- The weighted law is finite. -/
theorem isFiniteMeasure_orbitLaw {χ : G → ℝ} (hχ : Continuous χ) :
    IsFiniteMeasure (orbitLaw (g := g) μ χ) := by
  have : IsFiniteMeasure ((Measure.pi fun _ : Fin g × Fin 2 => μ).withDensity
      fun x => ENNReal.ofReal (χ (relator x g))) :=
    isFiniteMeasure_withDensity_ofReal
      (((hχ.comp (continuous_relator g)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral)
  unfold orbitLaw
  infer_instance

omit [CompactSpace G] [T2Space G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] in
/-- The integral of a continuous function against the weighted law. -/
theorem integral_orbitLaw {χ : G → ℝ} (hχ : Continuous χ) (hχ0 : ∀ z, 0 ≤ χ z)
    (F : C(ConjOrbits (Fin g × Fin 2) G, ℝ)) :
    ∫ q, F q ∂orbitLaw μ χ =
      ∫ x, χ (relator x g) * F (conjOrbit x) ∂Measure.pi fun _ : Fin g × Fin 2 => μ := by
  have hm : Measurable fun x : Fin g × Fin 2 → G => ENNReal.ofReal (χ (relator x g)) :=
    (hχ.comp (continuous_relator g)).measurable.ennreal_ofReal
  rw [orbitLaw, integral_map (continuous_conjOrbit.measurable.aemeasurable)
    F.continuous.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hχ0 _)]

variable {m : Type*} [Fintype m] [DecidableEq m] (ι : G →* Matrix m m ℂ)

include μ ι in
/-- **The mass of the limit.**  A measure on the orbits that lives on those with product of
commutators `1` and on an open set `R`, which contains all of these orbits with first pair outside
a negligible closed invariant set `E`, and is there the local limit of the laws weighted by a
central approximate unit, has the mass `∑ d ^ (2 - 2 g)`. -/
theorem measure_univ_eq_of_orbit_limits (hι : Continuous ι) (hinj : Function.Injective ι)
    {J : Type*} {d : J → ℕ} {π : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) ℂ}
    (hπ : IsIrrepSystem π) (hsum : Summable fun j => ((d j : ℝ) ^ 2)⁻¹) (hg : 2 ≤ g)
    {χ : ℕ → G → ℝ} (hχ : IsApproxUnit atTop μ χ) (hcen : ∀ n a z, χ n (a * z * a⁻¹) = χ n z)
    {E : Set (G × G)} (hE : IsClosed E) (hnull : μ.prod μ E = 0)
    (hEinv : ∀ a : G, ∀ p ∈ E, (a * p.1 * a⁻¹, a * p.2 * a⁻¹) ∈ E)
    {R : Set (ConjOrbits (Fin g × Fin 2) G)} (hR : IsOpen R)
    (hER : ∀ x : Fin g × Fin 2 → G, relator x g = 1 →
      (x (⟨0, by omega⟩, 0), x (⟨0, by omega⟩, 1)) ∉ E → conjOrbit x ∈ R)
    {M : Measure (ConjOrbits (Fin g × Fin 2) G)} (hMR : M Rᶜ = 0)
    (hM : M (conjOrbit '' {x | relator x g = 1})ᶜ = 0)
    (hloc : ∀ x : Fin g × Fin 2 → G, relator x g = 1 → conjOrbit x ∈ R →
      ∃ O, IsOpen O ∧ conjOrbit x ∈ O ∧
        IsLocalLimit atTop (fun n => orbitLaw μ (χ n)) M O) :
    M Set.univ = ENNReal.ofReal (∑' j, (d j : ℝ) ^ 2 / (d j : ℝ) ^ (2 * g)) := by
  have := secondCountableTopology_conjOrbits (G := G) (Fin g × Fin 2)
  let _ := TopologicalSpace.metrizableSpaceMetric (ConjOrbits (Fin g × Fin 2) G)
  have := fun n => isFiniteMeasure_orbitLaw (g := g) μ (hχ.continuous n)
  set P : (Fin g × Fin 2 → G) → G × G := fun x => (x (⟨0, by omega⟩, 0), x (⟨0, by omega⟩, 1))
    with hPdef
  have hP : Continuous P := by fun_prop
  -- invariance of the first pair
  have hB : conjOrbit ⁻¹' (conjOrbit '' (P ⁻¹' E)) = P ⁻¹' E := by
    refine (Set.subset_preimage_image _ _).antisymm' ?_
    rintro x ⟨y, hy, hyx⟩
    obtain ⟨a, rfl⟩ := Quotient.exact hyx
    exact hEinv a _ hy
  have hint : ∀ n (F : C(ConjOrbits (Fin g × Fin 2) G, ℝ)), ∫ q, F q ∂orbitLaw μ (χ n) =
      ∫ z, χ n (commutatorMap g z) * F (conjOrbit (uncurryPairs z)) ∂pairMeasure μ g := by
    intro n F
    have hc := hχ.continuous n
    rw [integral_orbitLaw μ hc (hχ.nonneg n),
      ← (measurePreserving_uncurryPairs μ).map_eq, integral_map
      (measurePreserving_uncurryPairs μ).measurable.aemeasurable (by
        refine Continuous.aestronglyMeasurable ?_
        exact (hc.comp (continuous_relator g)).mul (F.continuous.comp continuous_conjOrbit))]
    simp only [relator_uncurryPairs]
  refine measure_univ_eq_of_local_limits (l := atTop) (ν := fun n => orbitLaw μ (χ n))
    (B := conjOrbit '' (P ⁻¹' E)) hR hMR ?_ ?_ ?_
  · have h := tendsto_integral_approxUnit_commutatorMap μ ι hι hinj hπ hsum hg hχ
    refine h.congr fun n => ?_
    simpa [measureReal_def] using (hint n (ContinuousMap.const _ (1 : ℝ))).symm
  · intro ε hε
    obtain ⟨φ, hφ0, hφ1, hφinv, hφE, hφlim⟩ := exists_invariant_weights μ hE hnull hEinv
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    obtain ⟨k, hk⟩ := (exists_forall_integral_weight_mul_le μ ι hι hinj hπ hsum
      (show 1 ≤ g' by omega) (φ := fun n p => φ n p) (fun n => (φ n).continuous)
      hφ0 hφ1 hφlim hε).exists
    obtain ⟨U, hU, hEU, hU1⟩ := hφE k
    let φ' : C(ConjOrbits (Fin (g' + 1) × Fin 2) G, ℝ) :=
      ⟨Quotient.lift (fun x => φ k (P x)) fun x y hxy => by
        obtain ⟨a, rfl⟩ := hxy
        exact (hφinv k a (P x)).symm,
      ((φ k).continuous.comp hP).quotient_lift _⟩
    refine ⟨φ', ?_, ?_, ⟨conjOrbit '' (P ⁻¹' U), isOpenMap_conjOrbit _ (hU.preimage hP),
      Set.image_mono (Set.preimage_mono hEU), ?_⟩, .of_forall fun n => ?_⟩
    · exact fun q => Quotient.inductionOn q fun x => hφ0 k _
    · exact fun q => Quotient.inductionOn q fun x => hφ1 k _
    · rintro _ ⟨x, hx, rfl⟩
      exact hU1 _ hx
    · rw [hint]
      refine le_of_eq_of_le (integral_congr_ae (.of_forall fun z => ?_))
        (hk (χ n) (hχ.continuous n) (hχ.nonneg n) (hχ.integral_eq_one n))
      exact mul_comm _ _
  · intro q hq
    induction q using Quotient.inductionOn with | _ x => ?_
    by_cases hx : relator x g = 1
    · refine hloc x hx ?_
      rcases hq with hq | hq
      · exact hq
      · exact hER x hx fun h => hq ⟨x, h, rfl⟩
    obtain ⟨U, hU, hUc, hUs⟩ := exists_mem_nhds_isClosed_subset
      (isOpen_compl_singleton.mem_nhds (Ne.symm hx : (1 : G) ≠ relator x g))
    refine ⟨conjOrbit '' {y | relator y g ∉ U}, isOpenMap_conjOrbit _
      (hUc.isOpen_compl.preimage (continuous_relator g)), ⟨x, fun h => hUs h rfl, rfl⟩,
      isLocalLimit_of_eventually_zero ?_ (measure_mono_null ?_ hM)⟩
    · filter_upwards [hχ.eventually_eq_zero U hU] with n hn
      have hO : IsOpen (conjOrbit '' {y : Fin g × Fin 2 → G | relator y g ∉ U}) :=
        isOpenMap_conjOrbit _ (hUc.isOpen_compl.preimage (continuous_relator g))
      rw [orbitLaw, Measure.map_apply continuous_conjOrbit.measurable hO.measurableSet,
        withDensity_apply _ (hO.preimage continuous_conjOrbit).measurableSet]
      refine setLIntegral_eq_zero (hO.preimage continuous_conjOrbit).measurableSet ?_
      rintro y ⟨w, hw, hwy⟩
      obtain ⟨a, rfl⟩ := Quotient.exact hwy
      simp only [relator_conj, hcen, hn _ hw, ENNReal.ofReal_zero, Pi.zero_apply]
    · rintro _ ⟨y, hy, rfl⟩ ⟨w, hw, hwy⟩
      obtain ⟨a, rfl⟩ := Quotient.exact hwy
      refine hy ?_
      rw [relator_conj, hw, mul_one, mul_inv_cancel]
      exact mem_of_mem_nhds hU

end WittenVolume
