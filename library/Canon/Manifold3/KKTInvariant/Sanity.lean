import Canon.Bordism.Empty
import Canon.Jacobi.Connected
import Canon.Lemmas.FurtherTheory.KKT.RotationNumber
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.PropagatorSeries
import Canon.Lemmas.Manifold.SignatureFormula.FramingNumber
import Canon.Lemmas.Manifold3.KKT.Assembly
import Canon.Lemmas.Manifold3.KKT.EndGerm
import Canon.Lemmas.Manifold3.KKT.Transport.Value
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Manifold.OrientedDiffeomorphic.Sanity
import Canon.Manifold3.KKTInvariant
import Canon.Manifold3.KKTInvariant.Witnesses.Choices
import Canon.Manifold3.KKTInvariant.Witnesses.ThreeSphere
import Canon.Manifold3.KKTInvariant.Witnesses.TurnedFraming
import Canon.Jacobi.ConfigurationSeries.Sanity
import Canon.Lemmas.Manifold.Pontryagin.FramingNumberIndependence

/-!
# Tests for the values of the configuration space invariant

* The series `framingAnomaly` of the faces of total collision, scaled to a framing of number four,
  is a framing anomaly (`isFramingAnomaly_framingAnomaly`), and with it the three-sphere has the
  value one (`isKKTValue_threeSphere`).  Its term of degree one is one twelfth of the theta graph,
  which is four times `r₁ = 1/24` in the unit `θ/2`, in which the invariant is a sixth of the
  integral (`exists_isKKTValue_one`).
* A value goes along diffeomorphisms that keep the orientation (`isKKTValue_of_diffeomorphic`),
  begins with the empty graph, and its logarithm is connected (`log_value_mem`).  The manifold
  without points has none, two is no value, and the series one is no anomaly.
* **The choices do not matter**, with no hypothesis: each point at infinity, framing and propagator
  of a rational homology sphere gives all values of the manifold, one for each Pontryagin number of
  the framing (`isKKTValue_iff_of_choice`), and each of the three-sphere gives the framing anomaly,
  as the logarithm of the series is a quarter of a number of the framing times it
  (`exists_log_eq_smul`).  A framing anomaly is the multiple of it by the quotient of two numbers of
  one framing (`exists_eq_smul_of_isFramingAnomaly`).
* **Uniqueness**, with no hypothesis: a framing has one Pontryagin number (`framingNumber_unique`),
  by Hirzebruch's formula `p₁ = 3 sign` for closed four-manifolds.  So there is one anomaly
  (`isFramingAnomaly_iff`), one vector for all framings of all manifolds (`log_sub_log`); the value
  is what all choices give (`isKKTValue_iff_forall_choices`), the only one (`isKKTValue_unique`);
  and without a correction there is none (`not_isKKTValue_uncorrected`).
-/

noncomputable section

namespace Manifold3.KKTInvariantSanity

open Jacobi
open Jacobi.ConfigurationSeriesSanity (component_one_framingAnomaly)
open KKT (framingAnomaly component_zero_framingAnomaly)
open scoped Manifold ContDiff

/-- The frames of the tangent spaces of a manifold. -/
abbrev Frames (M : BordismB.ClosedOrientedManifold 3) : Type :=
  (x : M.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x

/-- The forms of degree two on the pairs of points of a manifold. -/
abbrev PairForms (M : BordismB.ClosedOrientedManifold 3) : Type :=
  (q : M.carrier × M.carrier) → TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ

/-- **A framing that is standard at infinity has one Pontryagin number.** -/
theorem framingNumber_unique {M : BordismB.ClosedOrientedManifold 3}
    {e : EuclideanSpace ℝ (Fin 3) → M.carrier} {r : ℝ} {τ : Frames M} {p p' : ℝ}
    (hp : Manifold.IsAsymptoticFramingNumber M.orientation e r τ p)
    (hp' : Manifold.IsAsymptoticFramingNumber M.orientation e r τ p') : p = p' :=
  have : Nonempty M.carrier := ⟨e 0⟩
  Supplements.isAsymptoticFramingNumber_unique hp hp'

section Correction

variable {δ Z Z' : Space.Completed ℝ}

/-- The corrected series as a product: `Z` is multiplied by `exp (-(p/4) δ)`. -/
theorem correctedSeries_eq_mul
    (hδ : GradedCompletion.component (Space.degreePart ℝ) 0 δ = 0) (p : ℝ)
    (hZ : GradedCompletion.component (Space.degreePart ℝ) 0 Z = 1) :
    correctedSeries δ p Z = GradedCompletion.exp (-(p / 4) • δ) * Z :=
  KKT.correctedSeries_eq_mul p hδ hZ

/-- Property: as for a connected sum, the correction of a product of two series for the sum of two
Pontryagin numbers is the product of the corrections. -/
theorem correctedSeries_mul
    (hδ : GradedCompletion.component (Space.degreePart ℝ) 0 δ = 0) (p q : ℝ)
    (hZ : GradedCompletion.component (Space.degreePart ℝ) 0 Z = 1)
    (hZ' : GradedCompletion.component (Space.degreePart ℝ) 0 Z' = 1) :
    correctedSeries δ (p + q) (Z * Z') = correctedSeries δ p Z * correctedSeries δ q Z' := by
  have h : ∀ (p : ℝ) (Z : Space.Completed ℝ), GradedCompletion.component (Space.degreePart ℝ) 0
      (GradedCompletion.log Z - (p / 4) • δ) = 0 := fun p Z => by
    rw [map_sub, map_smul, hδ, smul_zero, GradedCompletion.component_zero_log, sub_zero]
  rw [correctedSeries, correctedSeries, correctedSeries,
    ← GradedCompletion.exp_add (h p Z) (h q Z') (Commute.all _ _),
    GradedCompletion.log_mul hZ hZ' (Commute.all _ _)]
  congr 1
  module

/-- Property: a framing of number zero needs no correction. -/
theorem correctedSeries_zero (δ : Space.Completed ℝ)
    (hZ : GradedCompletion.component (Space.degreePart ℝ) 0 Z = 1) :
    correctedSeries δ 0 Z = Z := by
  rw [correctedSeries, zero_div, zero_smul, sub_zero, GradedCompletion.exp_log hZ]

/-- Property: with `δ = 0` nothing is corrected. -/
theorem correctedSeries_zero_left (p : ℝ)
    (hZ : GradedCompletion.component (Space.degreePart ℝ) 0 Z = 1) :
    correctedSeries 0 p Z = Z := by
  rw [correctedSeries, smul_zero, sub_zero, GradedCompletion.exp_log hZ]

/-- Property: in degree one the correction takes `p/4` times the term of `δ` away. -/
theorem component_one_correctedSeries (δ : Space.Completed ℝ) (p : ℝ)
    (hZ : GradedCompletion.component (Space.degreePart ℝ) 0 Z = 1) :
    GradedCompletion.component (Space.degreePart ℝ) 1 (correctedSeries δ p Z) =
      GradedCompletion.component (Space.degreePart ℝ) 1 Z -
        (p / 4) • GradedCompletion.component (Space.degreePart ℝ) 1 δ := by
  rw [correctedSeries, GradedCompletion.component_one_exp, map_sub, map_smul,
    ← GradedCompletion.component_one_exp (GradedCompletion.log Z), GradedCompletion.exp_log hZ]

end Correction

section Values

variable {δ z : Space.Completed ℝ} {M N : BordismB.ClosedOrientedManifold 3}

/-- Property: a value begins with the empty graph. -/
theorem component_zero_value (h : IsKKTValue δ M z) :
    GradedCompletion.component (Space.degreePart ℝ) 0 z = 1 := by
  obtain ⟨-, -, e, r, τ, η, p, Z, -, -, -, rfl⟩ := h
  exact GradedCompletion.component_zero_exp _

/-- Property: the terms of the framing anomaly are sums of connected graphs. -/
theorem component_anomaly_mem (h : IsFramingAnomaly δ) (n : ℕ) :
    GradedCompletion.component (Space.degreePart ℝ) n δ ∈ connSubmodule ℝ Empty := by
  obtain ⟨M, -, e, r, τ, η, Z, -, -, hZ, rfl⟩ := h
  exact Vacuum.component_log_mem_connSubmodule hZ n

/-- Property: the terms of the logarithm of a value are sums of connected graphs. -/
theorem log_value_mem (h : IsKKTValue δ M z) (n : ℕ) :
    GradedCompletion.component (Space.degreePart ℝ) n (GradedCompletion.log z) ∈
      connSubmodule ℝ Empty := by
  obtain ⟨-, hδ, e, r, τ, η, p, Z, -, -, hZ, rfl⟩ := h
  rw [KKT.log_correctedSeries hδ.component_zero, map_sub, map_smul]
  exact Submodule.sub_mem _ (Vacuum.component_log_mem_connSubmodule hZ n)
    (Submodule.smul_mem _ _ (component_anomaly_mem hδ n))

/-- Non-example: the manifold without points has no value. -/
theorem not_isKKTValue_empty (δ z : Space.Completed ℝ) :
    ¬ IsKKTValue δ (BordismB.ClosedOrientedManifold.empty 3) z :=
  fun ⟨_, _, e, _⟩ => IsEmpty.false (e 0)

/-- Non-example: two is no value. -/
theorem not_isKKTValue_two (δ : Space.Completed ℝ) (M : BordismB.ClosedOrientedManifold 3) :
    ¬ IsKKTValue δ M 2 := fun h => by
  have h0 := component_zero_value h
  rw [show (2 : Space.Completed ℝ) = 1 + 1 from one_add_one_eq_two.symm, map_add,
    GradedCompletion.component_one, if_pos rfl] at h0
  exact Jacobi.ConfigurationSeriesSanity.one_ne_zero_space (add_eq_left.1 h0)

/-- Non-example: the series one has a term of degree zero and is no anomaly. -/
theorem not_isFramingAnomaly_one : ¬ IsFramingAnomaly 1 := fun h => by
  have h0 := h.component_zero
  rw [GradedCompletion.component_one, if_pos rfl] at h0
  exact Jacobi.ConfigurationSeriesSanity.one_ne_zero_space h0

/-- Property: a value of a manifold is a value of every manifold that is related to it by a
diffeomorphism that keeps the orientation. -/
theorem isKKTValue_of_diffeomorphic (h : IsKKTValue δ M z)
    (hMN : M.orientation.Diffeomorphic N.orientation) : IsKKTValue δ N z := by
  obtain ⟨hM, hδ, e, r, τ, η, p, Z, hη, hp, hZ, rfl⟩ := h
  obtain ⟨Φ, hΦ⟩ := hMN
  obtain ⟨h1, -, -, -, h5, h6⟩ := hM
  refine ⟨⟨h1, inferInstance, inferInstance, inferInstance,
      Φ.surjective.connectedSpace Φ.continuous, ?_⟩, hδ, Φ ∘ e, r,
    Manifold.mapFraming Φ (by simp) τ, Manifold.formImage Φ η, p, Z, hη.image Φ hΦ,
    (KKT.hasTransport M N Φ hΦ).1 e r τ p hp, (KKT.hasTransport M N Φ hΦ).2 η Z hZ, rfl⟩
  exact @Finite.of_equiv _ _ h6
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso (TopCat.isoOfHomeo (X := TopCat.of M.carrier)
        (Y := TopCat.of N.carrier) Φ.toHomeomorph)).toLinearEquiv.toEquiv

end Values

section ThreeSphere

open Manifold.PropagatorSanity Manifold.PropagatorWitnesses KKTInvariantWitnesses

attribute [local instance] Manifold.PropagatorWitnesses.chartedSpace
  Manifold.PropagatorWitnesses.isManifold

/-- The translations of `ℝ³ = S³ \ ∞` have Pontryagin number zero within every radius. -/
theorem framingNumber_translations {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Manifold.IsAsymptoticFramingNumber threeSphere.orientation end₃ s sphereFrame 0 := by
  obtain ⟨e₀, -, r₀, τ₀, -, h⟩ := Manifold.FramingNumberTest.exists_isAsymptoticFramingNumber_zero
  obtain ⟨p₀, hp₀⟩ := FurtherTheory.RotationNumber.exists_number_of_exists
    (h.1.of_eqOn h.1.1 (lt_min hs h.1.2.1) (min_le_right s r₀) fun _ _ => rfl) h
  exact (framingNumber_and_diffeomorphic (min_le_left _ _) hs1 hp₀).1

/-- Value: some framing of the three-sphere of number four has a propagator whose series has the
logarithm `framingAnomaly`, so that the correction takes it to one. -/
theorem exists_corrected_turned :
    ∃ τ η Z, Manifold.IsPropagator threeSphere.orientation end₃ (1 / 2) τ η ∧
      Manifold.IsAsymptoticFramingNumber threeSphere.orientation end₃ (1 / 2) τ 4 ∧
      Space.IsConfigurationSeries threeSphere.orientation η Z ∧
      GradedCompletion.log Z = framingAnomaly ∧ correctedSeries framingAnomaly 4 Z = 1 := by
  obtain ⟨τ, η, Z, hη, hZ, h, hp⟩ :=
    exists_turned (M := threeSphere) isPropagator_sphereForm series_sphereForm
  have hp₀ := hp 0 (framingNumber_translations one_half_pos one_half_lt_one.le)
  rw [zero_add] at hp₀
  rw [GradedCompletion.log_one, zero_add] at h
  exact ⟨τ, η, Z, hη, hp₀, hZ, h, by
    rw [correctedSeries, h, div_self four_ne_zero, one_smul, sub_self, GradedCompletion.exp_zero]⟩

/-- **Example**: the series of the faces of total collision is a framing anomaly. -/
theorem isFramingAnomaly_framingAnomaly : IsFramingAnomaly framingAnomaly := by
  obtain ⟨τ, η, Z, hη, hp, hZ, h, -⟩ := exists_corrected_turned
  exact ⟨threeSphere, diffeomorphic_threeSphere, end₃, 1 / 2, τ, η, Z, hη, hp, hZ, h.symm⟩

/-- **Example and value**: with the framing anomaly the three-sphere has the value one. -/
theorem isKKTValue_threeSphere : IsKKTValue framingAnomaly threeSphere 1 :=
  ⟨isRationalHomologySphere_threeSphere, isFramingAnomaly_framingAnomaly, end₃, 1, sphereFrame,
    sphereForm, 0, 1, isPropagator_sphereForm, framingNumber_translations one_pos le_rfl,
    series_sphereForm, (correctedSeries_zero _ (by rw [GradedCompletion.component_one,
      if_pos rfl])).symm⟩

/-- Example and value: with a correction that has one twelfth of the theta graph in degree one,
which is four times `r₁ = 1/24` in the unit `θ/2`, a three-sphere has the value one, and a series
with one twelfth of the theta graph, that of a framing of number four, is taken to one. -/
theorem exists_isKKTValue_one :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (δ : Space.Completed ℝ),
      M.orientation.Diffeomorphic (Manifold.sphereOrientation 3) ∧ IsKKTValue δ M 1 ∧
      GradedCompletion.component (Space.degreePart ℝ) 1 δ =
        (4 * (1 / 24) : ℝ) • (1 / 2 : ℝ) • Diagram.theta.cls ℝ ∧
      ∃ e r τ η Z, Manifold.IsPropagator M.orientation e r τ η ∧
        Manifold.IsAsymptoticFramingNumber M.orientation e r τ 4 ∧
        Space.IsConfigurationSeries M.orientation η Z ∧
        GradedCompletion.component (Space.degreePart ℝ) 1 Z = (1 / 12 : ℝ) • Diagram.theta.cls ℝ ∧
        correctedSeries δ 4 Z = 1 := by
  obtain ⟨τ, η, Z, hη, hp, hZ, hlog, h⟩ := exists_corrected_turned
  refine ⟨threeSphere, framingAnomaly, diffeomorphic_threeSphere, isKKTValue_threeSphere, ?_, end₃,
    1 / 2, τ, η, Z, hη, hp, hZ, ?_, h⟩
  · rw [component_one_framingAnomaly, smul_smul]
    norm_num
  · rw [← component_one_framingAnomaly, ← hlog,
      ← GradedCompletion.component_one_exp (GradedCompletion.log Z),
      GradedCompletion.exp_log (KKT.component_zero_series (M := threeSphere.carrier) hZ)]

/-- Example and non-example: some manifold has a value with an anomaly without a term of degree
zero, and none with the series one in its place. -/
theorem exists_isKKTValue_and_one :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (δ : Space.Completed ℝ),
      (∃ z, IsKKTValue δ M z) ∧ GradedCompletion.component (Space.degreePart ℝ) 0 δ = 0 ∧
        ∀ z, ¬ IsKKTValue 1 M z :=
  ⟨threeSphere, framingAnomaly, ⟨1, isKKTValue_threeSphere⟩, component_zero_framingAnomaly,
    fun _ h => not_isFramingAnomaly_one h.2.1⟩

/-- Example and property: some manifold has a value, and the logarithm of every value of it is a sum
of connected graphs. -/
theorem exists_isKKTValue_and_log_mem :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (δ : Space.Completed ℝ),
      (∃ z, IsKKTValue δ M z) ∧ ∀ z, IsKKTValue δ M z → ∀ n,
        GradedCompletion.component (Space.degreePart ℝ) n (GradedCompletion.log z) ∈
          connSubmodule ℝ Empty :=
  ⟨threeSphere, framingAnomaly, ⟨1, isKKTValue_threeSphere⟩, fun _ => log_value_mem⟩

/-- A series that corrects the series of every choice on the three-sphere to one is the framing
anomaly. -/
theorem isFramingAnomaly_of_forall_correctedSeries_eq_one {δ : Space.Completed ℝ}
    (hδ : GradedCompletion.component (Space.degreePart ℝ) 0 δ = 0)
    (h : ∀ e r τ η p Z, Manifold.IsPropagator threeSphere.orientation e r τ η →
      Manifold.IsAsymptoticFramingNumber threeSphere.orientation e r τ p →
      Space.IsConfigurationSeries threeSphere.orientation η Z → correctedSeries δ p Z = 1) :
    IsFramingAnomaly δ := by
  obtain ⟨τ, η, Z, hη, hp, hZ, -⟩ := exists_corrected_turned
  have h1 := congrArg GradedCompletion.log (h _ _ _ _ _ _ hη hp hZ)
  rw [KKT.log_correctedSeries hδ, GradedCompletion.log_one, div_self four_ne_zero, one_smul] at h1
  exact ⟨threeSphere, diffeomorphic_threeSphere, end₃, 1 / 2, τ, η, Z, hη, hp, hZ,
    (sub_eq_zero.1 h1).symm⟩

section Choices

/-- **Every framing of the three-sphere gives the anomaly**: the logarithm of the series of any
propagator is a quarter of a Pontryagin number of its framing times `framingAnomaly`. -/
theorem exists_log_eq_smul {M : BordismB.ClosedOrientedManifold 3}
    (hM : M.orientation.Diffeomorphic (Manifold.sphereOrientation 3))
    {e : EuclideanSpace ℝ (Fin 3) → M.carrier} {r : ℝ} {τ : Frames M} {η : PairForms M}
    {Z : Space.Completed ℝ} (hη : Manifold.IsPropagator M.orientation e r τ η)
    (hZ : Space.IsConfigurationSeries M.orientation η Z) :
    ∃ p, Manifold.IsAsymptoticFramingNumber M.orientation e r τ p ∧
      GradedCompletion.log Z = (p / 4) • framingAnomaly := by
  have hS := diffeomorphic_threeSphere.trans hM.symm
  obtain ⟨p, hp, h⟩ := exists_number_log_eq (M := threeSphere)
    (isKKTValue_of_diffeomorphic isKKTValue_threeSphere hS).1 hS isPropagator_sphereForm
    (framingNumber_translations one_pos le_rfl) series_sphereForm hη hZ
  exact ⟨p, hp, by rw [h, GradedCompletion.log_one, add_zero, sub_zero]⟩

/-- A framing anomaly is `framingAnomaly`, up to the quotient of two Pontryagin numbers of one
framing. -/
theorem exists_eq_smul_of_isFramingAnomaly {δ : Space.Completed ℝ} (h : IsFramingAnomaly δ) :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (e : EuclideanSpace ℝ (Fin 3) → M.carrier) (r : ℝ)
      (τ : Frames M) (p : ℝ), Manifold.IsAsymptoticFramingNumber M.orientation e r τ 4 ∧
        Manifold.IsAsymptoticFramingNumber M.orientation e r τ p ∧
        δ = (p / 4) • framingAnomaly := by
  obtain ⟨M, hM, e, r, τ, η, Z, hη, hp, hZ, rfl⟩ := h
  obtain ⟨p, hp', h⟩ := exists_log_eq_smul hM hη hZ
  exact ⟨M, e, r, τ, p, hp, hp', h⟩

/-- **Every choice gives the same values**: any point at infinity, framing and propagator of a
rational homology sphere give all its values, one for each Pontryagin number of the framing. -/
theorem isKKTValue_iff_of_choice {M : BordismB.ClosedOrientedManifold 3}
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    {e : EuclideanSpace ℝ (Fin 3) → M.carrier} {r : ℝ} {τ : Frames M} {η : PairForms M}
    {z Z : Space.Completed ℝ} (hη : Manifold.IsPropagator M.orientation e r τ η)
    (hZ : Space.IsConfigurationSeries M.orientation η Z) :
    IsKKTValue framingAnomaly M z ↔
      ∃ p, Manifold.IsAsymptoticFramingNumber M.orientation e r τ p ∧
        z = correctedSeries framingAnomaly p Z := by
  refine ⟨?_, fun ⟨p, hp, h⟩ =>
    ⟨hM, isFramingAnomaly_framingAnomaly, e, r, τ, η, p, Z, hη, hp, hZ, h⟩⟩
  rintro ⟨-, -, e', r', τ', η', p', Z', hη', hp', hZ', rfl⟩
  obtain ⟨p, hp, h⟩ :=
    exists_number_log_eq hM (KKT.diffeomorphic_refl M) hη' hp' hZ' hη hZ
  exact ⟨p, hp, KKT.correctedSeries_eq_of_log h⟩

end Choices

section Uniqueness

/-- **There is one framing anomaly**, whatever framing of the three-sphere with number four and
whatever propagator it is read off. -/
theorem isFramingAnomaly_iff {δ : Space.Completed ℝ} : IsFramingAnomaly δ ↔ δ = framingAnomaly := by
  refine ⟨fun h => ?_, fun h => h ▸ isFramingAnomaly_framingAnomaly⟩
  obtain ⟨M, e, r, τ, p, h4, hp, rfl⟩ := exists_eq_smul_of_isFramingAnomaly h
  rw [framingNumber_unique hp h4, div_self four_ne_zero, one_smul]

/-- The source's notion back: `z` is the value if some choice of point at infinity, framing,
Pontryagin number and propagator is admissible and all of them give `z`. -/
theorem isKKTValue_iff_forall_choices {δ z : Space.Completed ℝ}
    {M : BordismB.ClosedOrientedManifold 3} :
    IsKKTValue δ M z ↔ IsRationalHomologySphere (𝓡 3) M.carrier ∧ IsFramingAnomaly δ ∧
      (∃ e r p, ∃ (τ : Frames M) (η : PairForms M), Manifold.IsPropagator M.orientation e r τ η ∧
        Manifold.IsAsymptoticFramingNumber M.orientation e r τ p) ∧
      ∀ e r p Z (τ : Frames M) (η : PairForms M), Manifold.IsPropagator M.orientation e r τ η →
        Manifold.IsAsymptoticFramingNumber M.orientation e r τ p →
        Space.IsConfigurationSeries M.orientation η Z →
        GradedCompletion.exp (-(p / 4) • δ) * Z = z := by
  constructor
  · intro h
    obtain ⟨hM, hδ, e, r, τ, η, p, Z, hη, hp, hZ, -⟩ := id h
    refine ⟨hM, hδ, ⟨e, r, p, τ, η, hη, hp⟩, fun e' r' p' Z' τ' η' hη' hp' hZ' => ?_⟩
    rw [← correctedSeries_eq_mul hδ.component_zero p' (KKT.component_zero_series hZ')]
    obtain rfl := isFramingAnomaly_iff.1 hδ
    obtain ⟨q, hq, rfl⟩ := (isKKTValue_iff_of_choice hM hη' hZ').1 h
    rw [framingNumber_unique hp' hq]
  · rintro ⟨hM, hδ, ⟨e, r, p, τ, η, hη, hp⟩, h⟩
    obtain ⟨Z, hZ, -⟩ := Jacobi.PropagatorSeries.existsUnique_isConfigurationSeries hη
    exact ⟨hM, hδ, e, r, τ, η, p, Z, hη, hp, hZ, (h e r p Z τ η hη hp hZ).symm.trans
      (correctedSeries_eq_mul hδ.component_zero p (KKT.component_zero_series hZ)).symm⟩

/-- **One vector for all framings**: on every rational homology sphere a change of the point at
infinity, of the framing and of the propagator moves the logarithm of the series by a quarter of the
change of the Pontryagin number times the framing anomaly of the three-sphere. -/
theorem log_sub_log {δ : Space.Completed ℝ} (hδ : IsFramingAnomaly δ)
    {M : BordismB.ClosedOrientedManifold 3} (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    {e e' : EuclideanSpace ℝ (Fin 3) → M.carrier} {r r' p p' : ℝ} {τ τ' : Frames M}
    {η η' : PairForms M} {Z Z' : Space.Completed ℝ}
    (hη : Manifold.IsPropagator M.orientation e r τ η)
    (hη' : Manifold.IsPropagator M.orientation e' r' τ' η')
    (hp : Manifold.IsAsymptoticFramingNumber M.orientation e r τ p)
    (hp' : Manifold.IsAsymptoticFramingNumber M.orientation e' r' τ' p')
    (hZ : Space.IsConfigurationSeries M.orientation η Z)
    (hZ' : Space.IsConfigurationSeries M.orientation η' Z') :
    GradedCompletion.log Z' - GradedCompletion.log Z = ((p' - p) / 4) • δ := by
  obtain rfl := isFramingAnomaly_iff.1 hδ
  obtain ⟨q, hq, h⟩ := exists_number_log_eq hM (KKT.diffeomorphic_refl M) hη hp hZ hη' hZ'
  rw [framingNumber_unique hp' hq, h, add_sub_cancel_right]

/-- **A manifold has at most one value.** -/
theorem isKKTValue_unique {δ δ' z z' : Space.Completed ℝ} {M : BordismB.ClosedOrientedManifold 3}
    (h : IsKKTValue δ M z) (h' : IsKKTValue δ' M z') : z = z' := by
  obtain ⟨-, hδ', e, r, τ, η, p, Z, hη, hp, hZ, rfl⟩ := h'
  rw [correctedSeries_eq_mul hδ'.component_zero p (KKT.component_zero_series hZ),
    isFramingAnomaly_iff.1 hδ', ← isFramingAnomaly_iff.1 h.2.1]
  exact ((isKKTValue_iff_forall_choices.1 h).2.2.2 _ _ _ _ _ _ hη hp hZ).symm

/-- The three-sphere has the value one and no other, with the correction `framingAnomaly` alone. -/
theorem isKKTValue_threeSphere_iff {δ z : Space.Completed ℝ} :
    IsKKTValue δ threeSphere z ↔ δ = framingAnomaly ∧ z = 1 :=
  ⟨fun h => ⟨isFramingAnomaly_iff.1 h.2.1, isKKTValue_unique h isKKTValue_threeSphere⟩,
    fun ⟨hδ, hz⟩ => hδ ▸ hz ▸ isKKTValue_threeSphere⟩

/-- Non-example: without a correction no manifold has a value. -/
theorem not_isKKTValue_uncorrected (M : BordismB.ClosedOrientedManifold 3)
    (z : Space.Completed ℝ) : ¬ IsKKTValue 0 M z := fun h => by
  have h1 := component_one_framingAnomaly
  rw [← isFramingAnomaly_iff.1 h.2.1, map_zero] at h1
  exact smul_ne_zero (by norm_num) (cls_theta_ne_zero ℝ) h1.symm

/-- Value: in degree one a value is the term of the series of any choice less `p/48` theta
graphs. -/
theorem component_one_value {M : BordismB.ClosedOrientedManifold 3} {δ z : Space.Completed ℝ}
    (h : IsKKTValue δ M z) {e r τ η p Z} (hη : Manifold.IsPropagator M.orientation e r τ η)
    (hp : Manifold.IsAsymptoticFramingNumber M.orientation e r τ p)
    (hZ : Space.IsConfigurationSeries M.orientation η Z) :
    GradedCompletion.component (Space.degreePart ℝ) 1 z =
      GradedCompletion.component (Space.degreePart ℝ) 1 Z - (p / 48) • Diagram.theta.cls ℝ := by
  have h0 : GradedCompletion.component (Space.degreePart ℝ) 0 Z = 1 := KKT.component_zero_series hZ
  rw [← (isKKTValue_iff_forall_choices.1 h).2.2.2 _ _ _ _ _ _ hη hp hZ,
    ← correctedSeries_eq_mul h.2.1.component_zero p h0, component_one_correctedSeries _ p h0,
    isFramingAnomaly_iff.1 h.2.1, component_one_framingAnomaly, smul_smul]
  congr 2
  ring

end Uniqueness

end ThreeSphere

end Manifold3.KKTInvariantSanity

end
