/-
The stabilisation map over the integers of the diagram of genus zero of the three-sphere.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport.Sanity
import Canon.FloerAnalysis.Naturality.Stabilisation.Sanity
import Canon.FloerAnalysis.Naturality.System.Sanity
import Canon.Lemmas.FloerApplications.ContactIndependence.CrossingCarrying
import Canon.Lemmas.FloerApplications.ContactIndependence.SignedStabilisation
import Canon.Lemmas.FloerTheory.StabilisationExample.Witnesses.Value
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.HeegaardFloer.GenusZeroVertex
import Canon.Lemmas.StatementNotions.SignedPerturbation.MatchedGenerators
import Canon.Models.FloerApplications.ContactIndependence.SphereStabilisation

/-!
# The stabilisation map of the three-sphere over the integers

The one tuple of the diagram of genus zero goes to the crossing of the torus.  Every system of
orientations of the torus is induced from every one of the point, and the matching of the two
generators is the stabilisation map.

## Main results

* `FurtherNotions.SphereStabilisation.isSignedStabilisationMap_matching`: the matching is the map.
* `FurtherNotions.SphereStabilisation.exists_equiv_isSignedStabilisationMap_iff`: it is an isomorphism,
  and the only map.
-/

open FloerAnalysis HeegaardFloer Set
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherNotions.SphereStabilisation

open FarFloer.ContactIndependence FloerTheory StabilisationExample

/-- For any systems of orientations at the diagrams of genus zero and one of the sphere the matching
of the tuple with the crossing is the stabilisation map. -/
theorem isSignedStabilisationMap_matching {f : Flavour} {s : baseSphere.SpinClass}
    {o : base.Orientations} {o' : stabilisedBase.Orientations}
    {m : base.integralHomology o basePath f (base.spinGenerators s) →ₗ[ℤ[X]]
      stabilisedBase.integralHomology o' StabilisedVertex.path f (stabilisedBase.spinGenerators s)}
    (hm : IsInducedBySignedRelation (StabilisationTests.datum.AppendsCrossing
      StabilisationTests.eighth (Homeomorph.refl AngleTorus)) 1 o o' f basePath
      StabilisedVertex.path (base.spinGenerators s) (stabilisedBase.spinGenerators s) m) :
    IsSignedStabilisationMap StabilisationTests.datum (StabilisationTests.eighth : ℝ)
      StabilisedVertex.path o o' m := by
  refine ⟨rfl, StabilisationTests.eighth.2,
    Homeomorph.refl AngleTorus, StabilisationTests.isPlacedBy_example,
    ⟨fun _ => StabilisedVertex.crossing,
      fun x _ => StabilisationTests.appendsCrossing_sphere StabilisationTests.eighth x,
      hasProductSigns_of_carriesOrientation ?_⟩, hm⟩
  have : Subsingleton (SymmetricProductSpace base.Surface (base.genus + 1 - 1)) :=
    SphereDiagram.subsingleton_symmetricProduct base.Surface
  have hI : ∀ (t : ℝ) (y : SymmetricProductSpace AngleTorus 1) (v : Fin 1 → ℂ),
      (show Fin 1 → ℂ from complexStructurePath (SymmetricProductSpace AngleTorus 1) t y v) =
        Complex.I • v := fun _ _ _ => rfl
  let : ChartedSpace (Fin 0 → ℂ) base.SymProduct :=
    (inferInstance : ChartedSpace (Fin (base.genus + 1 - 1) → ℂ) base.SymProduct)
  have : IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ base.SymProduct :=
    (inferInstance : IsManifold 𝓘(ℝ, Fin (base.genus + 1 - 1) → ℂ) ∞ base.SymProduct)
  let : ChartedSpace (Fin 1 → ℂ) stabilisedBase.SymProduct :=
    (inferInstance : ChartedSpace (Fin (stabilisedBase.genus + 1 - 1) → ℂ)
      stabilisedBase.SymProduct)
  have : IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ stabilisedBase.SymProduct :=
    (inferInstance : IsManifold 𝓘(ℝ, Fin (stabilisedBase.genus + 1 - 1) → ℂ) ∞
      stabilisedBase.SymProduct)
  have : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω stabilisedBase.SymProduct :=
    (inferInstance : IsManifold 𝓘(ℂ, Fin (stabilisedBase.genus + 1 - 1) → ℂ) ω
      stabilisedBase.SymProduct)
  exact carriesOrientation_crossing (X₀ := base.SymProduct)
    (X := stabilisedBase.SymProduct) o o' _ _
    StabilisationExample.isNearlySymmetric_baseInterp StabilisedVertex.isNearlySymmetricPathFor
    ComplexStructurePath.isAlmostComplexPath_smul_I hI _

/-- A stabilisation of the sphere from genus zero to genus one has one map at most. -/
theorem isSignedStabilisationMap_unique {f : Flavour} {s : baseSphere.SpinClass}
    {o : base.Orientations} {o' : stabilisedBase.Orientations}
    {m m' : base.integralHomology o basePath f (base.spinGenerators s) →ₗ[ℤ[X]]
      stabilisedBase.integralHomology o' StabilisedVertex.path f (stabilisedBase.spinGenerators s)}
    {K : StabilisationDatum base basePath} {ε : ℝ}
    (hm : IsSignedStabilisationMap K ε StabilisedVertex.path o o' m)
    (hm' : IsSignedStabilisationMap K ε StabilisedVertex.path o o' m') : m = m' := by
  obtain ⟨-, hε, h, hp, -, hi⟩ := hm
  obtain ⟨-, _, h', hp', -, hi'⟩ := hm'
  have happ : ∀ h, K.IsPlacedBy ⟨ε, hε⟩ stabilisedBase StabilisedVertex.path h →
      ∀ (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s),
        K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1 := by
    rintro h ⟨-, -, -, hl, hu, -⟩ x y
    obtain ⟨a, ha⟩ := hl.ge (mem_insert _ _)
    obtain ⟨b, hb⟩ := hu.ge (mem_insert _ _)
    have hc := K.inter_eq.ge (mem_singleton K.crossing)
    obtain ⟨p, hpx⟩ := SymmetricProductSpace.mk_surjective x.1.1
    rw [StabilisedVertex.coe_generator]
    refine ⟨p, (finSuccEquiv 0 : Fin 1 ≃ Option (Fin 0)), hpx, ?_⟩
    change SymmetricProductSpace.mk _ = SymmetricProductSpace.mk
      fun _ : Fin 1 => (StabilisationTests.datum.crossing : AngleTorus)
    refine congrArg SymmetricProductSpace.mk (funext fun j => ?_)
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact eq_of_mem_singleton (StabilisationTests.datum.inter_eq.le
      ⟨ha.ge ⟨_, hc.1, rfl⟩, hb.ge ⟨_, hc.2, rfl⟩⟩)
  have hr : (fun (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s) =>
      K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1) =
        fun x y => K.AppendsCrossing ⟨ε, hε⟩ h' x.1.1 y.1.1 :=
    funext₂ fun x y => propext (iff_of_true (happ h hp x y) (happ h' hp' x y))
  unfold IsInducedBySignedRelation at hi hi'
  rw [hr] at hi
  exact hi.unique hi'

/-- **The stabilisation map of the three-sphere** over the integers is one isomorphism, for every
flavour and all systems of orientations, and no other multiple of it is the same map. -/
theorem exists_equiv_isSignedStabilisationMap_iff (f : Flavour) (s : baseSphere.SpinClass)
    (o : base.Orientations) (o' : stabilisedBase.Orientations) :
    ∃ e : base.integralHomology o basePath f (base.spinGenerators s) ≃ₗ[ℤ[X]]
        stabilisedBase.integralHomology o' StabilisedVertex.path f
          (stabilisedBase.spinGenerators s),
      (∀ m, IsSignedStabilisationMap StabilisationTests.datum (StabilisationTests.eighth : ℝ)
        StabilisedVertex.path o o' m ↔ m = e.toLinearMap) ∧
        ∀ k : ℤ, k • e.toLinearMap = e.toLinearMap → k = 1 := by
  have hone := StabilisedVertex.subsingleton_spinGenerators s
  have hpoint := SphereDiagram.subsingleton_symmetricProduct base.Surface
  obtain ⟨⟨x₀⟩, ⟨y₀⟩⟩ := FloerTheory.StabilisationValue.nonempty_spinGenerators s
  have happ : ∀ (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s),
      StabilisationTests.datum.AppendsCrossing StabilisationTests.eighth
        (Homeomorph.refl AngleTorus) x.1.1 y.1.1 := fun x y => by
    rw [StabilisedVertex.coe_generator]
    exact StabilisationTests.appendsCrossing_sphere _ _
  have h0 : ∀ (x y : base.spinGenerators s) n,
      StatementNotions.discCount (X := baseSphere) base o basePath x.1 y.1 n = 0 :=
    fun _ _ n => ScalarMaps.count_eq_zero (S := base.Surface) _ _ _ _ _ _ _ n
  obtain ⟨e, he⟩ := StatementNotions.exists_equiv_isInducedBySignedRelation (X := baseSphere)
    (J := basePath) (J' := StabilisedVertex.path)
    (R := StabilisationTests.datum.AppendsCrossing StabilisationTests.eighth
      (Homeomorph.refl AngleTorus)) f
    ⟨fun _ : base.spinGenerators s => y₀, fun _ => x₀,
      fun _ => Subtype.ext (Subtype.ext (hpoint.elim _ _)), fun _ => hone.elim _ _⟩
    (fun x y => ⟨fun _ => hone.elim _ _, fun _ => happ x y⟩) o o'
    (fun _ _ n => ScalarMaps.count_eq_zero (S := base.Surface) _ _ _ _ _ _ _ n)
    fun x y n => count_stabilised_eq_zero x y _ n
  obtain ⟨j, hj⟩ : f.levels.Nonempty := by
    rcases f.levels_eq with h | h | h | h <;> rw [h]
    exacts [singleton_nonempty 0, nonempty_Ici, nonempty_Iio, univ_nonempty]
  refine ⟨e, fun m => ⟨fun h => isSignedStabilisationMap_unique h
    (isSignedStabilisationMap_matching he), fun h => h ▸ isSignedStabilisationMap_matching he⟩,
    fun k hk => ScalarMaps.smul_id_injective (L := f.levels)
      (c := fun x y : base.spinGenerators s =>
        StatementNotions.discCount (X := baseSphere) base o basePath x.1 y.1)
      (Finsupp.lhom_ext fun p c => by simp [levelDifferential, h0]) (x₀, ⟨j, hj⟩) ?_⟩
  refine LinearMap.ext fun v => e.injective ?_
  rw [one_smul]
  exact (map_zsmul e k v).trans (LinearMap.congr_fun hk v)

end FurtherNotions.SphereStabilisation

end
