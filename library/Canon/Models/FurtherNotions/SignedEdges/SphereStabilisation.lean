/-
The stabilisation of the three-sphere from genus zero to genus one over the integers.
-/
import Canon.FloerApplications.ContactIndependence.SignedStabilisation
import Canon.FloerAnalysis.Naturality.System.Sanity
import Canon.Lemmas.FloerApplications.ContactIndependence.CrossingCarrying
import Canon.Lemmas.FloerApplications.ContactIndependence.SignedStabilisation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.FurtherNotions.SignedEdges.StayingFamily
import Canon.Lemmas.StatementNotions.SignedPerturbation.MatchedGenerators
import Canon.Lemmas.StatementNotions.StepMap.PointDiagram
import Canon.Models.FloerApplications.ContactIndependence.SphereStabilisation

/-!
# The stabilisation of the three-sphere over the integers

The diagram of genus zero of the three-sphere has one generator, the empty tuple, and its
stabilisation, a torus with two circles, has one as well, the crossing of the circles.  Nothing is
counted on either side.  Every system of orientations of the torus is induced from every one of the
point, so the matching of the two generators is the stabilisation map, and with either sign it is a
map of the edge.

## Main results

* `FurtherNotions.SignedEdges.exists_equiv_isSignedStabilisationMap_iff`: the stabilisation map.
* `FurtherNotions.SignedEdges.exists_isSignedStabilisation_sphere`: the maps of the edge.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set
open FloerTheory.StabilisedVertexValues (vertex)
open FloerAnalysis.StabilisationExample (base basePath baseSphere stabilisedBase)
open StatementNotions (sphereVertex)
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherNotions.SignedEdges

/-- The crossing is appended to the empty tuple. -/
theorem appendsCrossing (x : base.Generator) (y : stabilisedBase.Generator) :
    StabilisationTests.datum.AppendsCrossing StabilisationTests.eighth (Homeomorph.refl AngleTorus)
      x.1 y.1 := by
  rw [StabilisedVertex.coe_generator]
  exact StabilisationTests.appendsCrossing_sphere _ _

/-- Every system of orientations of the torus is carried from every one of the point, with either
sign. -/
theorem carriesOrientation (o : base.Orientations) (o' : stabilisedBase.Orientations)
    (U : Set base.SymProduct) (F : base.SymProduct → stabilisedBase.SymProduct)
    (ε : base.Generator → ℤˣ) :
    CarriesOrientation U F (fun _ _ => complexStructure base.SymProduct)
      (fun _ => complexStructure stabilisedBase.SymProduct) o o' ε := by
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
  exact carriesOrientation_crossing (X₀ := base.SymProduct) (X := stabilisedBase.SymProduct)
    o o' _ _ StabilisationExample.isNearlySymmetric_baseInterp
    StabilisedVertex.isNearlySymmetricPathFor ComplexStructurePath.isAlmostComplexPath_smul_I hI ε

variable {f : Flavour} {s : baseSphere.SpinClass} {o : base.Orientations}
  {o' : stabilisedBase.Orientations}

/-- A stabilisation of the sphere from genus zero to genus one has one map at most. -/
theorem isSignedStabilisationMap_unique
    {m m' : base.integralHomology o basePath f (base.spinGenerators s) →ₗ[ℤ[X]]
      stabilisedBase.integralHomology o' StabilisedVertex.path f (stabilisedBase.spinGenerators s)}
    {K : StabilisationDatum base basePath} {η : ℝ}
    (hm : IsSignedStabilisationMap K η StabilisedVertex.path o o' m)
    (hm' : IsSignedStabilisationMap K η StabilisedVertex.path o o' m') : m = m' := by
  obtain ⟨-, hη, h, hp, -, hi⟩ := hm
  obtain ⟨-, _, h', hp', -, hi'⟩ := hm'
  have happ : ∀ h, K.IsPlacedBy ⟨η, hη⟩ stabilisedBase StabilisedVertex.path h →
      ∀ (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s),
        K.AppendsCrossing ⟨η, hη⟩ h x.1.1 y.1.1 := by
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
      K.AppendsCrossing ⟨η, hη⟩ h x.1.1 y.1.1) =
        fun x y => K.AppendsCrossing ⟨η, hη⟩ h' x.1.1 y.1.1 :=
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
  have h0 : ∀ (x y : base.spinGenerators s) n,
      StatementNotions.discCount (X := baseSphere) base o basePath x.1 y.1 n = 0 :=
    fun _ _ n => ScalarMaps.count_eq_zero (S := base.Surface) _ _ _ _ _ _ _ n
  obtain ⟨e, he⟩ := StatementNotions.exists_equiv_isInducedBySignedRelation (X := baseSphere)
    (J := basePath) (J' := StabilisedVertex.path)
    (R := StabilisationTests.datum.AppendsCrossing StabilisationTests.eighth
      (Homeomorph.refl AngleTorus)) f
    ⟨fun _ : base.spinGenerators s => y₀, fun _ => x₀,
      fun _ => Subtype.ext (Subtype.ext (hpoint.elim _ _)), fun _ => hone.elim _ _⟩
    (fun x y => ⟨fun _ => hone.elim _ _, fun _ => appendsCrossing x.1 y.1⟩) o o'
    (fun _ _ n => ScalarMaps.count_eq_zero (S := base.Surface) _ _ _ _ _ _ _ n)
    fun x y n => count_stabilised_eq_zero x y _ n
  have hst : IsSignedStabilisationMap StabilisationTests.datum (StabilisationTests.eighth : ℝ)
      StabilisedVertex.path o o' e.toLinearMap :=
    ⟨rfl, StabilisationTests.eighth.2, Homeomorph.refl AngleTorus,
      StabilisationTests.isPlacedBy_example, ⟨fun _ => StabilisedVertex.crossing,
        fun x _ => StabilisationTests.appendsCrossing_sphere StabilisationTests.eighth x,
        hasProductSigns_of_carriesOrientation (carriesOrientation o o' _ _ _)⟩, he⟩
  obtain ⟨j, hj⟩ : f.levels.Nonempty := by
    rcases f.levels_eq with h | h | h | h <;> rw [h]
    exacts [singleton_nonempty 0, nonempty_Ici, nonempty_Iio, univ_nonempty]
  refine ⟨e, fun m => ⟨fun h => isSignedStabilisationMap_unique h hst, fun h => h ▸ hst⟩,
    fun k hk => ScalarMaps.smul_id_injective (L := f.levels)
      (c := fun x y : base.spinGenerators s =>
        StatementNotions.discCount (X := baseSphere) base o basePath x.1 y.1)
      (Finsupp.lhom_ext fun p c => by simp [levelDifferential, h0]) (x₀, ⟨j, hj⟩) ?_⟩
  refine LinearMap.ext fun v => e.injective ?_
  rw [one_smul]
  exact (map_zsmul e k v).trans (LinearMap.congr_fun hk v)

/-- **The maps of the edge**: for all systems of orientations at the two ends and either sign `u`,
the matching of the tuple with the crossing times `u` is a map of the stabilisation and of its edge,
and it is not zero. -/
theorem exists_isSignedStabilisation_sphere (f : Flavour) (s : baseSphere.SpinClass) :
    ∃ (n n' : FloerVertex baseSphere f s) (μ : ElementaryMove n n')
      (K : StabilisationDatum n.diagram n.path) (η : Ioo (0 : ℝ) (1 / 4))
      (J' : n'.diagram.StructurePath) (h : K.ConnectedSum η ≃ₜ n'.diagram.Surface),
      n.diagram.genus = 0 ∧ n'.diagram.genus = 1 ∧ Nonempty n.diagram.Orientations ∧
      Nonempty n'.diagram.Orientations ∧
      ∀ (o : n.diagram.Orientations) (o' : n'.diagram.Orientations) (u : ℤˣ),
        ∃ m, IsInducedBySignedRelation (K.AppendsCrossing η h) (fun _ _ => u) o o' f n.path n'.path
            (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) m ∧
          IsSignedStabilisation K η J' o o' m ∧ IsSignedEdgeMap μ o o' m ∧ m ≠ 0 := by
  refine ⟨sphereVertex f s, vertex f s, .stabilisation (sphereVertex f s) (vertex f s)
      StabilisationTests.datum (sphereVertex Flavour.minus s).isAdmissible
      (StabilisationTests.isGeneralPosition_datum s) (1 / 8) StabilisedVertex.path
      (SystemSanity.isLongNeck_example s).1 (SystemSanity.isLongNeck_example s).2,
    StabilisationTests.datum, StabilisationTests.eighth, StabilisedVertex.path,
    Homeomorph.refl AngleTorus, rfl, rfl, AnalyticDiagram.nonempty_orientations _,
    AnalyticDiagram.nonempty_orientations _, fun o o' u => ?_⟩
  have hone := StabilisedVertex.subsingleton_spinGenerators s
  obtain ⟨⟨x₀⟩, ⟨y₀⟩⟩ := FloerTheory.StabilisationValue.nonempty_spinGenerators s
  obtain ⟨j, hj⟩ : f.levels.Nonempty := by
    rcases f.levels_eq with h | h | h | h <;> rw [h]
    exacts [singleton_nonempty 0, nonempty_Ici, nonempty_Iio, univ_nonempty]
  let _ : Fintype (stabilisedBase.spinGenerators s) := Fintype.ofSubsingleton y₀
  have hc : ∀ (x y : base.spinGenerators s) n,
      StatementNotions.discCount (X := baseSphere) base o basePath x.1 y.1 n = 0 :=
    fun _ _ n => ScalarMaps.count_eq_zero (S := base.Surface) _ _ _ _ _ _ _ n
  have hc' : ∀ (x y : stabilisedBase.spinGenerators s) n, StatementNotions.discCount
      (X := baseSphere) stabilisedBase o' StabilisedVertex.path x.1 y.1 n = 0 :=
    fun x y n => count_stabilised_eq_zero x.1 y.1 _ n
  obtain ⟨m, hm⟩ := exists_inducesOnHomology_signed (L := f.levels)
    (fun (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s) =>
      StabilisationTests.datum.AppendsCrossing StabilisationTests.eighth
        (Homeomorph.refl AngleTorus) x.1.1 y.1.1) (fun _ _ => u) hc hc'
  have hst : IsSignedStabilisation (n := sphereVertex f s) (n' := vertex f s)
      StabilisationTests.datum StabilisationTests.eighth StabilisedVertex.path o o' m :=
    ⟨StabilisationTests.eighth.2, Homeomorph.refl AngleTorus, o',
      fun _ => StabilisedVertex.crossing, fun _ => u, m, ((1 : ℤˣ) : ℤ) • LinearMap.id,
      (SystemSanity.isLongNeck_example s).1, StabilisationTests.isPlacedBy_example,
      fun x _ => StabilisationTests.appendsCrossing_sphere StabilisationTests.eighth x,
      carriesOrientation o o' _ _ _, hm,
      isSignedContinuation_smul_id (vertex f s).mem_generic o' f s 1,
      LinearMap.ext fun v => (one_smul ℤ (m v)).symm⟩
  refine ⟨m, hm, hst, hst, ne_zero_of_inducesOnHomology hc hc' hm (p := (x₀, ⟨j, hj⟩)) ?_⟩
  rw [levelMap_signedPointCoefficient_single, Fintype.sum_subsingleton _ y₀]
  rw [Finsupp.single_ne_zero, signedPointCoefficient, if_pos ⟨rfl, appendsCrossing x₀.1 y₀.1⟩]
  exact u.ne_zero

end FurtherNotions.SignedEdges

end
