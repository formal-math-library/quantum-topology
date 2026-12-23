/-
The odd tangent bundle of a manifold as a supermanifold.
-/
import Canon.Lemmas.Manifold.SuperPoint.OddTangentAlgebraChart
import Canon.Supergeometry.Supermanifold
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# The parity-reversed tangent bundle as a supermanifold

The functions on the odd tangent bundle over the open sets of a manifold, with the exterior
algebras of the cotangent spaces read in a fixed basis, form a supermanifold whose even and odd
dimensions are both the dimension of the manifold: in a chart they are the maps with smooth
coefficients into the exterior algebra of that basis.

## Main definitions

* `Supermanifold.OddTangent.flatSections I V`: the functions over `V`, in the basis.
* `Supermanifold.OddTangent.base I X`: the supermanifold.
-/

open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open Manifold.SuperPoint

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Supermanifold.OddTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X]

variable (E) in
/-- The coordinates of covectors in the dual of a fixed basis. -/
def modelCovector : Module.Dual ℝ E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  (Module.finBasis ℝ E).dualBasis.equivFun

variable (E) in
/-- The exterior algebra of the cotangent space in a fixed basis. -/
def modelExterior :
    CotangentExterior E ≃ₐ[ℝ] ExteriorAlgebra ℝ (Fin (Module.finrank ℝ E) → ℝ) :=
  AlgEquiv.ofAlgHom (ExteriorAlgebra.map (modelCovector E).toLinearMap)
    (ExteriorAlgebra.map (modelCovector E).symm.toLinearMap)
    (by rw [ExteriorAlgebra.map_comp_map, LinearEquiv.comp_symm, ExteriorAlgebra.map_id])
    (by rw [ExteriorAlgebra.map_comp_map, LinearEquiv.symm_comp, ExteriorAlgebra.map_id])

/-- The fixed basis respects the grade involution. -/
theorem modelExterior_involute (w : CotangentExterior E) :
    modelExterior E (CliffordAlgebra.involute w) = CliffordAlgebra.involute (modelExterior E w) :=
  (ExteriorAlgebra.involute_map _ w).symm

/-- The inverse of the fixed basis respects the grade involution. -/
theorem modelExterior_symm_involute (w : ExteriorAlgebra ℝ (Fin (Module.finrank ℝ E) → ℝ)) :
    (modelExterior E).symm (CliffordAlgebra.involute w) =
      CliffordAlgebra.involute ((modelExterior E).symm w) :=
  (ExteriorAlgebra.involute_map _ w).symm

/-- The functions on the odd tangent bundle over `V`, in the fixed basis. -/
def flatSections (V : Opens X) :
    Subalgebra ℝ (V → ExteriorAlgebra ℝ (Fin (Module.finrank ℝ E) → ℝ)) :=
  (oddTangentSections I V).comap (AlgHom.compLeft (modelExterior E).symm.toAlgHom V)

variable {I}

/-- A function in the fixed basis, with values in the cotangent exterior algebras. -/
def unflatten {V : Opens X} (a : flatSections I V) : oddTangentSections I V :=
  ⟨fun y => (modelExterior E).symm (a.1 y), a.2⟩

/-- A function with values in the cotangent exterior algebras, in the fixed basis. -/
def flatten {V : Opens X} (s : oddTangentSections I V) : flatSections I V :=
  ⟨fun y => modelExterior E (s.1 y), by
    show (fun y => (modelExterior E).symm (modelExterior E (s.1 y))) ∈ oddTangentSections I V
    simpa only [AlgEquiv.symm_apply_apply] using s.2⟩

/-- `Supermanifold.OddTangent.flatten` inverts `Supermanifold.OddTangent.unflatten`. -/
theorem flatten_unflatten {V : Opens X} (a : flatSections I V) : flatten (unflatten a) = a :=
  Subtype.ext (funext fun _ => AlgEquiv.apply_symm_apply _ _)

/-- `Supermanifold.OddTangent.unflatten` inverts `Supermanifold.OddTangent.flatten`. -/
theorem unflatten_flatten {V : Opens X} (s : oddTangentSections I V) :
    unflatten (flatten s) = s :=
  Subtype.ext (funext fun _ => AlgEquiv.symm_apply_apply _ _)

/-- The parity on the functions in the fixed basis. -/
def flatParity (V : Opens X) : flatSections I V →ₐ[ℝ] flatSections I V where
  toFun a := ⟨fun y => CliffordAlgebra.involute (a.1 y), by
    show (fun y => (modelExterior E).symm (CliffordAlgebra.involute (a.1 y))) ∈
      oddTangentSections I V
    simp only [modelExterior_symm_involute]
    exact (oddTangentParity V (unflatten a)).2⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  commutes' r := Subtype.ext (funext fun _ => AlgHom.commutes _ r)

/-- The parity is an involution. -/
theorem flatParity_flatParity (V : Opens X) (a : flatSections I V) :
    flatParity V (flatParity V a) = a :=
  Subtype.ext (funext fun _ => CliffordAlgebra.involute_involute _)

variable (I) in
/-- The supercommutative algebra of functions on the odd tangent bundle over `V`. -/
def functionsOn (V : Opens X) : SuperCommAlgebra.{u} where
  carrier := flatSections I V
  parity := AlgEquiv.ofBijective (flatParity V)
    (Function.Involutive.bijective (flatParity_flatParity V))
  parity_parity := flatParity_flatParity V
  even_comm a b h := Subtype.ext (funext fun y =>
    ((ExteriorAlgebra.commute_of_involute_eq_self (b.1 y)
      (congrFun (congrArg Subtype.val h) y)).eq).symm)
  odd_comm a b h := by
    refine Subtype.ext (funext fun y => ?_)
    have hy : CliffordAlgebra.involute (a.1 y) = -(a.1 y) := congrFun (congrArg Subtype.val h) y
    have key := ExteriorAlgebra.mul_eq_mul_involute_of_involute_eq_neg
      (CliffordAlgebra.involute (b.1 y)) hy
    rw [CliffordAlgebra.involute_involute] at key
    exact key.symm

/-- The restriction of functions. -/
def flatRestrict {U V : Opens X} (h : U ≤ V) :
    SuperCommAlgebra.Hom (functionsOn I V) (functionsOn I U) where
  toFun a := (⟨fun y => a.1 (Opens.inclusion h y), (oddTangentRestrict h (unflatten a)).2⟩ :
    flatSections I U)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_parity _ := rfl

variable [IsManifold I ∞ X] [I.Boundaryless] [T2Space X]

/-! ### The chart isomorphism -/

section Chart

variable (x : X)

/-- The domain of the chart at `x`, as an open set. -/
def chartDomain : Opens X := ⟨(extChartAt I x).source, isOpen_extChartAt_source x⟩

/-- The image of the chart at `x` in the Euclidean space of the same dimension. -/
def chartImage : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  ⟨(toEuclidean (E := E)).symm ⁻¹' (extChartAt I x).target,
    (isOpen_extChartAt_target x).preimage toEuclidean.symm.continuous⟩

omit [IsManifold I ∞ X] [T2Space X] in
/-- The Euclidean coordinates of a point of the chart's domain lie in the image of the chart. -/
theorem toEuclidean_mem_chartImage {y : X} (hy : y ∈ (extChartAt I x).source) :
    toEuclidean (extChartAt I x y) ∈ chartImage (I := I) x := by
  show toEuclidean.symm (toEuclidean (extChartAt I x y)) ∈ (extChartAt I x).target
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I x).map_source hy

/-- The point of the chart at `x` with given Euclidean coordinates. -/
def chartPoint (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : X :=
  (extChartAt I x).symm ((toEuclidean (E := E)).symm v)

omit [IsManifold I ∞ X] [I.Boundaryless] [T2Space X] in
/-- The point with the coordinates of a point of the domain is that point. -/
theorem chartPoint_toEuclidean {y : X} (hy : y ∈ (extChartAt I x).source) :
    chartPoint (I := I) x (toEuclidean (extChartAt I x y)) = y := by
  rw [chartPoint, ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I x).left_inv hy

omit [IsManifold I ∞ X] [T2Space X] in
/-- The coordinates of the point with given coordinates. -/
theorem toEuclidean_extChartAt_chartPoint {v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hv : v ∈ chartImage (I := I) x) :
    toEuclidean (extChartAt I x (chartPoint (I := I) x v)) = v := by
  rw [chartPoint, (extChartAt I x).right_inv hv, ContinuousLinearEquiv.apply_symm_apply]

/-- The chart at `x`, as a homeomorphism to an open subset of Euclidean space. -/
def chartHomeomorph : chartDomain (I := I) x ≃ₜ chartImage (I := I) x where
  toFun y := ⟨toEuclidean (extChartAt I x y.1), toEuclidean_mem_chartImage x y.2⟩
  invFun v := ⟨chartPoint (I := I) x v.1, (extChartAt I x).map_target v.2⟩
  left_inv y := Subtype.ext (chartPoint_toEuclidean x y.2)
  right_inv v := Subtype.ext (toEuclidean_extChartAt_chartPoint x v.2)
  continuous_toFun := (toEuclidean.continuous.comp
    ((continuousOn_extChartAt x).comp_continuous continuous_subtype_val fun y => y.2)).subtype_mk _
  continuous_invFun := ((continuousOn_extChartAt_symm x).comp_continuous
    ((toEuclidean (E := E)).symm.continuous.comp continuous_subtype_val) fun v => v.2).subtype_mk _

variable {x}

omit [IsManifold I ∞ X] [T2Space X] in
/-- The point of the manifold with given coordinates lies over the open set of coordinates. -/
theorem symm_mem_chartPreimage {V : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (h : V ≤ chartImage (I := I) x) (v : V) :
    (extChartAt I x).symm ((toEuclidean (E := E)).symm v.1) ∈
      Supermanifold.chartPreimage (chartHomeomorph (I := I) x) V := by
  refine ⟨(chartHomeomorph (I := I) x).symm ⟨v.1, h v.2⟩, ?_, rfl⟩
  show ((chartHomeomorph (I := I) x) ((chartHomeomorph (I := I) x).symm ⟨v.1, h v.2⟩)).1 ∈ V
  rw [Homeomorph.apply_symm_apply]
  exact v.2

omit [IsManifold I ∞ X] [T2Space X] in
/-- The open set over a set of coordinates is inside the domain of the chart. -/
theorem chartPreimage_subset (V : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :
    (Supermanifold.chartPreimage (chartHomeomorph (I := I) x) V : Set X) ⊆
      (extChartAt I x).source := by
  rintro y ⟨y', -, rfl⟩
  exact y'.2

omit [IsManifold I ∞ X] [T2Space X] in
/-- The coordinates of a point of the open set over a set of coordinates. -/
theorem toEuclidean_mem_of_mem_chartPreimage
    {V : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} {y : X}
    (hy : y ∈ Supermanifold.chartPreimage (chartHomeomorph (I := I) x) V) :
    toEuclidean (extChartAt I x y) ∈ V := by
  obtain ⟨y', hy', rfl⟩ := hy
  exact hy'

omit [IsManifold I ∞ X] [T2Space X] in
/-- The set of coordinates, in the model space, of the open set over `V`. -/
theorem coordinates_chartPreimage {V : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (h : V ≤ chartImage (I := I) x) :
    (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹'
      (Supermanifold.chartPreimage (chartHomeomorph (I := I) x) V : Set X) =
        toEuclidean ⁻¹' (V : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    have := toEuclidean_mem_of_mem_chartPreimage hz'
    rwa [(extChartAt I x).right_inv hz] at this
  · intro hz
    have h1 : z ∈ (extChartAt I x).target := by
      have := h hz
      change (toEuclidean (E := E)).symm (toEuclidean z) ∈ (extChartAt I x).target at this
      rwa [ContinuousLinearEquiv.symm_apply_apply] at this
    refine ⟨h1, ?_⟩
    have := symm_mem_chartPreimage h ⟨_, hz⟩
    rwa [ContinuousLinearEquiv.symm_apply_apply] at this

/-- A function on the odd tangent bundle, read in the chart as a map on a set of coordinates. -/
def chartValue {V : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (h : V ≤ chartImage (I := I) x) :
    flatSections I (Supermanifold.chartPreimage (chartHomeomorph (I := I) x) V) →ₐ[ℝ]
      (V → ExteriorAlgebra ℝ (Fin (Module.finrank ℝ E) → ℝ)) where
  toFun a v := modelExterior E
    (ExteriorAlgebra.map
      (pullCovector I x ((extChartAt I x).symm ((toEuclidean (E := E)).symm v.1)))
      ((unflatten a).1 ⟨_, symm_mem_chartPreimage h v⟩))
  map_one' := funext fun _ => by simp [unflatten]
  map_mul' a b := funext fun _ => by simp [unflatten]
  map_zero' := funext fun _ => by simp [unflatten]
  map_add' a b := funext fun _ => by simp [unflatten]
  commutes' r := funext fun _ => by simp [unflatten]

/-- A map on coordinates with smooth components is smooth as a map on the open set. -/
theorem contMDiff_restrict_of_contDiffOn {p : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (V : Set (EuclideanSpace ℝ (Fin p)))) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ) ∞ fun v : V => f v.1 := fun v =>
  contMDiffAt_subtype_iff.2 ((hf.contDiffAt (V.isOpen.mem_nhds v.2)).contMDiffAt)

/-- A smooth function on an open set extends to a function smooth on it. -/
theorem contDiffOn_extend_of_contMDiff {p : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
    {f : V → ℝ} (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (Function.extend Subtype.val f 0) (V : Set (EuclideanSpace ℝ (Fin p))) := by
  intro v hv
  have h := hf ⟨v, hv⟩
  have he : f = fun w : V => Function.extend Subtype.val f 0 w.1 :=
    funext fun w => (Subtype.val_injective.extend_apply f 0 w).symm
  rw [he] at h
  exact (contMDiffAt_subtype_iff.1 h).contDiffAt.contDiffWithinAt

/-- In a chart the functions on the odd tangent bundle have smooth coefficients. -/
theorem chartValue_mem {V : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (h : V ≤ chartImage (I := I) x)
    (a : flatSections I (Supermanifold.chartPreimage (chartHomeomorph (I := I) x) V)) :
    chartValue h a ∈ Supermanifold.grassmannFunctions (Module.finrank ℝ E)
      (Module.finrank ℝ E) V := by
  intro s
  have hF := (mem_oddTangentSections_iff_chart x (chartPreimage_subset V) _).1 (unflatten a).2
    (((Supermanifold.grassmannBasis _).coord s).comp (modelExterior E).toLinearMap)
  rw [coordinates_chartPreimage h] at hF
  have h2 := hF.comp toEuclidean.symm.contDiff.contDiffOn (s := (V : Set _)) fun v hv => by
    show toEuclidean (toEuclidean.symm v) ∈ V
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  refine (contMDiff_restrict_of_contDiffOn h2).congr fun v => ?_
  simp only [Function.comp_apply, chartAlgHom_apply]
  rw [show Function.extend Subtype.val (unflatten a).1 0
      ((extChartAt I x).symm ((toEuclidean (E := E)).symm v.1)) =
      (unflatten a).1 ⟨_, symm_mem_chartPreimage h v⟩
    from Subtype.val_injective.extend_apply _ _ ⟨_, symm_mem_chartPreimage h v⟩]
  rfl

omit [T2Space X] in
/-- Reading in a chart is injective. -/
theorem chartValue_injective {V : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (h : V ≤ chartImage (I := I) x) : Function.Injective (chartValue (I := I) h) := by
  intro a b hab
  rw [← flatten_unflatten a, ← flatten_unflatten b]
  refine congrArg flatten (Subtype.ext (funext fun y => ?_))
  have hy : y.1 ∈ (extChartAt I x).source := chartPreimage_subset V y.2
  have hv := toEuclidean_mem_of_mem_chartPreimage y.2
  have key := congrFun hab ⟨_, hv⟩
  have hpt : (⟨(extChartAt I x).symm (toEuclidean.symm (toEuclidean (extChartAt I x y.1))),
      symm_mem_chartPreimage h ⟨_, hv⟩⟩ :
        Supermanifold.chartPreimage (chartHomeomorph (I := I) x) V) = y :=
    Subtype.ext (chartPoint_toEuclidean x hy)
  have key' := (modelExterior E).injective key
  rw [hpt] at key'
  rw [show (extChartAt I x).symm (toEuclidean.symm (toEuclidean (extChartAt I x y.1))) = y.1 from
    congrArg Subtype.val hpt] at key'
  have := congrArg (ExteriorAlgebra.map (tangentCoordChange I y.1 x y.1).toLinearMap.dualMap) key'
  rwa [map_pullCovector_leftInverse hy, map_pullCovector_leftInverse hy] at this

/-- Every map with smooth coefficients is a function on the odd tangent bundle read in the
chart. -/
theorem exists_chartValue_eq {V : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (h : V ≤ chartImage (I := I) x)
    (g : Supermanifold.grassmannFunctions (Module.finrank ℝ E) (Module.finrank ℝ E) V) :
    ∃ a, chartValue (I := I) h a = g.1 := by
  set B := Supermanifold.grassmannBasis (Module.finrank ℝ E)
  set c : Finset (Fin (Module.finrank ℝ E)) → E → ℝ := fun s =>
    Function.extend Subtype.val (fun v : V => B.repr (g.1 v) s) 0 ∘ toEuclidean
  set F : E → CotangentExterior E := fun z => ∑ s, c s z • (modelExterior E).symm (B s)
  have hF : F ∈ coefficientSmoothOn (CotangentExterior E) ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹'
        (Supermanifold.chartPreimage (chartHomeomorph (I := I) x) V : Set X)) := by
    rw [coordinates_chartPreimage h]
    intro φ
    simp only [F, map_sum, map_smul, smul_eq_mul]
    exact ContDiffOn.sum fun s _ => ((contDiffOn_extend_of_contMDiff (g.2 s)).comp
      toEuclidean.contDiff.contDiffOn fun z hz => hz).mul contDiffOn_const
  obtain ⟨t, ht, -⟩ := existsUnique_oddTangentSection_chart x (chartPreimage_subset V) hF
  refine ⟨flatten t, funext fun v => ?_⟩
  show modelExterior E (ExteriorAlgebra.map _ ((unflatten (flatten t)).1 _)) = _
  rw [unflatten_flatten, ht ⟨_, symm_mem_chartPreimage h v⟩]
  have hz : (extChartAt I x) ((extChartAt I x).symm ((toEuclidean (E := E)).symm v.1)) =
      (toEuclidean (E := E)).symm v.1 :=
    (extChartAt I x).right_inv (h v.2)
  simp only [hz, F, c, map_sum, map_smul, AlgEquiv.apply_symm_apply, Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply, Subtype.val_injective.extend_apply]
  exact B.sum_repr (g.1 v)

/-- The functions over a set of coordinates are the maps with smooth coefficients. -/
def chartEquiv {V : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (h : V ≤ chartImage (I := I) x) :
    functionsOn I (Supermanifold.chartPreimage (chartHomeomorph (I := I) x) V) ≃ₐ[ℝ]
      Supermanifold.grassmannFunctions (Module.finrank ℝ E) (Module.finrank ℝ E) V :=
  AlgEquiv.ofBijective ((chartValue h).codRestrict _ (chartValue_mem h))
    ⟨fun _ _ hab => chartValue_injective h (congrArg Subtype.val hab), fun g => by
      obtain ⟨a, ha⟩ := exists_chartValue_eq h g
      exact ⟨a, Subtype.ext ha⟩⟩

end Chart

variable (I) (X) in
/-- **The supermanifold `ΠTX`**, with the functions on the odd tangent bundle over the open
sets of the manifold. -/
def base [SecondCountableTopology X] : Supermanifold.{u} where
  space := X
  evenDim := Module.finrank ℝ E
  oddDim := Module.finrank ℝ E
  functions := functionsOn I
  constants := Algebra.ofId ℝ _
  restrict := flatRestrict
  restrict_refl _ _ := rfl
  restrict_restrict _ _ _ := rfl
  glue {ι} U s hs := by
    obtain ⟨t, ht, huniq⟩ := oddTangentSections_glue (I := I) U (le_iSup U)
      (fun x hx => Opens.mem_iSup.1 hx) (fun i => unflatten (s i))
      (fun i j => congrArg unflatten (hs i j))
    refine ⟨flatten t, fun i => ?_, fun b hb => ?_⟩
    · exact (congrArg flatten (ht i)).trans (flatten_unflatten (s i))
    · refine (flatten_unflatten b).symm.trans (congrArg flatten (huniq _ fun i => ?_))
      exact congrArg unflatten (hb i)
  locallyTrivial x := ⟨chartDomain (I := I) x, chartImage (I := I) x, chartHomeomorph x,
    mem_extChartAt_source x, fun V h => (chartEquiv h).toRingEquiv,
    fun V h c => (congrArg (chartEquiv h) (AlgHom.commutes _ c)).trans ((chartEquiv h).commutes c),
    fun V h a => funext fun v => by
      show modelExterior E (ExteriorAlgebra.map _
          ((modelExterior E).symm (CliffordAlgebra.involute (a.1 _)))) =
        CliffordAlgebra.involute (modelExterior E (ExteriorAlgebra.map _
          ((modelExterior E).symm (a.1 _))))
      rw [modelExterior_symm_involute, ← ExteriorAlgebra.involute_map, modelExterior_involute],
    fun V V' h h' a v => rfl⟩

end Supermanifold.OddTangent
