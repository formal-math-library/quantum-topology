/-
Classifying maps of stabilised tangent bundles, and maps that represent the first Pontryagin class.
-/
import Canon.CobordismProgram.TangentialStructure
import Canon.Lemmas.Manifold.P1Lift.FrameDeterminant
import Canon.Manifold.P1Lift
import Canon.FurtherNotions.PontryaginClass

/-!
# The first Pontryagin class of the universal bundle and classifying maps

The space `BSO(3)` is the Grassmannian `TopCat.infiniteOrientedGrassmannian 3` of the oriented
three-dimensional subspaces of `ℝ^∞`, with its tautological bundle.

## Main definitions

* `Manifold.P1Fibre.RepresentsPontryagin ι p`: the map `p : BSO(3) → K(ℤ, 4)` represents the first
  Pontryagin class.
* `Manifold.P1Fibre.TangentClassifier o k`: the classifying maps of the oriented bundle `ℝᵏ ⊕ TM`.
* `Manifold.P1Fibre.TangentClassifier.lift`: a trivialisation of the complexified bundle as a map to
  the space of the oriented planes with a complex frame.
-/

open AlgebraicTopology Bundle CobordismProgram Module TopCat
open scoped Manifold

noncomputable section

namespace Manifold.P1Fibre

/-- The map `p` from `BSO(3)` to the space of the class `ι` **represents the first Pontryagin
class**: for every map `f` of a compact Hausdorff space to `BSO(3)`, the composite `p ∘ f` pulls `ι`
back to the first Pontryagin class of the bundle that `f` classifies. -/
def RepresentsPontryagin {K : Type} [TopologicalSpace K] (ι : singularCohomologyB ℤ K ℤ 4)
    (p : C(infiniteOrientedGrassmannian 3, K)) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
    (f : C(Y, infiniteOrientedGrassmannian 3)),
    ComparisonTheorems.FramingNumber.IsFirstPontryaginClass (EuclideanSpace ℝ (Fin 3))
      (TangentialFibre ((orientedGrassmannianCover 3).hom.comp f))
      (singularCohomologyB.map ℤ ℤ 4 (p.comp f) ι)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A **classifying map of the oriented bundle `ℝᵏ ⊕ TM`**, of rank three: a map from `M` to
`BSO(3)` with an isomorphism from `ℝᵏ ⊕ TM` to the pullback of the tautological bundle, which
respects the orientations. -/
structure TangentClassifier (o : Orientation I M) (k : ℕ) where
  /-- The map to the Grassmannian. -/
  toMap : C(M, infiniteOrientedGrassmannian 3)
  /-- The isomorphisms of the fibres. -/
  iso (x : M) : ((Fin k → ℝ) × TangentSpace I x) ≃ₗ[ℝ] subspace (toMap x)
  continuous_iso : Continuous fun q : (Fin k → ℝ) × TangentBundle I M =>
    (⟨toMap q.2.proj, iso q.2.proj (q.1, q.2.2)⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 3)) (TangentialFibre (orientedGrassmannianCover 3).hom))
  add_finrank : k + finrank ℝ E = 3
  orientation_iff (x : M) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    ∃ c : Basis (Fin 3) ℝ (subspace (toMap x)),
      (∀ j, c j = iso x (stabilizedFrame add_finrank b j)) ∧
        (c.orientation (M := subspace (toMap x)) = orientation (toMap x) ↔
          b.orientation = o.toFun x)

namespace TangentClassifier

variable {o : Orientation I M} {k : ℕ} (c : TangentClassifier o k)

/-- The map on the plane over a point has positive determinant on positive bases. -/
theorem det_mem (φ : P1Lift o k) (x : M) (b : Basis (Fin 3) ℝ (subspace (c.toMap x)))
    (hb : b.orientation (M := subspace (c.toMap x)) = orientation (c.toMap x)) :
    (Matrix.of fun i j => (φ.toFun x ∘ₗ (c.iso x).symm.toLinearMap) (b j) i) ∈
      positiveMatrices := by
  let v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := Module.finBasis ℝ E
  obtain ⟨a, ha, ho⟩ := c.orientation_iff x v
  obtain ⟨r, h0, hr, h⟩ := φ.det_sign x v
  obtain ⟨s, -, hs, h'⟩ := exists_det_of_basis (W := subspace (c.toMap x))
    (L := φ.toFun x ∘ₗ (c.iso x).symm.toLinearMap) (b := a) h0 (hr.trans ho.symm)
    (fun i j => by
      rw [ha, Matrix.of_apply, LinearMap.comp_apply]
      exact congrFun (congrArg _ ((c.iso x).symm_apply_apply _).symm) i) h (fun _ _ => rfl)
  exact ⟨s, hs.2 hb, h'⟩

/-- A trivialisation of the complexified bundle, as a family of planes with a complex frame. -/
def liftFun (φ : P1Lift o k) (x : M) : FramedPlane :=
  ⟨c.toMap x, φ.toFun x ∘ₗ (c.iso x).symm.toLinearMap, c.det_mem φ x⟩

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- The stabilized vectors of a frame of the tangent space that comes from a frame of the model. -/
theorem exists_stabilizedFrame_eq (h : k + finrank ℝ E = 3) (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (j : Fin 3) : ∃ (a : Fin k → ℝ) (v : E), ∀ (x : M) (A : E ≃ₗ[ℝ] TangentSpace I x),
      stabilizedFrame h (b.map A) j = (a, A v) := by
  unfold stabilizedFrame
  induction Fin.cast h.symm j using Fin.addCases with
  | left i => exact ⟨Pi.single i 1, 0, fun x A => by simp⟩
  | right i => exact ⟨0, b i, fun x A => by simp⟩

/-- The families of planes of a continuous family of trivialisations depend continuously on the
parameter and the point. -/
theorem continuous_liftFun_family {T : Type*} [TopologicalSpace T] {F : T → P1Lift o k}
    (hF : Continuous fun q : T × (Fin k → ℝ) × TangentBundle I M =>
      (F q.1).toFun q.2.2.proj (q.2.1, q.2.2.2)) :
    Continuous fun p : T × M => c.liftFun (F p.1) p.2 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  refine continuous_iff_continuousAt.2 fun ⟨τ₀, x₀⟩ => ?_
  obtain ⟨K, hK, hx₀⟩ := exists_compact_mem_nhds x₀
  obtain ⟨q, hq⟩ := Theta.exists_le_finiteCoordinates
    (hK.image ((orientedGrassmannianCover 3).hom.continuous.comp c.toMap.continuous))
  let e := trivializationAt E (TangentSpace I) x₀
  let U := interior K ∩ e.baseSet
  have hU : IsOpen U := isOpen_interior.inter e.open_baseSet
  have hxU : x₀ ∈ U :=
    ⟨mem_interior_iff_mem_nhds.2 hx₀, FiberBundle.mem_baseSet_trivializationAt' x₀⟩
  suffices h : ContinuousOn (fun p : T × M => c.liftFun (F p.1) p.2) (Set.univ ×ˢ U) from
    h.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ _, hxU⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  let A (p : ↥((Set.univ : Set T) ×ˢ U)) : E ≃ₗ[ℝ] TangentSpace I p.1.2 :=
    (e.continuousLinearEquivAt ℝ p.1.2 p.2.2.2).symm.toLinearEquiv
  have hv (j : Fin 3) : Continuous fun p : ↥((Set.univ : Set T) ×ˢ U) =>
      ((stabilizedFrame c.add_finrank ((Module.finBasis ℝ E).map (A p)) j).1,
        (⟨p.1.2, (stabilizedFrame c.add_finrank ((Module.finBasis ℝ E).map (A p)) j).2⟩ :
          TangentBundle I M)) := by
    obtain ⟨a, v, h⟩ := exists_stabilizedFrame_eq (I := I) (M := M) c.add_finrank
      (Module.finBasis ℝ E) j
    simp only [h]
    refine continuous_const.prodMk ?_
    have h1 : Continuous fun p : ↥((Set.univ : Set T) ×ˢ U) =>
        e.toOpenPartialHomeomorph.symm (p.1.2, v) :=
      e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const) fun p => by
          rw [e.target_eq]
          exact ⟨p.2.2.2, Set.mem_univ _⟩
    refine h1.congr fun p => ?_
    exact e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) p.1.2 p.2.2.2 v
  choose a ha _ using fun p : ↥((Set.univ : Set T) ×ˢ U) =>
    c.orientation_iff p.1.2 ((Module.finBasis ℝ E).map (A p))
  refine continuous_of_basis (q := q) a (fun p j m hm => ?_) (fun j m => ?_) fun j => ?_
  · obtain ⟨y, hy⟩ := hq _ ⟨p.1.2, interior_subset p.2.2.1, rfl⟩ (a p j).2
    refine (DFunLike.congr_fun hy m).symm.trans ?_
    rw [finiteCoordinates_apply, dif_neg (not_lt.2 hm)]
  · have h := (continuous_apply m).comp
      ((TangentialFibre.continuous_vec _).comp (c.continuous_iso.comp (hv j)))
    exact h.congr fun p =>
      congrArg (fun v : subspace (c.toMap p.1.2) => (v : ℕ →₀ ℝ) m) (ha p j).symm
  · have h := hF.comp ((continuous_fst.comp continuous_subtype_val).prodMk (hv j))
    exact h.congr fun p => congrArg ((F p.1.1).toFun p.1.2)
      ((LinearEquiv.eq_symm_apply (c.iso p.1.2)).2 (ha p j).symm)

theorem continuous_liftFun (φ : P1Lift o k) : Continuous (c.liftFun φ) :=
  (c.continuous_liftFun_family (T := Unit) (F := fun _ => φ)
    (φ.continuous_toFun.comp continuous_snd)).comp (Continuous.prodMk_right ())

/-- **A trivialisation of the complexified bundle as a lift of the classifying map** to the space of
the planes with a complex frame. -/
def lift (φ : P1Lift o k) : C(M, FramedPlane) :=
  ⟨c.liftFun φ, c.continuous_liftFun φ⟩

/-- The complex frame of the plane over a point is the trivialisation. -/
theorem map_lift (φ : P1Lift o k) (x : M) (v : (Fin k → ℝ) × TangentSpace I x) :
    (c.lift φ x).map (c.iso x v) = φ.toFun x v :=
  congrArg (φ.toFun x) ((c.iso x).symm_apply_apply v)

/-- The frames at a point agree exactly when the trivialisations do. -/
theorem lift_apply_eq_iff {φ ψ : P1Lift o k} {x : M} :
    c.lift φ x = c.lift ψ x ↔ φ.toFun x = ψ.toFun x := by
  refine ⟨fun h => LinearMap.ext fun v => ?_, fun h => FramedPlane.eq_iff.2 ⟨rfl, fun v hv _ => ?_⟩⟩
  · exact (c.map_lift φ x v).symm.trans
      (((FramedPlane.eq_iff.1 h).2 _ (c.iso x v).2 (c.iso x v).2).trans (c.map_lift ψ x v))
  · exact DFunLike.congr_fun h ((c.iso x).symm ⟨v, hv⟩)

end TangentClassifier

end Manifold.P1Fibre
