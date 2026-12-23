import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.RingTheory.SmoothEtaleSection
import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.PointsInOpen
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ParameterConnection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.TransportedRestrictions

/-!
# The torsors of a bundle with connection at classical points of the de Rham space

Let `X` be a smooth separated curve in characteristic zero and `A` a bundle with connection on
`X_R` under `Spec H`.  At an algebra of finite type `B` with a point of `X` in its reduction a
lift of the point gives the inverse image of the bundle on `R ⊗ B`.  By the transport these are
functorial in the bundle and the point and give a functor to the locally trivial torsors over
`R ⊗ B`.

## Main definitions

* `LanglandsStatement.connectionTorsors`: the functor.

## Main results

* `HopfAlgebra.AffineTorsor.isLocallyTrivial_of_smooth`
* `LanglandsStatement.connectionTorsors_forget`: it lies over the tensor products.
* `LanglandsStatement.isTransported_connectionTorsors_map`: its maps are transports.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DeRhamCrystal
  SatakeTheory.RankOne.DeRhamCrystal
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open scoped TensorProduct

namespace SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

open SatakeTheory.RankOne _root_.HopfAlgebra

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]

/-- **A torsor under a smooth group is étale locally trivial.** -/
theorem isLocallyTrivial_of_smooth [Infinite k] [Algebra.Smooth k H] (U : AffineTorsor k H B) :
    U.IsLocallyTrivial := by
  have := U.isTorsor.faithfullyFlat
  have : Algebra.Smooth B U.A := U.isTorsor.smooth
  obtain ⟨S, _, _, hE, hF, ⟨x⟩⟩ := Algebra.Smooth.exists_etale_faithfullyFlat_algHom k (R := B)
    (A := U.A) PrimeSpectrum.comap_surjective_of_faithfullyFlat
  let _ : Algebra k S := ((algebraMap B S).comp (algebraMap k B)).toAlgebra
  have : IsScalarTower k B S := .of_algebraMap_eq fun _ ↦ rfl
  let f := IsScalarTower.toAlgHom k B S
  let e := U.baseChangeHom f
  obtain ⟨s, ⟨-, hs⟩, -⟩ := e.existsUnique_algHom (x.restrictScalars k) (AlgHom.id k S)
    fun b ↦ x.commutes b
  obtain ⟨φ, -⟩ := exists_hom_unit_of_section (U.baseChange f)
    { s with commutes' := fun b ↦ DFunLike.congr_fun hs b }
  exact ⟨S, inferInstance, inferInstance, f, RingHom.etale_algebraMap.mpr hE,
    RingHom.faithfullyFlat_algebraMap_iff.mpr hF, _, ⟨e⟩, ⟨φ⟩⟩

end SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

namespace SatakeTheory.RankOne.DeRhamCrystal

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {B B' R R' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- Close points of `X` give points with values in tensor products that are close over a change of
parameters. -/
theorem isParameterClose_lift_tensor {a : (Spec (.of B)).asOver (Spec (.of k)) ⟶ X}
    {a' : (Spec (.of B')).asOver (Spec (.of k)) ⟶ X} (β : B →ₐ[k] B') (γ : R →ₐ[k] R')
    (h : IsClose a' (algHomEquivSpec β ≫ a)) :
    IsParameterClose (R' ⊗[k] B')
      (lift (algHomEquivSpec Algebra.TensorProduct.includeRight ≫ a')
        (algHomEquivSpec Algebra.TensorProduct.includeLeft) ≫ X ◁ algHomEquivSpec γ)
      (algHomEquivSpec (Algebra.TensorProduct.map γ β) ≫
        lift (algHomEquivSpec Algebra.TensorProduct.includeRight ≫ a)
          (algHomEquivSpec Algebra.TensorProduct.includeLeft)) := by
  refine ⟨?_, ?_⟩
  · have h' := h.comp (Algebra.TensorProduct.includeRight : B' →ₐ[k] R' ⊗[k] B')
    simp only [Category.assoc, whiskerLeft_fst, lift_fst]
    rw [← algHomEquivSpec_comp_assoc, Algebra.TensorProduct.map_comp_includeRight,
      algHomEquivSpec_comp_assoc]
    exact h'
  · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp,
      Algebra.TensorProduct.map_comp_includeLeft]

end SatakeTheory.RankOne.DeRhamCrystal

namespace SatakeTheory.RankOne.LanglandsStatement

open SatakeTheory.RankOne

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))

omit [CharZero k] [Algebra.FiniteType k H] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    in
/-- The group is affine. -/
theorem isAffineHom_group : IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom :=
  inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k H))))

/-- The transport of a bundle with connection. -/
def connectionTransport :
    Transport A.toBunPoint.torsor.proj
      (fun T _ _ (a b : _ ⟶ X ⊗ parameters A.toBunPoint.algebra) => IsParameterClose T a b) :=
  have := isAffineHom_group (k := k) (H := H)
  (exists_parameterTransport A.connection).choose

omit [Algebra.FiniteType k H] in
/-- It extends the connection. -/
theorem extendsConnection_connectionTransport :
    (connectionTransport A).ExtendsConnection A.connection :=
  have := isAffineHom_group (k := k) (H := H)
  (exists_parameterTransport A.connection).choose_spec

variable (x : ReductionPoint X)

/-- A lift of a classical point. -/
def pointLift : parameters x.1.obj ⟶ X :=
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  (ReductionPoint.exists_lift x).choose

omit [CharZero k] in
/-- The lift restricts to the point. -/
theorem reductionInclusion_pointLift :
    ReductionPoint.reductionInclusion x.1.obj ≫ pointLift x = x.2 :=
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  (ReductionPoint.exists_lift x).choose_spec

variable (R : CommAlgCat.{u} k)

/-- The tensor product of the algebra of parameters and that of a point. -/
abbrev pointValues : CommAlgCat.{u} k :=
  CommAlgCat.of k (R ⊗[k] x.1.obj)

/-- The lift, with the parameters. -/
def parameterLift : (Spec (.of (R ⊗[k] x.1.obj))).asOver (Spec (.of k)) ⟶ X ⊗ parameters R :=
  lift (algHomEquivSpec Algebra.TensorProduct.includeRight ≫ pointLift x)
    (algHomEquivSpec Algebra.TensorProduct.includeLeft)

variable {A x} {R' : CommAlgCat.{u} k} {x' : ReductionPoint X}

omit [CharZero k] in
/-- Lifts of points connected by a map are close. -/
theorem isParameterClose_parameterLift (g : R ⟶ R') (f : x ⟶ x') :
    IsParameterClose (pointValues x' R')
      (parameterLift x' R' ≫ X ◁ (algSpec (CommRingCat.of k)).map g.op)
      (algHomEquivSpec (Algebra.TensorProduct.map g.hom f.1.hom.hom) ≫ parameterLift x R) := by
  have hf : IsClose (pointLift x')
      ((algSpec (CommRingCat.of k)).map f.1.hom.op ≫ pointLift x) := by
    refine (reductionInclusion_pointLift x').trans (f.2.symm.trans ?_)
    refine (congrArg (_ ≫ ·) (reductionInclusion_pointLift x).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pointLift x)
      (ReductionPoint.reductionInclusion_naturality f.1.hom)).trans (Category.assoc _ _ _))
  exact isParameterClose_lift_tensor f.1.hom.hom g.hom hf

variable (A x) in
/-- The inverse image of the bundle along the lift. -/
def pointRestriction :
    AffineRestriction A.toBunPoint.torsor (parameterLift x A.toBunPoint.algebra) :=
  (SchemeTorsor.exists_affineRestriction _ _).some

variable {A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

omit [Algebra.FiniteType k H] in
/-- A map of bundles and one of points give exactly one transported map. -/
theorem existsUnique_transported (m : A ⟶ A') (f : x ⟶ x') :
    ∃! φ : HopfAlgebra.AffineTorsor.Hom
        (Algebra.TensorProduct.map m.toBunHom.map.hom f.1.hom.hom)
        (pointRestriction A x).torsor (pointRestriction A' x').torsor,
      IsTransported (connectionTransport A) m.toBunHom.torsor (pointRestriction A x)
        (pointRestriction A' x') φ := by
  have hc := isParameterClose_parameterLift A.toBunPoint.algebra m.toBunHom.map f
  obtain ⟨φ, hφ⟩ := exists_isTransported
    (fun p a b h h' => have := isAffineHom_group (k := k) (H := H)
      Transport.map_act_parameter (extendsConnection_connectionTransport A) p a b h h')
    (pointRestriction A x) (pointRestriction A' x') hc
  exact ⟨φ, hφ, fun φ' hφ' => hφ'.unique hc hφ⟩

/-- The map of torsors. -/
def transportedMap (m : A ⟶ A') (f : x ⟶ x') :
    HopfAlgebra.AffineTorsor.Hom (Algebra.TensorProduct.map m.toBunHom.map.hom f.1.hom.hom)
      (pointRestriction A x).torsor (pointRestriction A' x').torsor :=
  (existsUnique_transported m f).exists.choose

omit [Algebra.FiniteType k H] in
/-- It is transported. -/
theorem isTransported_transportedMap (m : A ⟶ A') (f : x ⟶ x') :
    IsTransported (connectionTransport A) m.toBunHom.torsor (pointRestriction A x)
      (pointRestriction A' x') (transportedMap m f) :=
  (existsUnique_transported m f).exists.choose_spec

variable (k H X) [IsAlgClosed k] in
/-- **The torsors of the bundles with connection at the classical points.** -/
def connectionTorsors :
    LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) × ReductionPoint X ⥤
      LocallyTrivialTorsor k H where
  obj a :=
    ⟨pointValues a.2 a.1.toBunPoint.algebra, (pointRestriction a.1 a.2).torsor,
      have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero
      HopfAlgebra.AffineTorsor.isLocallyTrivial_of_smooth _⟩
  map {a b} f :=
    ⟨CommAlgCat.ofHom (Algebra.TensorProduct.map f.1.toBunHom.map.hom f.2.1.hom.hom),
      transportedMap f.1 f.2⟩
  map_id a := by
    let r := pointRestriction a.1 a.2
    have hψ : ∀ s, Algebra.TensorProduct.map (𝟙 a.1 : a.1 ⟶ a.1).toBunHom.map.hom
        (𝟙 a.2 : a.2 ⟶ a.2).1.hom.hom s = s := fun s =>
      DFunLike.congr_fun Algebra.TensorProduct.map_id s
    let φ := (HopfAlgebra.AffineTorsor.Hom.id r.torsor).comp
      (HopfAlgebra.AffineTorsor.Hom.id r.torsor) (fun s => hψ s)
    refine LocallyTrivialTorsor.Hom.ext (CommAlgCat.hom_ext (AlgHom.ext hψ)) ?_
    refine (congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom
      ((isTransported_transportedMap (𝟙 a.1) (𝟙 a.2)).unique
        (isParameterClose_parameterLift _ _ (𝟙 a.2))
        (isTransported_id r rfl hψ (φ := φ) (AlgHom.id_comp _)))).trans (AlgHom.id_comp _)
  map_comp {a b c} f g := by
    have := isAffineHom_group (k := k) (H := H)
    have hψ : ∀ s, Algebra.TensorProduct.map (f.1 ≫ g.1).toBunHom.map.hom
        (f.2 ≫ g.2).1.hom.hom s =
        Algebra.TensorProduct.map g.1.toBunHom.map.hom g.2.1.hom.hom
          (Algebra.TensorProduct.map f.1.toBunHom.map.hom f.2.1.hom.hom s) := fun s =>
      DFunLike.congr_fun (Algebra.TensorProduct.map_comp _ _ _ _) s
    refine LocallyTrivialTorsor.Hom.ext (CommAlgCat.hom_ext (AlgHom.ext hψ)) ?_
    exact congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom
      ((isTransported_transportedMap (f.1 ≫ g.1) (f.2 ≫ g.2)).unique
        (isParameterClose_parameterLift _ _ (f.2 ≫ g.2))
        ((isTransported_transportedMap f.1 f.2).comp
          (fun p c' h h' => Transport.map_mapOver_parameter (m := f.1.toBunHom.torsor)
            (extendsConnection_connectionTransport a.1)
            (extendsConnection_connectionTransport b.1) f.1.comm p c' h h')
          rfl hψ (isParameterClose_parameterLift _ _ f.2) (isParameterClose_parameterLift _ _ g.2)
          (isTransported_transportedMap g.1 g.2)))

variable [IsAlgClosed k]

/-- They lie over the tensor products. -/
theorem connectionTorsors_forget :
    connectionTorsors k H X ⋙ LocallyTrivialTorsor.forget k H =
      (LocalSystemPoint.toAlgebra X _).prod (ReductionPoint.forget X) ⋙
        MonoidalCategory.tensor (CommAlgCat.{u} k) :=
  rfl

/-- **Its maps are the transports.** -/
theorem isTransported_connectionTorsors_map {a b : LocalSystemPoint X
    ((Spec (.of H)).asOver (Spec (.of k))) × ReductionPoint X} (f : a ⟶ b) :
    IsTransported (connectionTransport a.1) f.1.toBunHom.torsor (pointRestriction a.1 a.2)
      (pointRestriction b.1 b.2) ((connectionTorsors k H X).map f).map :=
  isTransported_transportedMap f.1 f.2

end SatakeTheory.RankOne.LanglandsStatement

end
