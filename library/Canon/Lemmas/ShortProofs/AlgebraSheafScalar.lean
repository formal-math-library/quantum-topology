/-
Matrices over the structure sheaf of a scheme that are scalar at a point.
-/
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The matrices that are scalar at a point

The two by two matrices over the structure sheaf whose germ at a point `p` is scalar are a sheaf of
algebras.  Away from `p` its sections are all matrices; where functions are determined by their germ
at `p` they are the scalar ones.

## Main definitions and results

* `ShortProofs.AlgebraSheafScalar.scalarAt p`: the sheaf, receiving `O_X` by `scalarAtMap p`.
* `ShortProofs.AlgebraSheafScalar.isAzumaya_of_notMem`,
  `ShortProofs.AlgebraSheafScalar.isAzumaya_of_injective`: its sections are Azumaya in both cases.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace ShortProofs.AlgebraSheafScalar

variable {X : Scheme.{u}} (p : X)

/-- The matrices over `U` whose germ at `p` is scalar. -/
def scalarSections (U : X.Opens) : Subring (Matrix (Fin 2) (Fin 2) Γ(X, U)) :=
  ⨅ h : p ∈ U, (Matrix.scalar (Fin 2)).range.comap (X.presheaf.germ U p h).hom.mapMatrix

variable {p} in
/-- A matrix is such a section when its germ at `p` is scalar. -/
theorem mem_scalarSections {U : X.Opens} {m : Matrix (Fin 2) (Fin 2) Γ(X, U)} :
    m ∈ scalarSections p U ↔ ∀ h : p ∈ U, ∃ c : X.presheaf.stalk p,
      Matrix.scalar (Fin 2) c = m.map (X.presheaf.germ U p h) := by
  simp only [scalarSections, Subring.mem_iInf, Subring.mem_comap, RingHom.mem_range]
  rfl

/-- The presheaf of the matrices whose germ at `p` is scalar. -/
def presheaf : TopCat.Presheaf RingCat.{u} X.toTopCat where
  obj U := RingCat.of (scalarSections p U.unop)
  map {U V} f := RingCat.ofHom
    (((X.presheaf.map f).hom.mapMatrix.comp (scalarSections p U.unop).subtype).codRestrict
      (scalarSections p V.unop) fun m => mem_scalarSections.2 fun h => by
        obtain ⟨c, hc⟩ := mem_scalarSections.1 m.2 (f.unop.le h)
        exact ⟨c, hc.trans (Matrix.ext fun i j =>
          (X.presheaf.germ_res_apply f.unop p h (m.1 i j)).symm)⟩)
  map_id U := by
    ext1
    exact RingHom.ext fun m => Subtype.ext (Matrix.ext fun i j => by simp)
  map_comp f g := by
    ext1
    exact RingHom.ext fun m => Subtype.ext (Matrix.ext fun i j => by simp)

/-- Such matrices glue. -/
theorem isSheaf_presheaf : (presheaf p).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro κ U sf hsf
  have hk := fun i j => X.sheaf.existsUnique_gluing U (fun k => (sf k).1 i j) fun k l =>
    congrFun (congrFun (congrArg Subtype.val (hsf k l)) i) j
  choose s hs hu using hk
  refine ⟨⟨Matrix.of s, mem_scalarSections.2 fun h => ?_⟩, fun k => Subtype.ext (Matrix.ext
    fun i j => hs i j k), fun t ht => Subtype.ext (Matrix.ext fun i j => hu i j (t.1 i j)
      fun k => congrFun (congrFun (congrArg Subtype.val (ht k)) i) j)⟩
  obtain ⟨k, hk⟩ := Opens.mem_iSup.1 h
  obtain ⟨c, hc⟩ := mem_scalarSections.1 (sf k).2 hk
  refine ⟨c, hc.trans (Matrix.ext fun i j => ?_)⟩
  exact (congrArg (X.presheaf.germ (U k) p hk) (hs i j k)).symm.trans
    (X.presheaf.germ_res_apply (Opens.leSupr U k) p hk (s i j))

/-- The sheaf of the two by two matrices over `O_X` whose germ at `p` is scalar. -/
def scalarAt : TopCat.Sheaf RingCat.{u} X :=
  ⟨presheaf p, isSheaf_presheaf p⟩

/-- A ring map commutes with scalar matrices. -/
theorem scalar_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) :
    Matrix.scalar (Fin 2) (φ c) = (Matrix.scalar (Fin 2) c).map φ :=
  (Matrix.diagonal_map (map_zero φ)).symm

/-- The scalar matrices. -/
def scalarAtMap : X.ringCatSheaf ⟶ scalarAt p :=
  ⟨{ app := fun U => RingCat.ofHom ((Matrix.scalar (Fin 2)).codRestrict (scalarSections p U.unop)
      fun c => mem_scalarSections.2 fun h => ⟨X.presheaf.germ U.unop p h c,
        scalar_map (X.presheaf.germ U.unop p h).hom c⟩)
     naturality := fun U V f => by
      ext1
      exact RingHom.ext fun c => Subtype.ext (scalar_map (X.presheaf.map f).hom c) }⟩

/-- Scalar matrices are central. -/
theorem scalarAtMap_central (U : X.Opens) (c : X.ringCatSheaf.presheaf.obj (op U))
    (a : (scalarAt p).presheaf.obj (op U)) :
    (scalarAtMap p).hom.app (op U) c * a = a * (scalarAtMap p).hom.app (op U) c :=
  Subtype.ext (Matrix.scalar_commute (α := Γ(X, U)) c (fun _ => mul_comm _ _) a.1)

/-- The sections over `U` as an algebra over the functions. -/
abbrev scalarAlgebra (U : X.Opens) : Algebra Γ(X, U) ((scalarAt p).presheaf.obj (op U)) :=
  RingHom.toAlgebra' ((scalarAtMap p).hom.app (op U)).hom (scalarAtMap_central p U)

/-- Away from `p` the sections are all matrices, an Azumaya algebra. -/
theorem isAzumaya_of_notMem {U : X.Opens} (h : p ∉ U) :
    letI := scalarAlgebra p U
    IsAzumaya Γ(X, U) ((scalarAt p).presheaf.obj (op U)) := by
  let := scalarAlgebra p U
  let e : Matrix (Fin 2) (Fin 2) Γ(X, U) ≃+* (scalarAt p).presheaf.obj (op U) :=
    { toFun := fun m => ⟨m, mem_scalarSections.2 fun h' => absurd h' h⟩
      invFun := Subtype.val
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have := IsAzumaya.matrix Γ(X, U) (Fin 2)
  exact IsAzumaya.of_AlgEquiv Γ(X, U) (Matrix (Fin 2) (Fin 2) Γ(X, U)) _
    (AlgEquiv.ofRingEquiv (f := e) fun c => Subtype.ext rfl)

/-- Where functions are determined by their germ at `p` the sections are the scalars. -/
theorem isAzumaya_of_injective {U : X.Opens} (h : p ∈ U)
    (hi : Function.Injective (X.presheaf.germ U p h)) :
    letI := scalarAlgebra p U
    IsAzumaya Γ(X, U) ((scalarAt p).presheaf.obj (op U)) := by
  let := scalarAlgebra p U
  refine IsAzumaya.of_AlgEquiv Γ(X, U) Γ(X, U) _ (AlgEquiv.ofBijective
    (Algebra.ofId Γ(X, U) ((scalarAt p).presheaf.obj (op U))) ⟨fun a b hab => ?_, fun m => ?_⟩)
  · exact congrFun (congrFun (congrArg Subtype.val hab) 0) 0
  · obtain ⟨c, hc⟩ := mem_scalarSections.1 m.2 h
    have h0 : c = X.presheaf.germ U p h (m.1 0 0) := congrFun (congrFun hc 0) 0
    refine ⟨m.1 0 0, Subtype.ext (Matrix.ext fun i j => hi ?_)⟩
    exact (congrFun (congrFun (scalar_map (X.presheaf.germ U p h).hom (m.1 0 0)) i) j).symm.trans
      (h0 ▸ congrFun (congrFun hc i) j)

section Local

variable (R : CommRingCat.{u}) [IsLocalRing R]

/-- On the spectrum of a local ring the functions near the closed point are determined by their
germ there. -/
theorem germ_closedPoint_injective {U : (Spec R).Opens} (h : IsLocalRing.closedPoint R ∈ U) :
    Function.Injective ((Spec R).presheaf.germ U (IsLocalRing.closedPoint R) h) := by
  obtain rfl : U = ⊤ := (IsLocalRing.closedPoint_mem_iff U).1 h
  have e : (Spec R).presheaf.germ ⊤ (IsLocalRing.closedPoint R) h ≫ (stalkClosedPointIso R).hom =
    (Scheme.ΓSpecIso R).hom := germ_stalkClosedPointIso_hom R
  intro a b hab
  refine (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.injective ?_
  change (Scheme.ΓSpecIso R).hom a = (Scheme.ΓSpecIso R).hom b
  rw [← e]
  exact congrArg (stalkClosedPointIso R).hom hab

/-- The matrices that are scalar at the closed point have Azumaya sections over every open. -/
theorem isAzumaya_closedPoint (U : (Spec R).Opens) :
    letI := scalarAlgebra (X := Spec R) (IsLocalRing.closedPoint R) U
    IsAzumaya Γ(Spec R, U) ((scalarAt (X := Spec R) (IsLocalRing.closedPoint R)).presheaf.obj
      (op U)) := by
  by_cases h : IsLocalRing.closedPoint R ∈ U
  · exact isAzumaya_of_injective (X := Spec R) _ h (germ_closedPoint_injective R h)
  · exact isAzumaya_of_notMem (X := Spec R) _ h

end Local

end ShortProofs.AlgebraSheafScalar

end
