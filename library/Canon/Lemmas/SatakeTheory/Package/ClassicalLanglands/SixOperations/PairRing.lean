import Canon.ClassicalLanglands.DModule.BiOperators
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TensorPair

/-!
# The tensor product of two sheaves of algebras

Two sheaves of rings on a space with the same central constants form a tensor pair into the
presheaf `U ↦ A(U) ⊗ B(U)` and its sheaf. Germs of sections carry constants to an inverse image.
The sheaf of bi-operators of a scheme is the case of two copies of the differential operators.

## Main definitions

* `ClassicalLanglands.CentralConstants`: central constants in a sheaf of rings.
* `ClassicalLanglands.CentralConstants.pullback`: those of an inverse image.
* `ClassicalLanglands.pairSheaf`, `ClassicalLanglands.isTensorPair_pairPresheaf`.
* `ClassicalLanglands.isTensorPair_biOperators`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite TensorProduct

universe u

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

variable {X Y : TopCat.{u}} (K : Type u) [CommRing K]

/-- A ring of constants mapped into the centre of a sheaf of rings, compatibly with restriction. -/
structure CentralConstants (A : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}) where
  /-- The constants among the sections. -/
  toRingHom (U : Opens Y) : K →+* A.obj.obj (op U)
  /-- They are central. -/
  comm (U : Opens Y) (c : K) (a : A.obj.obj (op U)) : toRingHom U c * a = a * toRingHom U c
  /-- They restrict to each other. -/
  map {U U' : Opens Y} (i : U' ⟶ U) (c : K) : A.obj.map i.op (toRingHom U c) = toRingHom U' c

variable {K} {A B : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

/-- The germs of a section, as a section of the inverse image. -/
private def germsHom (f : X ⟶ Y) (P : (Opens Y)ᵒᵖ ⥤ RingCat.{u}) (U : Opens X) :
    P.obj (op ⊤) ⟶ (inverseImageRing f P).obj.obj (op U) :=
  RingCat.ofHom (toGerms (f := f) (P := P) (U := U) (V := ⊤) fun _ _ => trivial)

/-- The germs of a central section are central in the inverse image. -/
private theorem germsHom_comm (f : X ⟶ Y) {P : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {r : P.obj (op ⊤)}
    (hr : ∀ (V : Opens Y) (a : P.obj (op V)),
      P.map (homOfLE le_top).op r * a = a * P.map (homOfLE le_top).op r) (U : Opens X)
    (s : (inverseImageRing f P).obj.obj (op U)) :
    germsHom f P U r * s = s * germsHom f P U r := Subtype.ext (funext fun x => by
  obtain ⟨W, V, a, hxW, hU, hV, he⟩ := s.2 x.1 x.2
  have hs : s.1 x = germHom P (f x.1) (hV hxW) a := he x.1 hxW
  have hc : germHom P (f x.1) (show f x.1 ∈ (⊤ : Opens Y) from trivial) r =
      germHom P (f x.1) (hV hxW) (P.map (homOfLE le_top).op r) :=
    (TopCat.Presheaf.germ_res_apply P (homOfLE le_top) (f x.1) (hV hxW) _).symm
  change germHom P (f x.1) _ r * s.1 x = s.1 x * germHom P (f x.1) _ r
  rw [hs, hc, ← map_mul, ← map_mul, hr])

/-- The constants of an inverse image. -/
def CentralConstants.pullback (f : X ⟶ Y) (α : CentralConstants K A) :
    CentralConstants K (inverseImageRing f A.obj) where
  toRingHom U := (germsHom f A.obj U).hom.comp (α.toRingHom ⊤)
  comm U c := germsHom_comm f (fun V a => (congrArg (· * a) (α.map _ c)).trans
    ((α.comm V c a).trans (congrArg (a * ·) (α.map _ c).symm))) U
  map _ _ := rfl

variable (α : CentralConstants K A) (β : CentralConstants K B)

/-- The constants make the sections an algebra. -/
@[implicit_reducible]
def CentralConstants.algebra (U : Opens Y) : Algebra K (A.obj.obj (op U)) :=
  (α.toRingHom U).toAlgebra' (α.comm U)

/-- Restriction, as a map of algebras. -/
def CentralConstants.restrict {U U' : Opens Y} (i : U' ⟶ U) :
    letI := α.algebra U
    letI := α.algebra U'
    A.obj.obj (op U) →ₐ[K] A.obj.obj (op U') :=
  letI := α.algebra U
  letI := α.algebra U'
  { (A.obj.map i.op).hom with commutes' := α.map i }

/-- The ring `A(U) ⊗ B(U)`. -/
def pairRingObj (U : Opens Y) : RingCat.{u} :=
  letI := α.algebra U
  letI := β.algebra U
  RingCat.of (A.obj.obj (op U) ⊗[K] B.obj.obj (op U))

/-- Restriction on `A(U) ⊗ B(U)`. -/
def pairRingMap {U U' : Opens Y} (i : U' ⟶ U) : pairRingObj α β U ⟶ pairRingObj α β U' :=
  letI := α.algebra U
  letI := α.algebra U'
  letI := β.algebra U
  letI := β.algebra U'
  RingCat.ofHom (Algebra.TensorProduct.map (α.restrict i) (β.restrict i)).toRingHom

/-- The presheaf of rings `U ↦ A(U) ⊗ B(U)`. -/
def pairPresheaf : (Opens Y)ᵒᵖ ⥤ RingCat.{u} where
  obj U := pairRingObj α β U.unop
  map i := pairRingMap α β i.unop
  map_id U := by
    let := α.algebra U.unop
    let := β.algebra U.unop
    refine RingCat.hom_ext (RingHom.ext fun x => ?_)
    change Algebra.TensorProduct.map (α.restrict (𝟙 U.unop)) (β.restrict (𝟙 U.unop)) x = x
    have e : Algebra.TensorProduct.map (α.restrict (𝟙 U.unop)) (β.restrict (𝟙 U.unop)) =
        AlgHom.id K _ := Algebra.TensorProduct.ext'
      fun a b => congrArg₂ (· ⊗ₜ[K] ·) (ConcreteCategory.congr_hom (A.obj.map_id U) a)
        (ConcreteCategory.congr_hom (B.obj.map_id U) b)
    exact AlgHom.congr_fun e x
  map_comp {U V W} i j := by
    let := α.algebra U.unop
    let := α.algebra V.unop
    let := α.algebra W.unop
    let := β.algebra U.unop
    let := β.algebra V.unop
    let := β.algebra W.unop
    refine RingCat.hom_ext (RingHom.ext fun x => ?_)
    change Algebra.TensorProduct.map (α.restrict (j.unop ≫ i.unop)) (β.restrict (j.unop ≫ i.unop))
        x = (Algebra.TensorProduct.map (α.restrict j.unop) (β.restrict j.unop)).comp
          (Algebra.TensorProduct.map (α.restrict i.unop) (β.restrict i.unop)) x
    refine AlgHom.congr_fun (Algebra.TensorProduct.ext' fun a b => ?_) x
    exact congrArg₂ (· ⊗ₜ[K] ·) (ConcreteCategory.congr_hom (A.obj.map_comp i j) a)
      (ConcreteCategory.congr_hom (B.obj.map_comp i j) b)

/-- `a ↦ a ⊗ 1`. -/
def pairLeft : A.obj ⟶ pairPresheaf α β where
  app U :=
    letI := α.algebra U.unop
    letI := β.algebra U.unop
    RingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := A.obj.obj U)
      (B := B.obj.obj U))
  naturality U V i := by
    let := α.algebra U.unop
    let := α.algebra V.unop
    let := β.algebra U.unop
    let := β.algebra V.unop
    refine RingCat.hom_ext (RingHom.ext fun a => ?_)
    exact congrArg ((show A.obj.obj V from A.obj.map i a) ⊗ₜ[K] ·) (map_one (B.obj.map i).hom).symm

/-- `b ↦ 1 ⊗ b`. -/
def pairRight : B.obj ⟶ pairPresheaf α β where
  app U :=
    letI := α.algebra U.unop
    letI := β.algebra U.unop
    RingCat.ofHom (Algebra.TensorProduct.includeRight (R := K) (A := A.obj.obj U)
      (B := B.obj.obj U)).toRingHom
  naturality U V i := by
    let := α.algebra U.unop
    let := α.algebra V.unop
    let := β.algebra U.unop
    let := β.algebra V.unop
    refine RingCat.hom_ext (RingHom.ext fun b => ?_)
    exact congrArg (· ⊗ₜ[K] (show B.obj.obj V from B.obj.map i b)) (map_one (A.obj.map i).hom).symm

/-- `U ↦ A(U) ⊗ B(U)` is a tensor pair of `A` and `B`. -/
theorem isTensorPair_pairPresheaf :
    IsTensorPair α.toRingHom β.toRingHom (pairLeft α β) (pairRight α β) where
  comm U a b := by
    let := α.algebra U
    let := β.algebra U
    change (a ⊗ₜ[K] (1 : B.obj.obj (op U))) * ((1 : A.obj.obj (op U)) ⊗ₜ[K] b) =
      ((1 : A.obj.obj (op U)) ⊗ₜ[K] b) * (a ⊗ₜ[K] (1 : B.obj.obj (op U)))
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  constants U c := by
    let := α.algebra U
    let := β.algebra U
    change (algebraMap K (A.obj.obj (op U)) c) ⊗ₜ[K] (1 : B.obj.obj (op U)) =
      (1 : A.obj.obj (op U)) ⊗ₜ[K] (algebraMap K (B.obj.obj (op U)) c)
    simp only [Algebra.algebraMap_eq_smul_one, smul_tmul]
  existsUnique_lift U _ _ f g hfg hk := by
    let := α.algebra U
    let := β.algebra U
    exact Algebra.TensorProduct.existsUnique_ringHom f g hfg hk

/-- The sheaf of rings associated with `U ↦ A(U) ⊗ B(U)`. -/
def pairSheaf : Sheaf (Opens.grothendieckTopology Y) RingCat.{u} :=
  (presheafToSheaf (Opens.grothendieckTopology Y) RingCat.{u}).obj (pairPresheaf α β)

/-- The map to the associated sheaf. -/
def toPairSheaf : pairPresheaf α β ⟶ (pairSheaf α β).obj :=
  toSheafify (Opens.grothendieckTopology Y) (pairPresheaf α β)

instance : Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) (toPairSheaf α β) :=
  inferInstanceAs (Presheaf.IsLocallyInjective _
    (toSheafify (Opens.grothendieckTopology Y) (pairPresheaf α β)))

instance : Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) (toPairSheaf α β) :=
  inferInstanceAs (Presheaf.IsLocallySurjective _
    (toSheafify (Opens.grothendieckTopology Y) (pairPresheaf α β)))

/-- The first factor `A ⟶ A ⊗ B`. -/
def pairFirst : A ⟶ pairSheaf α β :=
  ⟨pairLeft α β ≫ toPairSheaf α β⟩

/-- The second factor `B ⟶ A ⊗ B`. -/
def pairSecond : B ⟶ pairSheaf α β :=
  ⟨pairRight α β ≫ toPairSheaf α β⟩

/-- Constants given on the opposite of the opens. -/
private def CentralConstants.ofOp (c : ∀ U : (Opens Y)ᵒᵖ, K →+* A.obj.obj U)
    (comm : ∀ U x (a : A.obj.obj U), c U x * a = a * c U x)
    (map : ∀ {U U' : (Opens Y)ᵒᵖ} (i : U ⟶ U') (x : K), A.obj.map i (c U x) = c U' x) :
    CentralConstants K A where
  toRingHom U := c (op U)
  comm U := comm (op U)
  map i := map i.op

/-- A tensor pair over one open: a universal pair of commuting ring maps which agree on the
constants. -/
private structure IsRingPair {R S T : RingCat.{u}} (c : K →+* R) (d : K →+* S) (l : R ⟶ T)
    (r : S ⟶ T) : Prop where
  comm (a : R) (b : S) : l a * r b = r b * l a
  constants (x : K) : l (c x) = r (d x)
  existsUnique_lift {C : Type u} [Ring C] (f : R →+* C) (g : S →+* C)
    (hfg : ∀ a b, Commute (f a) (g b)) (hk : ∀ x, f (c x) = g (d x)) :
    ∃! h : T →+* C, h.comp l.hom = f ∧ h.comp r.hom = g

private theorem isTensorPair_of_isRingPair {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
    {c : ∀ U : Opens Y, K →+* A.obj.obj (op U)} {d : ∀ U : Opens Y, K →+* B.obj.obj (op U)}
    {l : A.obj ⟶ Q} {r : B.obj ⟶ Q}
    (h : ∀ U : Opens Y, IsRingPair (c U) (d U) (l.app (op U)) (r.app (op U))) :
    IsTensorPair c d l r where
  comm U := (h U).comm
  constants U := (h U).constants
  existsUnique_lift U _ _ := (h U).existsUnique_lift

section Subalgebra

variable {E : Type u} [Ring E] [Algebra K E] (R : Subalgebra K E)

/-- The constants of a subalgebra. -/
private def constantsHom : K →+* RingCat.of R := algebraMap K R

/-- `a ↦ a ⊗ 1`. -/
private def tensorLeft : RingCat.of R ⟶ RingCat.of (R ⊗[K] R) :=
  RingCat.ofHom (Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := R) (B := R)).toRingHom

/-- `a ↦ 1 ⊗ a`. -/
private def tensorRight : RingCat.of R ⟶ RingCat.of (R ⊗[K] R) :=
  RingCat.ofHom (Algebra.TensorProduct.includeRight (R := K) (A := R) (B := R)).toRingHom

private theorem isRingPair_tensor :
    IsRingPair (constantsHom R) (constantsHom R) (tensorLeft R) (tensorRight R) where
  comm a b := by
    change (a ⊗ₜ[K] (1 : R)) * ((1 : R) ⊗ₜ[K] b) = ((1 : R) ⊗ₜ[K] b) * (a ⊗ₜ[K] (1 : R))
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  constants x := by
    change (algebraMap K R x) ⊗ₜ[K] (1 : R) = (1 : R) ⊗ₜ[K] (algebraMap K R x)
    simp only [Algebra.algebraMap_eq_smul_one, smul_tmul]
  existsUnique_lift f g hfg hk := Algebra.TensorProduct.existsUnique_ringHom f g hfg hk

end Subalgebra

section BiOperators

open AlgebraicGeometry DerivedGeometry

variable {k : Type u} [CommRing k] (Z : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- The constants of the differential operators. -/
def operatorConstants : CentralConstants k (differentialOperatorSheaf Z) :=
  .ofOp (constantOperator Z) constantOperator_comm map_constantOperator

/-- The bi-operators form a tensor pair of two copies of the differential operators. -/
theorem isTensorPair_biOperators :
    IsTensorPair (S := differentialOperatorSheaf Z) (P := differentialOperatorSheaf Z)
      (operatorConstants Z).toRingHom (operatorConstants Z).toRingHom
      (firstFactorPresheaf Z) (secondFactorPresheaf Z) :=
  isTensorPair_of_isRingPair fun U => isRingPair_tensor (differentialOperatorsOn Z U)

end BiOperators

end SatakePackage.ClassicalLanglands

end
