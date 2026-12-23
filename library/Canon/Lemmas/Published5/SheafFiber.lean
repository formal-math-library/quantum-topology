/-
Sections of quasi-coherent sheaves on the quotient stack of a representation variety over trivial
torsors.
-/
import Canon.CharacterStack.QCoh
import Canon.Lemmas.Published5.Conjugation
import Canon.Lemmas.Published5.TorsorDescent
import Canon.Lemmas.Published5.TrivialPoint
import Canon.Published5.HomQuotientStack

/-!
# Fibres of sheaves on the quotient stack of a representation variety

Let `F` be a quasi-coherent sheaf on the quotient stack `[Hom(Γ, G) / G]` and let `σ` be a
homomorphism from `Γ` to the points of `G = Spec H` with values in `R`.  It gives a point of the
quotient stack over `R`, on the trivial torsor, and the sections of `F` over this point are an
`R`-module.  If `G` acts on `Spec R` such that `σ` is equivariant, then it acts on this module.

## Main definitions

* `Published5.Fiber F y`: the sections of a sheaf over a point.
* `Published5.Fiber.conjugate F σ`: the fibre at the conjugates of `σ` by the points of `G`.
* `Published5.Fiber.coact F β hβ`: the coaction on the fibre at an equivariant homomorphism.

## Main results

* `Published5.Fiber.coassoc_coact`, `Published5.Fiber.counit_coact`: the coaction is coassociative
  and counital.
* `Published5.Fiber.coact_toRep`: the sections over a point are invariant in the fibre over its
  torsor.
-/

open AffineGroup CategoryTheory CharacterStack TensorProduct

universe u

noncomputable section

namespace Published5

section

variable {k H C M N : Type u} [CommRing k] [CommRing H] [Algebra k H] [CommRing C] [Algebra k C]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module (C ⊗[k] H) N]
  [IsScalarTower k (C ⊗[k] H) N]

variable (C) in
/-- The map `m ⊗ h ↦ (1 ⊗ h) • j m` to a module over `C ⊗ H`, for a map `j` out of a module
over `C`. -/
def extendScalars (j : M →ₗ[k] N) : M ⊗[k] H →ₗ[k] N :=
  TensorProduct.lift (((Algebra.lsmul k k N).toLinearMap ∘ₗ
    (Algebra.TensorProduct.includeRight : H →ₐ[k] C ⊗[k] H).toLinearMap).flip ∘ₗ j)

/-- Its value on pure tensors. -/
@[simp]
theorem extendScalars_tmul (j : M →ₗ[k] N) (m : M) (h : H) :
    extendScalars C j (m ⊗ₜ h) = ((1 : C) ⊗ₜ[k] h) • j m :=
  rfl

variable [Module C M] [IsScalarTower k C M]

/-- It is linear over `C ⊗ H`. -/
theorem extendScalars_tensorSMul (j : M →ₗ[k] N)
    (hj : ∀ (c : C) (m : M), j (c • m) = (c ⊗ₜ[k] (1 : H)) • j m) (x : C ⊗[k] H) (z : M ⊗[k] H) :
    extendScalars C j (tensorSMul x z) = x • extendScalars C j z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, smul_add, hz, hw]
  | tmul m g =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, add_smul, hx, hy]
    | tmul c h => simp [hj, smul_smul, mul_comm]

/-- It is bijective for an extension of scalars `j`. -/
theorem bijective_extendScalars (j : M →ₗ[k] N)
    (hj : ∀ (c : C) (m : M), j (c • m) = (c ⊗ₜ[k] (1 : H)) • j m)
    (h : ∀ (X : Type u) [AddCommGroup X] [Module (C ⊗[k] H) X] (g : M →+ X),
      (∀ (c : C) (m : M), g (c • m) = (c ⊗ₜ[k] (1 : H)) • g m) →
        ∃! l : N →ₗ[C ⊗[k] H] X, ∀ m, l (j m) = g m) :
    Function.Bijective (extendScalars (H := H) C j) := by
  let : Module C N :=
    Module.compHom N (Algebra.TensorProduct.includeLeft : C →ₐ[k] C ⊗[k] H).toRingHom
  have : IsScalarTower C (C ⊗[k] H) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let j' : M →ₗ[C] N := { j with map_smul' := hj }
  have hb : IsBaseChange (C ⊗[k] H) j' := isBaseChange_of_existsUnique j' h
  let e : M ⊗[k] H ≃ N := (AlgebraTensorModule.cancelBaseChange k C C M H).symm.toEquiv.trans
    ((TensorProduct.comm C M (C ⊗[k] H)).toEquiv.trans hb.equiv.toEquiv)
  have he : ⇑(extendScalars C j) = e := funext fun z => by
    change extendScalars C j z = hb.equiv (TensorProduct.comm C M (C ⊗[k] H)
      ((AlgebraTensorModule.cancelBaseChange k C C M H).symm z))
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul m h =>
      rw [AlgebraTensorModule.cancelBaseChange_symm_tmul, TensorProduct.comm_tmul, hb.equiv_tmul]
      rfl
  rw [he]
  exact e.bijective

end

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ] {R : Type u} [CommRing R] [Algebra k R]
  {S : Type u} [CommRing S] [Algebra k S]

/-- The conjugates of the image of a homomorphism. -/
theorem map_conjugates (f : R →ₐ[k] S) {σ : Γ →* Points k H R} {τ : Γ →* Points k H S}
    (h : ∀ γ, Points.map f (σ γ) = τ γ) (γ : Γ) :
    Points.map (Algebra.TensorProduct.map f (AlgHom.id k H)) (conjugates σ γ) = conjugates τ γ :=
  (isHom_trivialPoint f σ τ h).2 γ

/-- The homomorphism of a point of the quotient stack is equivariant. -/
theorem map_coact_rep (y : HomQuotientPoint k H Γ R) (γ : Γ) :
    Points.map y.torsor.coact (y.rep γ) = conjugates y.rep γ :=
  (isHom_coact y).2 γ

/-- The conjugates of the conjugates of a homomorphism. -/
theorem map_trivialCoact_conjugates (σ : Γ →* Points k H R) (γ : Γ) :
    Points.map (Torsor.trivialCoact k H R) (conjugates σ γ) = conjugates (conjugates σ) γ :=
  map_coact_rep (trivialPoint σ) γ

/-- The conjugate by the neutral element. -/
theorem map_unitSection_conjugates (σ : Γ →* Points k H R) (γ : Γ) :
    Points.map Torsor.unitSection (conjugates σ γ) = σ γ := by
  rw [conjugates_apply, map_mul, map_mul, map_inv, Torsor.map_unitSection_universalPoint,
    ← Points.map_comp, Torsor.unitSection_comp_trivialStr, Points.map_id, inv_one, one_mul, mul_one]

/-- The conjugation action on the universal homomorphism. -/
theorem map_conjugation_eq_conjugates (γ : Γ) :
    Points.map (conjugation k H Γ) (HomCoordinateRing.universal γ) =
      conjugates HomCoordinateRing.universal γ :=
  (map_conjugation_universal γ).trans (conjugates_apply _ γ).symm

/-- The neutral element acts trivially on the representation variety. -/
theorem unitSection_conjugation (a : HomCoordinateRing k H Γ) :
    Torsor.unitSection (conjugation k H Γ a) = a := by
  suffices h : Torsor.unitSection.comp (conjugation k H Γ) = AlgHom.id k _ from
    AlgHom.congr_fun h a
  refine HomCoordinateRing.algHom_ext fun γ => ?_
  rw [Points.map_comp, map_conjugation_eq_conjugates, map_unitSection_conjugates, Points.map_id]

variable (k H Γ) in
/-- The **universal point** of the quotient stack: the point of the universal homomorphism, over the
functions on the representation variety. -/
abbrev universalPoint : HomQuotientPoint k H Γ (HomCoordinateRing k H Γ) :=
  trivialPoint HomCoordinateRing.universal

namespace HomQuotientStack

/-- The map of the base algebras of a morphism between two points. -/
def base {x : HomQuotientPoint k H Γ R} {y : HomQuotientPoint k H Γ S} (φ : of x ⟶ of y) :
    R →ₐ[k] S :=
  φ.1.1.hom

variable {σ : Γ →* Points k H R} {τ : Γ →* Points k H S}

/-- The morphism of the points of two homomorphisms over a map of algebras. -/
def ofMap (f : R →ₐ[k] S) (h : ∀ γ, Points.map f (σ γ) = τ γ) :
    of (trivialPoint σ) ⟶ of (trivialPoint τ) :=
  ⟨(CommAlgCat.ofHom f, Algebra.TensorProduct.map f (AlgHom.id k H)), isHom_trivialPoint f σ τ h⟩

/-- The morphism from a point to the point of its homomorphism, over the functions on its torsor. -/
def toRep (y : HomQuotientPoint k H Γ R) : of y ⟶ of (trivialPoint y.rep) :=
  ⟨(CommAlgCat.ofHom y.torsor.str, y.torsor.coact), isHom_coact y⟩

variable (σ) in
/-- The morphism from the point of a homomorphism to the point of its conjugates. -/
def toConjugates : of (trivialPoint σ) ⟶ of (trivialPoint (conjugates σ)) :=
  toRep (trivialPoint σ)

/-- Morphisms with the same maps of algebras are equal. -/
theorem hom_ext {x y : (HomQuotientStack k H Γ).obj} {φ ψ : x ⟶ y}
    (h : ∀ r, φ.1.1.hom r = ψ.1.1.hom r) (h' : ∀ b, φ.1.2 b = ψ.1.2 b) : φ = ψ :=
  Subtype.ext (Prod.ext (CommAlgCat.hom_ext (AlgHom.ext h)) (AlgHom.ext h'))

/-- The morphisms to the points on trivial torsors are natural. -/
theorem comp_toRep {x : HomQuotientPoint k H Γ R} {y : HomQuotientPoint k H Γ S}
    (φ : of x ⟶ of y) : φ ≫ toRep y = toRep x ≫ ofMap φ.1.2 φ.2.2 :=
  hom_ext (fun r => (φ.2.1.1 r).symm) φ.2.1.2

/-- The morphisms to the conjugates are natural. -/
theorem ofMap_comp_toConjugates (f : R →ₐ[k] S) (h : ∀ γ, Points.map f (σ γ) = τ γ) :
    ofMap f h ≫ toConjugates τ = toConjugates σ ≫ ofMap _ (map_conjugates f h) :=
  comp_toRep (ofMap f h)

/-- The two morphisms from a point to the conjugates of its homomorphism. -/
theorem toRep_comp_toConjugates (y : HomQuotientPoint k H Γ R) :
    toRep y ≫ toConjugates y.rep = toRep y ≫ ofMap y.torsor.coact (map_coact_rep y) :=
  comp_toRep (toRep y)

/-- The morphisms over maps of algebras are compatible with composition. -/
theorem ofMap_comp_ofMap {T : Type u} [CommRing T] [Algebra k T] {υ : Γ →* Points k H T}
    (f : R →ₐ[k] S) (hf) (g : S →ₐ[k] T) (hg : ∀ γ, Points.map g (τ γ) = υ γ)
    (h : ∀ γ, Points.map (g.comp f) (σ γ) = υ γ) :
    (ofMap f hf : of (trivialPoint σ) ⟶ of (trivialPoint τ)) ≫ ofMap g hg =
      ofMap (g.comp f) h :=
  have e : (Algebra.TensorProduct.map g (AlgHom.id k H)).comp
      (Algebra.TensorProduct.map f (AlgHom.id k H)) =
        Algebra.TensorProduct.map (g.comp f) (AlgHom.id k H) :=
    (Algebra.TensorProduct.map_comp ..).symm
  hom_ext (fun _ => rfl) (AlgHom.congr_fun e)

/-- The morphism over the identity is the identity. -/
theorem ofMap_id (h : ∀ γ, Points.map (AlgHom.id k R) (σ γ) = σ γ) :
    ofMap (AlgHom.id k R) h = 𝟙 (of (trivialPoint σ)) :=
  hom_ext (fun _ => rfl) (AlgHom.congr_fun Algebra.TensorProduct.map_id)

variable (σ) in
/-- The restriction to the neutral element is a retraction. -/
theorem toConjugates_comp_unitSection :
    toConjugates σ ≫ ofMap Torsor.unitSection (map_unitSection_conjugates σ) = 𝟙 _ :=
  hom_ext (AlgHom.congr_fun Torsor.unitSection_comp_trivialStr)
    (AlgHom.congr_fun Torsor.unitSection_tensor_comp_trivialCoact)

end HomQuotientStack

open HomQuotientStack

/-- The **fibre** of a sheaf at a point of the quotient stack: its sections over the point. -/
def Fiber (F : (HomQuotientStack k H Γ).QCoh) (y : HomQuotientPoint k H Γ R) : Type u :=
  F.module (of y)

namespace Fiber

variable (F : (HomQuotientStack k H Γ).QCoh)

instance instAddCommGroup (y : HomQuotientPoint k H Γ R) : AddCommGroup (Fiber F y) :=
  (F.module (of y)).isAddCommGroup

instance instModule (y : HomQuotientPoint k H Γ R) : Module R (Fiber F y) :=
  (F.module (of y)).isModule

instance instModuleField (y : HomQuotientPoint k H Γ R) : Module k (Fiber F y) :=
  Module.compHom _ (algebraMap k R)

instance instIsScalarTower (y : HomQuotientPoint k H Γ R) : IsScalarTower k R (Fiber F y) :=
  .of_algebraMap_smul fun _ _ => rfl

variable {x : HomQuotientPoint k H Γ R} {y : HomQuotientPoint k H Γ S} (φ : of x ⟶ of y)

/-- The restriction of a sheaf along a map of points. -/
def map : Fiber F x →ₗ[k] Fiber F y where
  toFun := F.map φ
  map_add' := map_add (F.map φ)
  map_smul' c m := ((F.map φ).map_smulₛₗ (algebraMap k R c) m).trans
    (congrArg (fun s : S => s • (show Fiber F y from F.map φ m)) ((base φ).commutes c))

/-- The restriction is semilinear. -/
theorem map_smul (r : R) (m : Fiber F x) : map F φ (r • m) = base φ r • map F φ m :=
  (F.map φ).map_smulₛₗ r m

/-- Restricting along the identity. -/
theorem map_id (m : Fiber F x) : map F (𝟙 (of x)) m = m :=
  F.map_id _ m

/-- Restricting twice. -/
theorem map_comp {T : Type u} [CommRing T] [Algebra k T] {z : HomQuotientPoint k H Γ T}
    (ψ : of y ⟶ of z) (m : Fiber F x) : map F (φ ≫ ψ) m = map F ψ (map F φ m) :=
  F.map_comp φ ψ m

/-- The restriction is an extension of scalars. -/
theorem existsUnique_lift (X : Type u) [AddCommGroup X] [Module S X] (g : Fiber F x →+ X)
    (hg : ∀ (r : R) (m : Fiber F x), g (r • m) = base φ r • g m) :
    ∃! l : Fiber F y →ₗ[S] X, ∀ m, l (map F φ m) = g m :=
  let g' : Fiber F x →ₛₗ[(base φ).toRingHom] X := { g with map_smul' := hg }
  F.cartesian φ (ModuleCat.of S X) g'

section Coaction

variable {σ : Γ →* Points k H R} {τ : Γ →* Points k H S}

/-- The fibre at the conjugates of a homomorphism `σ` by the points of the group scheme is the
fibre at `σ` tensored with the functions on the group scheme. -/
def conjugate (σ : Γ →* Points k H R) :
    Fiber F (trivialPoint σ) ⊗[k] H ≃ₗ[k] Fiber F (trivialPoint (conjugates σ)) :=
  LinearEquiv.ofBijective (extendScalars R (map F (toConjugates σ))) <|
    bijective_extendScalars _ (map_smul F (toConjugates σ)) (existsUnique_lift F (toConjugates σ))

/-- Its value on pure tensors. -/
theorem conjugate_tmul (m : Fiber F (trivialPoint σ)) (h : H) :
    conjugate F σ (m ⊗ₜ h) = ((1 : R) ⊗ₜ[k] h) • map F (toConjugates σ) m :=
  rfl

/-- It is linear over the functions. -/
theorem conjugate_tensorSMul (x : R ⊗[k] H) (z : Fiber F (trivialPoint σ) ⊗[k] H) :
    conjugate F σ (tensorSMul x z) = x • conjugate F σ z :=
  extendScalars_tensorSMul _ (map_smul F (toConjugates σ)) x z

/-- The conjugation is natural. -/
theorem conjugate_rTensor (f : R →ₐ[k] S) (h : ∀ γ, Points.map f (σ γ) = τ γ)
    (z : Fiber F (trivialPoint σ) ⊗[k] H) :
    conjugate F τ ((map F (ofMap f h)).rTensor H z) =
      map F (ofMap _ (map_conjugates f h)) (conjugate F σ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul m a =>
    rw [LinearMap.rTensor_tmul, conjugate_tmul, conjugate_tmul, map_smul, ← map_comp, ← map_comp,
      ofMap_comp_toConjugates]
    congr 1
    exact (Algebra.TensorProduct.map_tmul f (AlgHom.id k H) 1 a).symm ▸ by rw [_root_.map_one]; rfl

/-- Restricting along two maps of algebras. -/
theorem map_ofMap_map_ofMap {T : Type u} [CommRing T] [Algebra k T] {υ : Γ →* Points k H T}
    (f : R →ₐ[k] S) (hf : ∀ γ, Points.map f (σ γ) = τ γ) (g : S →ₐ[k] T)
    (hg : ∀ γ, Points.map g (τ γ) = υ γ) (e : R →ₐ[k] T) (he : ∀ γ, Points.map e (σ γ) = υ γ)
    (h : ∀ r, g (f r) = e r) (m : Fiber F (trivialPoint σ)) :
    map F (ofMap g hg) (map F (ofMap f hf) m) = map F (ofMap e he) m := by
  obtain rfl : g.comp f = e := AlgHom.ext h
  rw [← map_comp, ofMap_comp_ofMap]

/-- The **coaction** on the fibre of a sheaf at a homomorphism, for an equivariant homomorphism. -/
def coact (β : R →ₐ[k] R ⊗[k] H) (hβ : ∀ γ, Points.map β (σ γ) = conjugates σ γ) :
    Fiber F (trivialPoint σ) →ₗ[k] Fiber F (trivialPoint σ) ⊗[k] H :=
  (conjugate F σ).symm.toLinearMap ∘ₗ map F (ofMap β hβ)

variable {β : R →ₐ[k] R ⊗[k] H} (hβ : ∀ γ, Points.map β (σ γ) = conjugates σ γ)

/-- The coaction is the restriction along the action. -/
theorem conjugate_coact (m : Fiber F (trivialPoint σ)) :
    conjugate F σ (coact F β hβ m) = map F (ofMap β hβ) m :=
  (conjugate F σ).apply_symm_apply _

/-- The coaction is semilinear. -/
theorem coact_smul (r : R) (m : Fiber F (trivialPoint σ)) :
    coact F β hβ (r • m) = tensorSMul (β r) (coact F β hβ m) :=
  (conjugate F σ).injective (by
    rw [conjugate_coact, conjugate_tensorSMul, conjugate_coact, map_smul]
    rfl)

/-- The restriction to the neutral element is the counit. -/
theorem map_unitSection_conjugate (z : Fiber F (trivialPoint σ) ⊗[k] H) :
    map F (ofMap Torsor.unitSection (map_unitSection_conjugates σ)) (conjugate F σ z) =
      TensorProduct.rid k _ ((Coalgebra.counit (R := k) (A := H)).lTensor _ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul m h =>
    have e : Torsor.unitSection ((1 : R) ⊗ₜ[k] h) =
        algebraMap k R (Coalgebra.counit (R := k) h) := by
      simp [Torsor.unitSection]
    rw [conjugate_tmul, map_smul, ← map_comp, toConjugates_comp_unitSection, map_id,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ← algebraMap_smul R]
    exact congrArg (· • m) e

/-- The coaction is counital. -/
theorem counit_coact (hβ' : ∀ r, Torsor.unitSection (β r) = r) (m : Fiber F (trivialPoint σ)) :
    (Coalgebra.counit (R := k) (A := H)).lTensor _ (coact F β hβ m) = m ⊗ₜ[k] (1 : k) := by
  refine (TensorProduct.rid k _).injective ?_
  rw [← map_unitSection_conjugate, conjugate_coact, TensorProduct.rid_tmul, one_smul,
    map_ofMap_map_ofMap F β hβ _ _ (AlgHom.id k R) (fun γ => Points.map_id _) hβ', ofMap_id, map_id]

/-- The coaction is natural. -/
theorem coact_map (f : R →ₐ[k] S) (h : ∀ γ, Points.map f (σ γ) = τ γ) {β' : S →ₐ[k] S ⊗[k] H}
    (hβ' : ∀ γ, Points.map β' (τ γ) = conjugates τ γ)
    (hf : ∀ r, β' (f r) = Algebra.TensorProduct.map f (AlgHom.id k H) (β r))
    (m : Fiber F (trivialPoint σ)) :
    coact F β' hβ' (map F (ofMap f h) m) = (map F (ofMap f h)).rTensor H (coact F β hβ m) := by
  refine (conjugate F τ).injective ?_
  rw [conjugate_coact, conjugate_rTensor, conjugate_coact, map_ofMap_map_ofMap F f h β' hβ'
    (β'.comp f) (fun γ => by rw [Points.map_comp, h, hβ']) fun _ => rfl]
  exact (map_ofMap_map_ofMap F β hβ _ _ _ _ (fun r => (hf r).symm) m).symm

/-- The sections over a point are invariant. -/
theorem coact_toRep (y : HomQuotientPoint k H Γ R) (m : Fiber F y) :
    coact F y.torsor.coact (map_coact_rep y) (map F (toRep y) m) =
      map F (toRep y) m ⊗ₜ[k] (1 : H) := by
  refine (conjugate F _).injective ?_
  rw [conjugate_coact, conjugate_tmul, ← Algebra.TensorProduct.one_def, one_smul, ← map_comp,
    ← map_comp, toRep_comp_toConjugates]

/-- The coaction on the fibre at the conjugates is the comultiplication on the second factor. -/
theorem coact_conjugate (z : Fiber F (trivialPoint σ) ⊗[k] H) :
    coact F (Torsor.trivialCoact k H R) (map_trivialCoact_conjugates σ) (conjugate F σ z) =
      (conjugate F σ).toLinearMap.rTensor H ((TensorProduct.assoc k _ H H).symm
        ((Coalgebra.comul (R := k) (A := H)).lTensor _ z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul m h =>
    have e : coact F (Torsor.trivialCoact k H R) (map_trivialCoact_conjugates σ)
        (map F (toConjugates σ) m) = map F (toConjugates σ) m ⊗ₜ[k] (1 : H) :=
      coact_toRep F (trivialPoint σ) m
    rw [conjugate_tmul, coact_smul, e, Torsor.trivialCoact_tmul, LinearMap.lTensor_tmul]
    induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, LinearMap.add_apply, ha, hb]
    | tmul a b => simp [conjugate_tmul]

/-- The coaction is coassociative. -/
theorem coassoc_coact (hβ' : ∀ r, TensorProduct.assoc k R H H (β.toLinearMap.rTensor H (β r)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor R (β r)) (m : Fiber F (trivialPoint σ)) :
    TensorProduct.assoc k _ H H ((coact F β hβ).rTensor H (coact F β hβ m)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor _ (coact F β hβ m) := by
  have h := coact_map F hβ β hβ (map_trivialCoact_conjugates σ) (fun r =>
    (TensorProduct.assoc k R H H).symm_apply_eq.2 (hβ' r).symm) m
  have e : map F (ofMap β hβ) = (conjugate F σ).toLinearMap ∘ₗ coact F β hβ :=
    LinearMap.ext fun m => (conjugate_coact F hβ m).symm
  rw [e, LinearMap.comp_apply, LinearMap.rTensor_comp_apply] at h
  exact (TensorProduct.assoc k _ H H).eq_symm_apply.1
    (((conjugate F σ).rTensor H).injective (h.symm.trans (coact_conjugate F _)))

variable {F} {G : (HomQuotientStack k H Γ).QCoh} (α : F ⟶ G)

/-- The map of the fibres of a map of sheaves. -/
def app (y : HomQuotientPoint k H Γ R) : Fiber F y →ₗ[R] Fiber G y :=
  α.1 (of y)

/-- The map of the fibres commutes with the restrictions. -/
theorem app_map {x : HomQuotientPoint k H Γ R} {y : HomQuotientPoint k H Γ S}
    (φ : of x ⟶ of y) (m : Fiber F x) : app α y (map F φ m) = map G φ (app α x m) :=
  α.2 φ m

/-- The map of the fibres commutes with the coactions. -/
theorem coact_app (m : Fiber F (trivialPoint σ)) :
    coact G β hβ (app α _ m) = ((app α _).restrictScalars k).rTensor H (coact F β hβ m) := by
  have h : ∀ z : Fiber F (trivialPoint σ) ⊗[k] H,
      conjugate G σ (((app α _).restrictScalars k).rTensor H z) = app α _ (conjugate F σ z) :=
    fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul m h => simp [conjugate_tmul, app_map]
  refine (conjugate G σ).injective ?_
  rw [h, conjugate_coact, conjugate_coact, app_map]

end Coaction

end Fiber

end Published5
