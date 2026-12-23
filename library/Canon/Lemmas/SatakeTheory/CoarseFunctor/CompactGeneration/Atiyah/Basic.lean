/-
Derivations of families of torsors on a curve, and the Atiyah algebra of a family.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Mathlib.Algebra.LieRinehartAlgebra.Defs

/-!
# The Atiyah algebra of a family of torsors

A derivation of a family of torsors on a two-chart curve is a derivation of the parameters with
compatible equivariant derivations of the torsor algebras over it.  These form the Atiyah algebra
of the family, a Lie–Rinehart algebra over the parameters: the relative tangent algebroid of the
parameters over the stack of torsors.  More generally there are derivations along a map of
families, with values in the target.

* `SatakeTheory.CoarseFunctor.IsTorsorDerivation`: an equivariant derivation along a map of torsors.
* `SatakeTheory.CoarseFunctor.FamilyDerivation`: a derivation along a map of families.
* `SatakeTheory.CoarseFunctor.Atiyah`: the Atiyah algebra of a family.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Torsor

variable {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}

/-- An equivariant derivation along a map of torsors, over a map of the bases. -/
structure IsTorsorDerivation (g : AffineTorsor.Hom ψ P P') (d : B →ₗ[k] B') (δ : P →ₗ[k] P') :
    Prop where
  leibniz : ∀ a b, δ (a * b) = g.toAlgHom a * δ b + g.toAlgHom b * δ a
  isEquivariant : P.coaction.IsEquivariant P'.coaction δ
  apply_algebraMap : ∀ b, δ (algebraMap B P b) = algebraMap B' P' (d b)

namespace IsTorsorDerivation

variable {g : AffineTorsor.Hom ψ P P'} {d d' : B →ₗ[k] B'} {δ δ' : P →ₗ[k] P'}

theorem zero (g : AffineTorsor.Hom ψ P P') : IsTorsorDerivation g 0 0 where
  leibniz a b := by simp
  isEquivariant := LinearMap.ext fun a ↦ by simp
  apply_algebraMap b := by simp

theorem add (h : IsTorsorDerivation g d δ) (h' : IsTorsorDerivation g d' δ') :
    IsTorsorDerivation g (d + d') (δ + δ') where
  leibniz a b := by
    simp only [LinearMap.add_apply, h.leibniz, h'.leibniz]
    ring
  isEquivariant := LinearMap.ext fun a ↦ by
    simp [LinearMap.rTensor_add, ← h.isEquivariant.apply, ← h'.isEquivariant.apply]
  apply_algebraMap b := by simp [h.apply_algebraMap, h'.apply_algebraMap]

theorem smul (b : B') (h : IsTorsorDerivation g d δ) :
    IsTorsorDerivation g (b • d) (algebraMap B' P' b • δ) where
  leibniz x y := by
    simp only [LinearMap.smul_apply, smul_eq_mul, h.leibniz]
    ring
  isEquivariant := (P'.isAlgebraCoaction.isEquivariant_mulLeft
    (P'.isTorsor.isInvariantOver b)).comp h.isEquivariant
  apply_algebraMap x := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, h.apply_algebraMap, smul_eq_mul, smul_eq_mul,
      map_mul]

/-- The commutator of two equivariant derivations of a torsor. -/
theorem lie {P : AffineTorsor k H B} {ψ : B →ₐ[k] B} {g : AffineTorsor.Hom ψ P P}
    (hg : ∀ a, g.toAlgHom a = a) {d d' : B →ₗ[k] B} {δ δ' : P →ₗ[k] P}
    (h : IsTorsorDerivation g d δ) (h' : IsTorsorDerivation g d' δ') :
    IsTorsorDerivation g (d ∘ₗ d' - d' ∘ₗ d) (δ ∘ₗ δ' - δ' ∘ₗ δ) where
  leibniz x y := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, h.leibniz, h'.leibniz, map_add, hg]
    ring
  isEquivariant := LinearMap.ext fun a ↦ by
    rw [LinearMap.comp_apply, LinearMap.rTensor_sub, LinearMap.sub_apply,
      (h.isEquivariant.comp h'.isEquivariant).apply,
      (h'.isEquivariant.comp h.isEquivariant).apply, ← map_sub]
    rfl
  apply_algebraMap x := by simp [h.apply_algebraMap, h'.apply_algebraMap]

end IsTorsorDerivation

end Torsor

/-- The parameters as functions on a torsor over a chart. -/
def paramHom {R A : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
    (P : AffineTorsor k H (R ⊗[k] A)) : R →+* P :=
  (algebraMap (R ⊗[k] A) P).comp (algebraMap R (R ⊗[k] A))

/-- The constants as functions on a torsor over a chart. -/
theorem paramHom_algebraMap {R A : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
    (P : AffineTorsor k H (R ⊗[k] A)) (t : k) :
    paramHom P (algebraMap k R t) = algebraMap k P t := by
  rw [paramHom, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply k R (R ⊗[k] A),
    ← IsScalarTower.algebraMap_apply k (R ⊗[k] A) P]

/-- Scaling a map of the parameters scales its extension to a chart. -/
theorem rTensor_smul_param {R R' A : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] [CommRing A] [Algebra k A] (r : R') (d : R →ₗ[k] R') :
    (r • d).rTensor A = (r ⊗ₜ[k] (1 : A)) • d.rTensor A := by
  ext a b
  simp

variable {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] {f : R →ₐ[k] R'} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- A derivation along a map of families of torsors: a derivation of the parameters along their
map with compatible equivariant derivations of the torsor algebras, constant on the curve. -/
@[ext]
structure FamilyDerivation (h : TwoChartTorsor.Hom f T T') where
  /-- The derivation of the parameters. -/
  base : R →ₗ[k] R'
  /-- The derivation over the first chart. -/
  map₀ : T.P₀ →ₗ[k] T'.P₀
  /-- The derivation over the second chart. -/
  map₁ : T.P₁ →ₗ[k] T'.P₁
  /-- The derivation over the overlap. -/
  map : T.P →ₗ[k] T'.P
  leibniz : ∀ a b, base (a * b) = f a * base b + f b * base a
  isDerivation₀ : IsTorsorDerivation h.hom₀ (base.rTensor C.A₀) map₀
  isDerivation₁ : IsTorsorDerivation h.hom₁ (base.rTensor C.A₁) map₁
  isDerivation : IsTorsorDerivation h.homOverlap (base.rTensor C.A) map
  map_ι₀ : ∀ a, map (T.ι₀.toAlgHom a) = T'.ι₀.toAlgHom (map₀ a)
  map_ι₁ : ∀ a, map (T.ι₁.toAlgHom a) = T'.ι₁.toAlgHom (map₁ a)

namespace FamilyDerivation

variable {h : TwoChartTorsor.Hom f T T'}

instance : Zero (FamilyDerivation h) where
  zero :=
    { base := 0
      map₀ := 0
      map₁ := 0
      map := 0
      leibniz := fun a b ↦ by simp
      isDerivation₀ := by simpa using IsTorsorDerivation.zero h.hom₀
      isDerivation₁ := by simpa using IsTorsorDerivation.zero h.hom₁
      isDerivation := by simpa using IsTorsorDerivation.zero h.homOverlap
      map_ι₀ := fun a ↦ by simp
      map_ι₁ := fun a ↦ by simp }

instance : Add (FamilyDerivation h) where
  add x y :=
    { base := x.base + y.base
      map₀ := x.map₀ + y.map₀
      map₁ := x.map₁ + y.map₁
      map := x.map + y.map
      leibniz := fun a b ↦ by
        simp only [LinearMap.add_apply, x.leibniz, y.leibniz]
        ring
      isDerivation₀ := by simpa [LinearMap.rTensor_add] using x.isDerivation₀.add y.isDerivation₀
      isDerivation₁ := by simpa [LinearMap.rTensor_add] using x.isDerivation₁.add y.isDerivation₁
      isDerivation := by simpa [LinearMap.rTensor_add] using x.isDerivation.add y.isDerivation
      map_ι₀ := fun a ↦ by simp [x.map_ι₀, y.map_ι₀]
      map_ι₁ := fun a ↦ by simp [x.map_ι₁, y.map_ι₁] }

/-- The scaling of a derivation by the parameters of the target. -/
instance {S : Type*} [CommSemiring S] [Algebra S R'] : SMul S (FamilyDerivation h) where
  smul s x :=
    { base := algebraMap S R' s • x.base
      map₀ := paramHom T'.P₀ (algebraMap S R' s) • x.map₀
      map₁ := paramHom T'.P₁ (algebraMap S R' s) • x.map₁
      map := paramHom T'.P (algebraMap S R' s) • x.map
      leibniz := fun a b ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul, x.leibniz]
        ring
      isDerivation₀ := by
        rw [rTensor_smul_param]
        exact x.isDerivation₀.smul _
      isDerivation₁ := by
        rw [rTensor_smul_param]
        exact x.isDerivation₁.smul _
      isDerivation := by
        rw [rTensor_smul_param]
        exact x.isDerivation.smul _
      map_ι₀ := fun a ↦ by
        rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, x.map_ι₀,
          map_mul]
        congr 1
        refine Eq.trans ?_ (T'.ι₀.map_algebraMap _).symm
        simp [paramHom]
      map_ι₁ := fun a ↦ by
        rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, x.map_ι₁,
          map_mul]
        congr 1
        refine Eq.trans ?_ (T'.ι₁.map_algebraMap _).symm
        simp [paramHom] }

instance : Neg (FamilyDerivation h) where
  neg x := (-1 : ℤ) • x

instance : Sub (FamilyDerivation h) where
  sub x y := x + -y

/-- The four components. -/
def components (x : FamilyDerivation h) :
    (R →ₗ[k] R') × (T.P₀ →ₗ[k] T'.P₀) × (T.P₁ →ₗ[k] T'.P₁) × (T.P →ₗ[k] T'.P) :=
  (x.base, x.map₀, x.map₁, x.map)

theorem components_injective : Function.Injective (components (h := h)) := fun x y hxy ↦ by
  simp only [components, Prod.mk.injEq] at hxy
  exact FamilyDerivation.ext hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2

theorem components_zsmul (n : ℤ) (x : FamilyDerivation h) :
    (n • x).components = n • x.components := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
  refine LinearMap.ext fun a ↦ ?_
  · show algebraMap ℤ R' n • x.base a = n • x.base a
    simp
  · show paramHom T'.P₀ (algebraMap ℤ R' n) * x.map₀ a = n • x.map₀ a
    simp
  · show paramHom T'.P₁ (algebraMap ℤ R' n) * x.map₁ a = n • x.map₁ a
    simp
  · show paramHom T'.P (algebraMap ℤ R' n) * x.map a = n • x.map a
    simp

theorem components_nsmul (n : ℕ) (x : FamilyDerivation h) :
    (n • x).components = n • x.components := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
  refine LinearMap.ext fun a ↦ ?_
  · show algebraMap ℕ R' n • x.base a = n • x.base a
    simp
  · show paramHom T'.P₀ (algebraMap ℕ R' n) * x.map₀ a = n • x.map₀ a
    simp
  · show paramHom T'.P₁ (algebraMap ℕ R' n) * x.map₁ a = n • x.map₁ a
    simp
  · show paramHom T'.P (algebraMap ℕ R' n) * x.map a = n • x.map a
    simp

instance : AddCommGroup (FamilyDerivation h) :=
  components_injective.addCommGroup components rfl (fun _ _ ↦ rfl)
    (fun x ↦ (components_zsmul (-1) x).trans (neg_one_zsmul _))
    (fun x y ↦ by
      show x.components + ((-1 : ℤ) • y).components = _
      rw [components_zsmul, neg_one_zsmul, sub_eq_add_neg])
    (fun x n ↦ components_nsmul n x) fun x n ↦ components_zsmul n x

variable {S : Type*} [CommSemiring S] [Algebra S R'] (s : S) (x y : FamilyDerivation h)

@[simp] theorem zero_base : (0 : FamilyDerivation h).base = 0 := rfl
@[simp] theorem zero_map₀ : (0 : FamilyDerivation h).map₀ = 0 := rfl
@[simp] theorem zero_map₁ : (0 : FamilyDerivation h).map₁ = 0 := rfl
@[simp] theorem zero_map : (0 : FamilyDerivation h).map = 0 := rfl
@[simp] theorem add_base : (x + y).base = x.base + y.base := rfl
@[simp] theorem add_map₀ : (x + y).map₀ = x.map₀ + y.map₀ := rfl
@[simp] theorem add_map₁ : (x + y).map₁ = x.map₁ + y.map₁ := rfl
@[simp] theorem add_map : (x + y).map = x.map + y.map := rfl
theorem smul_base : (s • x).base = algebraMap S R' s • x.base := rfl
theorem smul_map₀ : (s • x).map₀ = paramHom T'.P₀ (algebraMap S R' s) • x.map₀ := rfl
theorem smul_map₁ : (s • x).map₁ = paramHom T'.P₁ (algebraMap S R' s) • x.map₁ := rfl
theorem smul_map : (s • x).map = paramHom T'.P (algebraMap S R' s) • x.map := rfl

instance : Module S (FamilyDerivation h) where
  one_smul x := by
    ext <;> simp [smul_base, smul_map₀, smul_map₁, smul_map]
  mul_smul s t x := by
    ext <;> simp [smul_base, smul_map₀, smul_map₁, smul_map, mul_assoc, Algebra.smul_def]
  smul_zero s := by
    ext <;> simp [smul_base, smul_map₀, smul_map₁, smul_map]
  smul_add s x y := by
    ext <;> simp [smul_base, smul_map₀, smul_map₁, smul_map]
  add_smul s t x := by
    ext <;> simp [smul_base, smul_map₀, smul_map₁, smul_map, add_mul, Algebra.smul_def]
  zero_smul x := by
    ext <;> simp [smul_base, smul_map₀, smul_map₁, smul_map]

instance {S' : Type*} [CommSemiring S'] [Algebra S S'] [Algebra S' R'] [IsScalarTower S S' R'] :
    IsScalarTower S S' (FamilyDerivation h) :=
  IsScalarTower.of_algebraMap_smul fun r x ↦ by
    ext a
    · simp only [smul_base, ← IsScalarTower.algebraMap_apply]
    · simp only [smul_map₀, ← IsScalarTower.algebraMap_apply]
    · simp only [smul_map₁, ← IsScalarTower.algebraMap_apply]
    · simp only [smul_map, ← IsScalarTower.algebraMap_apply]

/-- The derivation over the first chart on the parameters. -/
theorem map₀_paramHom (r : R) : x.map₀ (paramHom T.P₀ r) = paramHom T'.P₀ (x.base r) :=
  x.isDerivation₀.apply_algebraMap _

/-- The derivation over the second chart on the parameters. -/
theorem map₁_paramHom (r : R) : x.map₁ (paramHom T.P₁ r) = paramHom T'.P₁ (x.base r) :=
  x.isDerivation₁.apply_algebraMap _

/-- The derivation over the overlap on the parameters. -/
theorem map_paramHom (r : R) : x.map (paramHom T.P r) = paramHom T'.P (x.base r) :=
  x.isDerivation.apply_algebraMap _

end FamilyDerivation

/-- The Atiyah algebra of a family of torsors: the derivations of the family. -/
abbrev Atiyah (T : TwoChartTorsor H C R) : Type u :=
  FamilyDerivation (TwoChartTorsor.Hom.id T)

namespace Atiyah

open FamilyDerivation

/-- The commutator. -/
instance : Bracket (Atiyah T) (Atiyah T) where
  bracket x y :=
    { base := x.base ∘ₗ y.base - y.base ∘ₗ x.base
      map₀ := x.map₀ ∘ₗ y.map₀ - y.map₀ ∘ₗ x.map₀
      map₁ := x.map₁ ∘ₗ y.map₁ - y.map₁ ∘ₗ x.map₁
      map := x.map ∘ₗ y.map - y.map ∘ₗ x.map
      leibniz := fun a b ↦ by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, x.leibniz, y.leibniz, map_add,
          AlgHom.id_apply]
        ring
      isDerivation₀ := by
        rw [LinearMap.rTensor_sub, LinearMap.rTensor_comp, LinearMap.rTensor_comp]
        exact x.isDerivation₀.lie (fun _ ↦ rfl) y.isDerivation₀
      isDerivation₁ := by
        rw [LinearMap.rTensor_sub, LinearMap.rTensor_comp, LinearMap.rTensor_comp]
        exact x.isDerivation₁.lie (fun _ ↦ rfl) y.isDerivation₁
      isDerivation := by
        rw [LinearMap.rTensor_sub, LinearMap.rTensor_comp, LinearMap.rTensor_comp]
        exact x.isDerivation.lie (fun _ ↦ rfl) y.isDerivation
      map_ι₀ := fun a ↦ by simp [x.map_ι₀, y.map_ι₀]
      map_ι₁ := fun a ↦ by simp [x.map_ι₁, y.map_ι₁] }

variable (x y : Atiyah T)

theorem lie_base : ⁅x, y⁆.base = x.base ∘ₗ y.base - y.base ∘ₗ x.base := rfl
theorem lie_map₀ : ⁅x, y⁆.map₀ = x.map₀ ∘ₗ y.map₀ - y.map₀ ∘ₗ x.map₀ := rfl
theorem lie_map₁ : ⁅x, y⁆.map₁ = x.map₁ ∘ₗ y.map₁ - y.map₁ ∘ₗ x.map₁ := rfl
theorem lie_map : ⁅x, y⁆.map = x.map ∘ₗ y.map - y.map ∘ₗ x.map := rfl

instance : LieRing (Atiyah T) where
  add_lie x y z := by
    ext <;> simp [lie_base, lie_map₀, lie_map₁, lie_map] <;> abel
  lie_add x y z := by
    ext <;> simp [lie_base, lie_map₀, lie_map₁, lie_map] <;> abel
  lie_self x := by
    ext <;> simp [lie_base, lie_map₀, lie_map₁, lie_map]
  leibniz_lie x y z := by
    ext <;> simp [lie_base, lie_map₀, lie_map₁, lie_map] <;> abel

/-- The anchor: the Atiyah algebra acts on the parameters. -/
instance : LieRingModule (Atiyah T) R where
  bracket x r := x.base r
  add_lie _ _ _ := rfl
  lie_add x r s := map_add x.base r s
  leibniz_lie x y r := by
    show x.base (y.base r) = (x.base (y.base r) - y.base (x.base r)) + y.base (x.base r)
    abel

theorem lie_apply (r : R) : ⁅x, r⁆ = x.base r := rfl

instance : LieRinehartRing R (Atiyah T) where
  lie_smul_eq_mul' a b x := rfl
  leibniz_mul_right' x a b := by
    rw [lie_apply, x.leibniz, smul_eq_mul, lie_apply, lie_apply, mul_comm (x.base a)]
    rfl
  leibniz_smul_right' x y a := by
    ext b
    · simp only [lie_base, smul_base, lie_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, x.leibniz, add_base,
        Algebra.algebraMap_self, RingHom.id_apply, AlgHom.id_apply]
      ring
    · have hid : ∀ c, (TwoChartTorsor.Hom.id T).hom₀.toAlgHom c = c := fun _ ↦ rfl
      simp only [lie_map₀, smul_map₀, lie_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, x.isDerivation₀.leibniz, add_map₀,
        Algebra.algebraMap_self, RingHom.id_apply, x.map₀_paramHom, hid]
      ring
    · have hid : ∀ c, (TwoChartTorsor.Hom.id T).hom₁.toAlgHom c = c := fun _ ↦ rfl
      simp only [lie_map₁, smul_map₁, lie_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, x.isDerivation₁.leibniz, add_map₁,
        Algebra.algebraMap_self, RingHom.id_apply, x.map₁_paramHom, hid]
      ring
    · have hid : ∀ c, (TwoChartTorsor.Hom.id T).homOverlap.toAlgHom c = c := fun _ ↦ rfl
      simp only [lie_map, smul_map, lie_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, x.isDerivation.leibniz, add_map,
        Algebra.algebraMap_self, RingHom.id_apply, x.map_paramHom, hid]
      ring

instance : LieAlgebra k (Atiyah T) where
  lie_smul t x y := by
    ext b
    · simp [lie_base, smul_base, smul_sub]
    · simp [lie_map₀, smul_map₀, paramHom_algebraMap, smul_sub]
    · simp [lie_map₁, smul_map₁, paramHom_algebraMap, smul_sub]
    · simp [lie_map, smul_map, paramHom_algebraMap, smul_sub]

instance : IsScalarTower k R (Atiyah T) where
  smul_assoc t r x := by
    ext b
    · simp [smul_base]
    · simp [smul_map₀, paramHom_algebraMap, Algebra.smul_def, mul_assoc]
    · simp [smul_map₁, paramHom_algebraMap, Algebra.smul_def, mul_assoc]
    · simp [smul_map, paramHom_algebraMap, Algebra.smul_def, mul_assoc]

instance : LieModule k (Atiyah T) R where
  smul_lie t x r := by
    show (t • x).base r = t • x.base r
    simp [smul_base]
  lie_smul t x r := x.base.map_smul t r

instance : LieRinehartAlgebra k R (Atiyah T) where

end Atiyah

end SatakeTheory.CoarseFunctor
