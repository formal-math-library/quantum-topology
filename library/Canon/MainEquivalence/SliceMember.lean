import Canon.Lemmas.MainEquivalence.Separated.FamilyDictionary
import Canon.MainEquivalence.SliceBundle

/-!
# The members of a slice

A bundle with connection under a Levi subgroup, with forms `A` and `B` of weights `1` and `-1`,
gives the connections `∇ + a A + b B`. A local system is a member of this slice if a map of the
bundle carries one of these connections to its connection.

## Main definitions

* `MainEquivalence.SliceBundle.IsMember`: maps that carry the connection `∇ + a A + b B`.
* `MainEquivalence.SliceBundle.frame`: the rational points of members.
* `MainEquivalence.SliceBundle.Member`: the ways in which a local system is a member.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra
  TensorProduct
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

universe u

namespace MainEquivalence.SliceBundle

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ} {F : Type u} [Field F] [Algebra k F]
  {D : Derivation k F F} {V : WeightRep P.torus n} {l : Λ →+ ℤ}

section Families

variable {C : TwoChartCurve k} {E : C.CoordinateFields} {ψ : k ⊗[k] C.A →ₐ[k] F}
  {S : SliceBundle E ψ D V l} {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
  [Algebra k B'] {U : TwoChartTorsor H C B} {U' : TwoChartTorsor H C B'}

variable (S) in
/-- The map `φ` carries the connection `∇ + a A + b B` to `K`. -/
structure IsMember (φ : TwoChartTorsor.Hom (Algebra.ofId k B) S.torsor U) (K : FamilyConnection E U)
    (a b : B) : Prop where
  apply₀ : ∀ x, K.conn₀ (φ.map₀ x) = φ.map₀ ((S.conn 0).conn₀ x) +
    algebraMap (B ⊗[k] C.A₀) U.P₀ (a ⊗ₜ 1) * φ.map₀ ((S.conn 1).conn₀ x - (S.conn 0).conn₀ x) +
    algebraMap (B ⊗[k] C.A₀) U.P₀ (b ⊗ₜ 1) * φ.map₀ ((S.conn (-1)).conn₀ x - (S.conn 0).conn₀ x)
  apply₁ : ∀ x, K.conn₁ (φ.map₁ x) = φ.map₁ ((S.conn 0).conn₁ x) +
    algebraMap (B ⊗[k] C.A₁) U.P₁ (a ⊗ₜ 1) * φ.map₁ ((S.conn 1).conn₁ x - (S.conn 0).conn₁ x) +
    algebraMap (B ⊗[k] C.A₁) U.P₁ (b ⊗ₜ 1) * φ.map₁ ((S.conn (-1)).conn₁ x - (S.conn 0).conn₁ x)

/-- Horizontal maps carry members to members. -/
theorem IsMember.comp {φ : TwoChartTorsor.Hom (Algebra.ofId k B) S.torsor U}
    {K : FamilyConnection E U} {a b : B} (hφ : S.IsMember φ K a b) {g : B →ₐ[k] B'}
    {h : TwoChartTorsor.Hom g U U'} {K' : FamilyConnection E U'} (hh : h.IsHorizontal K K')
    {φ' : TwoChartTorsor.Hom (Algebra.ofId k B') S.torsor U'} (h₀ : φ'.map₀ = h.map₀.comp φ.map₀)
    (h₁ : φ'.map₁ = h.map₁.comp φ.map₁) : S.IsMember φ' K' (g a) (g b) where
  apply₀ x := by
    have e : K'.conn₀ (h.map₀ (φ.map₀ x)) = h.map₀ (K.conn₀ (φ.map₀ x)) :=
      (hh.isRestriction₀ _).trans (by rw [map_one, one_mul]; rfl)
    simp only [h₀, AlgHom.comp_apply, e, hφ.apply₀, map_add, map_mul, h.map_algebraMap₀,
      Algebra.TensorProduct.map_tmul, map_one]
  apply₁ x := by
    have e : K'.conn₁ (h.map₁ (φ.map₁ x)) = h.map₁ (K.conn₁ (φ.map₁ x)) :=
      (hh.isRestriction₁ _).trans (by rw [map_one, one_mul]; rfl)
    simp only [h₁, AlgHom.comp_apply, e, hφ.apply₁, map_add, map_mul, h.map_algebraMap₁,
      Algebra.TensorProduct.map_tmul, map_one]

variable (S) in
private theorem exists_frame (φ : TwoChartTorsor.Hom (Algebra.ofId k B) S.torsor U) :
    ∃! u : U.P.A →ₐ[k] B ⊗[k] F,
      u.comp φ.map = Algebra.TensorProduct.includeRight.comp
        (S.point.eval.comp S.reduction.hom.toAlgHom) ∧
      u.comp (IsScalarTower.toAlgHom k (B ⊗[k] C.A) U.P.A) =
        Algebra.TensorProduct.map (AlgHom.id k B) (ψ.comp Algebra.TensorProduct.includeRight) :=
  φ.homOverlap.existsUnique_algHom _ _ fun x => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, S.reduction.hom.map_algebraMap,
      S.point.eval_algebraMap]
    exact DFunLike.congr_fun (Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun a =>
      by simp) : Algebra.TensorProduct.includeRight.comp (ψ.comp (AlgHom.id k _)) =
        (Algebra.TensorProduct.map (AlgHom.id k B) (ψ.comp Algebra.TensorProduct.includeRight)).comp
          (Algebra.TensorProduct.map (Algebra.ofId k B) (AlgHom.id k C.A))) x

variable (S) in
/-- The rational point of the bundle of a slice gives one of each bundle to which it maps. -/
def frame (φ : TwoChartTorsor.Hom (Algebra.ofId k B) S.torsor U) : U.P.A →ₐ[k] B ⊗[k] F :=
  (S.exists_frame φ).choose

theorem frame_comp (φ : TwoChartTorsor.Hom (Algebra.ofId k B) S.torsor U) :
    (S.frame φ).comp φ.map = Algebra.TensorProduct.includeRight.comp
      (S.point.eval.comp S.reduction.hom.toAlgHom) :=
  (S.exists_frame φ).choose_spec.1.1

theorem frame_algebraMap (φ : TwoChartTorsor.Hom (Algebra.ofId k B) S.torsor U) (x : B ⊗[k] C.A) :
    S.frame φ (algebraMap _ U.P.A x) =
      Algebra.TensorProduct.map (AlgHom.id k B) (ψ.comp Algebra.TensorProduct.includeRight) x :=
  DFunLike.congr_fun (S.exists_frame φ).choose_spec.1.2 x

end Families

variable [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} {S : SliceBundle E ψ D V l}
  {ρ ρ' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

variable (S ρ) in
/-- A map of the bundle of a slice to a local system that carries one of the connections of the
slice to its connection. -/
@[ext]
structure Member where
  /-- The coefficient of the form of weight `1`. -/
  pos : ρ.toBunPoint.algebra
  /-- The coefficient of the form of weight `-1`. -/
  neg : ρ.toBunPoint.algebra
  /-- The map of bundles. -/
  hom : TwoChartTorsor.Hom (Algebra.ofId k ρ.toBunPoint.algebra) S.torsor
    (restriction C ρ.toBunPoint).family
  isMember (K) (_ : IsConnectionOf K ρ.connection) : S.IsMember hom K pos neg

/-- Maps of local systems carry members to members. -/
def Member.map (x : S.Member ρ) (m : ρ ⟶ ρ') : S.Member ρ' where
  pos := m.toBunHom.map.hom x.pos
  neg := m.toBunHom.map.hom x.neg
  hom :=
    let h := ((restriction C ρ.toBunPoint).hom (restriction C ρ'.toBunPoint) m.toBunHom).comp x.hom
    let e : m.toBunHom.map.hom.comp (Algebra.ofId k _) = Algebra.ofId k _ := Subsingleton.elim _ _
    ⟨h.map₀, h.map₁, h.map, e ▸ h.map_algebraMap₀, e ▸ h.map_algebraMap₁, e ▸ h.map_algebraMap,
      h.isEquivariant₀, h.isEquivariant₁, h.isEquivariant, h.comm₀, h.comm₁⟩
  isMember K' hK' := by
    obtain ⟨K, hK⟩ := exists_isConnectionOf E (restriction C ρ.toBunPoint) ρ.connection
    exact (x.isMember K hK).comp (isHorizontal_hom hK hK' m) rfl rfl

end MainEquivalence.SliceBundle

end
