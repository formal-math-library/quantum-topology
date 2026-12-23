/-
Derivations along maps of affine torsors as maps to the dual numbers.
-/
import Canon.Lemmas.AffineGroup.TorsorLifting.SplitForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Basic

/-!
# Derivations of torsors and the dual numbers

Let a torsor `E` over `B'[ε]` be the base change of a torsor `P'` over `B'`.  The maps of torsors
`P → E` which reduce to a map `g : P → P'` are the maps `g + ε δ` for the equivariant derivations
`δ` along `g`.

* `SatakeTheory.CoarseFunctor.IsDualBase`: the extension `B'[ε]` of the base.
* `SatakeTheory.CoarseFunctor.IsDualBase.exists_part`: the coefficient of `ε` on `E`.
* `SatakeTheory.CoarseFunctor.IsDualBase.isTorsorDerivation`,
  `SatakeTheory.CoarseFunctor.IsDualBase.exists_hom`: the correspondence.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H B B' D : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [CommRing D] [Algebra k D]

/-- The algebra `D` consists of the elements `x + ε y` for unique `x`, `y` in `B'`. -/
structure IsDualBase (σ : B' →ₐ[k] D) (ρ : D →ₐ[k] B') (p : D →ₗ[k] B') (ε : D) : Prop where
  /-- The constant of an element of `B'`. -/
  retract : ∀ x, ρ (σ x) = x
  /-- The coefficient of `ε` is linear over `B'`. -/
  part_mul : ∀ x y, p (σ x * y) = x * p y
  /-- Constants have no coefficient of `ε`. -/
  part_one : p 1 = 0
  /-- The coefficient of `ε` of `ε`. -/
  part_epsilon : p ε = 1
  /-- The square of `ε` is zero. -/
  mul_self : ε * ε = 0
  /-- The decomposition of an element. -/
  decomp : ∀ x, x = σ (ρ x) + ε * σ (p x)

namespace IsDualBase

variable {σ : B' →ₐ[k] D} {ρ : D →ₐ[k] B'} {p : D →ₗ[k] B'} {ε : D} {ψ : B →ₐ[k] B'}
  {v : B →ₐ[k] D} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} {E : AffineTorsor k H D}
  (h : IsDualBase σ ρ p ε) (s : AffineTorsor.Hom σ P' E)

include h

/-- **The coefficient of `ε`** on the trivial deformation of a torsor. -/
theorem exists_part (r : AffineTorsor.Hom ρ E P') (hrs : ∀ a, r.toAlgHom (s.toAlgHom a) = a) :
    ∃ π : E →ₗ[k] P', (∀ x a, π (algebraMap D E x * s.toAlgHom a) = algebraMap B' P' (p x) * a) ∧
      (∀ z, P'.coaction.coact (π z) = π.rTensor H (E.coaction.coact z)) ∧
      ∀ z, z = s.toAlgHom (r.toAlgHom z) + algebraMap D E ε * s.toAlgHom (π z) := by
  obtain ⟨π, hπ, hπ'⟩ := s.exists_component p h.part_mul
  refine ⟨π, hπ, hπ', fun z ↦ ?_⟩
  induction z using s.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, mul_add]
    rw [add_add_add_comm, ← hx, ← hy]
  | mul x a =>
    rw [hπ, map_mul r.toAlgHom, hrs, r.map_algebraMap, map_mul s.toAlgHom, map_mul s.toAlgHom,
      s.map_algebraMap, s.map_algebraMap, ← mul_assoc, ← add_mul, ← map_mul, ← map_add,
      ← h.decomp x]

/-- The coefficient of `ε` is determined. -/
theorem eq_of_epsilon_mul_eq {a b : P'} (hab : algebraMap D E ε * s.toAlgHom a =
    algebraMap D E ε * s.toAlgHom b) : a = b := by
  obtain ⟨π, hπ, -⟩ := s.exists_component p h.part_mul
  have := congrArg π hab
  rwa [hπ, hπ, h.part_epsilon, map_one, one_mul, one_mul] at this

/-- **A map to the trivial deformation is a derivation along its reduction.** -/
theorem isTorsorDerivation {g : AffineTorsor.Hom ψ P P'} {r : AffineTorsor.Hom ρ E P'}
    {π : E →ₗ[k] P'}
    (hπ : ∀ x a, π (algebraMap D E x * s.toAlgHom a) = algebraMap B' P' (p x) * a)
    (hπ' : ∀ z, P'.coaction.coact (π z) = π.rTensor H (E.coaction.coact z))
    (hdec : ∀ z, z = s.toAlgHom (r.toAlgHom z) + algebraMap D E ε * s.toAlgHom (π z))
    (F : AffineTorsor.Hom v P E) (hF : ∀ a, r.toAlgHom (F.toAlgHom a) = g.toAlgHom a) :
    IsTorsorDerivation g (p ∘ₗ v.toLinearMap) (π ∘ₗ F.toAlgHom.toLinearMap) where
  leibniz a b := by
    have hε : algebraMap D E ε * algebraMap D E ε = 0 := by rw [← map_mul, h.mul_self, map_zero]
    have h₀ : ∀ a, π (s.toAlgHom a) = 0 := fun a ↦ by simpa [h.part_one] using hπ 1 a
    have h₁ : ∀ a, π (algebraMap D E ε * s.toAlgHom a) = a := fun a ↦ by
      simpa [h.part_epsilon] using hπ ε a
    have key : ∀ a, F.toAlgHom a = s.toAlgHom (g.toAlgHom a) +
        algebraMap D E ε * s.toAlgHom (π (F.toAlgHom a)) := fun a ↦ (hdec _).trans (by rw [hF])
    have hab : F.toAlgHom (a * b) = s.toAlgHom (g.toAlgHom a * g.toAlgHom b) +
        algebraMap D E ε * s.toAlgHom
          (g.toAlgHom a * π (F.toAlgHom b) + g.toAlgHom b * π (F.toAlgHom a)) := by
      rw [map_mul F.toAlgHom, map_mul s.toAlgHom, map_add, map_mul s.toAlgHom, map_mul s.toAlgHom]
      linear_combination (F.toAlgHom b) * key a +
        (s.toAlgHom (g.toAlgHom a) + algebraMap D E ε * s.toAlgHom (π (F.toAlgHom a))) * key b +
        (s.toAlgHom (π (F.toAlgHom a)) * s.toAlgHom (π (F.toAlgHom b))) * hε
    show π (F.toAlgHom (a * b)) = _
    rw [hab, map_add, h₀, h₁, zero_add]
    rfl
  isEquivariant := LinearMap.ext fun a ↦ by
    show (π ∘ₗ F.toAlgHom.toLinearMap).rTensor H (P.coaction.coact a) =
      P'.coaction.coact (π (F.toAlgHom a))
    rw [LinearMap.rTensor_comp_apply, F.isEquivariant.apply, hπ']
    rfl
  apply_algebraMap b := by
    show π (F.toAlgHom (algebraMap B P b)) = _
    simpa [F.map_algebraMap] using hπ (v b) 1

/-- **A derivation along a map gives a map to the trivial deformation.** -/
theorem exists_hom {g : AffineTorsor.Hom ψ P P'} {d : B →ₗ[k] B'} {δ : P →ₗ[k] P'}
    (hδ : IsTorsorDerivation g d δ) (hv : ∀ b, v b = σ (ψ b) + ε * σ (d b)) :
    ∃ F : AffineTorsor.Hom v P E, ∀ a, F.toAlgHom a = s.toAlgHom (g.toAlgHom a) +
      algebraMap D E ε * s.toAlgHom (δ a) := by
  have hε : algebraMap D E ε * algebraMap D E ε = 0 := by rw [← map_mul, h.mul_self, map_zero]
  have hone : δ 1 = 0 := by simpa using hδ.leibniz 1 1
  let L : P →ₗ[k] E := s.toAlgHom.toLinearMap ∘ₗ g.toAlgHom.toLinearMap +
    LinearMap.mulLeft k (algebraMap D E ε) ∘ₗ s.toAlgHom.toLinearMap ∘ₗ δ
  have hL : ∀ a, L a = s.toAlgHom (g.toAlgHom a) + algebraMap D E ε * s.toAlgHom (δ a) :=
    fun a ↦ rfl
  refine ⟨⟨AlgHom.ofLinearMap L (by simp [hL, hone]) fun a b ↦ ?_, ?_, fun b ↦ ?_⟩, fun a ↦ rfl⟩
  · rw [hL, hL, hL, hδ.leibniz, map_mul, map_mul, map_add, map_mul s.toAlgHom, map_mul s.toAlgHom]
    linear_combination -(s.toAlgHom (δ a) * s.toAlgHom (δ b)) * hε
  · refine LinearMap.ext fun a ↦ ?_
    show L.rTensor H (P.coaction.coact a) = E.coaction.coact (L a)
    have h₁ : E.coaction.coact (algebraMap D E ε * s.toAlgHom (δ a)) =
        (LinearMap.mulLeft k (algebraMap D E ε)).rTensor H
          (E.coaction.coact (s.toAlgHom (δ a))) :=
      ((E.isAlgebraCoaction.isEquivariant_mulLeft (E.isTorsor.isInvariantOver ε)).apply _).symm
    have h₂ : ∀ a, E.coaction.coact (s.toAlgHom a) =
        s.toAlgHom.toLinearMap.rTensor H (P'.coaction.coact a) :=
      fun a ↦ (s.isEquivariant.apply a).symm
    have h₃ : P'.coaction.coact (g.toAlgHom a) =
        g.toAlgHom.toLinearMap.rTensor H (P.coaction.coact a) := (g.isEquivariant.apply a).symm
    rw [hL, map_add, h₂, h₃, h₁, h₂, ← hδ.isEquivariant.apply a]
    simp only [L, LinearMap.rTensor_add, LinearMap.add_apply, LinearMap.rTensor_comp_apply]
  · show L (algebraMap B P b) = _
    rw [hL, hδ.apply_algebraMap, g.map_algebraMap, s.map_algebraMap, s.map_algebraMap, hv, map_add,
      map_mul]

end IsDualBase

end SatakeTheory.CoarseFunctor
