import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Action
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.PowerGroup

/-!
# Representations of a power as comodules

A representation of the power `Gᵐ` of an affine group is given by `m` commuting coactions of the
functions on `G`.  It is a comodule over the functions `K` of any group with the points of `Gᵐ`: the
coaction is the action of the universal point, the one with values in `K`.

## Main definitions and results

* `SatakeTheory.powerComodule`
* `SatakeTheory.exists_powerComodule`
-/

universe u

open CategoryTheory DerivedGeometry LanglandsStatement LanglandsTheory HopfAlgebra
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {H K : Type u} [CommRing H] [HopfAlgebra k H] [CommRing K]
  [HopfAlgebra k K] {m : ℕ} (e : affineGroupFunctor k K ⟶ powerGroup k H m)
  (V : PowerRepresentation k H m)

/-- The action of the universal point of a group with a homomorphism to `Gᵐ`. -/
def powerCoact : V.carrier →ₗ[k] V.carrier ⊗[k] K :=
  (TensorProduct.comm k K V.carrier).toLinearMap ∘ₗ
    (V.action (CommAlgCat.of k K)
      (e.app (CommAlgCat.of k K) (universalPoint k K))).restrictScalars k ∘ₗ
        TensorProduct.mk k K V.carrier 1

/-- A point acts by the value at it of the action of the universal point. -/
theorem action_ofAlgHom {R : CommAlgCat.{u} k} (f : K →ₐ[k] R) (v : V.carrier) :
    V.action R (e.app R (Points.ofAlgHom k K f)) (1 ⊗ₜ v) =
      TensorProduct.comm k V.carrier R (f.toLinearMap.lTensor V.carrier (powerCoact e V v)) := by
  have h := RepresentationAction.action_natural V (R := CommAlgCat.of k K)
    (CommAlgCat.ofHom f) (e.app (CommAlgCat.of k K) (universalPoint k K)) (1 ⊗ₜ v)
  have hn := ConcreteCategory.congr_hom (e.naturality (CommAlgCat.ofHom f)) (universalPoint k K)
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at h
  refine (congrArg (fun g => V.action R g (1 ⊗ₜ v)) hn).trans (h.symm.trans ?_)
  have hc : ∀ t : K ⊗[k] V.carrier, f.toLinearMap.rTensor V.carrier t =
      TensorProduct.comm k V.carrier R
        (f.toLinearMap.lTensor V.carrier (TensorProduct.comm k K V.carrier t)) := fun t => by
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r w => simp
  exact hc _

/-- A point `f` acts on a value at `f'` by the value of the coaction at the pair. -/
theorem action_lTensor {R : CommAlgCat.{u} k} (f f' : K →ₐ[k] R) (t : V.carrier ⊗[k] K) :
    V.action R (e.app R (Points.ofAlgHom k K f))
        (TensorProduct.comm k V.carrier R (f'.toLinearMap.lTensor V.carrier t)) =
      TensorProduct.comm k V.carrier R ((LinearMap.mul' k R ∘ₗ
        TensorProduct.map f.toLinearMap f'.toLinearMap).lTensor V.carrier
          (TensorProduct.assoc k V.carrier K K ((powerCoact e V).rTensor K t))) := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul w x =>
    have h1 : TensorProduct.comm k V.carrier R (f'.toLinearMap.lTensor V.carrier (w ⊗ₜ[k] x)) =
        f' x • ((1 : R) ⊗ₜ[k] w) := by
      simp [TensorProduct.smul_tmul']
    rw [h1, map_smul, action_ofAlgHom, LinearMap.rTensor_tmul]
    generalize powerCoact e V w = s
    induction s with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, smul_add, hx, hy]
    | tmul z y => simp [TensorProduct.smul_tmul', mul_comm]

/-- A representation of `Gᵐ` as a comodule over the functions of a group with a homomorphism to
`Gᵐ`. -/
def powerComodule : FDComod.{u, u} k K where
  carrier := V.carrier
  coact := powerCoact e V
  coassoc := LinearMap.ext fun v => by
    let f₁ : K →ₐ[k] K ⊗[k] K := Algebra.TensorProduct.includeLeft
    let f₂ : K →ₐ[k] K ⊗[k] K := Algebra.TensorProduct.includeRight
    let R := CommAlgCat.of k (K ⊗[k] K)
    have h1 : LinearMap.mul' k (K ⊗[k] K) ∘ₗ TensorProduct.map f₁.toLinearMap f₂.toLinearMap =
        LinearMap.id := TensorProduct.ext' fun a b => by simp [f₁, f₂]
    have h2 : Points.ofAlgHom k K f₁ * Points.ofAlgHom k K f₂ =
        Points.ofAlgHom k K (Bialgebra.comulAlgHom k K) := by
      refine (PowerGroup.pointsEquiv k K (K ⊗[k] K)).injective (AlgHom.toLinearMap_injective ?_)
      exact congrArg (· ∘ₗ Coalgebra.comul (R := k) (A := K)) h1
    have h3 := action_lTensor e V (R := R) f₁ f₂ (powerCoact e V v)
    have h4 := action_ofAlgHom e V (R := R) (Bialgebra.comulAlgHom k K) v
    have h5 : V.action R (e.app R (Points.ofAlgHom k K (Bialgebra.comulAlgHom k K))) (1 ⊗ₜ v) =
        V.action R (e.app R (Points.ofAlgHom k K f₁))
          (V.action R (e.app R (Points.ofAlgHom k K f₂)) (1 ⊗ₜ v)) := by
      rw [← h2]
      exact (congrArg (fun g => V.action R g (1 ⊗ₜ v)) (map_mul (e.app R).hom _ _)).trans
        (LinearMap.congr_fun (RepresentationAction.action_mul V _ _) _)
    rw [action_ofAlgHom e V (R := R) f₂, h3, h4, h1, LinearMap.lTensor_id] at h5
    exact ((TensorProduct.comm k V.carrier (K ⊗[k] K)).injective h5).symm
  counit := LinearMap.ext fun v => by
    let R := CommAlgCat.of k k
    have h1 : Points.ofAlgHom k K (Bialgebra.counitAlgHom k K) = 1 :=
      (PowerGroup.pointsEquiv k K k).injective (AlgHom.ext fun _ => rfl)
    have h2 := action_ofAlgHom e V (R := R) (Bialgebra.counitAlgHom k K) v
    rw [h1] at h2
    have h3 : V.action R (e.app R (1 : Points k K k)) (1 ⊗ₜ v) = (1 : k) ⊗ₜ[k] v :=
      (congrArg (fun g => V.action R g (1 ⊗ₜ v)) (map_one (e.app R).hom)).trans
        (LinearMap.congr_fun (RepresentationAction.action_one V) _)
    exact (TensorProduct.comm k V.carrier k).injective (h2.symm.trans h3)

/-- **A representation of the power `Gᵐ` is a comodule** over the functions of a group with the
points of `Gᵐ`. -/
theorem exists_powerComodule (e : affineGroupFunctor k K ≅ powerGroup k H m)
    (V : PowerRepresentation k H m) :
    ∃ (M : FDComod.{u, u} k K) (φ : V.carrier ≃ₗ[k] M.carrier), ∀ (R : CommAlgCat.{u} k)
      (g : (affineGroupFunctor k K).obj R) (v : V.carrier),
        φ.toLinearMap.lTensor R (V.action R (e.hom.app R g) (1 ⊗ₜ v)) =
          (PowerRepresentation.ofComodule M).action R (fun _ => g) (1 ⊗ₜ φ v) := by
  refine ⟨powerComodule e.hom V, LinearEquiv.refl k V.carrier, fun R g v => ?_⟩
  have hg : Points.ofAlgHom k K (PowerGroup.pointsEquiv k K R g) = g :=
    (PowerGroup.pointsEquiv k K R).left_inv g
  have h := action_ofAlgHom e.hom V (PowerGroup.pointsEquiv k K R g) v
  rw [hg] at h
  refine (LinearMap.congr_fun (LinearMap.lTensor_id R V.carrier) _).trans (h.trans ?_)
  have h1 : (PowerRepresentation.ofComodule (powerComodule e.hom V)).action R (fun _ => g) =
      (PowerRepresentation.ofComodule (powerComodule e.hom V)).factorAction R 0 g := by
    simp [PowerRepresentation.action]
  rw [h1]
  exact ((RepresentationAction.factorAction_tmul (PowerRepresentation.ofComodule
    (powerComodule e.hom V)) 0 g 1 v).trans (one_smul _ _)).symm

end SatakeTheory

end
