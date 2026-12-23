/-
From a product of states to a linear map on the skein algebra of a marked surface.
-/
import Canon.Lemmas.MarkedSurface.StateSum.Basic
import Canon.Lemmas.MarkedSurface.SkeinBasic

/-!
# The linear map from the skein algebra to the module of states

A state sum `N` on the curve diagrams of a marked surface `(S, M)` satisfies the linear relations
of the skein algebra.  When the module of states carries a bilinear product which is commutative
and associative, has the state of the empty diagram as unit and is multiplicative on transverse
unions, the module of states is a commutative ring in which `N` satisfies all the defining
relations of the skein algebra.  The universal property of the skein algebra then gives a ring
homomorphism, hence a `ℤ`-linear map `Φ` from the skein algebra to the module of states with
`Φ ⟨K⟩ = N K` for every curve diagram `K`.

## Main results

* `LinearMap.exists_commRing_addEquiv_of_mul`: a commutative and associative bilinear product with
  a unit on an abelian group is the product of a commutative ring on that group.
* `MarkedSurface.IsStateSum.exists_linearMap_of_mul`: the linear map `Φ`, from a product on the
  module of states.
-/

/-- A bilinear product on an abelian group `V` that is commutative and associative and has a left
unit `e` is the product of a commutative ring: there are a commutative ring `R` and an isomorphism
`f` of abelian groups from `R` to `V` that carries the product of `R` to the given product and
`1` to `e`. -/
theorem LinearMap.exists_commRing_addEquiv_of_mul.{u} {V : Type u} [AddCommGroup V]
    (mul : V →ₗ[ℤ] V →ₗ[ℤ] V) (e : V) (hcomm : ∀ x y, mul x y = mul y x)
    (hassoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)) (hone : ∀ x, mul e x = x) :
    ∃ (R : Type u) (_ : CommRing R) (f : R ≃+ V),
      (∀ x y, f (x * y) = mul (f x) (f y)) ∧ f 1 = e := by
  let inst : CommRing V :=
    { (inferInstance : AddCommGroup V) with
      mul := fun x y => mul x y
      one := e
      left_distrib := fun x y z => map_add (mul x) y z
      right_distrib := fun x y z => by
        change mul (x + y) z = mul x z + mul y z
        rw [map_add, LinearMap.add_apply]
      zero_mul := fun x => by
        change mul 0 x = 0
        rw [map_zero, LinearMap.zero_apply]
      mul_zero := fun x => map_zero (mul x)
      mul_assoc := hassoc
      one_mul := hone
      mul_one := fun x => (hcomm x e).trans (hone x)
      mul_comm := hcomm }
  exact ⟨V, inst, AddEquiv.refl V, fun _ _ => rfl, rfl⟩

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S} {N : Set S → StateModule M}

/-- Let `N` be a state sum on the curve diagrams of the marked surface `(S, M)`, and let `mul` be
a bilinear product on the module of states that is commutative and associative, has `N ∅` as a
unit, and satisfies `N (K ∪ L) = mul (N K) (N L)` for transverse curve diagrams `K` and `L`
whose union is a curve diagram.  Then there is a `ℤ`-linear map `Φ` from the skein algebra to the
module of states with `Φ ⟨K⟩ = N K` for every curve diagram `K`. -/
theorem IsStateSum.exists_linearMap_of_mul (hN : IsStateSum M N)
    (mul : StateModule M →ₗ[ℤ] StateModule M →ₗ[ℤ] StateModule M)
    (hmul : ∀ K L, IsCurveDiagram M K → IsCurveDiagram M L → Transverse M K L →
      IsCurveDiagram M (K ∪ L) → N (K ∪ L) = mul (N K) (N L))
    (hcomm : ∀ x y, mul x y = mul y x) (hassoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hone : ∀ x, mul (N ∅) x = x) :
    ∃ Φ : SkeinAlgebra M →ₗ[ℤ] StateModule M,
      ∀ K, IsCurveDiagram M K → Φ (SkeinAlgebra.mk M K) = N K := by
  obtain ⟨R, _, f, hf, hf1⟩ := LinearMap.exists_commRing_addEquiv_of_mul mul (N ∅) hcomm hassoc hone
  have hsmul : ∀ (n : ℤ) (y : StateModule M), f.symm (n • y) = (n : R) * f.symm y := fun n y => by
    rw [map_zsmul, zsmul_eq_mul]
  obtain ⟨F, hF⟩ := SkeinAlgebra.exists_lift (M := M) (R := R) (fun K => f.symm (N K))
    (fun K K' hK hK' h => by rw [hN.isotopy K K' hK hK' h])
    (fun K K₁ K₂ p hK hK₁ hK₂ h => by rw [hN.resolution K K₁ K₂ p hK hK₁ hK₂ h, map_add])
    (fun K K' hK hK' h => by
      rw [hN.loop K K' hK hK' h, hsmul]
      norm_num)
    (fun K K' p hK hK' h => by
      rw [hN.puncture K K' p hK hK' h, hsmul]
      norm_num)
    (fun K hK h => by rw [hN.monogon K hK h, map_zero])
    (fun K₁ K₂ hK₁ hK₂ hK h => by
      apply f.injective
      rw [hf, f.apply_symm_apply, f.apply_symm_apply, f.apply_symm_apply, hmul K₁ K₂ hK₁ hK₂ h hK])
    (by rw [← hf1, f.symm_apply_apply])
  refine ⟨(f.toAddMonoidHom.comp F.toAddMonoidHom).toIntLinearMap, fun K hK => ?_⟩
  change f (F (SkeinAlgebra.mk M K)) = N K
  rw [hF K hK, f.apply_symm_apply]

end MarkedSurface
