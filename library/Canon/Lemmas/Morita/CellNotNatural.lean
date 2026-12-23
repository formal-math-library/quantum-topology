/-
Invertible 2-cells of the Morita bicategory that are components of no modification.
-/
import Canon.Lemmas.Morita.CellNaturality

/-!
# Changing one component of a pentagonator or a hexagonator

Left multiplication by a central element `z` of `A` with `z * z = 1` is an automorphism of every
1-cell out of `A`. For `X = k × k`, with `-1 ≠ 1` in `k`, let `z` be the element
`(1, -1) ⊗ 1 ⊗ ⋯ ⊗ 1` of a tensor power of `X`. The exchange of the two factors of `k × k` moves
`z`, so a component of a pentagonator, or of a hexagonator, that preserves the marked elements,
composed with this automorphism, is the component of no pentagonator and of no hexagonator.

* `Morita.Alg2.lsmulIso`: the automorphism.
* `Morita.Alg2.exists_iso_not_pentagonator_app`, `Morita.Alg2.exists_iso_not_hexR`,
  `Morita.Alg2.exists_iso_not_hexS`: the three statements.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Morita

namespace Alg2

open Bimodule
open Based (base)

set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 5000

variable {k : Type u} [CommRing k]

/-- Left multiplication by a central element with square one, as an automorphism of a 1-cell. -/
def lsmulIso {A B : Alg2.{u} k} (f : A ⟶ B) (z : A.carrier) (hz : z * z = 1)
    (hc : ∀ a : A.carrier, a * z = z * a) : f ≅ f :=
  BimoduleCat.isoMk (M := f) (N := f)
    { f.str.lsmul z with
      invFun := fun x => f.str.lsmul z x
      left_inv := fun x => show f.str.lsmul z (f.str.lsmul z x) = x by
        rw [← Module.End.mul_apply, ← map_mul, hz, map_one, Module.End.one_apply]
      right_inv := fun x => show f.str.lsmul z (f.str.lsmul z x) = x by
        rw [← Module.End.mul_apply, ← map_mul, hz, map_one, Module.End.one_apply] }
    ⟨fun a x => show f.str.lsmul z (f.str.lsmul a x) = f.str.lsmul a (f.str.lsmul z x) by
        rw [← Module.End.mul_apply, ← map_mul, ← hc, map_mul, Module.End.mul_apply],
      fun b x => show f.str.lsmul z (f.str.rsmul b x) = f.str.rsmul b (f.str.lsmul z x) from
        f.str.lsmul_rsmul z b x⟩

/-- A 2-cell preserving the marked elements, followed by the multiplication by `z`, has the
element `z`. -/
theorem trans_lsmulIso_base {A B : Alg2.{u} k} {f g : A ⟶ B} [Based f] [Based g] (e : f ≅ g)
    [Preserves e.hom] {z : A.carrier} (hz : z * z = 1) (hc : ∀ a : A.carrier, a * z = z * a) :
    (e ≪≫ lsmulIso g z hz hc).hom base = g.str.lsmul z base := by
  show g.str.lsmul z (e.hom base) = g.str.lsmul z base
  exact congrArg (g.str.lsmul z) (Preserves.map_base (η := e.hom))

/-- The exchange of the two factors of `k × k`. -/
private def swapFactors : (k × k) ≃ₐ[k] (k × k) :=
  AlgEquiv.ofRingEquiv (f := (RingEquiv.prodComm : k × k ≃+* k × k)) fun _ => rfl

/-- The projection of `(k × k) ⊗ (k × k)` to the product of the first coordinates. -/
private def firstCoord₂ : (k × k) ⊗[k] (k × k) →ₐ[k] k :=
  Algebra.TensorProduct.lift (AlgHom.fst k k k) (AlgHom.fst k k k) fun _ _ => Commute.all _ _

/-- With `X = k × k` and `-1 ≠ 1`: there is an automorphism of the target of `π_{X,X,X,X}` such
that no pentagonator differs by it at `(X, X, X, X)` from a 2-cell preserving the marked
elements. -/
theorem exists_iso_not_pentagonator_app (hk : (-1 : k) ≠ 1) :
    let X : Alg2.{u} k := of k (k × k)
    let T := tensorAssociator k
    ∃ e : T.assocApp (T.tensorObj X X) X X ≫ T.assocApp X X (T.tensorObj X X) ≅
        T.assocApp (T.tensorObj X X) X X ≫ T.assocApp X X (T.tensorObj X X),
      ∀ π π' : Pentagonator T, Preserves (π'.app X X X X).hom →
        π.app X X X X ≠ π'.app X X X X ≪≫ e := by
  intro X T
  let : CommRing (((k × k) ⊗[k] (k × k)) ⊗[k] (k × k)) := Algebra.TensorProduct.instCommRing
  let : Algebra k (((k × k) ⊗[k] (k × k)) ⊗[k] (k × k)) := Algebra.TensorProduct.leftAlgebra
  let : CommRing ((((k × k) ⊗[k] (k × k)) ⊗[k] (k × k)) ⊗[k] (k × k)) :=
    Algebra.TensorProduct.instCommRing
  let z : (((k × k) ⊗[k] (k × k)) ⊗[k] (k × k)) ⊗[k] (k × k) :=
    ((((1 : k), (-1 : k)) ⊗ₜ (1 : k × k)) ⊗ₜ (1 : k × k)) ⊗ₜ (1 : k × k)
  have hz : z * z = 1 := by
    simp [z, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def, Prod.mk_one_one]
  refine ⟨lsmulIso (A := T.tensorObj (T.tensorObj (T.tensorObj X X) X) X) _ z hz
    (fun a => mul_comm (G := (((k × k) ⊗[k] (k × k)) ⊗[k] (k × k)) ⊗[k] (k × k)) a z),
    fun π π' _ h => ?_⟩
  have hv := (congrArg (fun e => e.hom base) h).trans
    (trans_lsmulIso_base (π'.app X X X X) hz _)
  have h2 := pentagonator_app_natural π (A := X) (A' := X) (B := X) (B' := X) (C := X) (C' := X)
    (D := X) (D' := X) swapFactors AlgEquiv.refl AlgEquiv.refl AlgEquiv.refl hv hv
  let φ : (((k × k) ⊗[k] (k × k)) ⊗[k] (k × k)) ⊗[k] (k × k) →ₐ[k] k :=
    Algebra.TensorProduct.lift
      (Algebra.TensorProduct.lift firstCoord₂ (AlgHom.fst k k k) fun _ _ => Commute.all _ _)
      (AlgHom.fst k k k) fun _ _ => Commute.all _ _
  let z' : (((k × k) ⊗[k] (k × k)) ⊗[k] (k × k)) ⊗[k] (k × k) :=
    ((((-1 : k), (1 : k)) ⊗ₜ (1 : k × k)) ⊗ₜ (1 : k × k)) ⊗ₜ (1 : k × k)
  have h3 := congrArg φ (h2.trans (rfl : _ = z'))
  simp [φ, z, z', firstCoord₂] at h3
  exact hk h3.symm

/-- With `X = k × k` and `-1 ≠ 1`: there is an automorphism of the target of the first hexagonator
at `(X, X, X)` by which no first hexagonator differs there from a 2-cell preserving the marked
elements. -/
theorem exists_iso_not_hexR (hk : (-1 : k) ≠ 1) :
    let X : Alg2.{u} k := of k (k × k)
    let T := tensorAssociator k
    ∃ e : T.tensorHom ((braiding k).bApp X X) (𝟙 X) ≫ T.assocApp X X X ≫
          T.tensorHom (𝟙 X) ((braiding k).bApp X X) ≅
        T.tensorHom ((braiding k).bApp X X) (𝟙 X) ≫ T.assocApp X X X ≫
          T.tensorHom (𝟙 X) ((braiding k).bApp X X),
      ∀ H H' : Hexagonators (braiding k), Preserves (H'.hexR X X X).hom →
        H.hexR X X X ≠ H'.hexR X X X ≪≫ e := by
  intro X T
  let z : ((k × k) ⊗[k] (k × k)) ⊗[k] (k × k) :=
    (((1 : k), (-1 : k)) ⊗ₜ (1 : k × k)) ⊗ₜ (1 : k × k)
  have hz : z * z = 1 := by
    simp [z, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def, Prod.mk_one_one]
  refine ⟨lsmulIso (A := T.tensorObj (T.tensorObj X X) X) _ z hz
    (fun a => mul_comm (G := ((k × k) ⊗[k] (k × k)) ⊗[k] (k × k)) a z), fun H H' _ h => ?_⟩
  have hv := (congrArg (fun e => e.hom base) h).trans
    (trans_lsmulIso_base (H'.hexR X X X) hz _)
  have h2 := hexR_natural H (A := X) (A' := X) (B := X) (B' := X) (C := X) (C' := X)
    swapFactors AlgEquiv.refl AlgEquiv.refl hv hv
  let φ : ((k × k) ⊗[k] (k × k)) ⊗[k] (k × k) →ₐ[k] k :=
    Algebra.TensorProduct.lift firstCoord₂ (AlgHom.fst k k k) fun _ _ => Commute.all _ _
  let z' : ((k × k) ⊗[k] (k × k)) ⊗[k] (k × k) :=
    (((-1 : k), (1 : k)) ⊗ₜ (1 : k × k)) ⊗ₜ (1 : k × k)
  have h3 := congrArg φ (h2.trans (rfl : _ = z'))
  simp [φ, z, z', firstCoord₂] at h3
  exact hk h3.symm

/-- With `X = k × k` and `-1 ≠ 1`: there is an automorphism of the target of the second
hexagonator at `(X, X, X)` by which no second hexagonator differs there from a 2-cell preserving
the marked elements. -/
theorem exists_iso_not_hexS (hk : (-1 : k) ≠ 1) :
    let X : Alg2.{u} k := of k (k × k)
    let T := tensorAssociator k
    ∃ e : T.tensorHom (𝟙 X) ((braiding k).bApp X X) ≫ T.assocInvApp X X X ≫
          T.tensorHom ((braiding k).bApp X X) (𝟙 X) ≅
        T.tensorHom (𝟙 X) ((braiding k).bApp X X) ≫ T.assocInvApp X X X ≫
          T.tensorHom ((braiding k).bApp X X) (𝟙 X),
      ∀ H H' : Hexagonators (braiding k), Preserves (H'.hexS X X X).hom →
        H.hexS X X X ≠ H'.hexS X X X ≪≫ e := by
  intro X T
  let z : (k × k) ⊗[k] ((k × k) ⊗[k] (k × k)) :=
    ((1 : k), (-1 : k)) ⊗ₜ ((1 : k × k) ⊗ₜ (1 : k × k))
  have hz : z * z = 1 := by
    simp [z, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def, Prod.mk_one_one]
  refine ⟨lsmulIso (A := T.tensorObj X (T.tensorObj X X)) _ z hz
    (fun a => mul_comm (G := (k × k) ⊗[k] ((k × k) ⊗[k] (k × k))) a z), fun H H' _ h => ?_⟩
  have hv := (congrArg (fun e => e.hom base) h).trans
    (trans_lsmulIso_base (H'.hexS X X X) hz _)
  have h2 := hexS_natural H (A := X) (A' := X) (B := X) (B' := X) (C := X) (C' := X)
    swapFactors AlgEquiv.refl AlgEquiv.refl hv hv
  let φ : (k × k) ⊗[k] ((k × k) ⊗[k] (k × k)) →ₐ[k] k :=
    Algebra.TensorProduct.lift (AlgHom.fst k k k) firstCoord₂ fun _ _ => Commute.all _ _
  let z' : (k × k) ⊗[k] ((k × k) ⊗[k] (k × k)) :=
    ((-1 : k), (1 : k)) ⊗ₜ ((1 : k × k) ⊗ₜ (1 : k × k))
  have h3 := congrArg φ (h2.trans (rfl : _ = z'))
  simp [φ, z, z', firstCoord₂] at h3
  exact hk h3.symm

end Alg2

end Morita
