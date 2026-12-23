import Canon.Comodule.Basic
import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Trivialised
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineAction
import Canon.Lemmas.SatakeTheory.Existence.Representations.DegreeZero

/-!
# Quotients of affine schemes by affine groups

An affine group `G = Spec H` acts on an affine scheme `Spec R` by a coaction.  The quotient stack is
the stackification of the quotient prestack, with its map to the classifying stack of `G`.  The
functions on `Spec R` are a representation of `G`.

## Main definitions

* `MainEquivalence.functionComodule c`: the representation on functions.
* `MainEquivalence.inDegreeZero V`: a representation as a complex in degree zero.
* `MainEquivalence.IsAffineQuotient η c ζ f`: the quotient stack, over the classifying stack.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra SatakeTheory.DerivedFoundations SSet
open scoped TensorProduct

namespace MainEquivalence

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]

/-- A coaction on the left becomes one on the right: `∑ hᵢ ⊗ fᵢ` goes to `∑ fᵢ ⊗ S hᵢ`. -/
def flipCoaction : H ⊗[k] R →ₗ[k] R ⊗[k] H :=
  (antipode k).lTensor R ∘ₗ (TensorProduct.comm k H R).toLinearMap

/-- The representation of `G = Spec H` on the functions on `Spec R`: a point `g` takes a function
`f` to `x ↦ f (g⁻¹ x)`. -/
def functionComodule (c : AffineCoaction k H R) : Comod.{u, u, u} k H where
  carrier := R
  coact := flipCoaction ∘ₗ c.coact.toLinearMap
  coassoc := by
    let Ψ : (H ⊗[k] H) ⊗[k] R →ₗ[k] R ⊗[k] (H ⊗[k] H) :=
      (TensorProduct.map (antipode k) (antipode k) ∘ₗ
        (TensorProduct.comm k H H).toLinearMap).lTensor R ∘ₗ
          (TensorProduct.comm k (H ⊗[k] H) R).toLinearMap
    have h₁ : (Coalgebra.comul (R := k) (A := H)).lTensor R ∘ₗ flipCoaction =
        Ψ ∘ₗ (Coalgebra.comul (R := k) (A := H)).rTensor R :=
      TensorProduct.ext' fun h r => congrArg (r ⊗ₜ[k] ·) (Hopf.comul_antipode h)
    have h₂ : (TensorProduct.assoc k R H H).toLinearMap ∘ₗ
        (flipCoaction ∘ₗ c.coact.toLinearMap).rTensor H ∘ₗ flipCoaction =
          Ψ ∘ₗ (TensorProduct.assoc k H H R).symm.toLinearMap ∘ₗ c.coact.toLinearMap.lTensor H := by
      refine TensorProduct.ext' fun h r => ?_
      change TensorProduct.assoc k R H H (flipCoaction (c.coact r) ⊗ₜ antipode k h) =
        Ψ ((TensorProduct.assoc k H H R).symm (h ⊗ₜ c.coact r))
      induction c.coact r with
      | zero => simp
      | tmul h' r' => rfl
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
    refine LinearMap.ext fun a => ?_
    exact (LinearMap.congr_fun h₂ (c.coact a)).trans
      ((congrArg Ψ (AlgHom.congr_fun c.comul_coact a).symm).trans
        (LinearMap.congr_fun h₁ (c.coact a)).symm)
  counit := by
    refine LinearMap.ext fun a => ?_
    have h : (Coalgebra.counit (R := k) (A := H)).lTensor R ∘ₗ flipCoaction =
        (TensorProduct.comm k k R).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := H)).rTensor R :=
      TensorProduct.ext' fun h r => congrArg (r ⊗ₜ[k] ·) (HopfAlgebra.counit_antipode h)
    have h' : (TensorProduct.lid k R).toLinearMap ∘ₗ
        (Coalgebra.counit (R := k) (A := H)).rTensor R =
          (Algebra.TensorProduct.productMap ((Algebra.ofId k R).comp (Bialgebra.counitAlgHom k H))
            (AlgHom.id k R)).toLinearMap :=
      TensorProduct.ext' fun h r => Algebra.smul_def _ _
    refine (LinearMap.congr_fun h (c.coact a)).trans ((congrArg (TensorProduct.comm k k R)
      ((TensorProduct.lid k R).injective (?_ : _ = TensorProduct.lid k R (1 ⊗ₜ a)))).trans rfl)
    exact (LinearMap.congr_fun h' (c.coact a)).trans
      ((AlgHom.congr_fun c.counit_coact a).trans (one_smul k a).symm)

/-- A representation of any dimension as a complex in degree zero. -/
def inDegreeZero (V : Comod.{u, u, u} k H) : ComoduleComplex k H where
  toComod := V
  deg := SatakeTheory.zeroGrading V.carrier
  isInternal := SatakeTheory.isInternal_zeroGrading V.carrier
  coact_mem {n v} hv := by
    by_cases hn : n = 0
    · exact LinearMap.rTensor_surjective H
        (fun w => ⟨⟨w, by simp [SatakeTheory.zeroGrading, hn]⟩, rfl⟩) _
    · rw [SatakeTheory.eq_zero_of_mem_zeroGrading hn hv, map_zero]
      exact zero_mem _
  d := 0
  d_mem _ := zero_mem _
  d_d := Limits.comp_zero

/-- The map `f` to a classifying stack of `G = Spec H` is that of the quotient of `Spec R` by `G`:
its source is the stackification of the quotient prestack, by a map `ζ` that is compatible with the
torsors of points. -/
structure IsAffineQuotient {BG Z : Prestack k} (η : classifyingPoints k H ⟶ BG.obj)
    (c : AffineCoaction k H R)
    (ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj) (f : Z ⟶ BG) :
    Prop where
  isUniversalMapTo : IsUniversalMapTo IsDerivedStack ζ
  leftFibrations_points : leftFibrations (Prestack.Hom.points f)
  comp_points : ζ.left ≫ Prestack.Hom.points f =
    nerveMap (affineAction c).torsorFunctor ≫ η.left

end MainEquivalence

end
