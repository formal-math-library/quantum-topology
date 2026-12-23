import Canon.Lemmas.LanglandsSpectral.SL.ConnectedGeometrically
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.SmoothPowers

/-!
# Powers of connected algebras that contract to smooth ones

Over an algebraically closed field products of connected affine schemes are connected.  So tuples of
points of a connected algebra that contracts to a smooth one are the points of such an algebra.

## Main results

* `SatakeTheory.connectedSpace_tensorProduct`: products.
* `SatakeTheory.exists_connectedPower`: tuples of points.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

namespace SatakeTheory

/-- The product of two connected affine schemes over an algebraically closed field is connected. -/
theorem connectedSpace_tensorProduct {k : Type u} [Field k] [IsAlgClosed k] (B C : Type u)
    [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] [ConnectedSpace (PrimeSpectrum B)]
    [ConnectedSpace (PrimeSpectrum C)] : ConnectedSpace (PrimeSpectrum (B ⊗[k] C)) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k B))
  let g := Spec.map (CommRingCat.ofHom (algebraMap k C))
  have : ConnectedSpace (Spec (CommRingCat.of B)) := ‹ConnectedSpace (PrimeSpectrum B)›
  have : ConnectedSpace (Spec (CommRingCat.of C)) := ‹ConnectedSpace (PrimeSpectrum C)›
  have := LanglandsSpectral.geometricallyConnected_of_isAlgClosed f
  exact (pullbackSpecIso k B C).hom.homeomorph.connectedSpace_iff.1
    (inferInstanceAs (ConnectedSpace ↥(pullback f g)))

/-- **Tuples of points** of a connected algebra that contracts to a smooth one are points of such an
algebra. -/
theorem exists_connectedPower {k : Type u} [Field k] [IsAlgClosed k] {B : CommAlgCat.{u} k}
    (hB : ContractsToSmooth k B) [ConnectedSpace (PrimeSpectrum B)] (m : ℕ) :
    ∃ (C : CommAlgCat.{u} k) (c : Fin m → (B ⟶ C)), ContractsToSmooth k C ∧
      ConnectedSpace (PrimeSpectrum C) ∧
        ∀ R : CommAlgCat.{u} k, Function.Bijective fun (γ : C ⟶ R) j => c j ≫ γ := by
  induction m with
  | zero =>
    have : Algebra.Smooth k k := ⟨inferInstance, inferInstance⟩
    refine ⟨.of k k, Fin.elim0, .of_smooth k, inferInstanceAs (ConnectedSpace (PrimeSpectrum k)),
      fun R => ⟨fun γ δ _ => CommAlgCat.hom_ext (Subsingleton.elim _ _), fun β =>
        ⟨CommAlgCat.ofHom (Algebra.ofId k R), funext fun j => j.elim0⟩⟩⟩
  | succ m h =>
    obtain ⟨C, c, hC, _, hc⟩ := h
    let l : B ⟶ .of k (B ⊗[k] C) := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
    let r : C ⟶ .of k (B ⊗[k] C) := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
    refine ⟨.of k (B ⊗[k] C), Fin.cons l fun j => c j ≫ r, hB.tensorProduct hC,
      connectedSpace_tensorProduct B C, fun R => ⟨fun γ δ h => ?_, fun β => ?_⟩⟩
    · have h₀ : l ≫ γ = l ≫ δ := congrFun h 0
      have h₁ : r ≫ γ = r ≫ δ := (hc R).1 (funext fun j => by
        simpa using congrFun h j.succ)
      exact CommAlgCat.hom_ext (Algebra.TensorProduct.ext
        (congrArg CommAlgCat.Hom.hom h₀) (congrArg CommAlgCat.Hom.hom h₁))
    · obtain ⟨γ, hγ⟩ := (hc R).2 fun j => β j.succ
      refine ⟨CommAlgCat.ofHom (Algebra.TensorProduct.productMap (β 0).hom γ.hom),
        funext fun j => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) j
      · exact CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _)
      · have : r ≫ CommAlgCat.ofHom (Algebra.TensorProduct.productMap (β 0).hom γ.hom) = γ :=
          CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _)
        simpa [this] using congrFun hγ j

end SatakeTheory
