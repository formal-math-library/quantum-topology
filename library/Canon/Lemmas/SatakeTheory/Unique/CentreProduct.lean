import Canon.DerivedGeometry.ClassifyingMap
import Canon.LanglandsStatement.CentralTwist
import Canon.Lemmas.Comodule.ExternalTensor

/-!
# Multiplication by the centre as a map of Hopf algebras

For the inclusion of the centre `Z` of an affine group `G` multiplication `G × Z ⟶ G` is a
homomorphism, so on functions a map of Hopf algebras.

## Main definitions

* `SatakeTheory.centreComul hi`: the map.
* `SatakeTheory.classifyingTensor`: points of `G × Z` as pairs of points.

## Main results

* `SatakeTheory.pointsPrecomp_centreComul`: on points it is the product.
* `SatakeTheory.classifyingTensor_centreMultiplication`: on classifying prestacks it is
  multiplication by the centre.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement WithConv
open scoped TensorProduct

namespace SatakeTheory

variable {k H Hz : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing Hz]
  [HopfAlgebra k Hz]

section Convolution

variable {A B R : Type u} [CommRing A] [Bialgebra k A] [CommRing B] [Bialgebra k B] [CommRing R]
  [Algebra k R]

/-- The comultiplication is the product of the two inclusions. -/
theorem toConv_comulAlgHom :
    toConv (Bialgebra.comulAlgHom k A) =
      toConv (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) *
        toConv (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) := by
  refine ofConv_injective (AlgHom.ext fun a => ?_)
  rw [AlgHom.convMul_def]
  change _ = Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map _ _ (CoalgebraStruct.comul a))
  change CoalgebraStruct.comul a = _
  induction CoalgebraStruct.comul (R := k) a with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, ← hx, ← hy]
  | tmul x y => simp

/-- Products of algebra maps go along an algebra map. -/
theorem toConv_comp_mul {R' : Type u} [CommRing R'] [Algebra k R'] (h : R →ₐ[k] R')
    (f g : WithConv (A →ₐ[k] R)) :
    toConv (h.comp (f * g).ofConv) = toConv (h.comp f.ofConv) * toConv (h.comp g.ofConv) :=
  congrArg toConv (AlgHom.comp_convMul_distrib h f g)

/-- Products of algebra maps restrict along a map of bialgebras. -/
theorem toConv_mul_comp (f g : WithConv (A →ₐ[k] R)) (h : B →ₐc[k] A) :
    toConv ((f * g).ofConv.comp (h : B →ₐ[k] A)) =
      toConv (f.ofConv.comp (h : B →ₐ[k] A)) * toConv (g.ofConv.comp (h : B →ₐ[k] A)) :=
  congrArg toConv (AlgHom.convMul_comp_bialgHom_distrib f g h)

/-- A pair of maps after the comultiplication is their product. -/
theorem toConv_map_comp_comulAlgHom {R' : Type u} [CommRing R'] [Algebra k R'] (f : A →ₐ[k] R)
    (g : A →ₐ[k] R') :
    toConv ((Algebra.TensorProduct.map f g).comp (Bialgebra.comulAlgHom k A)) =
      toConv ((Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R').comp f) *
        toConv ((Algebra.TensorProduct.includeRight : R' →ₐ[k] R ⊗[k] R').comp g) := by
  have h := congrArg (fun c => toConv ((Algebra.TensorProduct.map f g).comp c.ofConv))
    (toConv_comulAlgHom (k := k) (A := A))
  refine h.trans ((toConv_comp_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)) <;>
  · exact ofConv_injective (AlgHom.ext fun a => by simp)

/-- The product of two homomorphisms whose points commute is a homomorphism. -/
def mulOfCommute (a b : A →ₐc[k] B)
    (h : Commute
      (toConv ((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B).comp (b : A →ₐ[k] B)))
      (toConv ((Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B).comp (a : A →ₐ[k] B)))) :
    A →ₐc[k] B :=
  BialgHom.ofAlgHom (toConv (a : A →ₐ[k] B) * toConv (b : A →ₐ[k] B)).ofConv
    (by
      have e : ∀ c : A →ₐc[k] B, toConv ((Bialgebra.counitAlgHom k B).comp (c : A →ₐ[k] B)) = 1 :=
        fun c => ofConv_injective (AlgHom.ext fun x => by simp [AlgHom.convOne_apply])
      refine toConv_injective ((toConv_comp_mul _ _ _).trans ?_)
      rw [e, e, one_mul]
      exact ofConv_injective (AlgHom.ext fun x => by simp [AlgHom.convOne_apply]))
    (by
      have e : ∀ c : A →ₐc[k] B, toConv ((Bialgebra.comulAlgHom k B).comp (c : A →ₐ[k] B)) =
          toConv ((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B).comp (c : A →ₐ[k] B)) *
            toConv ((Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B).comp
              (c : A →ₐ[k] B)) := fun c => by
        have h := congrArg (fun x => toConv (x.ofConv.comp (c : A →ₐ[k] B)))
          (toConv_comulAlgHom (k := k) (A := B))
        exact h.trans (toConv_mul_comp _ _ _)
      refine toConv_injective ((toConv_map_comp_comulAlgHom _ _).trans ?_)
      refine (congrArg₂ (· * ·) (toConv_comp_mul _ _ _) (toConv_comp_mul _ _ _)).trans
        (Eq.trans ?_ (toConv_comp_mul _ _ _).symm)
      rw [ofConv_toConv, ofConv_toConv, e, e]
      exact h.mul_mul_mul_comm _ _)

end Convolution

variable {i : H →ₐc[k] Hz} (hi : IsCentreInclusion i)

include hi in
/-- A point of the centre commutes with every point of the group, in the convolution product. -/
theorem commute_toConv {R : Type u} [CommRing R] [Algebra k R] (z : Hz →ₐ[k] R) (g : H →ₐ[k] R) :
    Commute (toConv (z.comp (i : H →ₐ[k] Hz))) (toConv g) := by
  have h := hi.commute (CommAlgCat.of k R) (HopfAlgebra.Points.ofAlgHom k Hz z)
    (HopfAlgebra.Points.ofAlgHom k H g)
  exact congrArg Units.val h

include hi in
/-- On the product of the group and its centre the two projections commute. -/
theorem commute_includeLeft_includeRight :
    Commute
      (toConv ((Algebra.TensorProduct.includeLeft :
          H ⊗[k] Hz →ₐ[k] (H ⊗[k] Hz) ⊗[k] (H ⊗[k] Hz)).comp
        (((FDComod.includeRightBialgHom k H Hz).comp i : H →ₐc[k] H ⊗[k] Hz) :
          H →ₐ[k] H ⊗[k] Hz)))
      (toConv ((Algebra.TensorProduct.includeRight :
          H ⊗[k] Hz →ₐ[k] (H ⊗[k] Hz) ⊗[k] (H ⊗[k] Hz)).comp
        (FDComod.includeLeftBialgHom k H Hz : H →ₐ[k] H ⊗[k] Hz))) :=
  commute_toConv hi ((Algebra.TensorProduct.includeLeft :
      H ⊗[k] Hz →ₐ[k] (H ⊗[k] Hz) ⊗[k] (H ⊗[k] Hz)).comp
    (Algebra.TensorProduct.includeRight : Hz →ₐ[k] H ⊗[k] Hz)) _

/-- **Multiplication `G × Z ⟶ G`** as a map of Hopf algebras. -/
def centreComul : H →ₐc[k] H ⊗[k] Hz :=
  mulOfCommute (FDComod.includeLeftBialgHom k H Hz) ((FDComod.includeRightBialgHom k H Hz).comp i)
    (commute_includeLeft_includeRight hi)

/-- The multiplication on functions: comultiply and restrict the second factor to the centre. -/
theorem centreComul_apply (h : H) :
    centreComul hi h = (i : H →ₗ[k] Hz).lTensor H (CoalgebraStruct.comul h) := by
  refine (AlgHom.convMul_apply _ _ _).trans ?_
  generalize CoalgebraStruct.comul (R := k) h = z
  induction z with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x y =>
    exact (Algebra.TensorProduct.tmul_mul_tmul x 1 1 (i y)).trans (by rw [mul_one, one_mul]; rfl)

/-- The multiplication on points. -/
theorem pointsPrecomp_centreComul (R : CommAlgCat.{u} k) (p : HopfAlgebra.Points k (H ⊗[k] Hz) R) :
    pointsPrecomp (centreComul hi) R p =
      pointsPrecomp (FDComod.includeLeftBialgHom k H Hz) R p *
        restrictPoints k i R (pointsPrecomp (FDComod.includeRightBialgHom k H Hz) R p) :=
  Units.ext (toConv_comp_mul p.1.ofConv
    (toConv (FDComod.includeLeftBialgHom k H Hz : H →ₐ[k] H ⊗[k] Hz))
    (toConv (((FDComod.includeRightBialgHom k H Hz).comp i : H →ₐc[k] H ⊗[k] Hz) :
      H →ₐ[k] H ⊗[k] Hz)))

variable (k H Hz) in
/-- The classifying prestack of the group `G × Z` with its algebra of functions, over the
classifying prestack of the product of the functors of points. -/
def classifyingTensor :
    (ClassicalPrestack.classifying (affineGroupFunctor k (H ⊗[k] Hz))).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.classifying
        (groupProd (affineGroupFunctor k H) (affineGroupFunctor k Hz))).toBasedCategory where
  obj a := ⟨a.base, PUnit.unit⟩
  map {_ b} f := ⟨f.base, (pointsPrecomp (FDComod.includeLeftBialgHom k H Hz) b.base f.elem,
    pointsPrecomp (FDComod.includeRightBialgHom k H Hz) b.base f.elem), rfl⟩
  map_id _ := ActedFunctor.QuotientPoint.Hom.ext rfl (Prod.ext (map_one _) (map_one _))
  map_comp {_ _ c} _ g := ActedFunctor.QuotientPoint.Hom.ext rfl
    (Prod.ext (map_mul (pointsPrecomp _ c.base) g.elem _)
      (map_mul (pointsPrecomp _ c.base) g.elem _))
  w := rfl

/-- On points multiplication of `G × Z` is given by the map of Hopf algebras. -/
theorem classifyingTensor_centreMultiplication :
    ClassicalPrestack.animatedPointsMap (classifyingTensor k H Hz) ≫
        ClassicalPrestack.animatedPointsMap (classifyingMap (centreMultiplication hi)) =
      classifyingPointsMap (centreComul hi) := by
  have h : (classifyingTensor k H Hz).toFunctor ⋙
      (classifyingMap (centreMultiplication hi)).toFunctor =
        (classifyingFunctor (centreComul hi)).toFunctor :=
    Functor.hext (fun _ => rfl) fun _ b f => heq_of_eq
      (ActedFunctor.QuotientPoint.Hom.ext rfl (pointsPrecomp_centreComul hi b.base f.elem).symm)
  exact Over.OverMorphism.ext (congrArg nerveMap h)

end SatakeTheory

end
