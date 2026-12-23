import Canon.Lemmas.ClassicalLanglands.BunDeterminant.AdjointPoint
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Agrees
import Canon.Lemmas.Hopf.PointTranslation
import Canon.Lemmas.LanglandsStatement.DetLine.GlobalSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.CentralChange
import Canon.Lemmas.FurtherNotions.BunDeterminant.Centre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families

/-!
# The centre on the determinant line

Central points of the group act trivially on its Lie algebra. So the automorphisms of a bundle that
they give act trivially on the determinant line.

## Main results

* `HopfAlgebra.adjoint_of_central`: central points act trivially on the Lie algebra.
* `SatakeTheory.CoarseFunctor.bunFamilyMap_eq_centralMap`: an automorphism that is a central point on
  the charts of a curve is the action of this point on the bundle.
* `SatakeTheory.CoarseFunctor.map_eq_self_of_centralAut`: it acts trivially on the determinant line.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open Coalgebra HopfAlgebra WithConv LanglandsStatement ClassicalLanglands ClassicalLanglands.BunG
open BeilinsonDrinfeldGrassmannian (IsBaseChange)
open ClassicalLanglands.BunG.TwoChartTorsor (central_comp)
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open scoped MonObj TensorProduct

namespace HopfAlgebra

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] {z : H →ₐ[k] k}
  (hz : ∀ a, z.toLinearMap.rTensor H (comul (R := k) a) =
    z.toLinearMap.rTensor H (TensorProduct.comm k H H (comul a)))

include hz

/-- The left and the right translation by a central point are equal. -/
theorem leftShift_of_central : leftShift z = rightShift z := by
  refine AlgHom.ext fun a => ?_
  have h₁ (u : H ⊗[k] H) : Algebra.TensorProduct.lid k H
      (Algebra.TensorProduct.map z (AlgHom.id k H) u) =
        TensorProduct.lid k H (z.toLinearMap.rTensor H u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => simp
  have h₂ (u : H ⊗[k] H) : Algebra.TensorProduct.rid k k H
      (Algebra.TensorProduct.map (AlgHom.id k H) z u) =
        TensorProduct.lid k H (z.toLinearMap.rTensor H (TensorProduct.comm k H H u)) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => simp
  exact (h₁ _).trans ((congrArg _ (hz a)).trans (h₂ _).symm)

/-- **A central point acts trivially on the Lie algebra.** -/
theorem adjoint_of_central (ξ : PointDerivation k H) : PointDerivation.adjoint z ξ = ξ := by
  refine PointDerivation.ext fun f => ?_
  rw [PointDerivation.adjoint_apply, pointConjugation, leftShift_of_central hz,
    rightShift_comp_rightShift, toConv_pointInv, mul_inv_cancel, rightShift_one, AlgHom.id_apply]

end HopfAlgebra

namespace FurtherNotions.BunCentre

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The constant map from an affine scheme, on functions. -/
theorem constant_eq_algHomEquivSpec (z : H →ₐ[k] k) (A : Type u) [CommRing A] [Algebra k A] :
    constant (toConv z) ((Spec (.of A)).asOver (Spec (.of k))) =
      algHomEquivSpec ((Algebra.ofId k A).comp z) := by
  ext1
  exact (Spec.map_comp (CommRingCat.ofHom z.toRingHom)
    (CommRingCat.ofHom (algebraMap k A))).symm

variable {z : H →ₐ[k] k} (hz : ∀ a, z.toLinearMap.rTensor H (comul (R := k) a) =
  z.toLinearMap.rTensor H (TensorProduct.comm k H H (comul a)))

include hz

/-- A point that is central on functions commutes with all points of the group. -/
theorem isCentral_of_central : IsCentral H (toConv z) := by
  intro T x
  have h : 𝟙 _ * constant (toConv z) ((Spec (.of H)).asOver (Spec (.of k))) =
      constant (toConv z) _ * 𝟙 _ := by
    rw [constant_eq_algHomEquivSpec, ← algHomEquivSpec_id]
    refine (algHomEquivSpec_mul (toConv (AlgHom.id k H)) (toConv (constPoint z))).symm.trans ?_
    refine (congrArg algHomEquivSpec ?_).trans
      (algHomEquivSpec_mul (toConv (constPoint z)) (toConv (AlgHom.id k H)))
    rw [← leftShift_eq, ← rightShift_eq, leftShift_of_central hz]
  simpa only [MonObj.comp_mul, Category.comp_id, comp_constant] using congrArg (x ≫ ·) h

/-- The action of a central point on a family of bundles acts on the determinant bundle as the
identity does. -/
theorem detAdjoint_map_centralMap [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))}
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    (Bun.detAdjoint H C).map (centralMap (isCentral_of_central hz) P) =
      (Bun.detAdjoint H C).map (𝟙 P) := by
  have hV : pointOp (adjointComodule k H) (toConv z) = (1 : k) • LinearMap.id :=
    LinearMap.ext fun ξ => (pointOp_adjointComodule z ξ).trans
      ((adjoint_of_central hz ξ).trans (one_smul k ξ).symm)
  have h := twistedBundleComparison_centralMap (isCentral_of_central hz) hV P
    (Bun.perfectTwist (Scheme.Modules.structureModule C.left))
  rw [map_one, Scheme.Modules.scale_one, Category.comp_id] at h
  have h' : (Bun.detCohomologyModule (adjointComodule k H)
      (Scheme.Modules.structureModule C.left)).map (centralMap (isCentral_of_central hz) P) =
        (Bun.detCohomologyModule (adjointComodule k H)
          (Scheme.Modules.structureModule C.left)).map (𝟙 P) :=
    congrArg (fun e => detBaseChange (𝟙 P.base) _ ≫ detCohomologyHom e) h
  exact congrArg (fun e => Scheme.Modules.tensorPullback _ _ _ ≫ Scheme.Modules.tensorMap e _) h'

end FurtherNotions.BunCentre

open FurtherNotions.BunCentre

namespace HopfAlgebra.AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {B : Type u} [CommRing B] [Algebra k B] (P : AffineTorsor k H B) {z : H →ₐ[k] k}
  {z' : H →ₐ[k] B} (hz : ∀ a, z'.toLinearMap.rTensor H (comul (R := k) a) =
    z'.toLinearMap.rTensor H (TensorProduct.comm k H H (comul a)))
  (h : ∀ a, algebraMap k B (z a) = z' a)

include h

/-- The automorphism of an affine torsor by a rational point is the action of a constant map. -/
theorem specMap_centralAut : (P.centralAut hz).specMap =
    lift (𝟙 _) (constant (toConv z) P.torsor.tot) ≫ P.torsor.act := by
  refine (SchemeTorsor.lift_specAct P.isAlgebraCoaction (AlgHom.id k P.A)
    (toConv ((IsScalarTower.toAlgHom k B P.A).comp z'))).symm.trans ?_
  have h' : (IsScalarTower.toAlgHom k B P.A).comp z' = (Algebra.ofId k P.A).comp z :=
    AlgHom.ext fun a => (congrArg (algebraMap B P.A) (h a)).symm.trans
      (IsScalarTower.algebraMap_apply k B P.A (z a)).symm
  exact congrArg₂ (fun x y => lift x y ≫ SchemeTorsor.specAct P.isAlgebraCoaction)
    algHomEquivSpec_id ((congrArg algHomEquivSpec h').trans
      (constant_eq_algHomEquivSpec z P.A).symm)

/-- Equivariant maps take the automorphism by a rational point to the action of a constant map. -/
theorem specMap_centralAut_comp {Y : Over (Spec (.of k))}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
    {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y} {q : P.torsor.tot ⟶ Q.tot}
    (hq : IsBaseChange P.torsor Q j q) :
    (P.centralAut hz).specMap ≫ q = q ≫ lift (𝟙 _) (constant (toConv z) Q.tot) ≫ Q.act := by
  rw [specMap_centralAut P hz h, Category.assoc, hq.act]
  simp [comp_constant, comp_lift_assoc, lift_fst_assoc]

end HopfAlgebra.AffineTorsor

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) {z : H →ₐ[k] k}
  (hz : ∀ a, z.toLinearMap.rTensor H (comul a) =
    z.toLinearMap.rTensor H (TensorProduct.comm k H H (comul a)))

/-- On the charts the action of a central point on a bundle is its automorphism of the family. -/
theorem centralAut_comp_map {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (B : Restriction C b) :
    (B.family.centralAut (central_comp hz (Algebra.ofId k b.algebra))).hom₀.specMap ≫ B.map₀ =
        B.map₀ ≫ lift (𝟙 _) (constant (toConv z) b.torsor.tot) ≫ b.torsor.act ∧
      (B.family.centralAut (central_comp hz (Algebra.ofId k b.algebra))).hom₁.specMap ≫ B.map₁ =
        B.map₁ ≫ lift (𝟙 _) (constant (toConv z) b.torsor.tot) ≫ b.torsor.act := by
  have h₀ := B.family.P₀.specMap_centralAut_comp (z := z) (central_comp
    (central_comp hz (Algebra.ofId k b.algebra)) Algebra.TensorProduct.includeLeft)
    (fun a => by simp) B.isRealisation.isBaseChange₀
  have h₁ := B.family.P₁.specMap_centralAut_comp (z := z) (central_comp
    (central_comp hz (Algebra.ofId k b.algebra)) Algebra.TensorProduct.includeLeft)
    (fun a => by simp) B.isRealisation.isBaseChange₁
  exact ⟨h₀, h₁⟩

/-- **An automorphism of a bundle that is a central point on the charts** is the action of this
point. -/
theorem bunFamilyMap_eq_centralMap {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (B : Restriction C b) {φ : b ⟶ b}
    (h : (B.hom B φ).Agrees (B.family.centralAut (central_comp hz (Algebra.ofId k b.algebra)))) :
    bunFamilyMap φ = centralMap (isCentral_of_central hz) (bunFamily b) := by
  obtain ⟨f, t⟩ := φ
  obtain rfl : f = 𝟙 _ := CommAlgCat.hom_ext h.1
  have hw : 𝟙 _ = (algSpec (.of k)).map (𝟙 b.algebra).op := by simp
  let c := (centralMap (isCentral_of_central hz) (bunFamily b)).map
  let t' : SchemeTorsor.MapOver (X ◁ (algSpec (.of k)).map (𝟙 b.algebra).op) b.torsor b.torsor :=
    ⟨c.hom, hw ▸ c.isPullback, c.act_hom⟩
  have hc := centralAut_comp_map C hz B
  have ht : (⟨𝟙 _, t⟩ : b ⟶ b) = ⟨𝟙 _, t'⟩ := by
    refine B.eq_of_hom_eq B (Eq.trans ?_ (B.eq_hom B ⟨𝟙 _, t'⟩ hc.1 hc.2).symm)
    exact TwoChartTorsor.Hom.ext h.2.1 h.2.2.1 h.2.2.2
  exact Bun.Hom.ext' hw.symm (congrArg (fun m : b ⟶ b => m.torsor.hom) ht)

/-- **The centre acts trivially on the determinant line.** -/
theorem map_eq_self_of_centralAut
    {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} (hL : IsDetLine L)
    {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (B : Restriction C b) {φ : b ⟶ b}
    (h : (B.hom B φ).Agrees (B.family.centralAut (central_comp hz (Algebra.ofId k b.algebra))))
    (x : L.module b) : L.map φ x = x := by
  obtain ⟨τ, hτ, -, hτ'⟩ := hL
  let F (ψ : bunFamily b ⟶ bunFamily b) := ((Bun.detAdjoint H X).map ψ).app ⊤
    (Scheme.Modules.pullbackSec ψ.base.left ((Bun.detAdjoint H X).obj (bunFamily b)) ⊤ (τ b x))
  have h₁ : F (centralMap (isCentral_of_central hz) (bunFamily b)) = F (𝟙 (bunFamily b)) := by
    have h₀ := detAdjoint_map_centralMap hz (bunFamily b)
    exact congrArg (fun m => Scheme.Modules.Hom.app m ⊤ (Scheme.Modules.pullbackSec
      (Bun.Hom.base (𝟙 (bunFamily b))).left ((Bun.detAdjoint H X).obj (bunFamily b)) ⊤ (τ b x))) h₀
  have h₂ : F (bunFamilyMap φ) = F (bunFamilyMap (𝟙 b)) := by
    rw [bunFamilyMap_eq_centralMap C hz B h, bunFamilyMap_id, h₁]
  have h₃ : τ b (L.map φ x) = F (bunFamilyMap φ) := hτ' φ x
  have h₄ : τ b (L.map (𝟙 b) x) = F (bunFamilyMap (𝟙 b)) := hτ' (𝟙 b) x
  refine (hτ b).1 (h₃.trans (h₂.trans (h₄.symm.trans ?_)))
  exact congrArg (τ b) (L.map_id b x)

end SatakeTheory.CoarseFunctor
