import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.AdjointPoint
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Canon.Lemmas.LanglandsStatement.DetLine.GlobalSections
import Canon.Lemmas.FurtherNotions.BunDeterminant.Centre
import Canon.MainEquivalence.GerbePullback
import Canon.MainEquivalence.TorsorTwist

/-!
# Central points act trivially on the determinant line

A central rational point of `G` is an automorphism of every `G`-bundle. It acts trivially on the Lie
algebra, so on the adjoint bundles and on the determinants of their cohomology.

## Main results

* `FurtherNotions.BunCentre.IsCentral.pointOp_adjointComodule`: the action on the Lie algebra.
* `SatakeTheory.MainEquivalence.bunCentre_mem_lineStabiliser`: the action on the determinant line.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement WithConv
  TensorProduct
open scoped MonObj

namespace FurtherNotions.BunCentre

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {g : WithConv (H →ₐ[k] k)}

/-- Central points are central in the algebra of linear forms. -/
theorem IsCentral.convMul_comm (hg : IsCentral H g) (φ : H →ₗ[k] k) :
    toConv g.ofConv.toLinearMap * toConv φ = toConv φ * toConv g.ofConv.toLinearMap := by
  let c : WithConv (H →ₐ[k] H) := toConv ((Algebra.ofId k H).comp g.ofConv)
  have e : constant g ((Spec (.of H)).asOver (Spec (.of k))) = algHomEquivSpec c.ofConv :=
    Over.OverMorphism.ext (Spec.map_comp _ _).symm
  have h := hg _ (𝟙 _)
  rw [e, ← algHomEquivSpec_id, ← ofConv_toConv (AlgHom.id k H), ← algHomEquivSpec_mul,
    ← algHomEquivSpec_mul] at h
  have h := congrArg (fun x : H →ₐ[k] H => toConv x.toLinearMap) (algHomEquivSpec.injective h)
  simp only [AlgHom.toLinearMap_convMul] at h
  refine WithConv.ofConv_injective (LinearMap.ext fun f => ?_)
  have h := congrArg φ (LinearMap.congr_fun (congrArg ofConv h) f)
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply] at h
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply]
  have h₁ : ∀ z : H ⊗[k] H, φ (LinearMap.mul' k H (TensorProduct.map c.ofConv.toLinearMap
      (AlgHom.id k H).toLinearMap z)) =
        LinearMap.mul' k k (TensorProduct.map g.ofConv.toLinearMap φ z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [c, ← Algebra.smul_def, Algebra.ofId_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₂ : ∀ z : H ⊗[k] H, φ (LinearMap.mul' k H (TensorProduct.map
      (AlgHom.id k H).toLinearMap c.ofConv.toLinearMap z)) =
        LinearMap.mul' k k (TensorProduct.map φ g.ofConv.toLinearMap z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have h : a * algebraMap k H (g.ofConv b) = g.ofConv b • a := by
        rw [Algebra.smul_def, mul_comm]
      simp [c, h, Algebra.ofId_apply, mul_comm (φ a)]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact (h₁ _).symm.trans (h.symm.trans (h₂ _))

variable [Algebra.FiniteType k H] (hg : IsCentral H g)

include hg

/-- **Central points act trivially on the Lie algebra.** -/
theorem IsCentral.pointOp_adjointComodule : pointOp (adjointComodule k H) g = LinearMap.id := by
  have h : toConv g.ofConv.toLinearMap * toConv (pointInv g.ofConv).toLinearMap = 1 :=
    (AlgHom.toLinearMap_convMul g g⁻¹).symm.trans
      ((congrArg (fun x : WithConv (H →ₐ[k] k) => toConv x.ofConv.toLinearMap)
        (mul_inv_cancel g)).trans AlgHom.toLinearMap_convOne)
  have key (ξ : PointDerivation k H) : PointDerivation.adjoint g.ofConv ξ = ξ := by
    refine PointDerivation.ext fun a => LinearMap.congr_fun (congrArg ofConv
      (?_ : toConv _ = toConv _)) a
    rw [PointDerivation.toConv_toForm_adjoint, hg.convMul_comm, mul_assoc, h, mul_one]
  exact LinearMap.ext fun ξ => (ClassicalLanglands.pointOp_adjointComodule g.ofConv ξ).trans (key ξ)

variable {C : Over (Spec (CommRingCat.of k))} (P : Bun C ((Spec (.of H)).asOver (Spec (.of k))))

/-- Central points act trivially on the determinants of cohomology of the adjoint bundles. -/
theorem IsCentral.map_detAdjoint :
    (Bun.detAdjoint H C).map (centralMap hg P) = (Bun.detAdjoint H C).map (𝟙 P) := by
  have h := twistedBundleComparison_centralMap hg (c := 1)
    (by rw [hg.pointOp_adjointComodule, one_smul]) P
    (Bun.perfectTwist (Scheme.Modules.structureModule C.left))
  rw [map_one, Scheme.Modules.scale_one, Category.comp_id] at h
  have h : (Bun.detCohomologyModule (adjointComodule k H)
      (Scheme.Modules.structureModule C.left)).map (centralMap hg P) =
        (Bun.detCohomologyModule _ _).map (𝟙 P) :=
    congrArg (fun t => detBaseChange _ _ ≫ detCohomologyHom t) h
  exact congrArg (fun t => Scheme.Modules.tensorPullback _ _ _ ≫ Scheme.Modules.tensorMap t _) h

omit hg in
/-- Inverse image of a section of the determinant bundle along an automorphism of a family. -/
abbrev detInverseImage (y : Γ((Bun.detAdjoint H C).obj P, ⊤)) (φ : P ⟶ P) :
    Γ((Bun.detAdjoint H C).obj P, ⊤) :=
  ((Bun.detAdjoint H C).map φ).app ⊤ (Scheme.Modules.pullbackSec φ.base.left _ ⊤ y)

/-- Central points fix the sections of the determinant bundle. -/
theorem IsCentral.detInverseImage_centralMap (y : Γ((Bun.detAdjoint H C).obj P, ⊤)) :
    detInverseImage P y (centralMap hg P) = detInverseImage P y (𝟙 P) := by
  unfold detInverseImage
  rw [hg.map_detAdjoint]
  rfl

end FurtherNotions.BunCentre

namespace SatakeTheory.MainEquivalence

open FurtherNotions.BunCentre (constant IsCentral centralMap detInverseImage)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X F : Over (Spec (CommRingCat.of k))} {j : F ⟶ hopfGroup k H} (hj : IsCentralPoint j)
  (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F)

include hj in
/-- Rational points of a central subgroup are central. -/
theorem exists_isCentral :
    ∃ g : WithConv (H →ₐ[k] k), IsCentral H g ∧ ∀ T, constant g T = toUnit T ≫ z ≫ j := by
  let K := (Spec (CommRingCat.of k)).asOver (Spec (CommRingCat.of k))
  let g : WithConv (H →ₐ[k] k) := toConv (algHomEquivSpec.symm (toUnit K ≫ z ≫ j))
  have hz (T : Over (Spec (CommRingCat.of k))) : constant g T = toUnit T ≫ z ≫ j := by
    have h := congrArg CommaMorphism.left (algHomEquivSpec.apply_symm_apply (toUnit K ≫ z ≫ j))
    refine Over.OverMorphism.ext ((congrArg (T.hom ≫ ·) h).trans (congrArg (T.hom ≫ ·) ?_))
    exact (congrArg (· ≫ (z ≫ j).left) (Spec.map_id _ : K.hom = 𝟙 _)).trans (Category.id_comp _)
  refine ⟨g, fun T x => ?_, hz⟩
  rw [hz, ← Category.assoc]
  exact (hj (toUnit T ≫ z) x).symm

/-- The automorphisms of a bundle over an algebra and of the family are the same. -/
theorem bunFamilyMap_centralHom {g : WithConv (H →ₐ[k] k)} (hg : IsCentral H g)
    (hz : ∀ T, constant g T = toUnit T ≫ z ≫ j) (a : BunPoint X (hopfGroup k H)) :
    bunFamilyMap (centralHom hj z a) = centralMap hg (bunFamily a) := by
  have e₁ : (bunFamilyMap (centralHom hj z a)).base = (centralMap hg (bunFamily a)).base :=
    (algSpec (CommRingCat.of k)).map_id (Opposite.op a.algebra)
  have e₂ : (bunFamilyMap (centralHom hj z a)).map.hom =
      (centralMap hg (bunFamily a)).map.hom := by
    refine congrArg (fun t => lift (𝟙 a.torsor.tot) t ≫ a.torsor.act) (?_ : _ = constant g _)
    rw [hz, Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ z ≫ j) (toUnit_unique _ _)
  exact Bun.Hom.ext' e₁ e₂

/-- **Central points act trivially on the determinant line.** -/
theorem bunCentre_mem_lineStabiliser [Algebra.FiniteType k H] [GrpObj F] [IsMonHom j]
    {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L) :
    bunCentre hj z ∈ lineStabiliser L := by
  obtain ⟨g, hg, hz⟩ := exists_isCentral (H := H) hj z
  obtain ⟨τ, hτ, -, hτn⟩ := hL
  intro (a : BunPoint X (hopfGroup k H)) x
  have h₁ : τ a (L.map (centralHom hj z a) x) = detInverseImage (bunFamily a) (τ a x) (𝟙 _) :=
    (hτn (centralHom hj z a) x).trans ((congrArg (detInverseImage (bunFamily a) (τ a x))
      (bunFamilyMap_centralHom hj z hg hz a)).trans (hg.detInverseImage_centralMap _ _))
  have h₂ : τ a (L.map (𝟙 a) x) = detInverseImage (bunFamily a) (τ a x) (𝟙 _) :=
    (hτn (𝟙 a) x).trans (congrArg (detInverseImage (bunFamily a) (τ a x)) (bunFamilyMap_id a))
  exact ((hτ a).1 (h₁.trans h₂.symm)).trans (L.map_id a x)

end SatakeTheory.MainEquivalence

end
