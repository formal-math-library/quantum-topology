import Canon.NumberTheory.EllipticCurve.Endomorphism.Jacobian
import Canon.NumberTheory.EllipticCurve.Endomorphism.Sanity
import Canon.AlgebraicGeometry.Curve.Correspondence.Sanity
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Algebra.Polynomial

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open MvPolynomial (X C eval pderiv)

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

namespace Scheme.JacobianModel

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [CompactSpace X] [IsIntegral X]
  [IsLocallyNoetherian X] (M : Scheme.JacobianModel k X)

/-- Characterisation: `ρ(−1) = −1` on `Tgt_0(J)`. -/
theorem tangentRep_inv [IsCommMonObj M.J] (t : tangentSpace M.J) : M.tangentRep ι[M.J] t = t⁻¹ :=
  Subtype.ext (Hom.inv_def t.1).symm

/-- Characterisation: `ρ(id) = id` on `Tgt_0(J)`. -/
theorem tangentRep_id : M.tangentRep (𝟙 M.J) = MonoidHom.id _ :=
  MonoidHom.ext fun t => Subtype.ext (Category.comp_id t.1)

/-- Characterisation: `ρ(α) = dα` is `k`-linear on `Tgt_0(J)`: `dα(c • t) = c • dα(t)`. -/
theorem tangentRep_smul (α : M.J ⟶ M.J) [IsMonHom α] (c : k) (t : tangentSpace M.J) :
    M.tangentRep α (c • t) = c • M.tangentRep α t :=
  Subtype.ext (Category.assoc _ _ _)

/-- Characterisation: `ρ_ℓ(α)` is `ℤ_ℓ`-linear on `T_ℓ J`. -/
theorem tateRep_smul [IsCommMonObj M.J] (ℓ : ℕ) [Fact ℓ.Prime] (α : M.J ⟶ M.J) [IsMonHom α]
    (a : ℤ_[ℓ]) (x : Additive (tateModule M.J ℓ)) :
    (M.tateRep ℓ α).toAdditive (a • x) = a • (M.tateRep ℓ α).toAdditive x :=
  Subtype.ext <| funext fun _ => MonObj.pow_comp _ _ _

/-- Characterisation: `ρ_ℓ(−1) = −1` on `T_ℓ J`. -/
theorem tateRep_inv [IsCommMonObj M.J] (ℓ : ℕ) (x : tateModule M.J ℓ) :
    M.tateRep ℓ ι[M.J] x = x⁻¹ :=
  Subtype.ext (funext fun n => (Hom.inv_def (x.1 n)).symm)

/-- Degenerate case `ℓ = 1`: `T_1 J = 0`. -/
theorem tateModule_one [IsCommMonObj M.J] : tateModule M.J 1 = ⊥ :=
  AlgebraicGeometry.tateModule_one

end Scheme.JacobianModel

/-- Characterisation: `ρ_B(id) = id` on `H_1(J(ℂ), ℤ)`. -/
theorem Scheme.JacobianModel.bettiRep_id {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [CompactSpace X]
    [IsIntegral X] [IsLocallyNoetherian X] (M : Scheme.JacobianModel ℂ X) :
    M.bettiRep (𝟙 M.J) = 𝟙 _ :=
  AlgebraicGeometry.bettiRep_id M.J

/-- Characterisation: the zero endomorphism of `J` acts by `0` on `H_1(J(ℂ), ℤ)`. -/
theorem Scheme.JacobianModel.bettiRep_zero {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [CompactSpace X] [IsIntegral X] [IsLocallyNoetherian X] (M : Scheme.JacobianModel ℂ X) :
    M.bettiRep (1 : M.J ⟶ M.J) = 0 :=
  AlgebraicGeometry.bettiRep_const _

/-- Characterisation: `aj_*` intertwines `ρ_B`: if `aj ∘ α = αJ ∘ aj` then
`ρ_B(αJ) ∘ aj_* = aj_* ∘ α_*`. -/
theorem Scheme.JacobianModel.abelJacobiHomology_comp_bettiRep {X : Scheme.{0}}
    [X.Over (Spec (.of ℂ))] [CompactSpace X] [IsIntegral X] [IsLocallyNoetherian X]
    (M : Scheme.JacobianModel ℂ X) (α : X ⟶ X) [α.IsOver (Spec (.of ℂ))] (αJ : M.J ⟶ M.J)
    (h : M.abelJacobi ≫ αJ = α.asOver (Spec (.of ℂ)) ≫ M.abelJacobi) :
    M.abelJacobiHomology ≫ M.bettiRep αJ =
      AlgebraicGeometry.bettiRep (α.asOver (Spec (.of ℂ))) ≫ M.abelJacobiHomology := by
  have hmap {Y Z Z' : Over (Spec (.of ℂ))} (f : Y ⟶ Z) (g : Z ⟶ Z') :
      TopCat.ofHom (AnalyticPoints.map (f ≫ g)) =
        TopCat.ofHom (AnalyticPoints.map f) ≫ TopCat.ofHom (AnalyticPoints.map g) := by
    ext P; exact (Category.assoc (P : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) f g).symm
  have hc := (hmap M.abelJacobi αJ).symm.trans
    ((congrArg (fun g => TopCat.ofHom (AnalyticPoints.map g)) h).trans (hmap _ M.abelJacobi))
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)
  exact (F.map_comp _ _).symm.trans ((congrArg F.map hc).trans (F.map_comp _ _))

end AlgebraicGeometry
