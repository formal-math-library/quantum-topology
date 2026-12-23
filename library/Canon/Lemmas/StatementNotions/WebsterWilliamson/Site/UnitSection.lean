import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Point
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TwistMaps

/-!
# The unit section of the twists of the constant sheaf

The functions with values in the group ring of the Weil group map to the twists of the constant
sheaf: the element of the group ring acts on the constant function `1`. This map is the unit of the
cohomology.

## Main definitions

* `WebsterWilliamson.unitSection`: the unit section of a twist of the constant sheaf.

## Main results

* `WebsterWilliamson.valueEnd_comp_unitSection`: the Frobenius automorphism multiplies the unit
  section by `q ^ (-b)`.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]

variable (k) in
/-- The eigenvalue `q ^ (-b)` of the Frobenius automorphism on a twist of the constant sheaf. -/
abbrev twistUnit (b : ℤ) : ℤ_[ℓ]ˣ := (isUnit_natCard k ℓ).unit ^ (-b)

variable (k) in
/-- The action of the group ring of the Weil group on the element `1` of a twist of
`ℤ_ℓ ⧸ ℓ ^ m`. -/
def unitValue (b : ℤ) (m : ℕ) : (ℤ →₀ ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ m :=
  Submodule.mkQ _ ∘ₗ Finsupp.linearCombination ℤ_[ℓ] fun n : ℤ ↦ (twistUnit k ℓ b ^ n).1

theorem unitValue_single (b : ℤ) (m : ℕ) (n : ℤ) :
    unitValue k ℓ b m (.single n 1) = Ideal.Quotient.mk _ (twistUnit k ℓ b ^ n).1 :=
  congrArg (Submodule.mkQ _) ((Finsupp.linearCombination_single ..).trans (one_smul _ _))

theorem unitValue_regularAut_zpow (b : ℤ) (m : ℕ) (n : ℤ) (x : ℤ →₀ ℤ_[ℓ]) :
    unitValue k ℓ b m ((regularAut ℓ ^ n).hom.app (.op m) x) =
      (twistUnit k ℓ b ^ n).1 • unitValue k ℓ b m x := by
  refine DFunLike.congr_fun (Finsupp.lhom_ext' fun j ↦ LinearMap.ext_ring ?_ :
    unitValue k ℓ b m ∘ₗ ((regularAut ℓ ^ n).hom.app (.op m)).hom =
      (twistUnit k ℓ b ^ n).1 • unitValue k ℓ b m) x
  refine (congrArg (unitValue k ℓ b m) (IsPoint.regularAut_zpow_single n j 1 _)).trans ?_
  rw [unitValue_single, zpow_add, mul_comm]
  exact (congrArg ((twistUnit k ℓ b ^ n).1 • ·) (unitValue_single ℓ b m j)).symm

variable (S : QuotientStack k) (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] (b : ℤ)

/-- The unit section of a twist of the constant sheaf. -/
def unitSection : regularSheaf S F ℓ ⟶ constantSheaf F ℓ ∅ b := ObjectProperty.homMk
  { app p := ModuleCat.ofHom (LocallyConstant.mapₗ ℤ_[ℓ] (unitValue k ℓ b p.unop.level))
    naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ LocallyConstant.ext fun _ ↦
      (unitValue_regularAut_zpow ℓ b _ _ _).trans (valueMap_scalarAut (M :=
        localCohomology.ringModIdeals <| localCohomology.idealPowersDiagram <|
          Ideal.span {(ℓ : ℤ_[ℓ])}) (twistUnit k ℓ b) f.unop (unitValue k ℓ b _ _)).symm }

variable {S} in
/-- The Frobenius automorphism multiplies the unit section of `Λ(b)` by `q ^ (-b)`. -/
theorem valueEnd_comp_unitSection :
    valueEnd F (regularAut ℓ) ∅ ≫ unitSection ℓ S F b =
      (twistUnit k ℓ b).1 • unitSection ℓ S F b := by
  have h (m : ℕ) := unitValue_regularAut_zpow (k := k) ℓ b m 1
  simp_rw [zpow_one] at h
  exact ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun _ ↦ LocallyConstant.ext fun _ ↦ h _ _

end WebsterWilliamson
