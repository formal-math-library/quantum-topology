import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Parameter
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped MonObj

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.IndCoh.SingularSupport.Parameter

/-- The multiplicative group `𝔾_m = Spec ℤ[T, T⁻¹]` over `Spec ℤ` (a group object through the
Hopf algebra of Laurent polynomials). -/
abbrev gm : Over (Spec (.of ℤ)) := (Spec (.of (LaurentPolynomial ℤ))).asOver (Spec (.of ℤ))

/-- The affine line `𝔸¹ = Spec ℤ[ℕ]` over `Spec ℤ`, the Lie algebra `𝔤𝔩₁` of `𝔾_m`; a monoid
object under multiplication (the bialgebra `ℤ[ℕ]`). -/
abbrev ga : Over (Spec (.of ℤ)) := (Spec (.of (AddMonoidAlgebra ℤ ℕ))).asOver (Spec (.of ℤ))

/-- The open immersion `𝔾_m → 𝔸¹`, a morphism of monoid schemes: `Spec` of `ℤ[ℕ] → ℤ[ℤ]`. -/
def gmToGa : gm ⟶ ga :=
  ((bialgSpec (.of ℤ)).map (CommBialgCat.ofHom
    (AddMonoidAlgebra.mapDomainBialgHom ℤ (Nat.castAddMonoidHom ℤ))).op).hom

instance : IsMonHom gmToGa :=
  inferInstanceAs (IsMonHom ((bialgSpec (.of ℤ)).map (CommBialgCat.ofHom
    (AddMonoidAlgebra.mapDomainBialgHom ℤ (Nat.castAddMonoidHom ℤ))).op).hom)

/-- `𝔾_m` acts on itself by right translation: the trivial `𝔾_m`-torsor `L_𝒪`. -/
instance gmRightActGm : RightActObj gm gm := RightActObj.regular gm

/-- `𝔾_m` acts on `𝔤𝔩₁ = 𝔸¹` by homotheties `x ↦ t x`. -/
instance gmModGa : ModObj gm ga :=
  letI := ModObj.regular ga
  Mod.scalarRestriction gmToGa ga

/-- The adjoint action of `𝔾_m` on `𝔤𝔩₁`, trivial since `𝔾_m` is commutative. -/
instance gmRightActGa : RightActObj gm ga where
  act := fst ga gm
  act_one x := lift_fst _ _
  act_mul x g h := by simp only [lift_fst]

theorem gm_act_eq_mul {T : Over (Spec (.of ℤ))} (x g : T ⟶ gm) :
    lift x g ≫ RightActObj.act (M := gm) (X := gm) = x * g :=
  rfl

/-- The trivial `𝔾_m`-torsor `𝔾_m` is a torsor. -/
theorem isTorsor_gm : IsTorsor gm gm where
  isIso_shear := by
    have h : RightActObj.act (M := gm) (X := gm) = fst gm gm * snd gm gm :=
      MonObj.mul_eq_mul gm
    refine ⟨⟨lift (fst gm gm) ((fst gm gm)⁻¹ * snd gm gm), ?_, ?_⟩⟩ <;> rw [h] <;>
      ext <;> simp only [Over.tensorObj_left, comp_lift, lift_fst, lift_snd, MonObj.comp_mul,
        GrpObj.comp_inv, inv_mul_cancel_left, mul_inv_cancel_left, lift_fst_snd,
        Category.id_comp, Over.fst_left, Over.snd_left]
  generate_mem_fpqcTopology := by
    have : IsSplitEpi gm.hom := IsSplitEpi.mk' ⟨η[gm].left, Over.w η[gm]⟩
    rw [Sieve.generate_of_singleton_isSplitEpi]
    exact fpqcTopology.top_mem _

instance : IsTorsor gm gm := isTorsor_gm

/-- The quotient map `[t, x] ↦ t x` of `𝔾_m ×^{𝔾_m} 𝔸¹` to `𝔸¹`. -/
def twistπ : contractedProductPresheaf gm gm ga ⟶ yoneda.obj ga where
  app U := TypeCat.ofHom <| Quot.lift (fun p => p.1 • p.2) fun p q ⟨g, h₁, h₂⟩ => by
    change p.1 • p.2 = q.1 • q.2
    rw [h₁, h₂, gm_act_eq_mul, mul_smul]
  naturality U V f := ConcreteCategory.hom_ext _ _ fun y => by
    obtain ⟨x⟩ := y
    exact (ModObj.comp_smul f.unop x.1 x.2).symm

theorem twistπ_bijective (U : (Over (Spec (.of ℤ)))ᵒᵖ) :
    Function.Bijective (twistπ.app U) := by
  have hmk (a : U.unop ⟶ gm) (b : U.unop ⟶ ga) :
      (Quot.mk _ (a, b) : (contractedProductPresheaf gm gm ga).obj U) = Quot.mk _ (1, a • b) :=
    Eq.symm (Quot.sound ⟨a, (one_mul a).symm, rfl⟩)
  refine ⟨?_, fun x => ⟨Quot.mk _ (1, x), ?_⟩⟩
  · rintro ⟨⟨a, b⟩⟩ ⟨⟨c, d⟩⟩ h
    change a • b = c • d at h
    rw [hmk a b, hmk c d, h]
  · exact one_smul (U.unop ⟶ gm) (show U.unop ⟶ ga from x)

/-- `𝔤_D = L_D ×^{𝔾_m} 𝔤 = 𝔸¹` for `D = 𝒪`. -/
def twistGa : ContractedProduct gm gm ga :=
  ⟨ga, twistπ,
    Presheaf.isLocallyInjective_of_injective _ _ fun U => (twistπ_bijective U).1,
    Presheaf.isLocallySurjective_of_surjective _ _ fun U => (twistπ_bijective U).2⟩

/-- `[𝔤_D/G]` for `G = GL₁ = 𝔾_m` over `Spec ℤ` and `D = 𝒪`: `𝔤_D = 𝔤𝔩₁ = 𝔸¹`, `[t, x] ↦ t x`,
with the (trivial) adjoint action of `𝔾_m`.
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, §4.14, p. 82, prose.
Catalogue: nt-con-twisted-adjoint-quotient-stack-g-d-g-and-its-cotangent-compl. -/
def twistedAdjointQuotientGL1 : TwistedAdjointQuotient gm gm gm ga where
  twist := twistGa
  rightActObj := gmRightActGa
  mk_act t x g := by
    change lift (t • x) g ≫ fst ga gm = t • (lift x g ≫ fst ga gm)
    rw [lift_fst, lift_fst]

end NT.Witnesses.AlgebraicGeometry.IndCoh.SingularSupport.Parameter
