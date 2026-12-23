import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.TangentCombination
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.CombinedDerivative
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Dual.Flip
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.VectorField.Instances

/-!
# A tangent direction along which the Poincaré bundle has a derivative is zero

Let `(B, P)` be dual to an abelian variety `A` in characteristic zero. If `P` has, on all of
`A × B`, a derivative along a combination with constant coefficients of an invariant frame of `A`,
the coefficients vanish: the derivative trivialises `P` on the product of `B` with the first order
neighbourhood of the origin in that direction, and `P` is non-degenerate on the side of `A`.

## Main results

* `LanglandsSpectral.RankOne.eq_zero_of_isDerivativeAlong_combined`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry ClassicalLanglands TrivSqZeroExt
open scoped DualNumber

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne _root_.LanglandsSpectral.RankOne

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {A B : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- The invariant derivation of the zero tangent vector vanishes. -/
theorem invariantDerivation_eq_zero_of_eq_one {v : TangentVector k A} (hv : v.1 = 1) {C : Type u}
    [CommRing C] [Algebra k C] (j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)) ⟶ A)
    [IsOpenImmersion j.left] (c : C) : invariantDerivation j v c = 0 := by
  have h := invariantDerivation_spec j v
  rw [tangentPoint, hv, MonObj.comp_one, _root_.mul_one] at h
  have e := congrArg (fun φ : C →ₐ[k] C[ε] => (φ c).snd) (specMap_injective
    (Over.OverMorphism.ext ((cancel_mono j.left).1 (congrArg CommaMorphism.left h))))
  simpa [derivationLift] using e

variable [IsAlgClosed k] [CharZero k] [IsAbelianVariety A] [GrpObj B] [IsAbelianVariety B]

/-- **The Poincaré bundle has no derivative along a non-zero combination of the frame.** -/
theorem eq_zero_of_isDerivativeAlong_combined {Pd : RigidifiedLineBundle η[A] B}
    (hPd : IsDualAbelianVariety A B Pd) (hlaw : Pd.IsTensorLaw) (F : InvariantFrame A)
    (t : Fin F.rank → k)
    {nabla : ∀ W : (A ⊗ B).left.Opens,
      Γ((Scheme.Modules.pullback (A ◁ 𝟙 B).left).obj Pd.bundle.1, W) →+
        Γ((Scheme.Modules.pullback (A ◁ 𝟙 B).left).obj Pd.bundle.1, W)}
    (hnabla : Scheme.Modules.IsDerivativeAlong (combinedDerivation F B t)
      ((Scheme.Modules.pullback (A ◁ 𝟙 B).left).obj Pd.bundle.1) nabla) : t = 0 := by
  have := IsAbelianVariety.smooth A
  obtain ⟨v, hv⟩ := exists_invariantDerivation_eq_sum F.tangent t
  obtain ⟨P, hP⟩ := exists_invariantVectorField v
  have hPsum : ∀ (U : A.left.Opens) (r : Γ(A.left, U)), P.1.1 ⟨U, le_top⟩ r =
      ∑ s, algebraMap k Γ(A.left, U) (t s) * (F.field s).1.1 ⟨U, le_top⟩ r := fun U r => by
    refine eq_of_forall_affine fun W hWU hW => ?_
    simp only [map_sum, map_mul, AlgHom.commutes]
    have : IsOpenImmersion (affineChart hW).left := isOpenImmersion_affineChart hW
    refine ((P.1.2.1 ⟨U, le_top⟩ ⟨W, le_top⟩ hWU r).trans ((hP W hW _).trans
      (hv (B := Γ(A.left, W)) (affineChart hW) _))).trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [Algebra.smul_def]
    exact congrArg _ ((F.field_apply s W hW _).symm.trans
      ((F.field s).1.2.1 ⟨U, le_top⟩ ⟨W, le_top⟩ hWU r).symm)
  let D₀ := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k[ε]))
  let g : B ⊗ D₀ ⟶ A ⊗ B := CartesianMonoidalCategory.lift 1
    (SemiCartesianMonoidalCategory.fst B D₀)
  obtain ⟨e⟩ := exists_iso_pullback_tangentTranslate_of_leibniz
    (SemiCartesianMonoidalCategory.snd B D₀) v g nabla
    (fun h y => hnabla.res h y) hP
    (fun {U V} h r y => by
      rw [hnabla.smul, combinedDerivation_apply]
      refine congrArg (· • y + _) ?_
      rw [hPsum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [(F.isLiftedField_lift B s).fst h, map_mul]
      exact congrArg (· * _) (AlgHom.commutes
        (pullSectionAlgHom (SemiCartesianMonoidalCategory.fst A B) h) (t s)).symm)
    (fun {W V} h r y => by
      rw [hnabla.smul, combinedDerivation_apply, Finset.sum_eq_zero fun s _ => by
        rw [(F.isLiftedField_lift B s).snd h, mul_zero], zero_smul, zero_add])
  obtain ⟨Q, ⟨eQ⟩, -, -, hQ, -⟩ := hPd.exists_flip hlaw
  -- the translate is the flip of `B × v`, and the point itself runs along the origin
  have h₁ : (tangentTranslate (SemiCartesianMonoidalCategory.snd B D₀) v g).left ≫ (A ◁ 𝟙 B).left =
      (tangentTranslate (SemiCartesianMonoidalCategory.snd B D₀) v g).left := by
    rw [← Over.comp_left, whiskerLeft_id, Category.comp_id]
  have h₂ : g.left ≫ (A ◁ 𝟙 B).left = g.left := by
    rw [← Over.comp_left, whiskerLeft_id, Category.comp_id]
  have h₃ : (tangentTranslate (SemiCartesianMonoidalCategory.snd B D₀) v g).left ≫
    (β_ A B).hom.left = (B ◁ v.1).left := by
    rw [← Over.comp_left]
    congr 1
    ext1
    · simp [tangentTranslate, g]
      rfl
    · simp [tangentTranslate, g]
      rfl
  have h₄ : (SemiCartesianMonoidalCategory.fst B D₀).left ≫ (sectionAlong η[A] B).left = g.left :=
    by
    rw [← Over.comp_left]
    congr 1
    ext1
    · simp only [g, sectionAlong, Category.assoc, lift_fst, Hom.one_def]
      rw [← Category.assoc]
      exact congrArg (· ≫ η[A]) (toUnit_unique _ _)
    · simp [g, sectionAlong]
  have hv1 : v.1 = 1 := hQ D₀ v.1
    ⟨(Scheme.Modules.pullbackPullbackIso h₃ Q.bundle.1).symm ≪≫
      (Scheme.Modules.pullback _).mapIso eQ ≪≫
      (Scheme.Modules.pullbackPullbackIso h₁ Pd.bundle.1).symm ≪≫ e ≪≫
      Scheme.Modules.pullbackPullbackIso h₂ Pd.bundle.1 ≪≫
      (Scheme.Modules.pullbackPullbackIso h₄ Pd.bundle.1).symm ≪≫
      (Scheme.Modules.pullback _).mapIso Pd.rigidification ≪≫
      Scheme.Modules.pullbackUnitIso _⟩
  have hzero : (fun s => algebraMap k Γ(A.left, ⊤) (t s)) = 0 := by
    refine (F.bijective ⊤).1 ?_
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    refine vectorFields_ext_affine fun W hW hWa r => ?_
    have : IsOpenImmersion (affineChart hWa).left := isOpenImmersion_affineChart hWa
    have h := (hP W hWa r).trans
      (invariantDerivation_eq_zero_of_eq_one hv1 (C := Γ(A.left, W)) _ r)
    rw [hPsum] at h
    refine Eq.trans ?_ (h.trans (LinearMap.zero_apply r).symm)
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      LinearMap.sum_apply, coe_smul_vectorFields]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact congrArg (· * _) (AlgHom.commutes (restrictSections A hW) (t s))
  have : Nontrivial Γ(A.left, ⊤) := ((IsAbelianVariety.bijective_appTop A).1.comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).1).nontrivial
  funext s
  exact (algebraMap k Γ(A.left, ⊤)).injective ((congrFun hzero s).trans (map_zero _).symm)

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
