import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.AffinePoints
import Canon.Lemmas.MainEquivalence.DeepBundles.RadicalScaling
import Canon.Lemmas.MainEquivalence.Separated.CentralTranslation
import Canon.Lemmas.MainEquivalence.VacuumCharacter.OrbitFunctions

/-!
# The centre of a Borel subgroup

The torus of a Borel subgroup acts on the functions of the unipotent radical with non-zero weights,
so only the unit of the radical commutes with the torus. Hence the central points of the Borel
subgroup lie in the torus, and the simple roots are trivial on them.

## Main results

* `HopfAlgebra.BorelTorus.borelProjection_comp_torusInclusion`: the centre lies in the torus.
* `LanglandsStatement.IsSimpleRootCoordinate.eq_one_of_isCentralPoint`: the simple roots.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry BunUnipotent
open BunUnipotent.Cospan PositiveGradedBialgebra
open AlgebraicGeometry.SchemeTorsor (IsCentralPoint)
open scoped MonObj TensorProduct

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {A : CommAlgCat.{u} k}

include hH

namespace HopfAlgebra.BorelTorus

variable {P : BorelTorus k H Λ}

/-- A point of the unipotent radical that commutes with the torus is trivial. -/
theorem eq_one_of_act_eq {g : Points k (H ⧸ P.radical) A}
    (hg : (CharacterAction.conjugation P.isNormalised_radical).act (AddMonoidAlgebra.of A Λ)
      (pointsMap k _ (AddMonoidAlgebra.singleZeroAlgHom : A →ₐ[k] AddMonoidAlgebra A Λ) g) =
        pointsMap k _ (AddMonoidAlgebra.singleZeroAlgHom : A →ₐ[k] AddMonoidAlgebra A Λ) g) :
    g = 1 := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  refine Units.ext (WithConv.ext (AlgHom.toLinearMap_injective
    (SatakeTheory.Parabolic.linearMap_ext_grading (CharacterAction.conjugation P.isNormalised_radical)
      fun x a ha => ?_)))
  change pointHom g a = pointHom (1 : Points k (H ⧸ P.radical) A) a
  obtain rfl | hx := eq_or_ne x 0
  · obtain ⟨c, rfl⟩ := Submodule.mem_one.1 (hA.zero_le ha)
    rw [AlgHom.commutes, AlgHom.commutes]
  have h := congrArg (fun p => pointHom p a) hg
  rw [MainEquivalence.pointHom_act_of_mem _ _ _ ha] at h
  have h' : AddMonoidAlgebra.single x (pointHom g a) = .single 0 (pointHom g a) := by
    refine Eq.trans ?_ h
    change _ = AddMonoidAlgebra.single 0 (pointHom g a) * AddMonoidAlgebra.single x 1
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  have h0 : pointHom g a = 0 := by
    simpa [Finsupp.single_apply, hx.symm] using congrArg (fun z => z.coeff x) h'
  exact h0.trans ((congrArg (algebraMap k A)
    (hA.counit_eq_zero_and_comul_sub_mem hx ha).1).trans (map_zero _)).symm

/-- **The centre of a Borel subgroup lies in its torus.** -/
theorem borelProjection_comp_torusInclusion {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {V : Over (Spec (CommRingCat.of k))}
    {z : V ⟶ P.borelGroup} (hz : IsCentralPoint z) :
    z ≫ borelProjection r ≫ P.torusInclusion = z := by
  obtain ⟨ν, hν⟩ := exists_radical_universal (P.productHom_injective (P.injective_torus_radical hH))
    hr
  have hz' : z = (z ≫ borelProjection r ≫ P.torusInclusion) * (z ≫ ν ≫ P.radicalInclusion) :=
    (Category.comp_id z).symm.trans ((congrArg (z ≫ ·) hν).trans (MonObj.comp_mul _ _ _))
  suffices h : z ≫ ν = 1 by
    rw [← Category.assoc z ν, h, MonObj.one_comp, mul_one] at hz'
    exact hz'.symm
  refine hom_ext_affinePoints fun R _ _ w => ?_
  obtain ⟨g, hg⟩ := (radicalPoint (P := P) (.of k R)).surjective (w ≫ z ≫ ν)
  suffices h : g = 1 from hg.symm.trans ((congrArg _ h).trans ((map_one _).trans
    (MonObj.comp_one w).symm))
  refine eq_one_of_act_eq hH ((radicalPoint (P := P) (.of k (AddMonoidAlgebra R Λ))).injective
    (radicalInclusion_cancel (mul_right_cancel ((radicalPoint_act _ _).trans ?_))))
  let f : CommAlgCat.of k R ⟶ .of k (AddMonoidAlgebra R Λ) :=
    CommAlgCat.ofHom AddMonoidAlgebra.singleZeroAlgHom
  let τ := charPoint (A := .of k (AddMonoidAlgebra R Λ)) (AddMonoidAlgebra.of R Λ) ≫
    P.torusInclusion
  let n := (affineMap f ≫ w) ≫ z ≫ ν ≫ P.radicalInclusion
  let b := (affineMap f ≫ w) ≫ z ≫ borelProjection r ≫ P.torusInclusion
  have h₁ : b * n * τ = τ * (b * n) := by
    have h := hz (affineMap f ≫ w) τ
    rw [hz', MonObj.comp_mul] at h
    exact h
  have h₂ : b * τ = τ * b := by
    have : b = ((affineMap f ≫ w) ≫ z ≫ borelProjection r) ≫ P.torusInclusion := by
      simp only [b, Category.assoc]
    rw [this, ← MonObj.mul_comp, ← MonObj.mul_comp]
    exact congrArg (· ≫ P.torusInclusion) (mul_comm _ _)
  have h₃ : τ * n = n * τ := by
    rw [← mul_assoc, ← h₂, mul_assoc, mul_assoc] at h₁
    exact (mul_left_cancel h₁).symm
  have h₄ : radicalPoint (P := P) (.of k (AddMonoidAlgebra R Λ)) (pointsMap k _ f.hom g) ≫
      P.radicalInclusion = n := by
    rw [← affineMap_radicalPoint, hg]
    exact (congrArg (· ≫ _) (Category.assoc _ w _).symm).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  exact (congrArg (τ * ·) h₄).trans (h₃.trans (congrArg (· * τ) h₄.symm))

end HopfAlgebra.BorelTorus

namespace LanglandsStatement

open HopfAlgebra HopfAlgebra.BorelTorus

variable {P : Pinning k H Λ} {α : Λ} {ξ a : H ⧸ P.borel}

/-- **The simple roots are trivial on the centre** of the Borel subgroup. -/
theorem IsSimpleRootCoordinate.eq_one_of_isCentralPoint (h : IsSimpleRootCoordinate P α ξ a)
    {t : Multiplicative Λ →* A} (ht : IsCentralPoint (charPoint t ≫ P.torusInclusion)) :
    t (Multiplicative.ofAdd α) = 1 := by
  obtain ⟨g, hg⟩ := h.exists_pointHom_eq hH (R := A) 1
  have e := h.pointHom_act hH t g
  have : (CharacterAction.conjugation P.isNormalised_radical).act t g = g := by
    refine (radicalPoint A).injective (radicalInclusion_cancel (mul_right_cancel
      ((radicalPoint_act _ _).trans ?_)))
    have := ht (𝟙 _) (radicalPoint A g ≫ P.radicalInclusion)
    rwa [Category.id_comp] at this
  rw [this, hg, mul_one] at e
  exact e.symm

end LanglandsStatement
