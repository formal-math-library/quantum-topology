import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.LineComparison
import Canon.Lemmas.MainEquivalence.TensorLinear.FibreTensor
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ModuleSheaves

/-!
# Tensoring with a kernel, on modules with labels

A section of the spectral family whose edges are coCartesian is, over a module with labels, the
pulled back sheaf of its value at the module.  So tensoring with it is, on sheaves on local systems
with tuples of points, the tensor product with this pulled back sheaf.

## Main results

* `SatakeTheory.MainEquivalence.equivalent_fromTupleSheaves_tensorSection`.
-/

universe u

open CategoryTheory SSet Simplicial CartesianMonoidalCategory InfinityCat Opposite
  LanglandsSpectral LanglandsTheory LanglandsTheory.FamilyTransform AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement
open LanglandsTheory.ModuleLabels (fromTupleSheaves)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- **Tensoring with a kernel, on modules with labels**, is the tensor product with the pulled back
value of the kernel at the module. -/
theorem equivalent_fromTupleSheaves_tensorSection [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} (τ : PointwiseTensor (moduleFamilyProj k))
    {K : nerve HeckeActionOperad.{u + 1} ⟶ spectralFamily X W}
    (hK : K ≫ spectralFamily.proj X W = 𝟙 _)
    (hKc : ∀ e, IsCoCartesianEdge (spectralFamily.proj X W) (K.app (op ⦋1⦌) e))
    {A : (QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌}
    (hA : AreNaturallyEquivalentOver (spectralFamily.proj X W)
      (SSet.const (K.app _ (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0))) :
        Δ[0] ⟶ _) (SSet.const ((spectralFamily.fromSheaves X W).app _ A).1)) (n : ℕ) {T}
    (hT : (qcohMonoidal hm
      (localSystemsWithTuples X W (ULift.{u} (Fin n)))).IsTensorProduct T) :
    AreNaturallyEquivalent
      (fromTupleSheaves X W n ≫ InfinityCat.fibreMap (p := spectralFamily.proj X W)
        (q := spectralFamily.proj X W) (tensorSection _ _ τ hm.1 K hK)
        (tensorSection_proj _ _ _ _ _ _) _)
      ((CartesianMonoidalCategory.lift (𝟙 _) (SSet.const
        ((underlyingPullback (forgetTuple X W (ULift.{u} (Fin n)))).app _ A)) ≫ T) ≫
          fromTupleSheaves X W n) := by
  have hq := SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have := hq.1
  have hKo : ∀ o, (spectralFamily.proj X W).app _ (K.app (op ⦋0⦌) o) = o := fun o =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hK (op ⦋0⦌)) o
  let κ (o) : Δ[0] ⟶ (fibre (spectralFamily.proj X W) o : SSet.{u + 1}) :=
    SSet.const ⟨K.app _ o, (vertex_mem_fibre_iff _ _ _).2 (hKo o)⟩
  have hκ : ∀ o, κ o ≫ (fibre _ _).ι = SSet.const (K.app _ o) := fun o => SSet.const_comp _ _
  let f : HeckeActionOperad.moduleObject.{u + 1} 0 ⟶ HeckeActionOperad.moduleObject n :=
    ModuleFibre.relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ Fin.elim0
  have h₁ : Carries (spectralFamily.proj X W) f (κ _) (κ _) :=
    carries_section hK hKc f (hκ _) (hκ _)
  have h₂ : AreNaturallyEquivalent (κ _) (SSet.const A ≫ spectralFamily.fromSheaves X W) :=
    AreNaturallyEquivalentOver.of_comp_fibre_ι ((congrArg₂ (AreNaturallyEquivalentOver _) (hκ _)
      ((congrArg (· ≫ _) (SSet.const_comp _ _)).trans (SSet.const_comp _ _))).mpr hA)
  let Y := localSystemsWithTuples X W (ULift.{u} (Fin n))
  let π := underlyingPullback (forgetTuple X W (ULift.{u} (Fin n)))
  have h₃ : AreNaturallyEquivalent (κ _)
      ((SSet.const (π.app _ A) : Δ[0] ⟶ (QCoh Y : SSet.{u + 1})) ≫ fromTupleSheaves X W n) := by
    refine h₁.unique hq (Carries.of_source ?_ h₂)
    have h := (Tori.carries_fromTupleSheaves X W f).precomp
      ((SSet.const A : Δ[0] ⟶ _) ≫ underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0))))
    refine (congrArg₂ (Carries _ f) ?_ ?_).mp h
    · rw [fromSheaves_eq, Category.assoc]
    · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ fromTupleSheaves X W n) ?_)
      rw [Category.assoc, ← Prestack.underlyingPullback_comp, tupleChange_forgetTuple,
        SSet.const_comp]
      rfl
  obtain ⟨R, hR, hRv⟩ := exists_moduleSections X W n
  let a : (QCoh Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1}) := SSet.const (π.app _ A)
  have := quasicategory_qcoh Y
  obtain ⟨x, pr, v, h⟩ := exists_isPointwiseTensorOf_pair hT (P := 𝟙 _) (Q := a)
    (areNaturallyEquivalent_refl _)
  let t := SSet.stdSimplex.isTerminalObj₀.from (QCoh Y : SSet.{u + 1})
  have h₄ : AreNaturallyEquivalent (t ≫ κ _) (a ≫ fromTupleSheaves X W n) := by
    have h := h₃.comp_left t
    rwa [← Category.assoc, SSet.comp_const] at h
  exact equivalent_fibreMap_tensorSection _ hm τ hq.1 hK (ModuleLabels.eq_labelRoot.{u} n) hRv hR
    (κ := t ≫ κ _) ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (hκ _)).trans
      (SSet.comp_const _ _))) h₄ h

end SatakeTheory.MainEquivalence
