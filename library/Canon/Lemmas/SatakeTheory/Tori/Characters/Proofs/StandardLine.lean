import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.PointSheaves
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.ClassifyingGenerator
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.DerivedPointModel
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses
import Canon.Lemmas.SatakeTheory.Unique.Proofs.LineStack

/-!
# The standard line bundle on the classifying stack of the multiplicative group

The character of weight one of the multiplicative group gives a line bundle on its classifying
stack.  Every line bundle there is a pullback of this one, so it generates.

See more: Toën–Vezzosi, *Homotopical algebraic geometry II*, 1.3.7.

## Main results

* `SatakeTheory.Tori.isGeneratingLineBundle_of_zpow`: a line bundle with all others as powers.
* `SatakeTheory.Tori.exists_standardLine`: the line bundle of weight one.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.LineBundleMaps

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}

/-- A line bundle generates if the classes of all line bundles are powers of its class. -/
theorem isGeneratingLineBundle_of_zpow {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsLineBundle Z L)
    {g : (SheafClasses Z)ˣ} (hg : Units.val g = sheafClass L)
    (h : ∀ M : (QCoh Z : SSet.{u + 1}) _⦋0⦌, IsLineBundle Z M →
      ∃ d : ℤ, sheafClass M = Units.val (g ^ d)) : IsGeneratingLineBundle Z L := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(QCohTensor Z : SSet.{u + 1}), qcohProj Z, isSymmetricMonoidal_qcoh Z⟩
  refine ⟨hL, fun M hM => ?_⟩
  obtain ⟨d, hd⟩ := h M hM
  obtain ⟨t, ht⟩ := LanglandsTheory.RankOne.CyclicPicard.exists_isTensorOf (C := C)
    fun _ : Fin d.natAbs => L
  have ht' : sheafClass t = Units.val g ^ d.natAbs := by
    obtain ⟨i⟩ := nonempty_iso_linePower_of_isTensorOf (C := C) ht
      (underlyingColour (C := C) L).2 (underlyingColour (C := C) t).2
    exact (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩).trans
      ((Operators.toSkeleton_linePower _ _).trans (congrArg (· ^ d.natAbs) hg.symm))
  refine ⟨d.natAbs, t, ht, ?_⟩
  rcases d.natAbs_eq with hn | hn
  · refine .inl (sheafClass_eq_iff.1 ?_)
    rw [hd, ht', ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← hn]
  · refine .inr ((hasUnitTensor_iff (isSymmetricMonoidal_qcoh Z)).2
      (sheafClass_mul_eq_one_iff.1 ?_))
    rw [hd, ht', ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add]
    nth_rewrite 1 [hn]
    rw [neg_add_cancel, zpow_zero, Units.val_one]

variable [IsAlgClosed k] {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) {c : SheafClasses Z}
  (hc : ∀ M : ComoduleComplex k (AddMonoidAlgebra k ℤ), M.IsWeightLine (1 : ℤ) →
    IsRepresentationClass η M c)

include hη hc

/-- **Every line bundle on the classifying stack is a pullback of the class of weight one**, and
this class is trivial at the trivial torsor. -/
theorem exists_pullbackClass_weightOne {π : point k ⟶ Z}
    (hπ : IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) η π) : pullbackClass π c = 1 ∧
      ∀ M : (QCoh Z : SSet.{u + 1}) _⦋0⦌, IsLineBundle Z M →
        ∃ h : Z ⟶ Z, pullbackClass h c = sheafClass M := by
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  obtain ⟨S, T, hS, hsurj, hiff, τ, ψ, hτ, hψ, hff, hcomp⟩ := exists_lineStack hη hc
  have := S.property.innerFibration
  have : Quasicategory S.points := quasicategory_of_innerFibration S.proj
  have := Z.property.innerFibration
  have : Quasicategory Z.points := quasicategory_of_innerFibration Z.proj
  let t : (point k).points _⦋0⦌ := (toAnimated k).app _ (algebraVertex (groundSemifree k))
  have ht : IsStronglyInitial t :=
    hT.isStronglyInitial_app (isStronglyInitial_groundSemifree k)
  have hv : IsStronglyInitial (S.obj.hom.app _ (torsorVertex _ (η ≫ ψ.hom))) := by
    refine (congrArg IsStronglyInitial ?_).mpr (isStronglyInitial_ofAlgebraFunctor_ground k)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (η ≫ ψ.hom)) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl))
  refine ⟨?_, fun M hM => ?_⟩
  · obtain ⟨e⟩ := hπ
    rw [← hψ, pullbackClass_pullbackClass, ← hτ]
    exact (hiff _ _).2 (areNaturallyEquivalentOver_of_mem_componentSet (T := (point k).obj)
      S.property hv ht (π ≫ ψ).hom τ.hom ⟨e.map (Hom.points ψ)⟩ (hcomp t))
  · obtain ⟨ψ', hψ'⟩ := hsurj (sheafClass M)
    -- the classifying map carries the trivial torsors into the component
    have hp : (Hom.points (π ≫ ψ')).app _ t ∈
        componentSet S.obj (torsorVertex _ (η ≫ ψ.hom)) := by
      obtain ⟨e, -⟩ := ((hiff (π ≫ ψ') τ).1 (by
        rw [← pullbackClass_pullbackClass, hψ', RK1.pullbackClass_point_eq_one hM π, hτ]
        )).areNaturallyEquivalent.symm.exists_edge t
      exact mem_componentSet_of_edge (hcomp t) e
    obtain ⟨i⟩ := nonempty_iso_of_isTrivialTorsorPoint hT hπ
    obtain ⟨e, -⟩ := TwoCells.exists_homMk_eq (E := Z.points) i.hom
    let P := (ClassicalPrestack.classifying (affineGroupFunctor k (AddMonoidAlgebra k ℤ))).p
    obtain ⟨a, ha, h⟩ := exists_torsorFunctor hS.1 hff (D := P) (f := (η ≫ ψ'.hom).left)
      (Over.w (η ≫ ψ'.hom)) fun x => by
        obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective x
        obtain ⟨b⟩ := torsor_mem_componentSet η R
        exact mem_componentSet_of_edge (mem_componentSet_of_edge hp (e.map (Hom.points ψ')))
          (b.map (Hom.points ψ'))
    -- extend the functor between trivial torsors to the classifying stack
    have hP : nerveMap a ≫ nerveMap P = nerveMap P := congrArg nerveMap ha
    have hw : (nerveMap a ≫ η.left) ≫ Z.obj.hom =
        nerveMap P ≫ animatedAlgebras.ofAlgebraFunctor k :=
      (Category.assoc _ _ _).trans ((congrArg (nerveMap a ≫ ·) (Over.w η)).trans
        ((Category.assoc (nerveMap a) (nerveMap P) _).symm.trans (congrArg (· ≫ _) hP)))
    obtain ⟨h₀, hh⟩ := (hη.2.2 Z.obj Z.property hη.2.1).exists_comp_areNaturallyEquivalentOver
      Z.property (Over.homMk (nerveMap a ≫ η.left) hw)
    refine ⟨ObjectProperty.homMk h₀, ?_⟩
    rw [← hψ, pullbackClass_pullbackClass, ← hψ']
    refine (hiff _ _).2 ((hη.2.2 S.obj S.property hS).areNaturallyEquivalentOver S.property ?_)
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := S.proj) ψ.hom.left
      (Over.w ψ.hom) hh
    refine CatTransfer.areNaturallyEquivalentOver_trans
      (leftFibrations.isCoCartesianFibration S.property) ?_ h
    simp only [Over.comp_left, Category.assoc] at h₁ ⊢
    exact h₁

omit hc in
/-- **The standard line bundle**: the character of weight one of the multiplicative group is that
of a line bundle that generates. -/
theorem exists_standardLine : ∃ L : (QCoh Z : SSet.{u + 1}) _⦋0⦌, IsGeneratingLineBundle Z L ∧
    ∀ M : ComoduleComplex k (AddMonoidAlgebra k ℤ), M.IsWeightLine (1 : ℤ) →
      IsRepresentationClass η M (sheafClass L) := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨E, hE⟩ := exists_weightClass hη
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) hT η
  obtain ⟨h₁, h₂⟩ := exists_pullbackClass_weightOne hη (hE 1) hπ
  obtain ⟨L, hL⟩ := exists_sheafClass_eq (E (.ofAdd 1))
  -- the sheaf is connective, as it is so at the trivial torsor
  have hconn : IsConnectiveSheaf Z L := by
    refine (mem_connectiveSheaves_iff_groundPoint hT hη hπ L).2 fun a n hn => ?_
    rw [← hL, pullbackClass_sheafClass, ← sheafClass_structureSheaf] at h₁
    have h' : IsConnectiveSheaf (point k) ((underlyingPullback π).app (op ⦋0⦌) L) :=
      mem_connectiveSheaves_of_iso (F' := structureSheaf (point k))
        (sheafClass_eq_iff.1 h₁).some (isLineBundle_structureSheaf (point k)).1
    have h := h' (groundPoint k)
    have e : (evaluation (point k) (groundPoint k) ≫ (DerivedGeometry.Mod _).ι).app _
          ((underlyingPullback π).app (op ⦋0⦌) L).1 =
        (evaluation Z ((dgPointsMap π).app _ (groundPoint k)) ≫ (DerivedGeometry.Mod _).ι).app _
          L.1 := by
      have h₀ : ((underlyingPullback π).app (op ⦋0⦌) L).1 =
          (Prestack.pullback π).app (op ⦋0⦌) L.1 := rfl
      rw [h₀, ← NatTrans.comp_app_apply, pullback_evaluation_ι]
    revert a
    rw [e] at h
    exact fun a => h a n hn
  -- its inverse is its pullback along the inversion
  obtain ⟨f, hf⟩ := LanglandsTheory.exists_inducedMap hη hη
    (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id ℤ))
  have hfc : pullbackClass f (sheafClass L) = E (.ofAdd ((-AddMonoidHom.id ℤ) 1)) :=
    hL ▸ pullbackClass_weightClass (-AddMonoidHom.id ℤ) hη hf (hE 1) (hE _)
  obtain ⟨L', hL', hL'f⟩ := pullbackClass_mem_connectiveClasses f ⟨L, hconn, rfl⟩
  have hline : IsLineBundle Z L := isLineBundle_iff_sheafClass.2 ⟨hconn, L', hL', by
    rw [hL'f, hfc, hL, ← map_mul, ← ofAdd_add, AddMonoidHom.neg_apply, AddMonoidHom.id_apply,
      add_neg_cancel, ofAdd_zero, map_one]⟩
  obtain ⟨L₀, hL₀⟩ := RK1.exists_isGeneratingLineBundle hη
  obtain ⟨u, hu, -⟩ := hL₀.1.exists_sheafClass_zpow
  obtain ⟨g, hg, -⟩ := hline.exists_sheafClass_zpow
  refine ⟨L, isGeneratingLineBundle_of_zpow hline hg fun M hM => ?_, hL ▸ hE 1⟩
  obtain ⟨d, hd⟩ := RK1.exists_zpow_of_isLineBundle hL₀ hu hM
  rcases eq_or_mul_eq_one_of_isGeneratingLineBundle hη hline (hL ▸ h₂) hL₀ with h | h
  · exact ⟨d, (Units.ext (hu.trans (h.trans hg.symm)) : u = g) ▸ hd⟩
  · refine ⟨-d, ?_⟩
    have hug : u = g⁻¹ :=
      eq_inv_of_mul_eq_one_left (Units.ext (by rw [Units.val_mul, hu, hg, h]; rfl))
    rw [hd, hug, inv_zpow, zpow_neg]

end SatakeTheory.Tori

end
