import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.ClassifyingGenerator
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.CoveringPoints
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.LineBundlePoints

/-!
# Every line bundle is pulled back from the classifying stack of the multiplicative group

A line bundle on a prestack is trivial on the affine prestacks mapping to a covering set of points.
So over these points it is pulled back from `pt/𝔾ₘ`, and as `pt/𝔾ₘ` and the stack of single modules
are derived stacks it is so on the whole prestack.

See more: Toën–Vezzosi, *Homotopical algebraic geometry II*, 1.3.7.

## Main results

* `SatakeTheory.Tori.exists_map_of_isLineBundle`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral.LineBundleMaps

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}

/-- **A sheaf on `pt/𝔾ₘ` that gives the classes trivial on affine prestacks gives every line
bundle.** -/
theorem exists_pullbackClass_eq_of_isLineBundle
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hL : ∀ {Y : Prestack k} (c : SheafClasses Y),
      (∀ (A : (animatedAlgebras k) _⦋0⦌) (f : Spec A ⟶ Y), pullbackClass f c = 1) →
        ∃ g : Y ⟶ Z, pullbackClass g (sheafClass L) = c)
    {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hM : IsLineBundle Y M) :
    ∃ g : Y ⟶ Z, pullbackClass g (sheafClass L) = sheafClass M := by
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  obtain ⟨S, T, Ψ, hS, hTc, hTe, -, hcomp⟩ := exists_componentSheaf hη
  have := S.property.innerFibration
  have : Quasicategory S.obj.left := quasicategory_of_innerFibration S.obj.hom
  obtain ⟨ψ, hψ⟩ := hTc (sheafClass M)
  obtain ⟨v, hv⟩ := hTc (sheafClass L)
  -- the points at which the line bundle is trivial
  let P : Set (Y.points _⦋0⦌) := {y | (Hom.points ψ).app _ y ∈
    componentSet S.obj (Ψ.hom.left.app _ (torsorVertex _ η))}
  have hP : ∀ {a b : Y.points _⦋0⦌}, SSet.Edge a b → a ∈ P → b ∈ P := fun e ha =>
    mem_componentSet_of_edge ha (e.map (Hom.points ψ))
  let Y₀ : Prestack k := ⟨Over.mk ((InfinityCat.fullSubcomplex Y.points P).ι ≫ Y.proj),
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (LeftLocalization.leftFibrations_fullSubcomplex_ι _ hP) Y.property⟩
  let j : Y₀ ⟶ Y := ObjectProperty.homMk (Over.homMk (InfinityCat.fullSubcomplex Y.points P).ι rfl)
  have hj : ∀ {W : Over (animatedAlgebras k : SSet.{u + 1})}, IsDerivedStack W →
      IsLocalAlong j.hom W := fun hW =>
    isLocalAlong_fullSubcomplex hT hW Y.property hP fun x q _ => by
      obtain ⟨r, hr, h⟩ := exists_forall_pullbackClass_eq_one hM x q
      refine ⟨r, hr, fun {z} e hu => ?_⟩
      obtain ⟨f, hf, hfz⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.property
        (Spec (Y.proj.app _ z)).proj (HomInitial.isStronglyInitial_identity _) z
        (Spec.proj_identityPoint _).symm
      let g : Spec (Y.proj.app _ z) ⟶ Y := ObjectProperty.homMk (Over.homMk f hf)
      refine Set.mem_of_eq_of_mem hfz.symm
        ((hcomp (g ≫ ψ)).2 (fun A a => ?_) (Spec.identityPoint _))
      rw [← pullbackClass_pullbackClass g ψ, hψ, h e hu g hfz, map_one]
  obtain ⟨g₀, hg₀⟩ := hL (pullbackClass j (sheafClass M)) fun A f => by
    rw [← hψ, pullbackClass_pullbackClass j ψ]
    exact (hcomp (j ≫ ψ)).1 (fun y => ((vertex_mem_fullSubcomplex_iff _).1 y.2 : y.1 ∈ P)) A f
  obtain ⟨g, hg⟩ := (hj hη.2.1).exists_comp_areNaturallyEquivalentOver Z.property g₀.hom
  refine ⟨ObjectProperty.homMk g, ?_⟩
  rw [← hv, pullbackClass_pullbackClass, ← hψ]
  refine (hTe _ _).2 ((hj hS).areNaturallyEquivalentOver S.property ?_)
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := S.proj) v.hom.left
    (Over.w v.hom) hg
  have h₂ := (hTe (g₀ ≫ v) (j ≫ ψ)).1 (by
    rw [← pullbackClass_pullbackClass g₀ v, hv, hg₀, ← pullbackClass_pullbackClass j ψ, hψ])
  exact CatTransfer.areNaturallyEquivalentOver_trans
    (leftFibrations.isCoCartesianFibration S.property) h₁ h₂

/-- **Every line bundle on a prestack is a pullback of a generating line bundle on `pt/𝔾ₘ`.** -/
theorem exists_map_of_isLineBundle (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hL : IsGeneratingLineBundle Z L) {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hM : IsLineBundle Y M) :
    ∃ g : Y ⟶ Z, pullbackClass g (sheafClass L) = sheafClass M := by
  obtain ⟨L₁, hL₁, hlift, -, hline⟩ := exists_classifyingSheaf hη
  have key : ∀ {N : (QCoh Y : SSet.{u + 1}) _⦋0⦌}, IsLineBundle Y N →
      ∃ g : Y ⟶ Z, pullbackClass g (sheafClass L₁) = sheafClass N :=
    exists_pullbackClass_eq_of_isLineBundle hη fun c hc => (hlift c hc).imp fun _ h => h.2
  rcases eq_or_mul_eq_one_of_isGeneratingLineBundle hη hL₁ hline hL with h | h
  · exact h ▸ key hM
  · obtain ⟨hc, N, hN, hMN⟩ := isLineBundle_iff_sheafClass.1 hM
    obtain ⟨g, hg⟩ := key (isLineBundle_iff_sheafClass.2 ⟨hN, M, hc, (mul_comm _ _).trans hMN⟩)
    refine ⟨g, left_inv_eq_right_inv (a := sheafClass N) ?_ ((mul_comm _ _).trans hMN)⟩
    rw [← hg, ← map_mul, h, map_one]

end SatakeTheory.Tori

end
