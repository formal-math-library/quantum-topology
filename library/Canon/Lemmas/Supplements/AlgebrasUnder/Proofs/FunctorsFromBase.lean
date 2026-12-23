import Canon.Bridge.Proofs.InfinityCat.PrLTensor.AlgebraComparison
import Canon.InfinityCat.SymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.ModuleCategory.PrescribedEnds
import Canon.Lemmas.InfinityCat.TraceFunctor.Unique
import Canon.Lemmas.Supplements.AlgebrasUnder.HomotopicMaps
import Canon.Lemmas.Supplements.AlgebrasUnder.LinearAlgebras
import Canon.Lemmas.Supplements.InvertibleObjects.AlgebraOver
import Canon.Lemmas.FurtherNotions.Proofs.LinearPresentable.Centre

/-!
# Algebras over a base are the symmetric monoidal functors out of it

Let `B` be a commutative algebra among presentable infinity-categories, and let `D` be the symmetric
monoidal infinity-category that it is.  A commutative algebra among the presentable
infinity-categories that are linear over `B` is a presentable symmetric monoidal infinity-category
`C` with a symmetric monoidal functor from `D` to `C` that preserves small colimits.  Every such
functor occurs: it is a natural transformation between the diagrams of `B` and of an algebra `A`
that `C` is, and this transformation lifts to a map of algebras from `B` to `A`.

## Main results

* `Supplements.AlgebrasUnder.exists_isAlgebraOver_of_preservesSmallColimits`
* `FurtherTheory.exists_isAlgebraOver_iff_isSymmetricMonoidalFunctor`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open AdditionalLemmas InfinityCat FurtherTheory InfinityCat.PrLTensor

noncomputable section

namespace Supplements.AlgebrasUnder

variable {B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌}

/-- Let the map `t` of algebras start at `B`, and let its diagram of infinity-categories be `H`, up
to a natural equivalence that is constant at `B`.  If `f` leads between the ends of the fibration
that `H` classifies, then it makes its target an algebra over `B`. -/
theorem exists_isAlgebraOver_of_transformation [IsSymmetricMonoidal PrLTensor.proj.{w, u}]
    {A : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌} {C : SSet.{u}} {qC : C ⟶ NFin.{u}}
    {f : catElements (algebraDiagram B) ⟶ C} {H : shape.{u} ⊗ Δ[1] ⟶ CatInfty.{u}}
    {t : shape.{u} ⊗ Δ[1] ⟶ PrLTensor.{w, u}} (ht : t ≫ PrLTensor.proj = fst _ _ ≫ NFin.ofULift)
    (ht₀ : ι₀ ≫ t = NFin.ofULift ≫ algebraSection _ B)
    (ht₁ : ι₁ ≫ t = NFin.ofULift ≫ algebraSection _ A)
    {T : (shape.{u} ⊗ Δ[1]) ⊗ Δ[1] ⟶ CatInfty.{u}} (hT₀ : ι₀ ≫ T = t ≫ toCatInfty)
    (hT₁ : ι₁ ≫ T = H) (hTB : ι₀ ▷ Δ[1] ≫ T = fst _ _ ≫ diagram (algebraSection _ B))
    (hT : IsInvertibleTransformation T)
    (h₀ : algebraDiagram B = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫
      (LeftStraighten.Family.uliftTensorIso NFin.{u} ⦋1⦌).inv ≫ H)
    (h : IsMapOfEnds (catElements.proj ((LeftStraighten.Family.uliftTensorIso NFin.{u} ⦋1⦌).inv ≫
      H)) (firstPart h₀) qC f) : ∃ H, IsAlgebraOver B H qC f := by
  have := PrLTensor.innerFibration_proj.{w, u}
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := Straightening.quasicategory_catInfty.{u}
  obtain ⟨j, hj, hj'⟩ := NFin.exists_inv_ofULift.{u}
  have hG : (j ▷ Δ[1] ≫ t) ≫ PrLTensor.proj = fst _ _ := by
    rw [Category.assoc, ht, whiskerRight_fst_assoc, hj, Category.comp_id]
  have hG₀ : ι₀ ≫ j ▷ Δ[1] ≫ t = algebraSection _ B := by
    rw [ι₀_comp_assoc, ht₀, reassoc_of% hj]
  have hG₁ : ι₁ ≫ j ▷ Δ[1] ≫ t = algebraSection _ A := by
    rw [ι₁_comp_assoc, ht₁, reassoc_of% hj]
  obtain ⟨K, hK, hK₀, hK₁, S, hS₀, hS₁, hS, hSB⟩ := exists_moduleMap (A := B) (U := 𝟙 _)
    ⟨Category.id_comp _, fun _ h => h⟩ hG (hG₀ ▸ isOperadMap_algebraSection _ B)
    (hG₁ ▸ isOperadMap_algebraSection _ A) (by rw [Category.comp_id, hG₀])
  obtain ⟨H', hH'⟩ := exists_algebraSection_eq hK₁
  let r : SSet.uliftFunctor.{u + 1, u}.obj (NFin.{u} ⊗ Δ[1]) ⟶ shape.{u} ⊗ Δ[1] :=
    (LeftStraighten.Family.uliftTensorIso NFin.{u} ⦋1⦌).inv
  have hr : SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ r = ι₀ := rfl
  have h₁ : algebraDiagram B = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ r ≫ t ≫ toCatInfty := by
    rw [reassoc_of% hr, reassoc_of% ht₀]
    rfl
  have h₂ : algebraDiagram B = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫
      FurtherTheory.mapDiagram (forgetLinear B) K := by
    refine (congrArg diagram regularAlgebra_comp_forgetLinear.symm).trans ?_
    rw [← hK₀]
    rfl
  have k₁ := isMapOfEnds_of_homotopy (H := r ▷ Δ[1] ≫ T) (χ := r ≫ t ≫ toCatInfty) (χ' := r ≫ H)
    (by rw [ι₀_comp_assoc, hT₀]) (by rw [ι₁_comp_assoc, hT₁]) (hT.restrict r) (by
      rw [← MonoidalCategory.comp_whiskerRight_assoc, hr, hTB]
      rfl) h₁ h₀ h
  have k₂ := isMapOfEnds_of_homotopy
    (H := r ▷ Δ[1] ≫ (NFin.ofULift ▷ Δ[1]) ▷ Δ[1] ≫ S ≫ toCatInfty)
    (χ := FurtherTheory.mapDiagram (forgetLinear B) K) (χ' := r ≫ t ≫ toCatInfty)
    (by
      rw [ι₀_comp_assoc, ι₀_comp_assoc, reassoc_of% hS₀]
      rfl)
    (by
      rw [ι₁_comp_assoc, ι₁_comp_assoc, reassoc_of% hS₁,
        ← MonoidalCategory.comp_whiskerRight_assoc, hj', MonoidalCategory.id_whiskerRight,
        Category.id_comp])
    (((hS.image toCatInfty).restrict (NFin.ofULift ▷ Δ[1])).restrict r)
    (by
      have e : SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ r ≫ NFin.ofULift ▷ Δ[1] =
        NFin.ofULift ≫ ι₀ := rfl
      rw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
        Category.assoc, e, MonoidalCategory.comp_whiskerRight_assoc, reassoc_of% hSB,
        whiskerRight_fst_assoc]
      rfl) h₂ h₁ k₁
  exact ⟨H', K, hK, hK₀, hH'.symm, h₂, k₂⟩

/-- Functors that are the same arrow preserve the same colimits. -/
theorem preservesSmallColimits_of_arrow_eq {X Y X' Y' : CatObj.{u}} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : Arrow.mk f = Arrow.mk g)
    (hf : SSet.PreservesSmallColimits.{w} (X := X.carrier) (Y := Y.carrier) f) :
    SSet.PreservesSmallColimits.{w} (X := X'.carrier) (Y := Y'.carrier) g := by
  obtain rfl : X = X' := congrArg Comma.left h
  obtain rfl : Y = Y' := congrArg Comma.right h
  obtain rfl := Arrow.mk_injective _ _ h
  exact hf

/-- Let `f` be the map between the ends of the fibration that `χ` classifies.  If it preserves
small colimits at a vertex, then so does the functor of `χ` there. -/
theorem preservesSmallColimits_edgeAt {K D Y : SSet.{u}} [Quasicategory K]
    {χ : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}} {q : Y ⟶ K} {p : D ⟶ K}
    {f : D ⟶ Y} (hf : f ≫ q = p) (h : IsAssociatedMap (catElements.proj χ) q f) {k : K _⦋0⦌}
    (hc : SSet.PreservesSmallColimits.{w} (fibreMap f hf k)) :
    SSet.PreservesSmallColimits.{w} (CatInfty.functor
      ((Ulift.edgeUp (coCartesianArrowsOver.edgeAt (cylinderArrows K) k)).map χ)).hom := by
  subst hf
  have hP := isCoCartesianFibration_catElementsProj χ
  obtain ⟨a, b, ha, hb, h', -, -⟩ := h.exists_named_values (h.isCoCartesianFibration hP)
    (h.isCoCartesianFibration_comp hP) (fun _ => rfl) (fun _ => rfl)
  let e := (Ulift.edgeUp (coCartesianArrowsOver.edgeAt (cylinderArrows K) k)).map χ
  obtain ⟨_, _, -⟩ := id (ha k)
  obtain ⟨_, _, β, hβ, hβ'⟩ := id (hb k)
  have hβe : IsEquivalence β := ⟨‹_›, ‹_›, _, hβ'.symm, hβ.symm⟩
  have he := ((h' k e rfl).comp_right β).trans
    ((congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mpr
      (hβ.comp_left (CatInfty.functor e).hom).symm)
  rw [Category.comp_id] at he
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent he).1
    (PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_comp
      (ha k).preservesSmallColimits hc) hβe.preservesSmallColimits)

/-- **A symmetric monoidal functor from `B` that preserves small colimits** makes its target an
algebra over `B`. -/
theorem exists_isAlgebraOver_of_preservesSmallColimits [IsSymmetricMonoidal PrLTensor.proj.{w, u}]
    {C : SymmetricMonoidalInfinityCategory.{u}} (hC : C.IsPresentablySymmetricMonoidal.{w})
    {f : catElements (algebraDiagram B) ⟶ C.total}
    (hf : IsSymMonFunctor (catElements.proj _) C.proj f)
    (hc : SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NFin.pt.{u} 1))) :
    ∃ H, IsAlgebraOver B H C.proj f := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨A, c, hA⟩ := C.exists_classifyingAlgebra hC
  obtain ⟨χ, h₀, h₁, h⟩ := exists_isMapOfEnds_of_ends hA hf.1 hf.2
  let r := LeftStraighten.Family.uliftTensorIso NFin.{u} ⦋1⦌
  have hχ : r.inv ≫ r.hom ≫ χ = χ := r.inv_hom_id_assoc χ
  obtain ⟨t, ht, ht₀, ht₁, T, hT₀, hT₁, hTB, -, hT⟩ := exists_lift_homotopy (r.hom ≫ χ) h₀.symm h₁
    (isOperadMap_algebraSection _ B) (isOperadMap_algebraSection _ A) fun g hg => by
      refine preservesSmallColimits_of_arrow_eq ((CatTransfer.arrowOfEdge_edge _).symm.trans
        (Eq.trans (congrArg _ ?_) hg)) (preservesSmallColimits_edgeAt hf.1
          (h.isAssociatedMap (isCoCartesianFibration_catElementsProj χ)
            (isPullback_firstPart h₀)).2 hc)
      have hk := ihomEdge_app (cylinderArrows NFin.{u}) (NFin.pt 1)
      rw [MonoidalClosed.uncurry_curry] at hk
      refine congrArg (fun y => χ.app _ ⟨y⟩) (hk.trans ?_)
      rw [lift_braiding_hom]
      refine Prod.ext (SSet.yonedaEquiv_const_one (NFin.pt.{u} 1)) ?_
      exact CatTransfer.intervalEdge_zero_one.symm
  have key : ∀ (ψ) (_ : ψ = χ) (h' : algebraDiagram B = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ ψ),
      IsMapOfEnds (catElements.proj ψ) (firstPart h') C.proj f := by
    rintro _ rfl _
    exact h
  exact exists_isAlgebraOver_of_transformation ht ht₀ ht₁ hT₀ hT₁ hTB hT (hχ.symm ▸ h₀)
    (key _ hχ _)

end Supplements.AlgebrasUnder

namespace FurtherTheory

/-- **The algebras over a base are the symmetric monoidal functors out of it.**  Let the symmetric
monoidal infinity-category `D` be the commutative algebra `B`.  A functor `f` over pointed finite
sets, from `D` to a symmetric monoidal infinity-category `C`, makes `C` an algebra over `B` exactly
if `C` is presentable with a tensor product that preserves small colimits in each variable, and `f`
is symmetric monoidal and preserves small colimits, as every functor between linear
infinity-categories does. -/
theorem exists_isAlgebraOver_iff_isSymmetricMonoidalFunctor
    {B : (commutativeAlgebras PrLTensor.proj.{w, w + 1}) _⦋0⦌}
    {C D : SymmetricMonoidalInfinityCategory.{w + 1}}
    {c : catElements (algebraDiagram B) ⟶ D.total}
    (hD : IsClassifyingEquivalence (algebraDiagram B) D.proj c) {f : D.total ⟶ C.total}
    (hf : f ≫ C.proj = D.proj) :
    (∃ H, IsAlgebraOver B H C.proj (c ≫ f)) ↔ C.IsPresentablySymmetricMonoidal.{w} ∧
      D.IsSymmetricMonoidalFunctor C f ∧ SSet.PreservesSmallColimits.{w} (underlyingMap f hf) := by
  constructor
  · rintro ⟨H, h⟩
    obtain ⟨_, _, -, hC, hs, hp⟩ :=
      Supplements.InvertibleObjects.isPresentablySymmetricMonoidal_of_isAlgebraOver
        (hf.symm ▸ hD.2) h
    have key {q : D.total ⟶ NFin} (hq : f ≫ C.proj = q) :
        SSet.PreservesSmallColimits.{w} (underlyingMap f hq) := by
      subst hq
      exact hp
    exact ⟨hC, ⟨hf, fun e he => hs.2 e (hf.symm ▸ he)⟩, key hf⟩
  · rintro ⟨hC, hs, hp⟩
    have := FurtherNotions.LinearPresentable.isSymmetricMonoidal_prLTensor.{w}
    have : Quasicategory NFin.{w + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{w + 1}))
    have hB := isCoCartesianFibration_catElementsProj (algebraDiagram B)
    have := hB.1
    have := hD.1.1
    have hcf : (c ≫ f) ≫ C.proj = catElements.proj (algebraDiagram B) :=
      (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) hf).trans hD.2.1)
    have hcf' : IsSymMonFunctor (catElements.proj (algebraDiagram B)) C.proj (c ≫ f) :=
      ⟨hcf, fun e he => hs.2 _ (hD.2.isCoCartesianEdge_app hB he)⟩
    have e : fibreMap (c ≫ f) hcf (NFin.pt 1) =
      fibreMap c hD.2.1 (NFin.pt 1) ≫ underlyingMap f hf := rfl
    have h' : SSet.PreservesSmallColimits.{w} (fibreMap (c ≫ f) hcf (NFin.pt 1)) := by
      rw [e]
      exact PresentableObj.preservesSmallColimits_comp
        (hD.2.isEquivalence_fibreMap (NFin.pt 1)).preservesSmallColimits hp
    exact Supplements.AlgebrasUnder.exists_isAlgebraOver_of_preservesSmallColimits hC hcf' h'

end FurtherTheory
