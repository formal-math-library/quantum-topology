import Canon.InfinityCat.RestrictedFamily
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsSpectral.HK.Family.OutputFibration
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.SectionTensor
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.UniversalParts
import Canon.Lemmas.SatakeTheory.Existence.PointwiseTensor.UnitLaw
import Canon.Lemmas.SatakeTheory.PowerFamily.Basic

/-!
# Tensoring a family on correspondences with a kernel

Let `s` be an object of a family over each part of an operation, natural in the spaces, such that
all its edges are coCartesian.  Tensoring with it is a map of the family on correspondences.  It
keeps coCartesian edges when the spaces depend only on the outputs, and it keeps the colours at
which the kernel is the unit.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7, §1.

## Main results

* `LanglandsTheory.FamilyTransform.isCoCartesianEdge_tensorSection`: coCartesian edges.
* `LanglandsTheory.FamilyTransform.tensorSection_keep`: colours.
-/

universe w

open CategoryTheory Limits SSet Simplicial CartesianMonoidalCategory MonoidalCategory InfinityCat
  Opposite LanglandsSpectral

noncomputable section

namespace LanglandsTheory.FamilyTransform

variable {O O₁ : Type w} [Category.{0} O] [Category.{0} O₁] {Ψ : O ⥤ O₁} {π : O ⥤ FinPtd.{w}}
  {π₁ : O₁ ⥤ FinPtd.{w}} {B E W W₁ : SSet.{w}} [Quasicategory B] {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ B} {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  (τ : PointwiseTensor p) (hp : IsCoCartesianFibration p)

/-- Tensoring with a section, on a chain of operators. -/
theorem exists_tensorSection_app_eq {K : nerve O ⟶ correspondenceFamily ω β p}
    (hK : K ≫ correspondenceFamily.proj ω β p = 𝟙 _) {d : SimplexCategoryᵒᵖ}
    (x : CorrespondenceSimplex ω β p d) {m : partPoints ω x.1 ⟶ E}
    {hm : IsCorrespondenceSection ω β p x.1 m} (hx : K.app d x.1 = ⟨x.1, m, hm⟩)
    {f : partPoints ω x.1 ⟶ Limits.pullback p p} (hf₀ : f ≫ pullback.fst p p = x.2.1)
    (hf₁ : f ≫ pullback.snd p p = m) :
    ∃ h, (tensorSection ω β τ hp K hK).app d x = ⟨x.1, f ≫ τ.map, h⟩ := by
  have key : ∀ (x' y' : CorrespondenceSimplex ω β p d) (e : x'.1 = y'.1),
      x' = x → y' = K.app d x.1 → ∃ h,
        (postcomp ω β τ.map τ.map_comp (isCoCartesianEdge_map_pair τ hp)).app _
          (pairSimplex ω β (IsPullback.of_hasPullback p p) rfl (fun _ h h' =>
            isCoCartesianEdge_comp_of_isPullback (IsPullback.of_hasPullback p p) h h')
              x' y' e) = ⟨x.1, f ≫ τ.map, h⟩ := by
    rw [hx]
    obtain ⟨σ, n, hn⟩ := x
    rintro _ _ e rfl rfl
    have h : (IsPullback.of_hasPullback p p).lift n (eqToHom rfl ≫ m)
        (by rw [hn.1, eqToHom_refl, Category.id_comp, hm.1]) = f := by
      refine (IsPullback.of_hasPullback p p).hom_ext ?_ ?_
      · rw [IsPullback.lift_fst, hf₀]
      · rw [IsPullback.lift_snd, eqToHom_refl, Category.id_comp, hf₁]
    subst h
    exact ⟨_, rfl⟩
  have e : 𝟙 _ ≫ correspondenceFamily.proj ω β p =
      (correspondenceFamily.proj ω β p ≫ K) ≫ correspondenceFamily.proj ω β p := by
    rw [Category.id_comp, Category.assoc, hK, Category.comp_id]
  have h₀ := pullback.lift_fst _ _ e
  have h₁ := pullback.lift_snd _ _ e
  exact key _ _ (pairChain ω β _) (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) x)

variable {s : universalPoints ω ⟶ E} (hs : s ≫ p = universalPoints.base ω β)
  (hc : ∀ e, IsCoCartesianEdge p (s.app (op ⦋1⦌) e))

omit [Quasicategory B] in
include hs in
/-- A simplex and the kernel form a pair. -/
theorem exists_kernelPair {d : SimplexCategoryᵒᵖ} (x : CorrespondenceSimplex ω β p d) :
    ∃ f : partPoints ω x.1 ⟶ Limits.pullback p p, f ≫ pullback.fst p p = x.2.1 ∧
      f ≫ pullback.snd p p = universalPoints.ofParts ω x.1 ≫ s :=
  ⟨pullback.lift x.2.1 (universalPoints.ofParts ω x.1 ≫ s) (by
    rw [x.2.2.1, Category.assoc, hs, universalPoints.ofParts_base]), pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩

/-- **Tensoring with a kernel keeps coCartesian edges** when the spaces depend only on the output
and all edges of the kernel are coCartesian. -/
theorem isCoCartesianEdge_tensorSection (hW : leftFibrations (lift ω β))
    (hO : LiftsAlongOutputs ω β) (hpart : HasPartitionExtensions p)
    {e : (correspondenceFamily ω β p) _⦋1⦌}
    (he : IsCoCartesianEdge (correspondenceFamily.proj ω β p) e) :
    IsCoCartesianEdge (correspondenceFamily.proj ω β p)
      ((tensorSection ω β τ hp (sectionOfParts ω β s hs fun e _ => hc e)
        (sectionOfParts_proj ω β s hs fun e _ => hc e)).app _ e) := by
  have := quasicategory_tensor_NFin B
  obtain ⟨σ, m, hm⟩ := e
  obtain ⟨F, hFp, hFM, hF₀⟩ := exists_coCartesian_section hW hO hp hpart σ
    (hm.restrict ω β p (SimplexCategory.δ (1 : Fin 2)).toOrderHom)
  let w : (correspondenceFamily ω β p) _⦋1⦌ := ⟨σ, F, hFp, fun x _ => hFM x⟩
  have hfib := isCoCartesianFibration_proj_of_liftsAlongOutputs hW hO hp hpart
  refine SatakeTheory.isCoCartesianEdge_app_of_same_source (b := 𝟙 _)
    ((tensorSection_proj ω β τ hp _ _).trans (Category.comp_id _).symm) hfib hfib he (w := w)
    (isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW hp hpart)
      (extendsFromEdge_of_coCartesian hW hO hp hpart (e := w) hFM))
    (congrArg (Sigma.mk _) (Subtype.ext hF₀.symm)) rfl ?_
  obtain ⟨f, hf₀, hf₁⟩ := exists_kernelPair hs w
  obtain ⟨h, hw⟩ := exists_tensorSection_app_eq τ hp
    (sectionOfParts_proj ω β s hs fun e _ => hc e) w rfl hf₀ hf₁
  refine Eq.mpr (congrArg _ hw) (isCoCartesianEdge_of_extends hp
    (extendsFromSpines_of_leftFibration hW hp hpart) (extendsFromEdge_of_coCartesian hW hO hp hpart
      (e := (⟨σ, f ≫ τ.map, h⟩ : (correspondenceFamily ω β p) _⦋1⦌)) fun x => ?_))
  rw [NatTrans.comp_app_apply]
  refine τ.isCoCartesianEdge_map hp _ ?_ ?_
  · rw [← NatTrans.comp_app_apply, hf₀]
    exact hFM x
  · rw [← NatTrans.comp_app_apply, hf₁, NatTrans.comp_app_apply]
    exact hc _

/-- **Tensoring with a kernel keeps the colours** at which the kernel is the unit. -/
theorem tensorSection_keep (ι : PositionEmbedding Ψ π π₁)
    (α : pullback (nerveMap (KeptOperation.toKept ι)) ω₁ ⟶ W)
    (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
    (hβ : α ≫ β = pullback.snd _ _ ≫ β₁) {U : B ⊗ NFin.{w} ⟶ E} (hτ : τ.IsUnital U)
    (hsU : ∀ {n : ℕ} (σ : ComposableArrows O n), partPoints.keep ι α hω σ ≫
      universalPoints.ofParts ω σ ≫ s = partPoints.base ω₁ β₁ (σ ⋙ Ψ) ≫ U) :
    tensorSection ω β τ hp (sectionOfParts ω β s hs fun e _ => hc e)
      (sectionOfParts_proj ω β s hs fun e _ => hc e) ≫ correspondenceFamily.keep ι p α hω hβ =
        correspondenceFamily.keep ι p α hω hβ := by
  obtain ⟨g, hg₀, hg₁, hg⟩ := hτ
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨f, hf₀, hf₁⟩ := exists_kernelPair hs x
  obtain ⟨h, hx⟩ := exists_tensorSection_app_eq τ hp
    (sectionOfParts_proj ω β s hs fun e _ => hc e) x rfl hf₀ hf₁
  rw [NatTrans.comp_app_apply, hx]
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  have e : partPoints.keep ι α hω x.1 ≫ f = (partPoints.keep ι α hω x.1 ≫ x.2.1) ≫ g := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hf₀, Category.assoc, hg₀, Category.comp_id]
    · rw [Category.assoc, hf₁, hsU, Category.assoc, hg₁, ← Category.assoc,
        (x.2.2.comp_keep ι p α hω hβ).1]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ τ.map) e).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg).trans (Category.comp_id _))))

end LanglandsTheory.FamilyTransform
