import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.MainEquivalence.Isogeny.EdgeValues
import Canon.Lemmas.MainEquivalence.TensorLinear.FibreTensor
import Canon.Lemmas.MainEquivalence.TensorLinear.KernelEdges
import Canon.Lemmas.MainEquivalence.TensorLinear.ModuleSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.EquivalentSections
import Canon.Lemmas.SatakeTheory.TupleFibre.OnePosition

/-!
# Tensoring with a sheaf at the module

A sheaf on the spaces over the operations of Hecke actions acts on a family on correspondences: by
the tensor product on modules, and trivially on colours.

## Main results

* `SatakeTheory.MainEquivalence.exists_moduleTensor`
-/

universe w

open CategoryTheory Limits SSet Simplicial CartesianMonoidalCategory MonoidalCategory InfinityCat
  Opposite LanglandsStatement LanglandsTheory LanglandsTheory.FamilyTransform LanglandsSpectral
open MainEquivalence (HasEdgeValues simplex_app_app)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Colours

variable {O₁ : Type w} [Category.{0} O₁] {π₁ : O₁ ⥤ FinPtd.{w}} {Ψ : HeckeActionOperad.{w} ⥤ O₁}
  {E B W W₁ : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}}
  {ω : W ⟶ nerve (Operation HeckeActionOperad.toFinPtd.{w})} {β : W ⟶ B}
  {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {U : B ⊗ NFin.{w} ⟶ E}

/-- **Kernels at the module are the unit at the colours.** -/
theorem keep_ofParts_eq_unit {s : universalPoints ω ⟶ E}
    (h : (sidePart outputSide (pullback.fst (nerveMap (UniversalPart.toOperation _)) ω) 1).ι ≫ s =
      (sidePart outputSide (pullback.fst _ ω) 1).ι ≫ universalPoints.base ω β ≫ U)
    (ι : PositionEmbedding Ψ HeckeActionOperad.toFinPtd.{w} π₁)
    (hι : ∀ X i, ι.toFun X i ≠ modulePosition X)
    (α : pullback (nerveMap (KeptOperation.toKept ι)) ω₁ ⟶ W)
    (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
    (hβ : α ≫ β = pullback.snd _ _ ≫ β₁) {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{w} n) :
    partPoints.keep ι α hω σ ≫ universalPoints.ofParts ω σ ≫ s =
      partPoints.base ω₁ β₁ (σ ⋙ Ψ) ≫ U := by
  let f := partPoints.keep ι α hω σ ≫ universalPoints.ofParts ω σ
  have hf : f ≫ pullback.fst (nerveMap (UniversalPart.toOperation _)) ω = pullback.fst _ _ ≫
      nerveMap (SubOperation.keep ι σ) ≫ nerveMap (UniversalPart.ofPart σ) := by
    refine (Category.assoc _ _ _).trans ((congrArg (partPoints.keep ι α hω σ ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg
        (· ≫ nerveMap (UniversalPart.ofPart σ)) (partPoints.keep_fst ι α hω σ)).trans ?_)))
    exact Category.assoc _ _ _
  have hmem : ∀ x : (partPoints ω₁ (σ ⋙ Ψ)) _⦋0⦌, outputSide.obj (nerveEquiv
      ((pullback.fst (nerveMap (UniversalPart.toOperation _)) ω).app _ (f.app _ x))) = 1 := fun x =>
    (congrArg (fun c => outputSide.obj (nerveEquiv c)) (ConcreteCategory.congr_hom
      (NatTrans.congr_app hf (op ⦋0⦌)) x)).trans (if_neg (hι _ _))
  let j : partPoints ω₁ (σ ⋙ Ψ) ⟶ (sidePart outputSide (pullback.fst _ ω) 1 : SSet.{w}) :=
    SSet.Subcomplex.lift f (range_le_fullSubcomplex _ hmem)
  have hj : j ≫ (sidePart outputSide (pullback.fst _ ω) 1).ι = f := SSet.Subcomplex.lift_ι _ _
  have hb : f ≫ universalPoints.base ω β = partPoints.base ω₁ β₁ (σ ⋙ Ψ) := by
    rw [Category.assoc, universalPoints.ofParts_base, partPoints.keep_base ι α hω hβ]
  rw [← Category.assoc, ← hb, Category.assoc f]
  change f ≫ s = _
  rw [← hj, Category.assoc, h, Category.assoc]

end Colours

section Modules

variable {E B W K : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}}
  {ω : W ⟶ nerve (Operation HeckeActionOperad.toFinPtd.{w})} {β : W ⟶ B} {a : K ⟶ B}
  {r : Fin (HeckeActionOperad.toFinPtd.obj (HeckeActionOperad.moduleObject.{w} 0)).card}
  (hr : ∀ s, s = r)
  {j : pullback (SSet.const (nerveEquiv.symm (Operation.identity
    (HeckeActionOperad.moduleObject.{w} 0) r)) : Δ[0] ⟶ nerve (Operation _)) ω ⟶ K}

/-- The section of an object of the fibre over the module that comes from a section. -/
theorem sectionsToSimplex_eq_evaluation
    (y : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) _⦋0⦌) :
    sectionsToSimplex hr ω p a j y = partPoints.toIdentity hr ω 0 ≫ j ≫
      lift (𝟙 K) (SSet.const y) ≫ sectionsEvaluation p a := by
  rw [sectionsToSimplex, partPoints.toSpace, lift_whiskerLeft_assoc, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const, comp_lift_assoc, comp_lift_assoc, Category.comp_id, SSet.comp_const,
    SSet.comp_const]

variable [Quasicategory B] (hj : j ≫ a = pullback.snd _ _ ≫ β) (hp : IsCoCartesianFamily p)
  (hF : InnerFibration (correspondenceFamily.proj ω β p)) (τ : PointwiseTensor p)
  {s : universalPoints ω ⟶ E} (hs : s ≫ p = universalPoints.base ω β)
  (hc : ∀ e, IsCoCartesianEdge p (s.app (op ⦋1⦌) e)) {ε : W ⟶ E}
  (hε : AreNaturallyEquivalentOver p (pullback.snd _ _ ≫ ε)
    (universalPoints.ofParts ω (constChain (HeckeActionOperad.moduleObject.{w} 0) 0) ≫ s))
  {y : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}
  (hy : AreNaturallyEquivalentOver p (pullback.snd _ _ ≫ ε)
    (j ≫ lift (𝟙 K) (SSet.const y) ≫ sectionsEvaluation p a))

include hj hp hF hε hy in
/-- **The value of the kernel at the module** is the sheaf of which it is made. -/
theorem exists_moduleKernelValue :
    ∃ κ : Δ[0] ⟶ (fibre (correspondenceFamily.proj ω β p)
        (nerveEquiv.symm (HeckeActionOperad.moduleObject.{w} 0)) : SSet.{w}),
      κ ≫ (fibre _ _).ι = SSet.const ((sectionOfParts ω β s hs fun e _ => hc e).app _
        (nerveEquiv.symm (HeckeActionOperad.moduleObject.{w} 0))) ∧
      AreNaturallyEquivalent κ
        (SSet.const y ≫ correspondenceFamily.sectionsToFibre hr ω β p a j hj) := by
  have := quasicategory_tensor_NFin B
  let σ₀ : ComposableArrows HeckeActionOperad.{w} 0 :=
    nerveEquiv.symm (HeckeActionOperad.moduleObject.{w} 0)
  have h₀ := isCorrespondenceSection_ofParts ω β s hs (fun e _ => hc e) (constantChain σ₀ 0)
  have h₁ := isCorrespondenceSection_sectionsToSimplex hr ω β p a j hj y
  have h : AreNaturallyEquivalentOver p (universalPoints.ofParts ω (constantChain σ₀ 0) ≫ s)
      (sectionsToSimplex hr ω p a j y) := by
    rw [sectionsToSimplex_eq_evaluation]
    refine CatTransfer.areNaturallyEquivalentOver_trans hp.1
      (CatTransfer.areNaturallyEquivalentOver_symm hp.1 hε) ?_
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left (partPoints.toIdentity hr ω 0) hy
    rwa [← Category.assoc, partPoints.toIdentity, pullback.lift_snd] at h
  obtain ⟨i⟩ := CoarseFunctor.nonempty_iso_sectionSimplex (σ₀ := σ₀) h₀ h₁ h
  have := quasicategory_fibre (correspondenceFamily.proj ω β p) (σ₀ : (nerve _) _⦋0⦌)
  obtain ⟨e, he⟩ := InfinityCat.exists_isInvertibleEdge_of_iso i
  refine ⟨SSet.const (sectionSimplex h₀), ?_, ?_⟩
  · exact SSet.const_comp _ _
  · rw [SSet.const_comp]
    exact areNaturallyEquivalent_const_of_edge e he

include hj hp hF hε hy in
/-- **Tensoring with a kernel at the module**, on sheaves over the module without labels. -/
theorem equivalent_sectionsToFibre_tensorSection
    {N : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
      (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w})} {x pr v}
    (h : IsPointwiseTensorOf (coCartesianSectionsProj p (a ▷ NFin.{w})) ![𝟙 _, SSet.const y]
      x pr N v) :
    AreNaturallyEquivalent (correspondenceFamily.sectionsToFibre hr ω β p a j hj ≫
        InfinityCat.fibreMap (tensorSection ω β τ hp.1 (sectionOfParts ω β s hs fun e _ => hc e)
          (sectionOfParts_proj ω β s hs fun e _ => hc e)) (tensorSection_proj _ _ _ _ _ _) _)
      (N ≫ correspondenceFamily.sectionsToFibre hr ω β p a j hj) := by
  obtain ⟨κ, hκ, hκy⟩ := exists_moduleKernelValue hr hj hp hF hs hc hε hy
  let σ₀ : ComposableArrows HeckeActionOperad.{w} 0 :=
    ComposableArrows.mk₀ (HeckeActionOperad.moduleObject.{w} 0)
  let j' : LanglandsTheory.Sections.positionPoints ω σ₀ r ⟶ K :=
    LanglandsTheory.Sections.toParts ω σ₀ r ≫ partPoints.toIdentity hr ω 0 ≫ j
  have hK : (partPoints.toIdentity hr ω 0 ≫ j) ≫ a = pullback.snd _ _ ≫ β := by
    rw [Category.assoc, hj, partPoints.toIdentity, pullback.lift_snd_assoc]
  have hj' : j' ≫ a = pullback.snd _ _ ≫ β := (Category.assoc _ _ _).trans
    ((congrArg (LanglandsTheory.Sections.toParts ω σ₀ r ≫ ·) hK).trans
      (pullback.lift_snd_assoc _ _ _ _))
  obtain ⟨R, hRF, hR⟩ := exists_vertexSections_of_one hr ω β p a j hj hj' rfl
  let t := SSet.stdSimplex.isTerminalObj₀.from
    (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w})
  have h₁ := hκy.comp_left t
  rw [← Category.assoc, SSet.comp_const] at h₁
  exact equivalent_fibreMap_tensorSection hj' hp τ hF (σ₀ := σ₀) _ hr hR hRF (κ := t ≫ κ)
    ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) hκ).trans (SSet.comp_const _ _))) h₁ h

end Modules

variable {E B W W₀ : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}}
  {ω : W ⟶ nerve (Operation HeckeActionOperad.toFinPtd.{w})} {β : W ⟶ B} {c : W ⟶ W₀}

/-- Maps keep constant edges. -/
theorem comp_app_eq_σ {f : W ⟶ W₀} (g : W₀ ⟶ E) {e : W _⦋1⦌}
    (h : f.app _ e = W₀.σ 0 (f.app _ (W.δ 1 e))) :
    (f ≫ g).app _ e = E.σ 0 ((f ≫ g).app _ (W.δ 1 e)) :=
  (congrArg (g.app _) h).trans (SSet.σ_naturality_apply g 0 _)

/-- **A kernel that comes from another space** is constant along the loops that are constant
there. -/
theorem hasEdgeValues_sectionOfParts
    {s : nerve (UniversalPart HeckeActionOperad.toFinPtd.{w}) ⊗ W₀ ⟶ E}
    {f : universalPoints ω ⟶ nerve (UniversalPart HeckeActionOperad.toFinPtd.{w}) ⊗ W₀}
    (hf : f = lift (pullback.fst _ _) (pullback.snd _ _ ≫ c))
    (hs : (f ≫ s) ≫ p = universalPoints.base ω β) (hc) {N : Set (W _⦋1⦌)}
    (hN : ∀ e ∈ N, c.app _ e = W₀.σ 0 (c.app _ (W.δ 1 e)))
    (X : ComposableArrows HeckeActionOperad.{w} 0) :
    HasEdgeValues (fun _ a m => m = E.σ 0 a) N
      ((sectionOfParts ω β (f ≫ s) hs hc).app (op ⦋0⦌) X) := by
  intro e he hl
  subst hf
  let P := partPoints ω X
  let q : P ⟶ nerve (SubOperation HeckeActionOperad.toFinPtd.{w} X) := pullback.fst _ _
  let r : P ⟶ W := pullback.snd _ _
  let u : P ⟶ nerve (UniversalPart HeckeActionOperad.toFinPtd.{w}) ⊗ W₀ :=
    universalPoints.ofParts ω X ≫ lift (pullback.fst _ _) (pullback.snd _ _ ≫ c)
  have hu : u = lift (q ≫ nerveMap (UniversalPart.ofPart X)) (r ≫ c) :=
    (comp_lift _ _ _).trans (congrArg₂ lift (pullback.lift_fst _ _ _)
      (pullback.lift_snd_assoc _ _ _ _))
  have h₁ := comp_app_eq_σ (nerveMap (UniversalPart.ofPart X)) (f := q) (he.trans (congrArg
    (SimplicialObject.σ (nerve _) 0) (SSet.δ_naturality_apply q 1 e).symm))
  have h₂ : (r ≫ c).app _ e = W₀.σ 0 ((r ≫ c).app _ (P.δ 1 e)) :=
    (hN _ hl).trans (congrArg (fun x => W₀.σ 0 (c.app _ x)) (SSet.δ_naturality_apply r 1 e).symm)
  exact comp_app_eq_σ s (f := u) (by rw [hu]; exact Prod.ext h₁ h₂)

variable [Quasicategory B] (hp : IsCoCartesianFamily p)
  {U : B ⊗ NFin.{w} ⟶ E} (hU : U ≫ p = 𝟙 _) (hUc : ∀ e, IsCoCartesianEdge p (U.app (op ⦋1⦌) e))
  {β₀ : W₀ ⟶ B} (hβ₀ : c ≫ β₀ = β) {ε : W₀ ⟶ E} (hε : ε ≫ p = lift β₀ (SSet.const (NFin.pt 1)))
  (hεc : ∀ e, IsCoCartesianEdge p (ε.app (op ⦋1⦌) e))

include hU hUc hβ₀ hε hεc in
/-- **Tensoring with a sheaf at the module**, as a map of a family on correspondences over the
operators: it is the identity on colours and the tensor product with the sheaf on modules without
labels, and it keeps universal edges under the projection formula. -/
theorem exists_moduleTensor :
    ∃ (t : correspondenceFamily ω β p ⟶ correspondenceFamily ω β p)
      (ht : t ≫ correspondenceFamily.proj ω β p = correspondenceFamily.proj ω β p),
      -- the colours
      (∀ {O₁ : Type w} [Category.{0} O₁] {π₁ : O₁ ⥤ FinPtd.{w}} {Ψ : HeckeActionOperad.{w} ⥤ O₁}
        {W₁ : SSet.{w}} {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B}
        (ι : PositionEmbedding Ψ HeckeActionOperad.toFinPtd.{w} π₁)
        (_ : ∀ X i, ι.toFun X i ≠ modulePosition X)
        (α : pullback (nerveMap (KeptOperation.toKept ι)) ω₁ ⟶ W)
        (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
        (hβ : α ≫ β = pullback.snd _ _ ≫ β₁),
        t ≫ correspondenceFamily.keep ι p α hω hβ = correspondenceFamily.keep ι p α hω hβ) ∧
      -- the modules without labels
      (InnerFibration (correspondenceFamily.proj ω β p) → ∀ {K : SSet.{w}} {a : K ⟶ B}
        {r : Fin (HeckeActionOperad.toFinPtd.obj (HeckeActionOperad.moduleObject.{w} 0)).card}
        (hr : ∀ s, s = r) {j : pullback (SSet.const (nerveEquiv.symm (Operation.identity
          (HeckeActionOperad.moduleObject.{w} 0) r)) : Δ[0] ⟶ nerve (Operation _)) ω ⟶ K}
        (hj : j ≫ a = pullback.snd _ _ ≫ β)
        {y : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}
        (_ : AreNaturallyEquivalentOver p (pullback.snd _ _ ≫ c ≫ ε)
          (j ≫ lift (𝟙 K) (SSet.const y) ≫ sectionsEvaluation p a))
        {N : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
          (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w})} {x pr v}
        (_ : IsPointwiseTensorOf (coCartesianSectionsProj p (a ▷ NFin.{w}))
          ![𝟙 _, SSet.const y] x pr N v),
        AreNaturallyEquivalent (correspondenceFamily.sectionsToFibre hr ω β p a j hj ≫
          InfinityCat.fibreMap t ht _) (N ≫ correspondenceFamily.sectionsToFibre hr ω β p a j hj)) ∧
      -- the universal edges
      (leftFibrations (lift ω β) → ∀ {e : (correspondenceFamily ω β p) _⦋1⦌}
        (_ : ∀ c : Fin (HeckeActionOperad.toFinPtd.obj (e.1.obj 1)).card,
          ∃ h : PartTransport ω β (pushHom c), have := quasicategory_tensor_NFin B
            Hecke.KeepsProjection hp h.target h.target_base)
        (_ : IsUniversalEdge ω β p e), IsUniversalEdge ω β p (t.app _ e)) ∧
      -- it is the tensor product with a section that comes from the space of the sheaf
      ∃ (τ : PointwiseTensor p) (s : nerve HeckeActionOperad.{w} ⟶ correspondenceFamily ω β p)
        (hs : s ≫ correspondenceFamily.proj ω β p = 𝟙 _), t = tensorSection ω β τ hp.1 s hs ∧
          ∀ {N : Set (W _⦋1⦌)}, (∀ e ∈ N, c.app _ e = W₀.σ 0 (c.app _ (W.δ 1 e))) →
            ∀ X, HasEdgeValues (fun _ a m => m = E.σ 0 a) N (s.app _ X) := by
  obtain ⟨τ, hτ⟩ := PointwiseTensor.exists_isUnital hp hU hUc
  obtain ⟨s, hs, hc, hs₁, h, s₀, rfl⟩ := exists_pointKernel hp hU hUc hβ₀ hε hεc
  exact ⟨tensorSection ω β τ hp.1 (sectionOfParts ω β _ hs fun e _ => hc e)
    (sectionOfParts_proj ω β _ hs fun e _ => hc e), tensorSection_proj _ _ _ _ _ _,
    fun ι hι α hω hβ => tensorSection_keep τ hp.1 hs hc ι α hω hβ hτ fun σ =>
      keep_ofParts_eq_unit hs₁ ι hι α hω hβ σ,
    fun hF _ _ _ hr _ hj _ hy _ _ _ _ h' =>
      equivalent_sectionsToFibre_tensorSection hr hj hp hF τ hs hc (h 0) hy h',
    fun hW _ hP he => isUniversalEdge_tensorSection hp τ hs hc hW hP he, τ, _, _, rfl,
    hasEdgeValues_sectionOfParts rfl hs _⟩

end SatakeTheory.MainEquivalence
