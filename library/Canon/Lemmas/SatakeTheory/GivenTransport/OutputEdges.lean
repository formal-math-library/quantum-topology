import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.LanglandsTheory.Family.CrossingUniversal
import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites
import Canon.Lemmas.LanglandsTheory.Sections.BaseChangeEdges
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ChangedValues

/-!
# Edges with universal values over spaces that depend on the output alone

Where the spaces over the operations depend only on the output, sections over the space of an
operation are those over the space of its output.  So an edge of a family on correspondences with
universal values is coCartesian.

## Main results

* `SatakeTheory.isEquivalence_pullFunctor_pushHom`: transport to an output.
* `SatakeTheory.isCoCartesianEdge_of_isUniversalEdge`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ : ComposableArrows O 1}
  {c : Fin (π.obj (σ.obj 1)).card}

/-- **Transport to an output is an equivalence of sections** where the spaces depend only on the
output. -/
theorem isEquivalence_pullFunctor_pushHom [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p) (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β)
    (T : PartTransport ω β (pushHom c)) : (T.pullFunctor p).IsEquivalence := by
  refine Sections.isEquivalence_sectionsFunctor_transport hp hW
    ((SubOperation.toOperation σ).map (pushHom c))
    (fun C θ hθ A w hw hA => hO θ (fun d => ?_) A w hw hA) T.target T.target_base T.path ?_
    T.path_base T.ι₀_path T.ι₁_path
  · have key : ∀ a : Arrow (Operation π),
        a = Arrow.mk (𝟙 ((SubOperation.toOperation σ).obj (startPart c))) ∨
          a = Arrow.mk ((SubOperation.toOperation σ).map (pushHom c)) →
        ∃ h : a.right.tgt = a.left.tgt, a.hom.post = eqToHom h := by
      rintro a (rfl | rfl)
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, σ.map_id _⟩
    exact key _ (hθ d)
  · rw [T.path_toOperation]
    refine congrArg (snd _ _ ≫ ·) ((SSet.yonedaEquiv_symm_comp _ _).trans ?_)
    exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The map from the raised part to the end is, on operations, that from the start. -/
theorem partEdge_endHom_toOperation :
    partEdge (endHom c) ≫ nerveMap (SubOperation.toOperation σ) =
      partEdge (pushHom c) ≫ nerveMap (SubOperation.toOperation σ) := by
  refine (SSet.yonedaEquiv_symm_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
  exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₁ rfl rfl
    ((Operation.Hom.ext rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- **Restriction of sections over the points at level one** to the space of the operation is an
equivalence where the spaces depend only on the output. -/
theorem isEquivalence_sectionsFunctor_toOutput [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p) (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β) :
    (sectionsFunctor p (toOutput ω c) (toOutput_base ω β c)).IsEquivalence := by
  obtain ⟨T⟩ := exists_partTransport hW (pushHom c)
  have := isEquivalence_pullFunctor_pushHom hp hW hO T
  have := isEquivalence_sectionsFunctor_toEnd (β := β) c hp hW
  let P := partsPoints (partEdge (endHom c)) T.path
    (T.path_toOperation.trans (congrArg (snd _ _ ≫ ·) partEdge_endHom_toOperation.symm))
  have hP : Subcomplex.range P ≤ outputPoints ω c := by
    rintro d _ ⟨z, rfl⟩ i
    refine (congrArg (fun F => F.obj i ∈ outputOf c) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst (f := nerveMap (SubOperation.toOperation σ)) (g := ω)
        (snd _ _ ≫ partEdge (endHom c)) T.path _) d) z)).mpr ?_
    change (ComposableArrows.mk₁ (endHom c)).obj (stdSimplex.asOrderHom z.2 i) ∈ outputOf c
    generalize stdSimplex.asOrderHom z.2 i = b
    obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hb : Subcomplex.lift P hP ≫ outputBase ω β c =
      fst _ _ ≫ partSpace.base ω β (startPart c) := by
    rw [outputBase, Subcomplex.lift_ι_assoc, pullback.lift_snd_assoc, T.path_base]
  have h₀ : ι₀ ≫ Subcomplex.lift P hP = toOutput ω c := by
    rw [← cancel_mono (outputPoints ω c).ι, Category.assoc, Subcomplex.lift_ι]
    refine Eq.trans ?_ (Subcomplex.lift_ι _ _).symm
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, ι₀_snd_assoc,
        ι₁_snd_assoc, SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, T.ι₀_path,
        ι₁_fst_assoc]
  have h₁ : ι₁ ≫ Subcomplex.lift P hP = T.target ≫ toEnd ω c := by
    rw [← cancel_mono (outputPoints ω c).ι, Category.assoc, Subcomplex.lift_ι, Category.assoc,
      toEnd_ι]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, ι₁_snd_assoc, toPoints,
        pullback.lift_fst, SSet.const_comp]
      exact (congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans (SSet.comp_const _ _).symm
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, toPoints_snd, T.ι₁_path]
  obtain ⟨e⟩ := Sections.nonempty_sectionsFunctor_iso hp (Subcomplex.lift P hP) hb h₀ h₁
    (toOutput_base ω β c) (by rw [Category.assoc, toEnd_base, T.target_base])
  have : (sectionsFunctor p (T.target ≫ toEnd ω c)
      (by rw [Category.assoc, toEnd_base, T.target_base])).IsEquivalence := by
    rw [← sectionsFunctor_comp p (toEnd ω c) (toEnd_base ω β c) T.target T.target_base]
    exact inferInstanceAs (_ ⋙ T.pullFunctor p).IsEquivalence
  exact Functor.isEquivalence_of_iso e.symm

/-- The value of an edge of sections at a point, through the family of the edge. -/
theorem edgeFamily_app {K : SSet.{w}} {a : K ⟶ B} (e : (sectionsOn p a) _⦋1⦌) (v : K _⦋0⦌) :
    (edgeFamily e).app (op ⦋1⦌) (K.σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])) =
      (familiesMap p (a ▷ NFin.{w})).app (op ⦋1⦌) (K.σ 0 v, e) := by
  have h : (SSet.yonedaEquiv.symm e).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) = e :=
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans
      (Equiv.apply_symm_apply _ _))
  exact congrArg (fun t => (familiesMap p (a ▷ NFin.{w})).app (op ⦋1⦌) (K.σ 0 v, t)) h

/-- **An edge with universal values is coCartesian** where the spaces depend only on the output. -/
theorem isCoCartesianEdge_of_isUniversalEdge [Quasicategory B] (hq : IsCoCartesianFamily p)
    (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β)
    {e : (correspondenceFamily ω β p) _⦋1⦌} (he : IsUniversalEdge ω β p e) :
    IsCoCartesianEdge (correspondenceFamily.proj ω β p) e := by
  have := quasicategory_tensor_NFin B
  refine Sections.isCoCartesianEdge_of_advancePoints hW hO hq.1
    (hasPartitionExtensions_of_isCoCartesianFamily hq) fun c v => ?_
  obtain ⟨x, y, θ, -, -, hθ, hθ', hu⟩ := exists_crossing_isUniversalOver hq.1 hW e.2.2 c (he c)
  have := isEquivalence_sectionsFunctor_toOutput (c := c) hq.1 hW hO
  have hl : (sectionsIndex p (partSpace.base ω β (startPart c))).IsHomLift
      ((SubOperation.toFinPtd e.1).map (pushHom c))
      (SSet.Truncated.HomotopyCategory.homMk θ.toTruncated) := by
    refine isHomLift_homMk _ θ _ (hθ'.trans ?_)
    rw [yonedaEquiv_partsPositions]
    rfl
  have hu' := isUniversalArrow_of_isUniversalOver
    (isOperatorCategory_sectionsIndex hq (partSpace.base ω β (startPart c)))
    (isOperatorCategory_sectionsIndex hq (outputBase ω β c))
    (T := sectionsFunctor p (toOutput ω c) (toOutput_base ω β c)) (sectionsFunctor_index p _ _)
    (y := SSet.Truncated.HomotopyCategory.mk y) hl hu
  have hc := (hq.1.isCoCartesianEdge_familiesProj_iff _).1
    (Operators.isCoCartesianEdge_of_isUniversalArrow
      (C := sectionsCategory hq (partSpace.base ω β (startPart c))) θ hu') v
  rw [← edgeFamily_app, hθ] at hc
  exact hc

end SatakeTheory

end
