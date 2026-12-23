import Canon.Bridge.Proofs.InfinityCat.LinearTransform.TensorValue
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.Unique
import Canon.LanglandsStatement.RankOne.Transform.Laws
import Canon.Lemmas.InfinityCat.RightAdjointValueNerve
import Canon.Lemmas.LanglandsStatement.RankOne.ImageExists
import Canon.Lemmas.LanglandsStatement.RankOne.TensorValueIso
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IntegralTransform.Balanced

/-!
# The value of a Fourier transform at a sheaf

The component of an integral transform at an object and a kernel is a value of a right adjoint at
their tensor product.  So the image of a sheaf `s` under a Fourier transform is the value, at a
tensor product of the pullback of `s` with a Poincaré bundle, of a right adjoint of pullback along
the projection to the Picard prestack.

## Main results

* `InfinityCat.IsIntegralTransform.exists_value`: the value of an integral transform.
* `InfinityCat.transformSquares.isTensorOf_output`: the target is a tensor product.
* `LanglandsStatement.HasPoincareKernel.exists_isRightAdjointValueAt`: the image of a sheaf.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap coreMap_comp coreMap_id kanComplex_core rlp_coreMap

namespace SatakeTheory.RankOne.InfinityCat

open SatakeTheory.RankOne _root_.InfinityCat

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E}
  {hC : C ⟶ E}

/-- A value of a right adjoint of a monoidal functor is one of its map of underlying
infinity-categories, at the end of its edge. -/
theorem IsRightAdjointValue.exists_isRightAdjointValueAt {h : hC ≫ qE = qC} {c : C _⦋0⦌}
    {e : E _⦋1⦌} (hv : IsRightAdjointValue hC h c e) :
    ∃ (y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌)
      (c' : (fibre qC (NDelta.corolla 1) : SSet.{u}) _⦋0⦌),
      c'.1 = c ∧
        y.1 = (SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm 1) ∧
        IsRightAdjointValueAt (fibreMap hC h (NDelta.corolla 1)) y c' := by
  obtain ⟨y, z, hz, hzc, hze⟩ := hv
  let F := fibreMap hC h (NDelta.corolla.{u} 1)
  refine ⟨y, (pullback.snd (altSliceOver.forget _) F).app _ z, hzc,
    eq_end_of_pointsCylinder _ (SSet.yonedaEquiv.eq_symm_apply.2 hze), ?_⟩
  have key : ∀ (t : Δ[0] ⟶ (deltaUnderlying 1 qE : SSet.{u})), t = SSet.const y →
      ∃ v : (pullback F (altSliceOver.forget t) : SSet.{u}) _⦋0⦌, SSet.IsHomTerminal _ v ∧
        (pullback.fst F (altSliceOver.forget t)).app _ v =
          (pullback.snd (altSliceOver.forget (SSet.const y)) F).app _ z := by
    rintro t rfl
    refine ⟨(pullbackSymmetry (altSliceOver.forget _) F).hom.app _ z,
      (SSet.isHomTerminal_iff_of_iso _ z).2 hz, ?_⟩
    rw [← NatTrans.comp_app_apply, pullbackSymmetry_hom_comp_fst]
  exact key _ (SSet.yonedaEquiv_symm_zero y)

/-- **The value of an integral transform**: at an object over `[0]` and a kernel there is a square
with these two entries at whose tensored family it is the value of a right adjoint. -/
theorem IsIntegralTransform.exists_value (hqE : IsDeltaMonoidal 1 qE) {h : hC ≫ qE = qC}
    {Φ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (leftModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qC g)}
    (hΦ : IsIntegralTransform p qB f g hB hC h Φ) (b : (leftModuleOfFunctor qB f) _⦋0⦌)
    (hb : (leftModuleOfFunctor.toAlgebra qB f ≫ p).app _ b = NDelta.pt (fun _ => ⦋0⦌))
    (K : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌) :
    ∃ (x : (transformSquares qE) _⦋0⦌) (y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌)
      (c : (fibre qC (NDelta.corolla 1) : SSet.{u}) _⦋0⦌),
      (transformSquares.output qE ≫ selfTensored.toBase qE).app _ x =
          NDelta.pt (fun _ => ⦋0⦌) ∧
        (transformSquares.inputs qE ≫ fst _ _ ≫ arrowEnd E 0).app _ x =
          hB.app _ ((leftModuleOfFunctor.source qB f).app _ b) ∧
        (transformSquares.inputs qE ≫ snd _ _).app _ x = K.1 ∧
        (transformSquares.output qE ≫ selfTensored.source qE).app _ x = y.1 ∧
        c.1 = (leftModuleOfFunctor.source qC g).app _
          (((homVertexEquiv _ _).symm (Φ.app _ K).1).app _ b) ∧
        IsRightAdjointValueAt (fibreMap hC h (NDelta.corolla 1)) y c := by
  obtain ⟨-, hg, hhB, -, hfg, ε, -, hε₁, -, hεv⟩ := hΦ
  obtain ⟨σ, -, hσ₁⟩ := exists_lift_of_rlp_mono (transformData.rlp_fst (f := f) hqE hhB)
    (⊥ : (leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u})).Subcomplex).ι
    (Subcomplex.isInitialBot.to _) (𝟙 _) (Subcomplex.isInitialBot.hom_ext _ _)
  have hσ : σ ≫ pullback.fst _ _ = lift (fst _ _) (snd _ _ ≫ 𝟙 _) := by
    rw [hσ₁, Category.comp_id, lift_fst_snd]
  let bK : (leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) : SSet.{u}) _⦋0⦌ :=
    (b, K)
  have hσp : σ ≫ pullback.snd _ _ ≫ transformSquares.output qE ≫ selfTensored.toBase qE =
      fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f ≫ p := by
    rw [selfTensored.toBase, reassoc_of% transformData.output_toOperad hσ hfg, h, hg.1]
  obtain ⟨z, hfst, hx⟩ : ∃ z : (transformData qB f hB qE) _⦋0⦌,
      (pullback.fst _ _ : transformData qB f hB qE ⟶ _).app _ z = bK ∧
        (selfTensored.toBase qE).app _ ((transformSquares.output qE).app _ ((pullback.snd _ _ :
          transformData qB f hB qE ⟶ transformSquares qE).app _ z)) =
            NDelta.pt (fun _ => ⦋0⦌) := by
    refine ⟨σ.app _ bK, ?_, ?_⟩
    · have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hσ₁ (op ⦋0⦌)) bK
      exact h₀
    · have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hσp (op ⦋0⦌)) bK
      simp only [NatTrans.comp_app_apply] at h₀ hb
      exact h₀.trans hb
  have hinputs : (transformSquares.inputs qE).app _ ((pullback.snd _ _ :
      transformData qB f hB qE ⟶ transformSquares qE).app _ z) =
      (((leftModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB) ⊗ₘ
        (deltaUnderlying 1 qE).ι).app (op ⦋0⦌) bK) := by
    rw [← hfst, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.condition]
  have hv := hεv z hx
  rw [hfst] at hv
  obtain ⟨y, c, hc, hy, hyc⟩ := hv.exists_isRightAdjointValueAt
  refine ⟨(pullback.snd _ _ : transformData qB f hB qE ⟶ transformSquares qE).app _ z, y, c,
    (NatTrans.comp_app_apply _ _ _ _).trans hx, ?_, ?_, ?_, hc.trans ?_, hyc⟩
  · rw [NatTrans.comp_app_apply, hinputs, ← NatTrans.comp_app_apply]
    change ((ihom (Δ[1] : SSet.{u})).map hB ≫ arrowEnd E 0).app _
      ((leftModuleOfFunctor.arrow qB f).app _ b) = _
    rw [map_arrowEnd, NatTrans.comp_app_apply]
    rfl
  · rw [NatTrans.comp_app_apply, hinputs]
    rfl
  · have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hε₁ (op ⦋0⦌)) z
    have hι : (lift (SSet.const z) (𝟙 Δ[1])).app _ (stdSimplex.obj₀Equiv.symm 1) =
        (ι₁ : transformData qB f hB qE ⟶ _ ⊗ Δ[1]).app _ z :=
      Prod.ext (InfinityCat.const_app_vertex z (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
        (stdSimplex.obj₀Equiv.injective rfl)
    simp only [NatTrans.comp_app_apply] at h₁
    simp only [hy, Equiv.symm_apply_apply, NatTrans.comp_app_apply, hι, h₁]
  · refine congrArg _ ?_
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (homVertexEquiv_symm_family (Φ ≫ Subcomplex.ι _) K) (op ⦋0⦌)) b
    rw [NatTrans.comp_app_apply] at h₁
    refine Eq.trans (congrArg _ ?_) h₁.symm
    exact Prod.ext rfl (InfinityCat.const_app_vertex _ _).symm

/-- **The tensored family over `[0]`** of a symmetric monoidal infinity-category is a tensor
product of the marked entry and the kernel. -/
theorem transformSquares.isTensorOf_output {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    [IsSymmetricMonoidal q] (x : (transformSquares (associativeMonoidal q)) _⦋0⦌)
    (hx : (transformSquares.output (associativeMonoidal q) ≫
      selfTensored.toBase (associativeMonoidal q)).app _ x =
      NDelta.pt (fun _ => ⦋0⦌)) :
    IsTensorOf q
      ![(pullback.fst q (NDelta.cut.{u} 1)).app _
          ((transformSquares.inputs (associativeMonoidal q) ≫ fst _ _ ≫ arrowEnd _ 0).app _ x),
        (pullback.fst q (NDelta.cut.{u} 1)).app _
          ((transformSquares.inputs (associativeMonoidal q) ≫ snd _ _).app _ x)]
      ((pullback.fst q (NDelta.cut.{u} 1)).app _
        ((transformSquares.output (associativeMonoidal q) ≫ selfTensored.source _).app _ x)) := by
  let qE := associativeMonoidal q
  have hp := (isDeltaMonoidal_associativeMonoidal q).isCoCartesianFibration
  have hq := (‹IsSymmetricMonoidal q›).isCoCartesianFibration
  have := hp.1
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
  let n₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  let y : (selfTensored (selfTensored.toBase qE) : SSet.{u}) _⦋0⦌ :=
    (pullback.snd _ _ : transformSquares qE ⟶ _).app _ x
  -- the edge to the marked entry, the edge to the kernel and the pushforward
  let l := (selfTensored.source (selfTensored.toBase qE) ≫ (selfTensored qE).ι).app _ y
  let r := (pullback.fst _ _ ≫ (coCartesianArrows qE).ι :
    transformSquares qE ⟶ _).app _ x
  let s := ((selfTensored (selfTensored.toBase qE)).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.source qE)).app _ y
  have hy : (selfTensored.toBase (selfTensored.toBase qE)).app _ y = n₀ := hx
  have hc := pullback.condition
    (f := (coCartesianArrows qE).ι ≫
      CartesianMonoidalCategory.lift (arrowEnd _ 0) ((ihom (Δ[1] : SSet.{u})).map qE))
    (g := CartesianMonoidalCategory.lift
      (selfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE)
      (selfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.lastIntervalArrow))
  have hc₀ := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (· ≫ fst _ _) hc)
    (op ⦋0⦌)) x
  have hc₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (· ≫ snd _ _) hc)
    (op ⦋0⦌)) x
  simp only [Category.assoc, lift_fst, lift_snd, NatTrans.comp_app_apply] at hc₀ hc₁
  have hl : ((ihom (Δ[1] : SSet.{u})).map qE).app _ l =
      NDelta.markedArrow.app _ (NDelta.pt fun _ => ⦋1⦌) := by
    simp only [l, ← NatTrans.comp_app_apply, Category.assoc, selfTensored.ι_map]
    rw [reassoc_of% selfTensored.source_comp, NatTrans.comp_app_apply, hy,
      NatTrans.comp_app_apply, NDelta.addMarked_pt]
  have hr : ((ihom (Δ[1] : SSet.{u})).map qE).app _ r = NDelta.lastIntervalArrow.app _ n₀ :=
    hc₁.trans (congrArg _ hy)
  have hs : ((ihom (Δ[1] : SSet.{u})).map qE).app _ s =
      ((ihom (Δ[1] : SSet.{u})).map NDelta.addMarked).app _ (NDelta.markedArrow.app _ n₀) := by
    simp only [s, ← NatTrans.comp_app_apply, Category.assoc, ← Functor.map_comp,
      selfTensored.source_comp]
    rw [Functor.map_comp, reassoc_of% selfTensored.ι_map, NatTrans.comp_app_apply, hy,
      NatTrans.comp_app_apply]
  have hrho : ∀ i : Fin 2, (NDelta.cut.{u} 1).app _
      (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => i).edge = (NFin.rho 2 i).edge := by
    intro i
    refine (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have hfold : (NDelta.cut.{u} 1).app _
      (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 3))).edge = (NFin.fold 2).edge := by
    refine (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
    funext j
    fin_cases j <;> rfl
  have hlq : q.app _ ((pullback.fst q _).app _ (ihomEdge l)) = (NFin.rho 2 0).edge := by
    rw [← hrho, ← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply,
      ← ihomEdge_ihomMap]
    refine congrArg _ ((congrArg ihomEdge hl).trans ?_)
    rw [NDelta.ihomEdge_markedArrow]
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    refine congrArg Quiver.Hom.op (funext fun k => ?_)
    ext i : 3
    fin_cases i <;> rfl
  have hrq : q.app _ ((pullback.fst q _).app _ (ihomEdge r)) = (NFin.rho 2 1).edge := by
    rw [← hrho, ← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply,
      ← ihomEdge_ihomMap]
    refine congrArg _ ((congrArg ihomEdge hr).trans ?_)
    refine (ihomEdge_curry_nerveHomotopy _ (op (DeltaN.of fun _ => ⦋0⦌))).trans ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    refine congrArg Quiver.Hom.op (funext fun k => ?_)
    ext i : 3
    fin_cases i <;> rfl
  have hsq : q.app _ ((pullback.fst q _).app _ (ihomEdge s)) = (NFin.fold 2).edge := by
    rw [← hfold, ← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply,
      ← ihomEdge_ihomMap]
    refine congrArg _ ((congrArg ihomEdge hs).trans ?_)
    rw [ihomEdge_ihomMap, NDelta.ihomEdge_markedArrow]
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    refine congrArg Quiver.Hom.op (funext fun k => ?_)
    ext i : 3
    fin_cases i <;> rfl
  have hl₀ : (arrowEnd _ 0).app _ s = (arrowEnd _ 0).app _ l := by
    simp only [s, l, selfTensored.source, ← NatTrans.comp_app_apply, Category.assoc,
      map_arrowEnd]
  have hr₀ : (arrowEnd _ 0).app _ r = (arrowEnd _ 0).app _ l := by
    simp only [r, l, y, selfTensored.source, ← NatTrans.comp_app_apply, Category.assoc] at hc₀ ⊢
    exact hc₀
  have hla : (arrowEnd _ 1).app _ l =
      (transformSquares.inputs qE ≫ fst _ _ ≫ arrowEnd _ 0).app _ x := by
    simp only [l, y, transformSquares.inputs, ← NatTrans.comp_app_apply, Category.assoc,
      lift_fst_assoc,
      map_arrowEnd]
    rfl
  have hso : (arrowEnd _ 1).app _ s = (transformSquares.output qE ≫ selfTensored.source qE).app _
    x := by
    simp only [s, y, transformSquares.output, selfTensored.toOperad, ← NatTrans.comp_app_apply,
      Category.assoc,
      map_arrowEnd]
  have mkEdge : ∀ (v : ((ihom (Δ[1] : SSet.{u})).obj (associativeMonoidalTotal q)) _⦋0⦌)
      (a b : (associativeMonoidalTotal q) _⦋0⦌), (arrowEnd _ 0).app _ v = a →
      (arrowEnd _ 1).app _ v = b → IsCoCartesianEdge qE (ihomEdge v) →
      ∀ φ, q.app _ ((pullback.fst q _).app _ (ihomEdge v)) = φ →
      ∃ e : SSet.Edge ((pullback.fst q (NDelta.cut.{u} 1)).app _ a)
          ((pullback.fst q (NDelta.cut.{u} 1)).app _ b),
        IsCoCartesianEdge q e.edge ∧ q.app _ e.edge = φ := by
    rintro v a b rfl rfl hv φ hφ
    refine ⟨(Edge.mk (ihomEdge v) (ihomEdge_δ_one_eq v) (ihomEdge_δ_zero_eq v)).map
      (pullback.fst q (NDelta.cut.{u} 1)), ?_, hφ⟩
    exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).2 hv
  refine ⟨(pullback.fst q (NDelta.cut.{u} 1)).app _ ((arrowEnd _ 0).app _ l),
    Fin.forall_fin_two.2 ⟨mkEdge l _ _ rfl hla ?_ _ hlq, mkEdge r _ _ hr₀ ?_ ?_ _ hrq⟩,
    mkEdge s _ _ hl₀ hso ?_ _ hsq⟩
  · exact selfTensored.isCoCartesianEdge_vertex _
  · rfl
  · exact (vertex_mem_fullSubcomplex_iff _).1
      ((pullback.fst _ _ : transformSquares qE ⟶ (coCartesianArrows qE : SSet.{u})).app _ x).2
  · rw [show s = ((ihom (Δ[1] : SSet.{u})).map (selfTensored.source qE)).app _
      ((selfTensored (selfTensored.toBase qE)).ι.app _ y) from NatTrans.comp_app_apply _ _ _ _,
      ihomEdge_ihomMap]
    exact selfTensored.isCoCartesianEdge_source hp (selfTensored.isCoCartesianEdge_vertex _)

end SatakeTheory.RankOne.InfinityCat

noncomputable section

open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open SatakeTheory.RankOne _root_.DerivedGeometry.Prestack

variable {k : Type w} [CommRing k] [Algebra ℚ k] {Y W U : Prestack k}

/-- **The image of a sheaf under an integral transform** along `f` and `g` is the value of a right
adjoint of `g^*` at a tensor product of `f^*` of the sheaf with the kernel. -/
theorem exists_isRightAdjointValueAt_of_isImageOf {f : U ⟶ Y} {g : U ⟶ W}
    {Φ : (deltaUnderlying 1 (associativeMonoidal (qcohProj U)) : SSet.{w + 1}) ⟶
      cocontinuousLinearFunctors.{w} (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y)
        (tensoredQCohAlgebra W)}
    (hΦ : IsIntegralTransform.{w} (associativeMonoidal (pointMonoidal k))
        (associativeMonoidal (qcohProj Y))
      (monoidalPullback (toPoint Y)) (monoidalPullback (toPoint W)) (monoidalPullback f)
      (monoidalPullback g) (monoidalPullback_proj g) Φ)
    (K : (deltaUnderlying 1 (associativeMonoidal (qcohProj U)) : SSet.{w + 1}) _⦋0⦌)
    {s : (QCoh Y : SSet.{w + 1}) _⦋0⦌} {d : (QCoh W : SSet.{w + 1}) _⦋0⦌}
    (h : IsImageOf ((homVertexEquiv _ _).symm (Φ.app _ K).1) s d) :
    ∃ t : (QCoh U : SSet.{w + 1}) _⦋0⦌,
      IsTensorOf (qcohProj U)
        ![((underlyingPullback f).app _ s).1, ((associativeUnderlying _).app _ K).1] t.1 ∧
      IsRightAdjointValueAt (underlyingPullback g) t d := by
  have := quasicategory_dgAlgebra k
  have := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) U
  obtain ⟨-, b, s', d', hbs, hbd, ⟨i⟩, ⟨j⟩⟩ := h
  obtain ⟨x, y, c, hx, hxl, hxr, hxo, hc, hv⟩ := hΦ.exists_value
    (isDeltaMonoidal_associativeMonoidal _) b.1 ((vertex_mem_fibre_iff _ _ _).1 b.2) K
  refine ⟨(associativeUnderlying (qcohProj U)).app _ y,
    isTensorOf_and_isRightAdjointValueAt_of_iso i j ?_ ?_⟩
  · have ht := transformSquares.isTensorOf_output x hx
    rw [hxl, hxr, hxo] at ht
    have hf := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst (f := qcohProj U) (g := NDelta.cut.{w + 1} 1)
        (pullback.fst (qcohProj Y) (NDelta.cut.{w + 1} 1) ≫ Prestack.pullback f)
        (pullback.snd _ _) (by rw [Category.assoc, pullback_proj, pullback.condition]))
      (op ⦋0⦌)) ((leftModuleOfFunctor.source (associativeMonoidal (qcohProj Y))
        (monoidalPullback (toPoint Y))).app _ b.1)
    refine (congrArg (fun a => IsTensorOf (qcohProj U)
      ![a, ((associativeUnderlying _).app _ K).1]
      ((associativeUnderlying (qcohProj U)).app _ y).1) ?_).mp ht
    exact hf.trans (congrArg ((Prestack.pullback f).app _) hbs)
  · have := isIso_associativeUnderlying (qcohProj U)
    have := isIso_associativeUnderlying (qcohProj W)
    have h' := (isRightAdjointValueAt_iff_of_iso (asIso (associativeUnderlying (qcohProj W)))
      (asIso (associativeUnderlying (qcohProj U)))
      (fibreMap_monoidalPullback_associativeUnderlying g) y c).1 hv
    refine (congrArg (IsRightAdjointValueAt (underlyingPullback g) _) ?_).mp h'
    exact Subtype.ext ((congrArg ((pullback.fst (qcohProj W)
      (NDelta.cut.{w + 1} 1)).app _) hc).trans hbd)

end SatakeTheory.RankOne.DerivedGeometry.Prestack

namespace SatakeTheory.RankOne.LanglandsStatement

open _root_.LanglandsStatement
open ClassicalLanglands AlgebraicGeometry

variable {k : Type w} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k}

/-- **The image of a sheaf under a Fourier transform** is the value of a right adjoint of pullback
to `LS × Pic_dR` at a tensor product of the pullback of the sheaf with a Poincaré bundle. -/
theorem HasPoincareKernel.exists_isRightAdjointValueAt
    {L : (Prestack.QCoh Z : SSet.{w + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {F : Prestack.tensoredQCoh (LanglandsStatement.localSystems X Z) ⟶
      Prestack.tensoredQCoh (picardPrestack X).deRham}
    (hF : HasPoincareKernel L a m F)
    {s : (Prestack.QCoh (LanglandsStatement.localSystems X Z) : SSet.{w + 1}) _⦋0⦌}
    {d : (Prestack.QCoh (picardPrestack X).deRham : SSet.{w + 1}) _⦋0⦌}
    (h : Prestack.IsImageOf F s d) :
    ∃ P, HasPoincareLaws L a m P ∧
      ∃ t : (Prestack.QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
        (picardPrestack X).deRham) :
          SSet.{w + 1}) _⦋0⦌,
        IsTensorOf (Prestack.qcohProj _) ![((Prestack.underlyingPullback (Prestack.prod.fst
          (LanglandsStatement.localSystems X Z) (picardPrestack X).deRham)).app _ s).1, P.1] t.1 ∧
        IsRightAdjointValueAt (Prestack.underlyingPullback (Prestack.prod.snd
          (LanglandsStatement.localSystems X Z) (picardPrestack X).deRham)) t d := by
  obtain ⟨Φ, K, hΦ, hP, rfl⟩ := hF
  exact ⟨_, hP, Prestack.exists_isRightAdjointValueAt_of_isImageOf hΦ K h⟩

end SatakeTheory.RankOne.LanglandsStatement

end
