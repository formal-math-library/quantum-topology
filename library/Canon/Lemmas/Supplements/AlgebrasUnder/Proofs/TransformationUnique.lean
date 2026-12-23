import Canon.Bridge.Proofs.InfinityCat.PrLTensor.AlgebraInvertible
import Canon.Lemmas.InfinityCat.BilinearDomain.PointTarget
import Canon.Lemmas.InfinityCat.ModuleCategory.AlgebraOfMap
import Canon.Lemmas.InfinityTwo.TrivialFibrationCores
import Canon.Lemmas.Supplements.AlgebrasUnder.Proofs.FunctorsFromBase
import Canon.Lemmas.Supplements.AlgebrasUnder.Proofs.HomotopyLift
import Canon.Lemmas.Supplements.AlgebrasUnder.RelativeEquivalence
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# Maps of algebras among presentable infinity-categories are determined by their diagrams

Two transformations in the operad of presentable infinity-categories, with the same start and with
algebras as their ends, are equivalent relative to the start if their diagrams of
infinity-categories are.

## Main results

* `InfinityCat.PrLTensor.isInvertibleEdge_component`: transformations between algebras that are
  invertible at `{*, 1}` are invertible.
* `InfinityCat.PrLTensor.areEquivalentRel_of_comp_toCatInfty`: the criterion.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet
open FurtherTheory

noncomputable section

namespace InfinityCat.PrLTensor

open PresentableFamily

/-- A transformation between algebras that is an equivalence at `{*, 1}` has invertible
components. -/
theorem isInvertibleEdge_component [IsSymmetricMonoidal proj.{w, u}]
    {t : NFin.{u + 1} ⊗ Δ[1] ⟶ PrLTensor.{w, u}} (ht : t ≫ proj = fst _ _)
    (h₀ : IsOperadMap (𝟙 _) proj.{w, u} (ι₀ ≫ t)) (h₁ : IsOperadMap (𝟙 _) proj.{w, u} (ι₁ ≫ t))
    (h : IsInvertibleEdge (Edge.mk' (toCatInfty.app _ (SSet.yonedaEquiv
      (lift (SSet.const (NFin.pt.{u + 1} 1)) (𝟙 Δ[1]) ≫ t))))) (k : NFin.{u + 1} _⦋0⦌) :
    PrLTensor.{w, u}.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ t)) := by
  obtain ⟨A, hA⟩ := exists_algebraSection_eq h₀
  obtain ⟨A', hA'⟩ := exists_algebraSection_eq h₁
  obtain ⟨e, he⟩ := exists_algebraEdge_of_transformation t ht hA.symm hA'.symm
  have hev (k : NFin.{u + 1} _⦋0⦌) : (evalAt PrLTensor.{w, u} k).app _ e.edge.1 =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ t) := by
    refine (congrArg ((evalAt PrLTensor.{w, u} k).app _) he).trans ?_
    rw [← SSet.yonedaEquiv_comp, curry_comp_evalAt]
  have hpt : PrLTensor.{w, u}.IsInvertibleEdge
      ((evalAt PrLTensor.{w, u} (NFin.pt 1)).app _ e.edge.1) := by
    rw [hev]
    let a := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const (NFin.pt.{u + 1} 1)) (𝟙 Δ[1]) ≫ t))
    refine (isInvertibleEdge_iff_edge a).1 (isInvertibleEdge_of_isEquivalence_toCatInfty a ?_
      (CatTransfer.isEquivalence_functor (isInvertibleEdge_of_edge_eq rfl h)))
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, ht, lift_fst]
    exact SSet.yonedaEquiv_const_one _
  rw [← hev]
  exact (isInvertibleEdge_iff_edge _).1 ((isInvertibleEdge_operadAlgebras e hpt).map
    ((operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u}).ι ≫ evalAt PrLTensor.{w, u} k))

/-- A vertex of a cylinder lies on one of its ends. -/
theorem exists_eq_end {Z : SSet.{u}} (v : (Z ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    ∃ z, v = ι₀.app _ z ∨ v = ι₁.app _ z := by
  obtain ⟨z, t⟩ := v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  refine ⟨z, ?_⟩
  fin_cases i
  · exact Or.inl (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  · exact Or.inr (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))

/-- **Maps of algebras are equivalent if their diagrams are**, relative to their start. -/
theorem areEquivalentRel_of_comp_toCatInfty [IsSymmetricMonoidal proj.{w, u}]
    {G₁ G₂ : NFin.{u + 1} ⊗ Δ[1] ⟶ PrLTensor.{w, u}} (hG₁ : G₁ ≫ proj = fst _ _)
    (hG₂ : G₂ ≫ proj = fst _ _) (h₀ : ι₀ ≫ G₁ = ι₀ ≫ G₂)
    (h₁ : IsOperadMap (𝟙 _) proj.{w, u} (ι₁ ≫ G₁)) (h₂ : IsOperadMap (𝟙 _) proj.{w, u} (ι₁ ≫ G₂))
    (h : AreEquivalentRel (toPoint CatInfty.{u}) (Subcomplex.range ι₀)
      (NFin.ofULift ▷ Δ[1] ≫ G₁ ≫ toCatInfty) (NFin.ofULift ▷ Δ[1] ≫ G₂ ≫ toCatInfty)) :
    AreEquivalentRel proj.{w, u} (Subcomplex.range ι₀) G₁ G₂ := by
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  have (x : CatInfty.{u} _⦋0⦌) : Quasicategory (CatInfty.obj x).obj := (CatInfty.obj x).property
  obtain ⟨H, hH, hH₀, hH₁, hHS⟩ := h
  -- the homotopy of diagrams consists of operators
  have hinv (v : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌) :=
    (isCoCartesianEdge_toPoint_iff _).1 (hH.component v)
  have hV (k : shape.{u} _⦋0⦌) : SSet.yonedaEquiv (lift (SSet.const (ι₁.app _ k)) (𝟙 Δ[1]) ≫ H) =
      (ι₁ ▷ Δ[1] ≫ H).app _ (verticalEdge k) := by
    rw [← const_comp, ← lift_whiskerRight_assoc, SSet.yonedaEquiv_comp]
    exact congrArg _ (Prod.ext (SSet.yonedaEquiv_const_one k)
      CatTransfer.intervalEdge_zero_one.symm)
  have hS : (Subcomplex.range (ι₀ : shape.{u} ⟶ _)).ι ≫ NFin.ofULift ▷ Δ[1] ≫ G₁ =
      (Subcomplex.range ι₀).ι ≫ NFin.ofULift ▷ Δ[1] ≫ G₂ := by
    rw [← cancel_epi (Subcomplex.toRange _), Subcomplex.toRange_ι_assoc,
      Subcomplex.toRange_ι_assoc, ι₀_comp_assoc, ι₀_comp_assoc, h₀]
  obtain ⟨K, hK₀, hK₁, hKS, hKp, hK⟩ := exists_homotopy_lift_rel (Subcomplex.range ι₀)
    (C₀ := NFin.ofULift ▷ Δ[1] ≫ G₁) (C₁ := NFin.ofULift ▷ Δ[1] ≫ G₂)
    (by rw [Category.assoc, Category.assoc, hG₁, hG₂]) hS (G := H) hH₀ hH₁ hHS fun v => by
      obtain ⟨k, rfl | rfl⟩ := exists_eq_end v
      · let C := NFin.ofULift ▷ Δ[1] ≫ G₁
        let z : (shape.{u} ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌ := ι₀.app _ k
        obtain ⟨o, ho, ha, hi⟩ := exists_operatorArrow_toCatInfty
          (C.app _ ((shape.{u} ⊗ Δ[1] : SSet.{u + 1}).σ 0 z)) (x := C.app _ z)
          (y := (NFin.ofULift ▷ Δ[1] ≫ G₂).app _ z)
          ((SSet.δ_naturality_apply C 1 _).symm.trans
            (congrArg (C.app _) (δ_comp_σ_succ_apply (n := 0) 0 z)))
          ((SSet.δ_naturality_apply C 0 _).symm.trans
            ((congrArg (C.app _) (δ_comp_σ_self_apply (n := 0) 0 z)).trans
              (ConcreteCategory.congr_hom (NatTrans.congr_app hS (op ⦋0⦌)) ⟨z, k, rfl⟩)))
        refine ⟨_, o, ho, ?_, ?_, areNaturallyEquivalent_refl _⟩
        · refine (congrArg Straightening.arrowOfEdge ?_).trans ha
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hHS (op ⦋1⦌))
            ((⟨(shape.{u} ⊗ Δ[1] : SSet.{u + 1}).σ 0 z, shape.{u}.σ 0 k,
              SSet.σ_naturality_apply ι₀ 0 k⟩, CatTransfer.intervalEdge 0 1 (Fin.zero_le _)) :
              ((Subcomplex.range (ι₀ : shape.{u} ⟶ _) : SSet.{u + 1}) ⊗ Δ[1] :
                SSet.{u + 1}) _⦋1⦌)
        · exact hi.symm.trans (SSet.σ_naturality_apply (C ≫ proj) 0 z)
      · let e := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const (ι₁.app _
          (⟨NFin.pt.{u} 1⟩ : shape.{u} _⦋0⦌))) (𝟙 Δ[1]) ≫ H))
        obtain ⟨g, o, ho, ha, hi, hgo⟩ := exists_operator_edge (ι₁ ▷ Δ[1] ≫ H) (a := ι₁ ≫ G₁)
          (a' := ι₁ ≫ G₂) (by rw [ι₀_comp_assoc, hH₀]; rfl) (by rw [ι₁_comp_assoc, hH₁]; rfl) h₁ h₂
          (fun f hf => Supplements.AlgebrasUnder.preservesSmallColimits_of_arrow_eq
            ((CatTransfer.arrowOfEdge_edge e).symm.trans
              ((congrArg Straightening.arrowOfEdge (hV _)).trans hf))
            (CatTransfer.isEquivalence_functor (e := e) (hinv _)).preservesSmallColimits)
          (shape.{u}.σ 0 k) 0 1 (Fin.zero_le _) (k := k) (l := k)
          (δ_comp_σ_succ_apply (n := 0) 0 k) (δ_comp_σ_self_apply (n := 0) 0 k)
        have hp : NFin.ofULift = ι₁ ≫ (NFin.ofULift ▷ Δ[1] ≫ G₁) ≫ proj.{w, u} := by
          rw [Category.assoc, hG₁, ι₁_comp_assoc, ι₁_fst, Category.comp_id]
        exact ⟨g, o, ho, ha, hi.symm.trans ((SSet.σ_naturality_apply NFin.ofULift 0 k).trans
          (congrArg (NFin.{u + 1}.σ 0) (ConcreteCategory.congr_hom
            (NatTrans.congr_app hp (op ⦋0⦌)) k))), hgo⟩
  -- its lift is invertible at the end, since it is so at `{*, 1}`
  obtain ⟨j, hj, hj'⟩ := NFin.exists_inv_ofULift.{u}
  have hq : IsCoCartesianFibration proj.{w, u} := IsSymmetricMonoidal.isCoCartesianFibration
  have h : AreEquivalentRel proj.{w, u} (Subcomplex.range ι₀) (NFin.ofULift ▷ Δ[1] ≫ G₁)
      (NFin.ofULift ▷ Δ[1] ≫ G₂) := by
    refine ⟨K, ⟨hKp, fun v => ?_⟩, hK₀, hK₁, hKS⟩
    have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
    obtain ⟨k, rfl | rfl⟩ := exists_eq_end v
    · let z : (Subcomplex.range (ι₀ : shape.{u} ⟶ _) : SSet.{u + 1}) _⦋0⦌ := ⟨ι₀.app _ k, k, rfl⟩
      have e : lift (SSet.const z) (𝟙 Δ[1]) ≫ (Subcomplex.range ι₀).ι ▷ Δ[1] ≫ K =
          SSet.const ((NFin.ofULift ▷ Δ[1] ≫ G₁).app _ (ι₀.app _ k)) := by
        rw [hKS, lift_fst_assoc, const_comp]
        rfl
      rw [lift_whiskerRight_assoc, const_comp] at e
      refine (congrArg (fun e => IsCoCartesianEdge proj.{w, u} (SSet.yonedaEquiv e)) e).mpr ?_
      rw [SSet.yonedaEquiv_const_one]
      exact isCoCartesianEdge_σ hq.1 _
    · let t := j ▷ Δ[1] ≫ ι₁ ▷ Δ[1] ≫ K
      have ht (k : shape.{u} _⦋0⦌) : lift (SSet.const (NFin.ofULift.app _ k)) (𝟙 Δ[1]) ≫ t =
          lift (SSet.const (ι₁.app _ k)) (𝟙 Δ[1]) ≫ K := by
        simp only [t]
        rw [lift_whiskerRight_assoc, const_comp, lift_whiskerRight_assoc, const_comp]
        exact congrArg (fun y => lift (SSet.const (ι₁.app _ y)) (𝟙 Δ[1]) ≫ K)
          (ConcreteCategory.congr_hom (NatTrans.congr_app hj' (op ⦋0⦌)) k)
      have htp : t ≫ proj = fst _ _ := by
        simp only [t, Category.assoc]
        rw [hKp, Category.assoc, hG₁, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
          ι₁_comp_assoc, ι₁_fst, Category.comp_id, hj, Category.comp_id]
      have ht₀ : ι₀ ≫ t = ι₁ ≫ G₁ := by
        rw [ι₀_comp_assoc, ι₀_comp_assoc, hK₀, ι₁_comp_assoc, reassoc_of% hj]
      have ht₁ : ι₁ ≫ t = ι₁ ≫ G₂ := by
        rw [ι₁_comp_assoc, ι₁_comp_assoc, hK₁, ι₁_comp_assoc, reassoc_of% hj]
      have hpt : IsInvertibleEdge (Edge.mk' (toCatInfty.app _ (SSet.yonedaEquiv
          (lift (SSet.const (NFin.ofULift.app _ (⟨NFin.pt.{u} 1⟩ : shape.{u} _⦋0⦌))) (𝟙 Δ[1]) ≫
            t)))) := by
        refine (isInvertibleEdge_iff_edge _).2 ((congrArg (fun y =>
          CatInfty.{u}.IsInvertibleEdge (toCatInfty.app _ (SSet.yonedaEquiv y))) (ht _)).mpr ?_)
        have h := (isInvertibleEdge_iff_edge _).1
          (hinv (ι₁.app _ (⟨NFin.pt.{u} 1⟩ : shape.{u} _⦋0⦌)))
        rw [Edge.mk'_edge, SSet.yonedaEquiv_comp] at h
        rw [SSet.yonedaEquiv_comp]
        exact AdditionalLemmas.InfinityTwo.isInvertibleEdge_of_areNaturallyEquivalent hK.symm h
      have h := isInvertibleEdge_component htp (ht₀ ▸ h₁) (ht₁ ▸ h₂) hpt (NFin.ofULift.app _ k)
      rw [← ht]
      exact isCoCartesianEdge_of_isInvertibleEdge hq.1 (Edge.mk' _) h
  have := h.comp_left (r := j ▷ Δ[1]) (A' := Subcomplex.range ι₀) fun d x ⟨k, hk⟩ =>
    ⟨j.app _ k, by subst hk; rfl⟩
  rwa [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hj,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp] at this

end InfinityCat.PrLTensor
