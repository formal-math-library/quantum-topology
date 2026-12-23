import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.Lemmas.ComparisonTheorems.TCPresentation.FirstPower.Points
import Canon.Lemmas.InfinityCat.PrLExchange.Proofs.Exchange
import Canon.Lemmas.InfinityCat.Proofs.WordLimits
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.BarSquares
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyDiagrams
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ObjectFibration

/-!
# Relative tensor products with a small module keep totalisations

Let `N` be the module of presheaves on a small module over a small monoidal infinity-category whose
objects have duals.  The relative tensor product with `N` is the colimit of the bar construction.
Each term of this keeps the totalisations that the underlying infinity-categories of the other
modules have, and so does the colimit, by exchange of limits and colimits.

## Main results

* `Supplements.preservesColimitsOfShape_op_endPoints`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open HigherCat HigherCat.Bridge InfinityCat ComparisonTheorems.CompositeAlgebra FurtherNotions.CompositeChains
open ComparisonTheorems.TCPresentation

noncomputable section

namespace Supplements

section Diagrams

/-- The composite algebras of a symmetric monoidal infinity-category. -/
abbrev compositeAlgebras {V : SSet.{1}} (q : V ⟶ NFin.{1}) (I : Fin 1 → SimplexCategory) :
    ((ihom (NDelta.over.{1} I)).obj (deltaPower q 1 (1 : ℕ) : SSet.{1})).Subcomplex :=
  predAlg (deltaPower.proj q 1 (1 : ℕ)) (DeltaAlg.IsComposite (deltaPower.proj q 1 (1 : ℕ))) I

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}} (hq : IsCoCartesianFibration q)
  {I : Fin 1 → SimplexCategory} {T : SSet.{1}} (t : T ⟶ (compositeAlgebras q I : SSet.{1}))

/-- The diagrams of a family of composite algebras. -/
def wordDiagrams : NDelta.over.{1} I ⊗ T ⟶ V :=
  MonoidalClosed.uncurry (t ≫ (compositeAlgebras q I).ι) ≫
    powerValue q 1

include hq

/-- They lie over the cells of the words. -/
theorem wordDiagrams_comp : wordDiagrams t ≫ q = fst _ _ ≫ NDelta.overProj I ≫ NDelta.cut 1 := by
  have h : MonoidalClosed.uncurry (t ≫
      (compositeAlgebras q I).ι) ≫
        deltaPower.proj q 1 (1 : ℕ) = fst _ _ ≫ NDelta.overProj.{1} I :=
    uncurry_sections_comp (t ≫ Subcomplex.homOfLE inf_le_left)
  rw [wordDiagrams, Category.assoc, powerValue_comp hq, reassoc_of% h]

/-- They are algebras. -/
theorem isCoCartesianEdge_lift_wordDiagrams (e : (NDelta.over.{1} I) _⦋1⦌) (k : T _⦋0⦌)
    (he : NDelta.IsInertEdge ((NDelta.overProj I).app _ e)) :
    IsCoCartesianEdge q ((lift (𝟙 _) (SSet.const k) ≫ wordDiagrams t).app _ e) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective (show ComposableArrows _ 1 from e)
  have hM : DeltaAlg.IsComposite (deltaPower.proj q 1 (1 : ℕ)) I ((homVertexEquiv _ _).symm
      (t.app _ k).1) := (vertex_mem_fullSubcomplex_iff _).1 (t.app _ k).2.2
  have h := (isCoCartesianEdge_powerValue_iff hq _).2
    (hM.2.2.1.2 _ (isCoCartesianEdge_nerveMap_over_forget_op _ f) he)
  have e' : (homVertexEquiv _ _).symm (t.app _ k).1 = lift (𝟙 _) (SSet.const k) ≫
      MonoidalClosed.uncurry (t ≫
        (compositeAlgebras q I).ι) :=
    homVertexEquiv_symm_app_eq_lift_comp_uncurry (t ≫ (compositeAlgebras q I).ι) k
  rw [e'] at h
  exact h

/-- They are algebras. -/
theorem isCoCartesianEdge_wordDiagrams (e : (NDelta.over.{1} I) _⦋1⦌) (k : T _⦋0⦌)
    (he : NDelta.IsInertEdge ((NDelta.overProj I).app _ e)) :
    IsCoCartesianEdge q ((wordDiagrams t).app _ (e, T.σ 0 k)) := by
  have h : IsCoCartesianEdge q ((wordDiagrams t).app _ (e, (SSet.const k).app _ e)) :=
    isCoCartesianEdge_lift_wordDiagrams hq t e k he
  have e' : (SSet.const k : NDelta.over.{1} I ⟶ T).app (op ⦋1⦌) e = T.σ 0 k :=
    congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => T.map g.op k) (Subsingleton.elim _ _)
  rwa [e'] at h

end Diagrams

section Words

variable {S : PrLModel} {T : SSet.{1}}

/-- The values of composite algebras at a morphism from the corolla, in the underlying
infinity-category of `S`. -/
theorem exists_letterValue (S : PrLModel) : ∃ f : (deltaUnderlying 1 (deltaPower.proj S.proj 1
    (1 : ℕ)) : SSet.{1}) ⟶ underlying S.proj, InfinityCat.IsEquivalence f ∧
      f ≫ (underlying S.proj).ι = (deltaUnderlying 1 _).ι ≫ powerValue S.proj 1 := by
  obtain ⟨f, hf, hr⟩ := exists_powerUnderlying S.proj S.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory (underlying S.proj : SSet.{1}) :=
    have := S.isSymmetricMonoidal.isCoCartesianFibration.1
    quasicategory_fibre S.proj _
  exact ⟨f, FurtherNotions.isEquivalence_of_rlp hr, hf⟩

/-- The letters of a family of composite algebras, as members of its diagram. -/
theorem letterValue_ι {f : (deltaUnderlying 1 (deltaPower.proj S.proj 1 (1 : ℕ)) : SSet.{1}) ⟶
    underlying S.proj} (hf : f ≫ (underlying S.proj).ι = (deltaUnderlying 1 _).ι ≫
      powerValue S.proj 1) {I : Fin 1 → SimplexCategory}
    (t : T ⟶ (compositeAlgebras S.proj I : SSet.{1})) (ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of I) :
    ((t ≫ (compositeValue _ I (corollaVertex ξ).1 : _ ⟶ (deltaUnderlying 1 (deltaPower.proj S.proj
      1 (1 : ℕ)) : SSet.{1}))) ≫ f) ≫ (underlying S.proj).ι =
        lift (SSet.const (corollaVertex ξ).1) (𝟙 T) ≫ wordDiagrams t := by
  let val : (compositeAlgebras S.proj I : SSet.{1}) ⟶
      (deltaUnderlying 1 (deltaPower.proj S.proj 1 (1 : ℕ)) : SSet.{1}) :=
    compositeValue _ I (corollaVertex ξ).1
  change ((t ≫ val) ≫ f) ≫ _ = _
  rw [Category.assoc, hf, ← Category.assoc, wordDiagrams, ← Category.assoc]
  exact congrArg (· ≫ powerValue S.proj 1)
    (NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun t => rfl))

/-- The simplex category is small. -/
theorem small_nDelta_one (n : SimplexCategoryᵒᵖ) : Small.{0} ((NDelta.{1} 1).obj n) := by
  have : Small.{0} (DeltaN.{1} 1) :=
    inferInstanceAs (Small.{0} (ULift.{1} (Fin 1 → SimplexCategory)))
  have : Small.{0} (DeltaN.{1} 1)ᵒᵖ := small_map equivToOpposite.symm
  exact small_nerve_obj_of_small _ n

/-- An edge of `N(Fin)` that folds all points is given by its source. -/
theorem eq_fold_of_δ_one {x : NFin.{1} _⦋1⦌} {m m' : ℕ} (h : x = (NFin.fold m').edge)
    (h' : NFin.{1}.δ 1 x = NFin.pt m) : x = (NFin.fold m).edge := by
  subst h
  have : NFin.pt.{1} m' = NFin.pt m := (NFin.fold m').src_eq.symm.trans h'
  obtain rfl : m' = m := congrArg FinPtd.card (nerveEquiv.symm.injective this)
  rfl

/-- The middle letters and the first one of a word of the bar construction lie over the first
edge. -/
theorem exists_cellHom_barOver (X : DeltaN.{1} 1)
    (d : DeltaN.Cell (DeltaN.barOver.obj X).left.shape)
    (hd : d ≠ fun _ => Fin.last ((X.shape 0).len + 1)) :
    ∃ ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌,
      DeltaN.cellHom _ d ≫ (DeltaN.barOver.obj X).hom =
        ξ ≫ (fun _ => SimplexCategory.δ (n := 1) 2 : DeltaN.of.{1} _ ⟶ DeltaN.of DeltaN.two) := by
  let a := (X.shape 0).len
  obtain ⟨l, hl⟩ : ∃ l : Fin (a + 1), d 0 = l.castSucc :=
    ⟨(d 0).castPred fun h => hd (funext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      exact h), (Fin.castSucc_castPred _ _).symm⟩
  refine ⟨fun _ => if l = 0 then 𝟙 ⦋1⦌ else SimplexCategory.const ⦋1⦌ ⦋1⦌ 1, funext fun k => ?_⟩
  obtain rfl : k = 0 := Subsingleton.elim k 0
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  have h₀ : DeltaN.barCellFun a (d 0).castSucc = if l = 0 then 0 else 1 := by
    rw [hl]
    split_ifs with h
    · subst h
      rfl
    · obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.2 h
      exact (congrArg _ (Fin.ext rfl)).trans (DeltaN.barCellFun_mid a l'.castSucc)
  have h₁ : DeltaN.barCellFun a (d 0).succ = 1 := by
    rw [hl]
    exact DeltaN.barCellFun_mid a l
  fin_cases x
  · refine Eq.trans h₀ ?_
    by_cases h : l = 0 <;> simp [h] <;> rfl
  · refine Eq.trans h₁ ?_
    by_cases h : l = 0 <;> simp [h] <;> rfl

/-- The last letter of a word of the bar construction is the second edge. -/
theorem cellHom_barOver_last (X : DeltaN.{1} 1) :
    DeltaN.cellHom (DeltaN.barOver.obj X).left.shape (fun _ => Fin.last ((X.shape 0).len + 1)) ≫
      (DeltaN.barOver.obj X).hom = (fun _ => SimplexCategory.δ (n := 1) 0 :
        DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two) := by
  funext k
  obtain rfl : k = 0 := Subsingleton.elim k 0
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  fin_cases x
  · exact (congrArg (DeltaN.barCellFun (X.shape 0).len) (Fin.ext rfl)).trans
      (DeltaN.barCellFun_mid _ (Fin.last _))
  · exact DeltaN.barCellFun_last _

variable (F : PresheafFunctor S.proj S.toPrL)
  (hgood : ∀ (D : SSet.{1}) (r : D ⟶ NDelta.{1} 1), IsDeltaOfSymmetric S.proj r →
    HasGoodRelativeTensorProducts r)
  (hdual : ∀ v : (underlying S.proj : SSet.{1}) _⦋0⦌, v.1 ∈ Set.range (F.functor.app (op ⦋0⦌)) →
    IsDualisable S.proj v)
  {N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0}}
  (hN₀ : IsWordAlgebra CatInftyTimes.proj N₀)
  (hr : IsRigid (lastEndWords ⋙ liftDiagram smallPointsProj N₀))
  (t : T ⟶ (compositeAlgebras S.proj DeltaN.two : SSet.{1}))
  (hN : NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ▷ T ≫ wordDiagrams t =
    fst _ _ ≫ N₀ ≫ F.functor)

include hgood hdual hN₀ hr hN

/-- **Relative tensor products with a small module keep totalisations** that the underlying
infinity-categories of the other modules have. -/
theorem preservesColimitsOfShape_op_endPoints
    (h : PreservesColimitsOfShape (NDelta.{1} 1) (opFunctor.map (t ≫ compositeValue _ DeltaN.two
      (corollaVertex (fun _ => SimplexCategory.δ (n := 1) 0 :
        DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two)).1))) :
    PreservesColimitsOfShape (NDelta.{1} 1)
      (opFunctor.map (t ≫ compositeValue _ DeltaN.two (corollaVertex endPoints).1)) := by
  let p := deltaPower.proj S.proj 1 (1 : ℕ)
  let A : SSet.{1} := predAlg p (DeltaAlg.IsComposite p) DeltaN.two
  have hq := S.isSymmetricMonoidal.isCoCartesianFibration
  have hp : IsDeltaMonoidal 1 p :=
    (hasGoodRelativeTensorProducts_deltaPower_one S.isSymmetricMonoidal hgood).1
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{1} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (deltaUnderlying 1 p : SSet.{1}) := quasicategory_fibre p _
  obtain ⟨f, hf, hfι⟩ := exists_letterValue S
  have := hf.2.1
  obtain ⟨E, e, hE, he⟩ := S.exists_isClassifyingEquivalence
  obtain ⟨H, ⟨G, hG, hG₀, hG₁⟩, hH₁, hHc⟩ := exists_barCocone_composites hp
  have hfd : wordDiagrams t = NDelta.over.{1} DeltaN.two ◁ t ≫ compositesEval p ≫
      powerValue S.proj 1 := by
    rw [wordDiagrams, MonoidalClosed.uncurry_natural_left, Category.assoc]
  have hGp (k : (A ⊗ NDelta.{1} 1 : SSet.{1}) _⦋0⦌) : ∃ m, S.proj.app _
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G ≫ powerValue S.proj 1)) =
        (NFin.fold m).edge := by
    have hGp : ι₁ ≫ G ≫ p = SSet.const (NDelta.corolla 1) := by
      rw [← Category.assoc, hG₁, Category.assoc, fibre_ι_comp, comp_const]
    obtain ⟨m, hm⟩ := exists_cut_eq_fold (hG k).2 (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, δ_zero_component, hGp,
        InfinityCat.const_app_vertex])
    refine ⟨m, hm ▸ ?_⟩
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    simp only [Category.assoc, powerValue_comp hq]
    rfl
  have hGc (k : (A ⊗ NDelta.{1} 1 : SSet.{1}) _⦋0⦌) : IsCoCartesianEdge S.proj
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G ≫ powerValue S.proj 1)) := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact (isCoCartesianEdge_powerValue_iff hq _).2 (hG k).1
  let H' : T ⊗ (NDelta.{1} 1 ⊗ Δ[1]) ⟶ (underlying S.proj : SSet.{1}) := t ▷ _ ≫ H ≫ f
  let val : A ⟶ (deltaUnderlying 1 p : SSet.{1}) :=
    compositeValue p DeltaN.two (corollaVertex endPoints).1
  have hH₁ : A ◁ ι₁ ≫ H = fst _ _ ≫ val := hH₁
  let t' : T ⟶ (underlying S.proj : SSet.{1}) := (t ≫ val) ≫ f
  have hJ := small_nDelta_one
  have key : PreservesColimitsOfShape (NDelta.{1} 1) (opFunctor.map t') := by
    refine preservesColimitsOfShape_op_of_exchange hE he (J := NDelta.{1} 1) hJ (Iso.refl _) hJ H'
      t' ?_ (fun a => ?_) (fun a b => ?_) fun j => ?_
    · change T ◁ ι₁ ≫ t ▷ _ ≫ H ≫ f = _
      rw [whisker_exchange_assoc, reassoc_of% hH₁, whiskerRight_fst_assoc]
      exact congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _).symm
    · have := (hf.isColimitCocone_comp_iff (hHc (t.app _ a)).1).2 (hHc (t.app _ a))
      rwa [Category.assoc, ← const_comp, ← lift_whiskerRight_assoc] at this
    · let m : NDelta.{1} 1 ⊗ Δ[1] ⟶ A ⊗ NDelta.{1} 1 :=
        lift (snd _ _ ≫ SSet.yonedaEquiv.symm b ≫ t) (fst _ _)
      have := isRightAdjointableSquare_bar F hN₀ hr
        (Φ := NDelta.over.{1} DeltaN.two ◁ SSet.yonedaEquiv.symm b ≫ wordDiagrams t)
        ?_ (fun k => ⟨?_, fun e he => ?_⟩) ?_ (G := m ▷ Δ[1] ≫ G ≫ powerValue S.proj 1) ?_
        (D := m ≫ (A ◁ ι₀ ≫ H) ≫ f) ?_ (fun k => ?_) a
      · refine (congrArg (IsRightAdjointableSquare _) ?_).mp this
        change _ = _ ≫ t ▷ _ ≫ H ≫ f
        simp only [m, ← Category.assoc]
        congr 2
      · rw [Category.assoc, wordDiagrams_comp hq, whiskerLeft_fst_assoc]
      · rw [Category.assoc, Category.assoc, wordDiagrams_comp hq, whiskerLeft_fst_assoc,
          lift_fst_assoc, Category.id_comp]
      · rw [lift_whiskerLeft_assoc, const_comp]
        exact isCoCartesianEdge_lift_wordDiagrams hq t e _ he
      · rw [← whisker_exchange_assoc, hN, whiskerLeft_fst_assoc]
      · rw [ι₀_comp_assoc, ← Category.assoc ι₀, hG₀, hfd]
        simp only [m, ← Category.assoc]
        congr 2
      · rw [ι₁_comp_assoc, ← Category.assoc ι₁, hG₁]
        simp only [Category.assoc, hfι]
        rfl
      · rw [lift_whiskerRight_assoc, const_comp]
        exact ⟨hGc _, hGp _⟩
    · let X : DeltaN.{1} 1 := (nerveEquiv (C := (DeltaN.{1} 1)ᵒᵖ) j).unop
      let C : SymmetricMonoidalInfinityCategory.{1} := ⟨S.V, S.proj, S.isSymmetricMonoidal⟩
      obtain ⟨Tp, hTp⟩ := C.exists_isTensorProduct_of_isPresentable
      let w := DeltaN.barOver.obj X
      let v : T ⟶ A ⊗ NDelta.{1} 1 := lift t (SSet.const j)
      have hv₀ : ι₀ ≫ v ▷ Δ[1] ≫ G ≫ powerValue S.proj 1 =
          lift (SSet.const (wordVertex w)) (𝟙 T) ≫ wordDiagrams t := by
        rw [ι₀_comp_assoc, ← Category.assoc ι₀, hG₀, hfd]
        simp only [v, ← Category.assoc]
        congr 2
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, lift_snd_assoc, const_comp,
            CartesianMonoidalCategory.lift_whiskerLeft, lift_fst]
          exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
        · simp
      have hpt : (NDelta.overProj DeltaN.two ≫ NDelta.cut 1).app _ (wordVertex w) =
          NFin.pt (DeltaN.numCells w.left.shape) := ComposableArrows.ext₀ rfl
      let D : T ⟶ (underlying S.proj : SSet.{1}) :=
        lift (𝟙 T) (SSet.const j) ≫ T ◁ ι₀ ≫ H'
      have hv₁ : ι₁ ≫ v ▷ Δ[1] ≫ G ≫ powerValue S.proj 1 = D ≫ (underlying S.proj).ι := by
        rw [ι₁_comp_assoc, ← Category.assoc ι₁, hG₁]
        simp only [Category.assoc]
        rw [← hfι]
        rfl
      let Lf (ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two) :
          T ⟶ (underlying S.proj : SSet.{1}) := (t ≫ (compositeValue _ DeltaN.two
            (corollaVertex ξ).1 : A ⟶ (deltaUnderlying 1 p : SSet.{1}))) ≫ f
      refine preservesColimitsOfShape_op_word (C := C) hTp (wordDiagrams_comp hq t)
        (isCoCartesianEdge_wordDiagrams hq t) w (G := v ▷ Δ[1] ≫ G ≫ powerValue S.proj 1)
        ⟨?_, fun k => ?_⟩ hv₀ hv₁ (L := fun c => Lf (DeltaN.cellHom _ c ≫ w.hom)) (fun c => ?_)
        (fun _ => Fin.last _) ?_ fun d hd => ?_
      · have : (NFin.{1}).IsStrictSegal := inferInstanceAs (nerve _).IsStrictSegal
        refine cylinder_hom_ext ?_ ?_ fun k => ?_
        · rw [← Category.assoc, hv₀, Category.assoc, wordDiagrams_comp hq, lift_fst_assoc,
            const_comp, ComplementaryLemmas.ι₀_snd_yonedaEquiv_symm]
          exact congrArg SSet.const (hpt.trans (NFin.fold _).src_eq.symm)
        · rw [← Category.assoc, hv₁, Category.assoc, fibre_ι_comp, comp_const,
            ComplementaryLemmas.ι₁_snd_yonedaEquiv_symm]
          exact congrArg SSet.const (NFin.fold _).tgt_eq.symm
        · rw [← component_eq_app_σ, ← component_eq_app_σ, lift_snd_assoc, Category.id_comp,
            Equiv.apply_symm_apply]
          obtain ⟨m', hm'⟩ := hGp (v.app _ k)
          refine eq_fold_of_δ_one (m' := m') ?_ ?_
          · rw [← hm', ← SSet.yonedaEquiv_comp, Category.assoc, lift_whiskerRight_assoc, const_comp]
            simp only [Category.assoc]
            rfl
          · rw [δ_one_component, ← Category.assoc, hv₀, Category.assoc, wordDiagrams_comp hq,
              lift_fst_assoc, const_comp, InfinityCat.const_app_vertex]
            exact hpt
      · rw [lift_whiskerRight_assoc, const_comp]
        exact hGc _
      · exact letterValue_ι hfι t (DeltaN.cellHom _ c ≫ w.hom)
      · change PreservesColimitsOfShape _ (opFunctor.map (Lf _))
        rw [cellHom_barOver_last]
        intro c x hc
        have := (hf.op.isColimitCocone_comp_iff (h c x hc).1).2 (h c x hc)
        refine (congrArg (fun g => IsColimitCocone g _) ?_).mp this
        exact (Category.assoc _ _ _).trans (congrArg (c ≫ ·) (Functor.map_comp _ _ _).symm)
      · obtain ⟨ξ, hξ⟩ := exists_cellHom_barOver X d hd
        let x := (corollaVertex ξ).1
        have hx : (N₀ ≫ F.functor).app _ x ∈ (underlying S.proj).obj (op ⦋0⦌) := by
          refine (vertex_mem_fibre_iff _ _ _).2 ?_
          change (N₀ ≫ F.functor ≫ S.proj).app _ x = _
          rw [F.functor_proj, hN₀.comp_eq]
          exact ComposableArrows.ext₀ rfl
        let v₀ : (underlying S.proj : SSet.{1}) _⦋0⦌ := ⟨(N₀ ≫ F.functor).app _ x, hx⟩
        refine ⟨v₀, hdual _ ⟨N₀.app _ x, rfl⟩, ?_⟩
        have e : Lf (DeltaN.cellHom _ d ≫ w.hom) = SSet.const v₀ := by
          rw [hξ, ← cancel_mono (underlying S.proj).ι, letterValue_ι hfι, const_comp]
          have e' : lift (SSet.const x) (𝟙 T) ≫ NDelta.overMap (fun _ : Fin 1 =>
              SimplexCategory.δ (n := 1) 2) ▷ T = lift (SSet.const (corollaVertex (ξ ≫
                (fun _ => SimplexCategory.δ (n := 1) 2 : DeltaN.of.{1} _ ⟶ DeltaN.of
                  DeltaN.two))).1) (𝟙 T) := by
            rw [CartesianMonoidalCategory.lift_whiskerRight, const_comp]
            exact congrArg (fun y => lift (SSet.const y) (𝟙 T)) (ComposableArrows.ext₀ rfl)
          rw [← e', Category.assoc, hN, lift_fst_assoc, const_comp]
          rfl
        rw [e]
        exact areNaturallyEquivalent_refl _
  intro c x hc
  exact (hf.op.isColimitCocone_comp_iff (F := opFunctor.map f)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc.1).trans (const_comp _ _)))).1 (by
      have := key c x hc
      rwa [Functor.map_comp, ← Category.assoc] at this)

end Words

end Supplements

end
