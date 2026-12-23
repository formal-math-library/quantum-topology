import Canon.Lemmas.InfinityCat.CatTransfer.HomotopySquare
import Canon.Lemmas.InfinityCat.Operators.FamilyTriangles
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.BarFolds
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.BarInsertionActions
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.BarInsertionAdjoints

/-!
# Arrows of the bar construction that are right adjointable

An arrow of the bar construction takes the insertions of small words to such insertions, up to an
action on the last member.  If these actions are right adjointable, so is the arrow, as the
insertions detect Cartesian edges.

## Main results

* `Supplements.IsWordInsertion.exists_arrow`
* `Supplements.isAdjointableArrow_bar`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.HomotopyAction InfinityCat.Operators
open InfinityCat.DeltaN (barOver)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace Supplements

variable {S : PrLModel}

section Classes

variable {x y z : S.families.total _⦋0⦌}
  {a b c : ((ihom (Δ[1] : SSet.{1})).obj (underlying S.proj : SSet.{1})) _⦋0⦌}

/-- Families of single objects lie over the pointed set with one point. -/
theorem homotopyIndex_obj_underlyingFamilies
    (a : ((ihom (Δ[1] : SSet.{1})).obj (underlying S.proj : SSet.{1})) _⦋0⦌) :
    (homotopyIndex S.families.proj).obj (HomotopyCategory.mk
      ((underlyingFamilies S.monoidal Δ[1]).app _ a)) = FinPtd.of 1 :=
  (mem_fibre_iff S.families _).1 ((vertex_mem_fibre_iff _ _ _).2
    ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (underlyingFamilies_comp_proj S.monoidal Δ[1]) (op ⦋0⦌)) a).trans
        (SSet.const_app_vertex (NFin.pt 1) a)))

/-- Classes that forget no point come from arrows between families of single objects. -/
theorem exists_arrow_of_class (ha : (underlyingFamilies S.monoidal Δ[1]).app _ a = x)
    (hb : (underlyingFamilies S.monoidal Δ[1]).app _ b = y)
    (g : (HomotopyCategory.mk x : ((truncation 2).obj S.families.total).HomotopyCategory) ⟶
      HomotopyCategory.mk y)
    (hg : FinPtd.IsTotal (Arrow.mk ((homotopyIndex S.families.proj).map g))) :
    ∃ (v : Edge a b) (v' : Edge x y), v'.edge = (underlyingFamilies S.monoidal Δ[1]).app _ v.edge ∧
      HomotopyCategory.homMk v'.toTruncated = g := by
  subst ha hb
  let J := underlyingFamilies S.monoidal Δ[1]
  have h (a) := homotopyIndex_obj_underlyingFamilies (S := S) a
  have h' (a) := (mem_fibre_iff S.families _).2 (h a)
  obtain ⟨f, hf⟩ := Operators.exists_fibre_edge (C := S.families) (x := ⟨J.app _ a, h' a⟩)
    (y := ⟨J.app _ b, h' b⟩) g (hg.eq_eqToHom (h a) (h b))
  obtain ⟨j, hj⟩ := exists_comp_underlyingFamilies S.monoidal Δ[1]
    (fibre S.families.proj (NFin.pt 1)).ι (fibre_ι_comp _ _)
  have inj {m : SimplexCategoryᵒᵖ} : Function.Injective (J.app m) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app J).1 inferInstance m)
  have e {m : SimplexCategoryᵒᵖ} (z : (fibre S.families.proj (NFin.pt 1) : SSet.{1}).obj m) :
      J.app m (j.app m z) = z.1 := ConcreteCategory.congr_hom (NatTrans.congr_app hj m) z
  exact ⟨Edge.mk (j.app _ f.edge) ((f.map j).src_eq.trans (inj (e _)))
    ((f.map j).tgt_eq.trans (inj (e _))), f.map (fibre S.families.proj (NFin.pt 1)).ι,
      (e f.edge).symm, hf⟩

/-- Triangles of classes give triangles of families of single objects. -/
theorem nonempty_compStruct_of_classes {f : Edge a b} {g : Edge b c} {k : Edge a c} {f' : Edge x y}
    {g' : Edge y z} {k' : Edge x z}
    (hf : f'.edge = (underlyingFamilies S.monoidal Δ[1]).app _ f.edge)
    (hg : g'.edge = (underlyingFamilies S.monoidal Δ[1]).app _ g.edge)
    (hk : k'.edge = (underlyingFamilies S.monoidal Δ[1]).app _ k.edge)
    (h : HomotopyCategory.homMk f'.toTruncated ≫ HomotopyCategory.homMk g'.toTruncated =
      HomotopyCategory.homMk k'.toTruncated) : Nonempty (Edge.CompStruct f g k) := by
  let J := underlyingFamilies S.monoidal Δ[1]
  obtain rfl : J.app _ a = x := by rw [← f'.src_eq, hf, ← δ_naturality_apply, f.src_eq]
  obtain rfl : J.app _ b = y := by rw [← f'.tgt_eq, hf, ← δ_naturality_apply, f.tgt_eq]
  obtain rfl : J.app _ c = z := by rw [← g'.tgt_eq, hg, ← δ_naturality_apply, g.tgt_eq]
  obtain rfl : f' = f.map J := Edge.ext hf
  obtain rfl : g' = g.map J := Edge.ext hg
  obtain rfl : k' = k.map J := Edge.ext hk
  exact nonempty_compStruct_of_familyClass h

/-- Folds forget no point. -/
theorem isTotal_of_fold {φ : Edge x y} {m : ℕ}
    (hφ : S.families.proj.app _ φ.edge = (NFin.fold m).edge) :
    FinPtd.IsTotal (Arrow.mk ((homotopyIndex S.families.proj).map
      (HomotopyCategory.homMk φ.toTruncated))) := by
  have h : Arrow.mk ((homotopyIndex S.families.proj).map (HomotopyCategory.homMk φ.toTruncated)) =
      Arrow.mk (FinPtd.fold.{1} m) :=
    (congrArg Arrow.mk (homotopyIndex_map_edgeClass S.families φ)).trans
      (ComposableArrows.arrowEquiv.symm.injective
        ((mk₁_arrowBelow (projNerve S.families) φ).trans hφ))
  rw [h]
  exact fun i => Option.some_ne_none _

end Classes

variable {F : PresheafFunctor S.proj S.toPrL}
  {N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0}}
  {Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V}
  {hΦ : Φ ≫ S.proj = fst _ _ ≫ NDelta.overProj DeltaN.two ≫ NDelta.cut 1}
  (hΦ' : ∀ k, IsWordAlgebra S.proj (lift (𝟙 _) (SSet.const k) ≫ Φ))
  (hN : NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ▷ Δ[1] ≫ Φ =
    fst _ _ ≫ N₀ ≫ F.functor)
  (hq' : IsCoCartesianFibration (opFunctor.map S.objectsProj))

include hΦ' hN hq' in
/-- The insertion of a small word, followed by the tensor product, is a right adjointable arrow. -/
theorem IsWordInsertion.exists_arrow {X : DeltaN.{1} 1} {w : CatInftyTimes.{0} _⦋1⦌}
    {e : lastMember hΦ ⟶ (wordValues hΦ).obj (op (barOver.obj X))}
      (h : IsWordInsertion F N₀ hΦ X w e)
    {a b : ((ihom (Δ[1] : SSet.{1})).obj (underlying S.proj : SSet.{1})) _⦋0⦌}
    (ha : (underlyingFamilies S.monoidal Δ[1]).app _ a = wordObject hΦ
      (moduleWords.obj (ordinal 0)))
    {φ : Edge (wordObject hΦ (op (barOver.obj X))) ((underlyingFamilies S.monoidal Δ[1]).app _ b)}
    (hφ : S.families.proj.app _ φ.edge = (NFin.fold ((X.shape 0).len + 2)).edge)
    (hφc : S.IsPointwiseCoCartesian φ.edge) :
    ∃ (v : Edge a b) (v' : Edge (wordObject hΦ (moduleWords.obj (ordinal 0)))
      ((underlyingFamilies S.monoidal Δ[1]).app _ b)),
      v'.edge = (underlyingFamilies S.monoidal Δ[1]).app _ v.edge ∧
        HomotopyCategory.homMk v'.toTruncated = e ≫ HomotopyCategory.homMk φ.toTruncated ∧
          IsAdjointableArrow S.objectsProj v := by
  obtain ⟨v, v', hv, hv'⟩ := exists_arrow_of_class ha rfl
    (e ≫ HomotopyCategory.homMk φ.toTruncated) (by
      let P := homotopyIndex S.families.proj
      have hl : P.map e ≫ P.map ((wordValues hΦ).map (lastPart X).op) = 𝟙 _ :=
        (P.map_comp _ _).symm.trans ((congrArg P.map h.comp_last).trans (P.map_id _))
      refine (congrArg (fun f => FinPtd.IsTotal (Arrow.mk f)) (P.map_comp _ _)).mpr
        (FinPtd.IsTotal.comp (FinPtd.IsTotal.of_comp
          (g := P.map ((wordValues hΦ).map (lastPart X).op)) ?_) (isTotal_of_fold hφ))
      exact (congrArg (fun f => FinPtd.IsTotal (Arrow.mk f)) hl).mpr fun i => Option.some_ne_none i)
  exact ⟨v, v', hv, hv', h.isAdjointableArrow hΦ' hN hq' hφ hφc hv hv'⟩

section Bar

variable {Y : NDelta.{1} 1 ⟶ (ihom (Δ[1] : SSet.{1})).obj (underlying S.proj : SSet.{1})}
  {H : NDelta.{1} 1 ⊗ Δ[1] ⟶ S.families.total}
  (h₀ : ι₀ ≫ H = barWords ≫ pointwiseDiagram S.monoidal hΦ)
  (h₁ : ι₁ ≫ H = Y ≫ underlyingFamilies S.monoidal Δ[1])
  (hH : ∀ x, (∃ m, S.families.proj.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) =
    (NFin.fold m).edge) ∧
      S.IsPointwiseCoCartesian (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))

/-- The value at a word of the bar construction. -/
theorem barWords_vertex (X : DeltaN.{1} 1) :
    (barWords ≫ pointwiseDiagram S.monoidal hΦ).app (op ⦋0⦌) (nerveEquiv.symm (op X)) =
      wordObject hΦ (op (barOver.obj X)) :=
  congrArg ((pointwiseDiagram S.monoidal hΦ).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The tensor product of the value at a word. -/
abbrev barFold (X : DeltaN.{1} 1) : Edge (wordObject hΦ (op (barOver.obj X)))
    ((underlyingFamilies S.monoidal Δ[1]).app _ (Y.app _ (nerveEquiv.symm (op X)))) :=
  (MapEdge.component H h₀ h₁ (nerveEquiv.symm (op X))).ofEq (barWords_vertex X) rfl

include hH in
/-- It lies over a fold. -/
theorem barFold_proj (X : DeltaN.{1} 1) :
    S.families.proj.app _ (barFold h₀ h₁ X).edge = (NFin.fold ((X.shape 0).len + 2)).edge := by
  obtain ⟨m, hm⟩ := (hH (nerveEquiv.symm (op X))).1
  refine hm.trans (fold_eq_of_source ?_)
  have h := (vertex_mem_fibre_iff _ _ _).1 ((mem_fibre_iff S.families _).2
    (homotopyIndex_obj_word (k := (X.shape 0).len + 2) S.families (pointwiseDiagram_proj hΦ)
      (barOver.obj X).hom))
  rw [← hm]
  refine (δ_naturality_apply S.families.proj 1 _).symm.trans
    ((congrArg _ (barFold h₀ h₁ X).src_eq).trans (h.trans (NFin.fold _).src_eq.symm))

/-- The tensor products are natural. -/
theorem barFold_naturality {X X' : DeltaN.{1} 1} (f : X' ⟶ X) :
    HomotopyCategory.homMk (barFold h₀ h₁ X).toTruncated ≫ HomotopyCategory.homMk
        (((nerve.edgeMk f.op).map Y).map (underlyingFamilies S.monoidal Δ[1])).toTruncated =
      (wordValues hΦ).map (barOver.map f).op ≫ HomotopyCategory.homMk (barFold h₀ h₁ X').toTruncated
        := by
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.families.total :=
    have := S.families.3.isCoCartesianFibration.1
    quasicategory_of_innerFibration S.families.proj
  obtain ⟨d, ⟨t⟩, ⟨t'⟩⟩ := exists_compStruct_of_homotopy H h₀ h₁ (nerve.edgeMk f.op)
  let d' := d.ofEq (barWords_vertex X) rfl
  have e : ((nerve.edgeMk f.op).map (barWords ≫ pointwiseDiagram S.monoidal hΦ)).edge =
      ((nerve.edgeMk (barOver.map f).op).map (pointwiseDiagram S.monoidal hΦ)).edge :=
    congrArg ((pointwiseDiagram S.monoidal hΦ).app (op ⦋1⦌))
      (CategoryTheory.nerveMap_app_mk₁ barOver.op f.op)
  exact ((TwoCells.nonempty_compStruct_iff _ _ d').1
    ⟨Edge.CompStruct.mk t'.simplex t'.d₂ t'.d₀ t'.d₁⟩).trans
      ((TwoCells.nonempty_compStruct_iff _ _ d').1
        ⟨Edge.CompStruct.mk t.simplex (t.d₂.trans e) t.d₀ t.d₁⟩).symm

end Bar

end Supplements

end
