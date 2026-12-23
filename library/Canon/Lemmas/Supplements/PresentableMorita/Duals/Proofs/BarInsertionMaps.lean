import Canon.Lemmas.Supplements.PresentableMorita.Duals.BarInsertions

/-!
# Insertions of small words and the maps of the bar construction

Faces and degeneracies of the bar construction take insertions of small words to insertions.  Only
the last face moves a letter to the last member, on which it acts.

## Main results

* `Supplements.exists_wordInsertion`
* `Supplements.IsWordInsertion.exists_comp`
* `Supplements.IsWordInsertion.exists_comp_of_last`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.HomotopyAction InfinityCat.Operators
open InfinityCat.DeltaN (barOver)
open SSet.Truncated (HomotopyCategory)

universe u

noncomputable section

namespace InfinityCat.Operators

variable {I : Fin 1 → SimplexCategory} {k : ℕ} (D : SymmetricMonoidalInfinityCategory.{u})
  {Ψ : NDelta.over.{u} I ⟶ D.total}

/-- The two parts of a word, written in any way. -/
theorem isSplit_word_of_eq (hΨ : Ψ ≫ D.proj = NDelta.overProj I ≫ NDelta.cut 1)
    (hi : ∀ e : (NDelta.over.{u} I) _⦋1⦌, NDelta.IsInertEdge ((NDelta.overProj I).app _ e) →
      IsCoCartesianEdge D.proj (Ψ.app _ e))
    {ω : (DeltaN.of.{u} fun _ : Fin 1 => ⦋k + 1⦌) ⟶ DeltaN.of I}
    {ω₁ : (DeltaN.of.{u} fun _ : Fin 1 => ⦋k⦌) ⟶ DeltaN.of I}
    {ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of I}
    (h₁ : (fun _ => SimplexCategory.δ (Fin.last (k + 1)) :
      (DeltaN.of.{u} fun _ : Fin 1 => ⦋k⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋k + 1⦌) ≫ ω = ω₁)
    (h₂ : DeltaN.cellHom (fun _ : Fin 1 => ⦋k + 1⦌) (fun _ => Fin.last k) ≫ ω = ξ) :
    IsSplit (homotopyIndex D.proj)
      ((nerveHoFunctor Ψ).map (Over.homMk (U := Over.mk ω₁) (V := Over.mk ω) _ h₁).op)
      ((nerveHoFunctor Ψ).map (Over.homMk (U := Over.mk ξ) (V := Over.mk ω) _ h₂).op) := by
  subst h₁ h₂
  exact isSplit_word D hΨ hi ω

end InfinityCat.Operators

namespace Supplements

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL)
  {N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0}}
  {Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V}
  (hΦ : Φ ≫ S.proj = fst _ _ ≫ NDelta.overProj DeltaN.two ≫ NDelta.cut 1)
  (hΦ' : ∀ k, IsWordAlgebra S.proj (lift (𝟙 _) (SSet.const k) ≫ Φ))
  (hN : NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ▷ Δ[1] ≫ Φ =
    fst _ _ ≫ N₀ ≫ F.functor)

include hΦ' in
/-- **The values of the bar construction** consist of the first members and the last one. -/
theorem isSplit_barOver (X : DeltaN.{1} 1) : IsSplit (homotopyIndex S.families.proj)
    ((wordValues hΦ).map (firstPart.app X).op) ((wordValues hΦ).map (lastPart X).op) :=
  isSplit_word_of_eq S.families (pointwiseDiagram_proj hΦ)
    (fun e he => isCoCartesianEdge_pointwiseDiagram hΦ fun k =>
      (congrArg (fun x => IsCoCartesianEdge S.proj (Φ.app (op ⦋1⦌) (e, x)))
        (const_app_one (A := NDelta.over.{1} DeltaN.two) k e)).mp ((hΦ' k).isCoCartesianEdge e he))
    (Over.w (firstPart.app X)) (Over.w (lastPart X))

include hN in
/-- The values at the words `(0, 1, …, 1)` are constant families of presheaves. -/
theorem overMap_comp_pointwiseDiagram :
    NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ≫
      pointwiseDiagram S.monoidal hΦ = N₀ ≫ F.functor ≫ pointwiseConstMap S.monoidal Δ[1] := by
  have h : NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ≫
      MonoidalClosed.curry ((β_ (Δ[1] : SSet.{1}) _).hom ≫ Φ) =
        (N₀ ≫ F.functor) ≫ MonoidalClosed.curry (snd (Δ[1] : SSet.{1}) S.V) := by
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      BraidedCategory.braiding_naturality_right_assoc, hN, whiskerLeft_snd, braiding_hom_fst_assoc]
  refine (isPullback_pointwise S.monoidal Δ[1]).hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwiseDiagram_fun hΦ)).trans
      (h.trans ?_))
    exact congrArg (fun f => N₀ ≫ F.functor ≫ f) (pointwiseConstMap_fst S.monoidal Δ[1]).symm
  · have h' := congrArg (fun f => lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ f ≫
      S.proj) hN
    simp only [Category.assoc, hΦ, whiskerRight_fst_assoc, lift_fst_assoc, Category.id_comp] at h'
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwiseDiagram_proj hΦ)).trans ?_)
    exact h'.trans (congrArg (fun f => N₀ ≫ F.functor ≫ f)
      (pointwiseConstMap_proj S.monoidal Δ[1])).symm

/-- A vertex of the words `(0, 1, …, 1)`. -/
abbrev firstVertex (X : DeltaN.{1} 1) : (NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌)) _⦋0⦌ :=
  nerveEquiv.symm (op (firstWords.obj X))

include hN in
/-- The values of the family at the first letters. -/
theorem pointwiseDiagram_firstVertex (X : DeltaN.{1} 1) :
    (F.functor ≫ pointwiseConstMap S.monoidal Δ[1]).app _ (N₀.app (op ⦋0⦌) (firstVertex X)) =
      (pointwiseDiagram S.monoidal hΦ).app (op ⦋0⦌)
        (nerveEquiv.symm (op (toTwo.obj (firstWords.obj X)))) := by
  refine (congrArg (fun f => f.app (op ⦋0⦌) (firstVertex X))
    (overMap_comp_pointwiseDiagram F hΦ hN)).symm.trans
      (congrArg ((pointwiseDiagram S.monoidal hΦ).app (op ⦋0⦌)) ?_)
  exact ComposableArrows.ext₀ rfl

include hN in
/-- The values of the family at the maps of the first letters. -/
theorem pointwiseDiagram_firstEdge {A B : (Over (DeltaN.of.{1} fun _ : Fin 1 => ⦋1⦌))}
    (g : A ⟶ B) : (F.functor ≫ pointwiseConstMap S.monoidal Δ[1]).app _
        (N₀.app (op ⦋1⦌) (nerve.edgeMk g.op).edge) =
      (pointwiseDiagram S.monoidal hΦ).app (op ⦋1⦌) (nerve.edgeMk (toTwo.map g).op).edge := by
  refine (congrArg (fun f => f.app (op ⦋1⦌) (nerve.edgeMk g.op).edge)
    (overMap_comp_pointwiseDiagram F hΦ hN)).symm.trans
      (congrArg ((pointwiseDiagram S.monoidal hΦ).app (op ⦋1⦌)) ?_)
  exact CategoryTheory.nerveMap_app_mk₁ _ g.op

/-- Edges of an infinity-category have composites. -/
theorem exists_composite {X : SSet.{1}} [Quasicategory X] {x y z : X _⦋0⦌} (e : Edge x y)
    (f : Edge y z) : ∃ T : X _⦋2⦌, X.δ 2 T = e.edge ∧ X.δ 0 T = f.edge := by
  obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk f.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e f k).2 hk.symm
  exact ⟨s.simplex, s.d₂, s.d₀⟩

/-- A small word is moved along a map of the first letters. -/
theorem exists_comp_smallWord {A B : Over (DeltaN.of.{1} fun _ : Fin 1 => ⦋1⦌)} (g : A ⟶ B)
    {w : CatInftyTimes.{0} _⦋1⦌}
    (hw : CatInftyTimes.{0}.δ 0 w = N₀.app (op ⦋0⦌) (nerveEquiv.symm (op B))) :
    ∃ T : CatInftyTimes.{0} _⦋2⦌, CatInftyTimes.{0}.δ 2 T = w ∧
      CatInftyTimes.{0}.δ 0 T = N₀.app (op ⦋1⦌) (nerve.edgeMk g.op).edge :=
  have : Quasicategory CatInftyTimes.{0} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{0}))
  exists_composite (Edge.mk w rfl hw) ((nerve.edgeMk g.op).map N₀)

include hN in
/-- The class of a small word, moved along a map of the first letters. -/
theorem exists_smallEdge {A B : Over (DeltaN.of.{1} fun _ : Fin 1 => ⦋1⦌)} (g : A ⟶ B)
    {T : CatInftyTimes.{0} _⦋2⦌}
    (hT : CatInftyTimes.{0}.δ 0 T = N₀.app (op ⦋1⦌) (nerve.edgeMk g.op).edge)
    {o : S.families.total _⦋0⦌}
    {v : Edge o (wordObject hΦ (op (toTwo.obj B)))}
    (hv : v.edge =
      (F.functor ≫ pointwiseConstMap S.monoidal Δ[1]).app _ (CatInftyTimes.{0}.δ 2 T)) :
    ∃ v' : Edge o (wordObject hΦ (op (toTwo.obj A))),
      v'.edge = (F.functor ≫ pointwiseConstMap S.monoidal Δ[1]).app _ (CatInftyTimes.{0}.δ 1 T) ∧
        HomotopyCategory.homMk v.toTruncated ≫ (wordValues hΦ).map (toTwo.map g).op =
          HomotopyCategory.homMk v'.toTruncated := by
  let G := F.functor ≫ pointwiseConstMap S.monoidal Δ[1]
  let e := (nerve.edgeMk (toTwo.map g).op).map (pointwiseDiagram S.monoidal hΦ)
  have h₀ : S.families.total.δ 0 (G.app _ T) = e.edge :=
    (δ_naturality_apply G 0 T).symm.trans ((congrArg (G.app (op ⦋1⦌)) hT).trans
      (pointwiseDiagram_firstEdge F hΦ hN g))
  have h₂ : S.families.total.δ 2 (G.app _ T) = v.edge :=
    (δ_naturality_apply G 2 T).symm.trans hv.symm
  let v' : Edge o (wordObject hΦ (op (toTwo.obj A))) :=
    Edge.mk (S.families.total.δ 1 (G.app _ T))
      ((SSet.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl _).symm.trans
        ((congrArg _ h₂).trans v.src_eq))
      ((SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) _).symm.trans ((congrArg _ h₀).trans e.tgt_eq))
  exact ⟨v', (δ_naturality_apply G 1 T).symm, (TwoCells.nonempty_compStruct_iff v e v').1
    ⟨Edge.CompStruct.mk (G.app _ T) h₂ h₀ rfl⟩⟩

/-- A constant family of empty families lies over the pointed set without points. -/
theorem homotopyIndex_obj_source {w : CatInftyTimes.{0} _⦋1⦌}
    (hw : CatInftyTimes.proj.app _ (CatInftyTimes.{0}.δ 1 w) = NFin.pt 0)
    {o p : S.families.total _⦋0⦌} {v : Edge o p}
    (hv : v.edge = (F.functor ≫ pointwiseConstMap S.monoidal Δ[1]).app _ w) :
    (homotopyIndex S.families.proj).obj (HomotopyCategory.mk o) = FinPtd.of 0 := by
  refine (mem_fibre_iff S.families o).1 ((vertex_mem_fibre_iff _ _ _).2 ?_)
  have e₁ : o = (F.functor ≫ pointwiseConstMap S.monoidal Δ[1]).app _ (CatInftyTimes.{0}.δ 1 w) :=
    v.src_eq.symm.trans ((congrArg _ hv).trans (δ_naturality_apply _ 1 w).symm)
  have e₂ : (F.functor ≫ pointwiseConstMap S.monoidal Δ[1]) ≫ S.families.proj =
      CatInftyTimes.proj := by
    rw [Category.assoc]
    exact (congrArg (F.functor ≫ ·) (pointwiseConstMap_proj S.monoidal Δ[1])).trans F.functor_proj
  rw [e₁]
  exact (congrArg (fun f => f.app (op ⦋0⦌) (CatInftyTimes.{0}.δ 1 w)) e₂).trans hw

include hΦ' hN in
/-- **Small words have insertions.** -/
theorem exists_wordInsertion (X : DeltaN.{1} 1) {w : CatInftyTimes.{0} _⦋1⦌}
    (hs : CatInftyTimes.proj.app _ (CatInftyTimes.{0}.δ 1 w) = NFin.pt 0)
    (ht : CatInftyTimes.{0}.δ 0 w =
      N₀.app (op ⦋0⦌) (nerveEquiv.symm (op (firstWords.obj X)))) :
    ∃ e, IsWordInsertion F N₀ hΦ X w e := by
  let G := F.functor ≫ pointwiseConstMap S.monoidal Δ[1]
  let v : Edge (G.app _ (CatInftyTimes.{0}.δ 1 w))
      (wordObject hΦ (op (toTwo.obj (firstWords.obj X)))) :=
    Edge.mk (G.app _ w) (δ_naturality_apply G 1 w).symm ((δ_naturality_apply G 0 w).symm.trans
      ((congrArg (G.app (op ⦋0⦌)) ht).trans (pointwiseDiagram_firstVertex F hΦ hN X)))
  have ho := homotopyIndex_obj_source F hs (v := v) rfl
  obtain ⟨u, -, -⟩ := (isOperatorCategory_homotopyIndex S.families).existsUnique_components
    (x := fun i : Fin 0 => i.elim0) (fun i => i.elim0) ho (fun i => i.elim0) (lastMember hΦ)
    (fun _ => none) (fun i => i.elim0) fun i => i.elim0
  obtain ⟨e, h₁, h₂⟩ := (isSplit_barOver hΦ hΦ' X).exists_insertion ho u
    (HomotopyCategory.homMk v.toTruncated)
  exact ⟨e, hs, ht, h₁, _, v, u, rfl, h₂⟩

include hΦ' hN in
/-- **The maps of the bar construction** take insertions of small words to insertions, up to the
action on the last member. -/
theorem IsWordInsertion.exists_comp {X Y : DeltaN.{1} 1} {w : CatInftyTimes.{0} _⦋1⦌}
    {e : lastMember hΦ ⟶ (wordValues hΦ).obj (op (barOver.obj Y))}
    (he : IsWordInsertion F N₀ hΦ Y w e) (f : X ⟶ Y) :
    ∃ (w' : CatInftyTimes.{0} _⦋1⦌)
      (e' : lastMember hΦ ⟶ (wordValues hΦ).obj (op (barOver.obj X))),
      IsWordInsertion F N₀ hΦ X w' e' ∧ e ≫ (wordValues hΦ).map (barOver.map f).op =
        (e ≫ (wordValues hΦ).map (barOver.map f).op ≫ (wordValues hΦ).map (lastPart X).op) ≫
          e' := by
  obtain ⟨hs, ht, -, o, v, u, hv, hr⟩ := he
  obtain ⟨T, hT₂, hT₀⟩ := exists_comp_smallWord (firstWords.map f) ht
  obtain ⟨v', hv', hvv'⟩ := exists_smallEdge F hΦ hN (firstWords.map f) hT₀ (hT₂.symm ▸ hv)
  have ho := homotopyIndex_obj_source F hs hv
  have h := isSplit_barOver hΦ hΦ' X
  obtain ⟨e', h₁, h₂⟩ := h.exists_insertion ho u (HomotopyCategory.homMk v'.toTruncated)
  refine ⟨CatInftyTimes.{0}.δ 1 T, e', ⟨?_, ?_, h₁, o, v', u, hv', h₂⟩, ?_⟩
  · rw [← hs, ← hT₂]
    exact congrArg _ (SSet.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl T).symm
  · refine (SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) T).symm.trans ((congrArg _ hT₀).trans ?_)
    exact ((nerve.edgeMk (firstWords.map f).op).map N₀).tgt_eq
  · refine h.insertion_comp (isOperatorCategory_homotopyIndex S.families) ho
      (ρ := (wordValues hΦ).map (toTwo.map (firstWords.map f)).op) ?_ hr h₁ (h₂.trans ?_)
    · rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
      exact congrArg (fun g => (wordValues hΦ).map (Quiver.Hom.op g)) (firstPart.naturality f).symm
    · exact congrArg (u ≫ ·) hvv'.symm

include hΦ' hN in
/-- **Maps that keep the last vertex** take insertions of small words to insertions. -/
theorem IsWordInsertion.exists_comp_of_last {X Y : DeltaN.{1} 1} {w : CatInftyTimes.{0} _⦋1⦌}
    {e : lastMember hΦ ⟶ (wordValues hΦ).obj (op (barOver.obj Y))}
    (he : IsWordInsertion F N₀ hΦ Y w e) (f : X ⟶ Y)
    (hf : (f 0).toOrderHom (Fin.last _) = Fin.last _) : ∃ w',
      IsWordInsertion F N₀ hΦ X w' (e ≫ (wordValues hΦ).map (barOver.map f).op) := by
  obtain ⟨w', e', he', h⟩ := he.exists_comp F hΦ hΦ' hN f
  have h₁ : e ≫ (wordValues hΦ).map (barOver.map f).op ≫ (wordValues hΦ).map (lastPart X).op =
      𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, lastPart_comp f hf, he.comp_last]
  rw [h₁, Category.id_comp] at h
  exact ⟨w', h ▸ he'⟩

end Supplements

end
