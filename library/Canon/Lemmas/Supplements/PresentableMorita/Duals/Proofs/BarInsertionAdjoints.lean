import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.InsertionAdjoints

/-!
# Insertions of small words are right adjointable

The insertions of small words in the values `N, S, …, S, L` of the bar construction give right
adjointable arrows from `L` to their tensor products.

## Main results

* `Supplements.IsWordInsertion.isAdjointableArrow`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.HomotopyAction InfinityCat.Operators
open InfinityCat.DeltaN (barOver)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace Supplements

section Letters

variable {I : Fin 1 → SimplexCategory} {N : ℕ}

/-- The projection of a word to a letter lies over the projection to a point, and is inert. -/
theorem proj_letter (ω : (DeltaN.of.{1} fun _ : Fin 1 => ⦋N⦌) ⟶ DeltaN.of I) (i : Fin N)
    {ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of I}
    (h : DeltaN.cellHom (fun _ : Fin 1 => ⦋N⦌) (fun _ => i) ≫ ω = ξ) :
    NDelta.IsInertEdge ((NDelta.overProj I).app _ (nerve.edgeMk (Over.homMk (U := Over.mk ξ)
      (V := Over.mk ω) (DeltaN.cellHom (fun _ : Fin 1 => ⦋N⦌) fun _ => i) h).op).edge) ∧
    (NDelta.cut.{1} 1).app _ ((NDelta.overProj I).app _ (nerve.edgeMk (Over.homMk (U := Over.mk ξ)
      (V := Over.mk ω) (DeltaN.cellHom (fun _ : Fin 1 => ⦋N⦌) fun _ => i) h).op).edge) =
        (NFin.rho N i).edge := by
  subst h
  have he : (NDelta.overProj I).app _ (nerve.edgeMk (letterPart ω fun _ => i).op).edge =
      (NDelta.cellEdge.{1} (fun _ : Fin 1 => ⦋N⦌) fun _ => i).edge :=
    letterEdge_proj (Over.mk ω) _
  refine ⟨?_, ?_⟩
  · refine (congrArg NDelta.IsInertEdge he).mpr ?_
    exact fun k i => by fin_cases i <;> simp [NDelta.cellEdge] <;> rfl
  · refine (congrArg ((NDelta.cut.{1} 1).app _) he).trans ?_
    rw [NDelta.cut_cellEdge_edge]
    exact rho_edge_eq (by simp [DeltaN.numCells]) (by simp [DeltaN.cellEquiv_val])

end Letters

variable {S : PrLModel} {F : PresheafFunctor S.proj S.toPrL}
  {N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0}}
  {Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V}
  {hΦ : Φ ≫ S.proj = fst _ _ ≫ NDelta.overProj DeltaN.two ≫ NDelta.cut 1}

/-- The values at words of `N` do not vary. -/
theorem overMap_pointwiseDiagram
    (hN : NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ▷ Δ[1] ≫ Φ =
      fst _ _ ≫ N₀ ≫ F.functor) :
    NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ≫ pointwiseDiagram S.monoidal hΦ
      =
      N₀ ≫ F.functor ≫ pointwiseConstMap S.monoidal Δ[1] := by
  let f := NDelta.overMap.{1} (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2)
  have e₁ : (f ≫ pointwiseDiagram S.monoidal hΦ) ≫ pointwiseFun S.monoidal Δ[1] =
      (N₀ ≫ F.functor ≫ pointwiseConstMap S.monoidal Δ[1]) ≫ pointwiseFun S.monoidal Δ[1] := by
    have h₁ := congrArg (f ≫ ·) (pointwiseDiagram_fun (C := S.monoidal) hΦ)
    have h₂ := congrArg ((N₀ ≫ F.functor) ≫ ·) (pointwiseConstMap_fst S.monoidal Δ[1])
    refine (Category.assoc _ _ _).trans (h₁.trans (Eq.trans ?_ (h₂.symm.trans ?_)))
    · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
        BraidedCategory.braiding_naturality_right_assoc, hN, whiskerLeft_snd]
      refine congrArg MonoidalClosed.curry ?_
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ N₀ ≫ F.functor) (braiding_hom_fst _ _))
    · simp only [Category.assoc]
  have e₂ : (f ≫ pointwiseDiagram S.monoidal hΦ) ≫ S.families.proj =
      (N₀ ≫ F.functor ≫ pointwiseConstMap S.monoidal Δ[1]) ≫ S.families.proj := by
    have h₁ := congrArg (f ≫ ·) (pointwiseDiagram_proj (C := S.monoidal) hΦ)
    have h₂ := congrArg ((N₀ ≫ F.functor) ≫ ·) (pointwiseConstMap_proj S.monoidal Δ[1])
    refine (Category.assoc _ _ _).trans (h₁.trans (Eq.trans ?_ (h₂.symm.trans ?_)))
    · have h₃ := congrArg (fun g => lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ g ≫
      S.proj) hN
      simp only [Category.assoc, hΦ, whiskerRight_fst_assoc, lift_fst_assoc, Category.id_comp] at h₃
      exact h₃.trans (Category.assoc _ _ _).symm
    · simp only [Category.assoc]
  exact (isPullback_pointwise S.monoidal Δ[1]).hom_ext e₁ e₂

/-- Inert maps of words give coCartesian arrows of families. -/
theorem isPointwiseCoCartesian_of_inert
    (hΦ' : ∀ k, IsWordAlgebra S.proj (lift (𝟙 _) (SSet.const k) ≫ Φ))
    {e : (NDelta.over.{1} DeltaN.two) _⦋1⦌}
    (he : NDelta.IsInertEdge ((NDelta.overProj DeltaN.two).app _ e)) :
    S.IsPointwiseCoCartesian ((pointwiseDiagram S.monoidal hΦ).app _ e) := fun j => by
  have hj : pointwiseDiagram S.monoidal hΦ ≫ S.familyEnd j =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ Φ := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ SSet.evalAt S.V _)
      (pointwiseDiagram_fun (C := S.monoidal) hΦ)).trans ?_)
    rw [comp_evalAt, MonoidalClosed.uncurry_curry, ← Category.assoc]
    refine congrArg (· ≫ Φ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  exact (congrArg (IsCoCartesianEdge S.proj) (ConcreteCategory.congr_hom
    (NatTrans.congr_app hj (op ⦋1⦌)) e)).mpr ((hΦ' _).isCoCartesianEdge e he)

/-- The projection of the value at a word to the value at a letter. -/
theorem proj_wordLetter (hΦ' : ∀ k, IsWordAlgebra S.proj (lift (𝟙 _) (SSet.const k) ≫ Φ)) {N : ℕ}
    (ω : (DeltaN.of.{1} fun _ : Fin 1 => ⦋N⦌) ⟶ DeltaN.of DeltaN.two) (i : Fin N)
    {ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two} (q : Over.mk ξ ⟶ Over.mk ω)
    (hq : q.left = DeltaN.cellHom.{1} (fun _ : Fin 1 => ⦋N⦌) fun _ => i) :
    S.families.proj.app _ ((nerve.edgeMk q.op).map (pointwiseDiagram S.monoidal hΦ)).edge =
        (NFin.rho N i).edge ∧
      S.IsPointwiseCoCartesian ((nerve.edgeMk q.op).map (pointwiseDiagram S.monoidal hΦ)).edge := by
  have hw : DeltaN.cellHom (fun _ : Fin 1 => ⦋N⦌) (fun _ => i) ≫ ω = ξ := hq ▸ Over.w q
  obtain ⟨p₁, p₂⟩ := proj_letter ω i hw
  obtain rfl : q = Over.homMk (U := Over.mk ξ) (V := Over.mk ω)
    (DeltaN.cellHom (fun _ : Fin 1 => ⦋N⦌) fun _ => i) hw := Over.OverMorphism.ext hq
  exact ⟨(ConcreteCategory.congr_hom (NatTrans.congr_app
    (pointwiseDiagram_proj (C := S.monoidal) hΦ) (op ⦋1⦌)) _).trans p₂,
      isPointwiseCoCartesian_of_inert hΦ' p₁⟩

/-- **Insertions of small words are right adjointable**, followed by the tensor product. -/
theorem IsWordInsertion.isAdjointableArrow
    (hΦ' : ∀ k, IsWordAlgebra S.proj (lift (𝟙 _) (SSet.const k) ≫ Φ))
    (hN : NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ▷ Δ[1] ≫ Φ =
      fst _ _ ≫ N₀ ≫ F.functor)
    {X : DeltaN.{1} 1} {w : CatInftyTimes.{0} _⦋1⦌}
    {e : lastMember hΦ ⟶ (wordValues hΦ).obj (op (barOver.obj X))}
      (h : IsWordInsertion F N₀ hΦ X w e)
    (hq' : IsCoCartesianFibration (opFunctor.map S.objectsProj))
    {a b : ((ihom (Δ[1] : SSet.{1})).obj (underlying S.proj : SSet.{1})) _⦋0⦌} {v : Edge a b}
    {φ : Edge ((pointwiseDiagram S.monoidal hΦ).app _ (nerveEquiv.symm (op (barOver.obj X))))
      ((underlyingFamilies S.monoidal Δ[1]).app _ b)}
    (hφ : S.families.proj.app _ φ.edge = (NFin.fold ((X.shape 0).len + 2)).edge)
    (hφc : S.IsPointwiseCoCartesian φ.edge)
    {v' : Edge ((pointwiseDiagram S.monoidal hΦ).app _
      (nerveEquiv.symm (moduleWords.obj (ordinal 0))))
        ((underlyingFamilies S.monoidal Δ[1]).app _ b)}
    (hv' : v'.edge = (underlyingFamilies S.monoidal Δ[1]).app _ v.edge)
    (hv : HomotopyCategory.homMk v'.toTruncated = e ≫ HomotopyCategory.homMk φ.toTruncated) :
    IsAdjointableArrow S.objectsProj v := by
  have hD := S.families.3.isCoCartesianFibration
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.families.total :=
    have := hD.1
    quasicategory_of_innerFibration S.families.proj
  have : Quasicategory CatInftyTimes.{0} :=
    have := (inferInstance : InfinityCat.IsSymmetricMonoidal
      CatInftyTimes.proj.{0}).isCoCartesianFibration.1
    quasicategory_of_innerFibration CatInftyTimes.proj
  let Ψ := pointwiseDiagram S.monoidal hΦ
  let G := F.functor ≫ pointwiseConstMap S.monoidal Δ[1]
  let m := (X.shape 0).len
  have hG {j : SimplexCategoryᵒᵖ} (z : (NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌)).obj j) :
      Ψ.app j ((NDelta.overMap fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2).app j z) =
        G.app j (N₀.app j z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (overMap_pointwiseDiagram hN) j) z
  have proj (i : Fin (m + 2)) {ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two}
      (q : Over.mk ξ ⟶ barOver.obj X)
      (hq : q.left = DeltaN.cellHom.{1} (fun _ : Fin 1 => ⦋m + 2⦌) fun _ => i) :=
    proj_wordLetter (hΦ := hΦ) hΦ' (barOver.obj X).hom i q hq
  -- the small word
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq (E := S.families.total) e
  obtain ⟨o, v₁, u, hv₁, hu⟩ := h.exists_comp_first
  obtain rfl : G.app _ (CatInftyTimes.{0}.δ 1 w) = o :=
    (δ_naturality_apply G 1 w).trans ((congrArg _ hv₁.symm).trans v₁.src_eq)
  obtain ⟨u', hu'⟩ := TwoCells.exists_homMk_eq (E := S.families.total) u
  let w₀ : Edge (CatInftyTimes.{0}.δ 1 w) (N₀.app _ (nerveEquiv.symm (op (firstWords.obj X)))) :=
    Edge.mk w rfl h.target
  have last := proj (Fin.last (m + 1)) (lastPart X) rfl
  refine PrLModel.isAdjointableArrow_of_edge F hq' (e := e') (φ := φ) hv'
    (hv.trans (congrArg (· ≫ _) he'.symm)) hφ hφc
    (l := (nerve.edgeMk (lastPart X).op).map Ψ) last.1 last.2 (by rw [he']; exact h.comp_last)
    h.source (u := u') fun k => ?_
  -- its letters
  let c := letterPart (firstWords.obj X).hom fun _ => k
  let q := toTwo.map c ≫ firstPart.app X
  have hq : q.left = DeltaN.cellHom.{1} (fun _ : Fin 1 => ⦋m + 2⦌) fun _ => k.castSucc :=
    funext fun j => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
      fin_cases x
      · exact Fin.succAbove_last_apply _
      · exact (Fin.succAbove_last_apply _).trans (Fin.succ_castSucc k).symm))
  obtain ⟨p₁, p₂⟩ := proj k.castSucc q hq
  let W := Over.mk (DeltaN.cellHom (fun _ : Fin 1 => ⦋m + 1⦌) (fun _ => k) ≫ (firstWords.obj X).hom)
  let ν : Edge (N₀.app _ (nerveEquiv.symm (op (firstWords.obj X))))
    (N₀.app _ (nerveEquiv.symm (op W))) := (nerve.edgeMk c.op).map N₀
  obtain ⟨x, hx⟩ := TwoCells.exists_homMk_eq (E := CatInftyTimes.{0})
    (HomotopyCategory.homMk w₀.toTruncated ≫
    HomotopyCategory.homMk ν.toTruncated)
  obtain ⟨tx⟩ := (TwoCells.nonempty_compStruct_iff w₀ ν x).2 hx.symm
  have hW : Ψ.app (op ⦋0⦌) (nerveEquiv.symm (op (toTwo.obj W))) =
      G.app (op ⦋0⦌) (N₀.app (op ⦋0⦌) (nerveEquiv.symm (op W))) :=
    (congrArg (Ψ.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans
      (hG (j := op ⦋0⦌) (nerveEquiv.symm (op W)))
  let p₀ := (nerve.edgeMk q.op).map Ψ
  let y₀ := (nerve.edgeMk (toTwo.map c).op).map Ψ
  have hy₀ : G.app _ ν.edge = y₀.edge := (hG (nerve.edgeMk c.op).edge).symm.trans
    (congrArg (Ψ.app _) (CategoryTheory.nerveMap_app_mk₁ toTwo.op c.op))
  let x₀ : Edge (G.app _ (CatInftyTimes.{0}.δ 1 w)) (Ψ.app _ (nerveEquiv.symm (op (toTwo.obj W))))
    :=
    Edge.mk (G.app _ x.edge) (x.map G).src_eq ((x.map G).tgt_eq.trans hW.symm)
  have tG := tx.map G
  have t₀ : Edge.CompStruct v₁ y₀ x₀ := Edge.CompStruct.mk tG.simplex (tG.d₂.trans hv₁.symm)
    (tG.d₀.trans hy₀) tG.d₁
  have hp₀ : HomotopyCategory.homMk p₀.toTruncated =
      (wordValues hΦ).map (firstPart.app X).op ≫ HomotopyCategory.homMk y₀.toTruncated :=
    (wordValues hΦ).map_comp (firstPart.app X).op (toTwo.map c).op
  obtain ⟨g₀, hg₀⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk e'.toTruncated ≫
    HomotopyCategory.homMk p₀.toTruncated)
  obtain ⟨a₀⟩ := (TwoCells.nonempty_compStruct_iff e' p₀ g₀).2 hg₀.symm
  obtain ⟨b₀⟩ := (TwoCells.nonempty_compStruct_iff u' x₀ g₀).2 (by
    rw [hg₀, hp₀, he', ← (TwoCells.nonempty_compStruct_iff v₁ y₀ x₀).1 ⟨t₀⟩, hu']
    exact (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ HomotopyCategory.homMk y₀.toTruncated) hu.symm).trans (Category.assoc _ _ _)))
  have hGp {j : SimplexCategoryᵒᵖ} (z : CatInftyTimes.{0}.obj j) :
      S.families.proj.app j (G.app j z) = CatInftyTimes.proj.app j z :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pointwiseConstMap_proj S.monoidal Δ[1]) j)
      (F.functor.app j z)).trans (ConcreteCategory.congr_hom (NatTrans.congr_app F.functor_proj j)
        z)
  exact ⟨{
    letter := N₀.app _ (nerveEquiv.symm (op W))
    proj_letter := by
      rw [← hGp, ← hW, ← p₀.tgt_eq, δ_naturality_apply]
      exact (congrArg (NFin.{1}.δ 0) p₁).trans (NFin.rho (m + 2) k.castSucc).tgt_eq
    object := x
    projection := p₀.ofEq rfl hW
    proj_projection := p₁
    isPointwiseCoCartesian := p₂
    comp_eq := ((TwoCells.nonempty_compStruct_iff _ _ (g₀.ofEq rfl hW)).1
      ⟨Edge.CompStruct.mk a₀.simplex a₀.d₂ a₀.d₀ a₀.d₁⟩).trans
        ((TwoCells.nonempty_compStruct_iff _ _ (g₀.ofEq rfl hW)).1
          ⟨Edge.CompStruct.mk b₀.simplex b₀.d₂ b₀.d₀ b₀.d₁⟩).symm }⟩

end Supplements

end
