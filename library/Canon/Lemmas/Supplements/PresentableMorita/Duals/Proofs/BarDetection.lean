import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.BarArrows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.WordDetection

/-!
# Insertions of small words detect Cartesian arrows in the bar construction

An arrow between objects of a value of the bar construction is Cartesian if its restrictions along
  all
insertions of small words are.  So an arrow of the bar construction is right adjointable if it takes
insertions to such insertions, up to right adjointable actions on the last member.

## Main results

* `Supplements.isCartesianEdge_of_arrows`
* `Supplements.isAdjointableArrow_bar`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.HomotopyAction InfinityCat.Operators
open InfinityCat.DeltaN (barOver)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace Supplements

variable {S : PrLModel} {F : PresheafFunctor S.proj S.toPrL}
  {N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0}}
  {Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V}
  {hΦ : Φ ≫ S.proj = fst _ _ ≫ NDelta.overProj DeltaN.two ≫ NDelta.cut 1}
  (hΦ' : ∀ k, IsWordAlgebra S.proj (lift (𝟙 _) (SSet.const k) ≫ Φ))
  (hN : NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ▷ Δ[1] ≫ Φ =
    fst _ _ ≫ N₀ ≫ F.functor)

/-- The arrow of pointed finite sets that forgets the last point, by its components. -/
theorem eq_none_iff_of_comp_rho {n : ℕ} {ρ : FinPtd.of.{1} (n + 1) ⟶ FinPtd.of n}
    (h : ∀ k : Fin n, ρ ≫ FinPtd.rho n k = FinPtd.rho (n + 1) k.castSucc) (i : Fin (n + 1)) :
    ρ i = none ↔ i = Fin.last n := by
  have h' (k : Fin n) (i : Fin (n + 1)) : (ρ i).bind (FinPtd.rho.{1} n k) =
      FinPtd.rho.{1} (n + 1) k.castSucc i := congrFun (h k) i
  constructor
  · intro hi
    induction i using Fin.lastCases with
    | last => rfl
    | cast k =>
      have := h' k k.castSucc
      rw [hi] at this
      exact absurd (this.trans (if_pos rfl)) (Option.some_ne_none _).symm
  · rintro rfl
    rcases hl : ρ (Fin.last n) with _ | j
    · rfl
    · have := h' j (Fin.last n)
      rw [hl] at this
      exact absurd ((if_pos rfl).symm.trans (this.trans (if_neg (Fin.castSucc_lt_last j).ne')))
        (Option.some_ne_none _)

include hΦ' in
/-- The projection of the value at a word to its first letters. -/
theorem exists_proj_firstPart (X : DeltaN.{1} 1) :
    ∃ ρ : FinPtd.of.{1} ((X.shape 0).len + 2) ⟶ FinPtd.of ((X.shape 0).len + 1),
      (∀ i, ρ i = none ↔ i = Fin.last _) ∧ S.families.proj.app _ ((nerve.edgeMk
        (firstPart.app X).op).map (pointwiseDiagram S.monoidal hΦ)).edge = (nerve.edgeMk ρ).edge ∧
          S.IsPointwiseCoCartesian ((nerve.edgeMk (firstPart.app X).op).map
            (pointwiseDiagram S.monoidal hΦ)).edge := by
  let Ψ := pointwiseDiagram S.monoidal hΦ
  let m := (X.shape 0).len
  let R := ((nerve.edgeMk (firstPart.app X).op).map Ψ).map S.families.proj
  have pt {N : ℕ} (ω : (DeltaN.of.{1} fun _ : Fin 1 => ⦋N⦌) ⟶ DeltaN.of DeltaN.two) :
      S.families.proj.app _ (wordObject hΦ (op (Over.mk ω))) = NFin.pt N :=
    (vertex_mem_fibre_iff _ _ _).1 ((mem_fibre_iff S.families _).2
      (homotopyIndex_obj_word (k := N) S.families (pointwiseDiagram_proj hΦ) ω))
  let R' : Edge (NFin.pt.{1} (m + 2)) (NFin.pt (m + 1)) := R.ofEq (pt (barOver.obj X).hom)
    (pt (toTwo.obj (firstWords.obj X)).hom)
  let ρ : FinPtd.of.{1} (m + 2) ⟶ FinPtd.of (m + 1) := nerve.homEquiv R'
  have hρ : R' = nerve.edgeMk ρ := (nerve.homEquiv.symm_apply_apply R').symm
  refine ⟨ρ, eq_none_iff_of_comp_rho fun k => ?_, congrArg Edge.edge hρ,
    isPointwiseCoCartesian_of_inert hΦ' ?_⟩
  · let c := letterPart (toTwo.obj (firstWords.obj X)).hom fun _ => k
    let q := c ≫ firstPart.app X
    have hq : q.left = DeltaN.cellHom.{1} (fun _ : Fin 1 => ⦋m + 2⦌) fun _ => k.castSucc :=
      funext fun j => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
        fin_cases x
        · exact Fin.succAbove_last_apply _
        · exact (Fin.succAbove_last_apply _).trans (Fin.succ_castSucc k).symm))
    have p₁ := (proj_wordLetter (hΦ := hΦ) hΦ' (barOver.obj X).hom k.castSucc q hq).1
    have p₂ := (proj_wordLetter (hΦ := hΦ) hΦ' (toTwo.obj (firstWords.obj X)).hom k c rfl).1
    have s : Edge.CompStruct (nerve.edgeMk (firstPart.app X).op) (nerve.edgeMk c.op)
      (nerve.edgeMk q.op) := ((nerve.nonempty_compStruct_iff _ _ _).2 rfl).some
    have t := (s.map Ψ).map S.families.proj
    exact (nerve.nonempty_compStruct_iff ρ (FinPtd.rho (m + 1) k) (FinPtd.rho (m + 2) k.castSucc)).1
      ⟨Edge.CompStruct.mk t.simplex (t.d₂.trans (congrArg Edge.edge hρ)) (t.d₀.trans p₂)
        (t.d₁.trans p₁)⟩
  · intro _ i
    have h (i : Fin (m + 2)) :
        ((SimplexCategory.δ (Fin.last (m + 2))).toOrderHom i : ℕ) = i :=
      congrArg Fin.val (Fin.succAbove_last_apply i)
    exact (h i).trans ((Nat.zero_add _).symm.trans (congrArg (· + (i : ℕ)) (h 0).symm))

section Bar

variable {Y : NDelta.{1} 1 ⟶ (ihom (Δ[1] : SSet.{1})).obj (underlying S.proj : SSet.{1})}
  {H : NDelta.{1} 1 ⊗ Δ[1] ⟶ S.families.total}
  (h₀ : ι₀ ≫ H = barWords ≫ pointwiseDiagram S.monoidal hΦ)
  (h₁ : ι₁ ≫ H = Y ≫ underlyingFamilies S.monoidal Δ[1])
  (hH : ∀ x, (∃ m, S.families.proj.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) =
    (NFin.fold m).edge) ∧
      S.IsPointwiseCoCartesian (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
  {a : ((ihom (Δ[1] : SSet.{1})).obj (underlying S.proj : SSet.{1})) _⦋0⦌}
  (ha : (underlyingFamilies S.monoidal Δ[1]).app _ a = wordObject hΦ (moduleWords.obj (ordinal 0)))

/-- The end `1` of a family of single objects. -/
theorem familyEnd_underlyingFamilies {m : SimplexCategoryᵒᵖ}
    (z : ((ihom (Δ[1] : SSet.{1})).obj (underlying S.proj : SSet.{1})).obj m) :
    (S.familyEnd 1).app m ((underlyingFamilies S.monoidal Δ[1]).app m z) =
      ((SSet.evalAt (K := Δ[1]) (underlying S.proj : SSet.{1}) (stdSimplex.obj₀Equiv.symm 1)).app m
        z).1 := by
  have h := congrArg (underlyingFamilies S.monoidal Δ[1] ≫ ·)
    (pointwiseFun_comp_evalAt S.monoidal Δ[1] (stdSimplex.obj₀Equiv.symm 1))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (h.trans (underlyingFamilies_comp_evalMap S.monoidal Δ[1] _)) m) z

include hΦ' hN hH ha in
/-- **Insertions of small words detect Cartesian arrows.** -/
theorem isCartesianEdge_of_arrows {X : DeltaN.{1} 1}
    {v : Edge (CoherentNerve.vertexOf CatFamily.empty.{0})
      (N₀.app (op ⦋0⦌) (nerveEquiv.symm (op (firstWords.obj X)))) →
        Edge a (Y.app _ (nerveEquiv.symm (op X)))}
    (hv : ∀ i, ∃ (e : lastMember hΦ ⟶ (wordValues hΦ).obj (op (barOver.obj X)))
      (v' : Edge (wordObject hΦ (moduleWords.obj (ordinal 0)))
        ((underlyingFamilies S.monoidal Δ[1]).app _ (Y.app _ (nerveEquiv.symm (op X))))),
      IsWordInsertion F N₀ hΦ X i.edge e ∧
        v'.edge = (underlyingFamilies S.monoidal Δ[1]).app _ (v i).edge ∧
          HomotopyCategory.homMk v'.toTruncated =
            e ≫ HomotopyCategory.homMk (barFold h₀ h₁ X).toTruncated)
    {g : S.objects _⦋1⦌} (hg : S.objectsProj.app _ (S.objects.δ 1 g) =
      (SSet.evalAt (K := Δ[1]) (underlying S.proj : SSet.{1}) (stdSimplex.obj₀Equiv.symm 1)).app
        (op ⦋0⦌)
        (Y.app (op ⦋0⦌) (nerveEquiv.symm (op X))))
    (h : ∀ i, ∃ t : S.objects _⦋2⦌, S.objects.δ 0 t = g ∧ S.objectsProj.app _ (S.objects.δ 2 t) =
      (SSet.evalAt (K := Δ[1]) (underlying S.proj : SSet.{1}) (stdSimplex.obj₀Equiv.symm 1)).app _
        (v i).edge ∧
        SSet.IsCartesianEdge S.objectsProj (S.objects.δ 2 t) ∧
          SSet.IsCartesianEdge S.objectsProj (S.objects.δ 1 t)) :
    SSet.IsCartesianEdge S.objectsProj g := by
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.families.total :=
    have := S.families.3.isCoCartesianFibration.1
    quasicategory_of_innerFibration S.families.proj
  let Ψ := pointwiseDiagram S.monoidal hΦ
  let E := S.familyEnd 1
  let ev := SSet.evalAt (K := Δ[1]) (underlying S.proj : SSet.{1}) (stdSimplex.obj₀Equiv.symm 1)
  obtain ⟨ρ, hρ, hr, hrc⟩ := exists_proj_firstPart (hΦ := hΦ) hΦ' X
  obtain ⟨hl, hlc⟩ := proj_wordLetter (hΦ := hΦ) hΦ' (barOver.obj X).hom (Fin.last _) (lastPart X)
    rfl
  have eL : E.app _ (wordObject hΦ (moduleWords.obj (ordinal 0))) = (ev.app _ a).1 :=
    (congrArg (E.app _) ha.symm).trans (familyEnd_underlyingFamilies a)
  have eN : E.app _ (wordObject hΦ (op (toTwo.obj (firstWords.obj X)))) =
      F.functor.app _ (N₀.app (op ⦋0⦌) (nerveEquiv.symm (op (firstWords.obj X)))) :=
    (congrArg (E.app _) (pointwiseDiagram_firstVertex F hΦ hN X).symm).trans
      (PrLModel.familyEnd_constMap 1 _)
  let r₀ := (nerve.edgeMk (firstPart.app X).op).map Ψ
  let l₀ := (nerve.edgeMk (lastPart X).op).map Ψ
  let φ₀ := barFold h₀ h₁ X
  refine PrLModel.isCartesianEdge_of_wordInsertions F hρ (r := (r₀.map E).ofEq rfl eN)
    (l := (l₀.map E).ofEq rfl eL) (φ := (φ₀.map E).ofEq rfl (familyEnd_underlyingFamilies _))
    ⟨(PrLModel.proj_familyEnd 1 _).trans hr, hrc 1⟩ ⟨(PrLModel.proj_familyEnd 1 _).trans hl, hlc 1⟩
    ⟨(PrLModel.proj_familyEnd 1 _).trans (barFold_proj h₀ h₁ hH X), (hH _).2 1⟩
    (i := fun i => (v i).map ev) (fun i => ?_) hg h
  obtain ⟨e, v', he, hv', hve⟩ := hv i
  obtain ⟨o, v₁, u, hv₁, hu⟩ := he.exists_comp_first
  let G := F.functor ≫ pointwiseConstMap S.monoidal Δ[1]
  obtain rfl : G.app _ (CoherentNerve.vertexOf CatFamily.empty) = o :=
    (i.map G).src_eq.symm.trans ((congrArg _ hv₁.symm).trans v₁.src_eq)
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq (E := S.families.total) e
  obtain ⟨u', hu'⟩ := TwoCells.exists_homMk_eq (E := S.families.total) u
  obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk e'.toTruncated ≫
    HomotopyCategory.homMk r₀.toTruncated)
  obtain ⟨s₁⟩ := (TwoCells.nonempty_compStruct_iff e' l₀ (Edge.id _)).2
    ((congrArg (· ≫ _) he').trans (he.comp_last.trans (HomotopyCategory.homMk_id _).symm))
  obtain ⟨s₂⟩ := (TwoCells.nonempty_compStruct_iff e' r₀ k).2 hk.symm
  obtain ⟨s₃⟩ := (TwoCells.nonempty_compStruct_iff u' v₁ k).2
    ((congrArg (· ≫ _) hu').trans (hu.symm.trans ((congrArg (· ≫ _) he'.symm).trans hk.symm)))
  obtain ⟨s₄⟩ := (TwoCells.nonempty_compStruct_iff e' φ₀ v').2
    ((congrArg (· ≫ _) he').trans hve.symm)
  have t₁ := s₁.map E
  have t₂ := s₂.map E
  have t₃ := s₃.map E
  have t₄ := s₄.map E
  refine ⟨(e'.map E).ofEq eL rfl, (u'.map E).ofEq eL (PrLModel.familyEnd_constMap 1 _),
    (k.map E).ofEq eL eN, ⟨Edge.CompStruct.mk t₁.simplex t₁.d₂ t₁.d₀ (t₁.d₁.trans ?_)⟩,
    ⟨Edge.CompStruct.mk t₂.simplex t₂.d₂ t₂.d₀ t₂.d₁⟩,
    ⟨Edge.CompStruct.mk t₃.simplex t₃.d₂ (t₃.d₀.trans ?_) t₃.d₁⟩,
    ⟨Edge.CompStruct.mk t₄.simplex t₄.d₂ t₄.d₀ (t₄.d₁.trans ?_)⟩⟩
  · exact (σ_naturality_apply E 0 _).trans (congrArg (S.V.σ 0) eL)
  · exact (congrArg (E.app _) hv₁).trans (PrLModel.familyEnd_constMap 1 _)
  · exact (congrArg (E.app _) hv').trans (familyEnd_underlyingFamilies _)

/-- The end `1` of an arrow between families. -/
theorem yonedaEquiv_ι₁_prismOf {V : SSet.{1}} {n : ℕ} (t : ((ihom (Δ[1] : SSet.{1})).obj V) _⦋n⦌) :
    SSet.yonedaEquiv (ι₁ ≫ prismOf t) =
      (SSet.evalAt (K := Δ[1]) V (stdSimplex.obj₀Equiv.symm 1)).app _ t := by
  refine (congrArg SSet.yonedaEquiv (lift_const_prismOf t (stdSimplex.obj₀Equiv.symm 1))).trans ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

include hΦ' hN h₀ h₁ hH ha in
/-- **An arrow of the bar construction is right adjointable** if it takes insertions of small words
  to
insertions, up to right adjointable actions on the last member. -/
theorem isAdjointableArrow_bar (hq' : IsCoCartesianFibration (opFunctor.map S.objectsProj))
    {X X' : DeltaN.{1} 1} (f : X' ⟶ X)
    (hact : ∀ {w} {e : lastMember hΦ ⟶ (wordValues hΦ).obj (op (barOver.obj X))},
      IsWordInsertion F N₀ hΦ X w e →
        ∃ (w' : _) (e' : lastMember hΦ ⟶ (wordValues hΦ).obj (op (barOver.obj X'))) (u : Edge a a)
          (u' : Edge (wordObject hΦ (moduleWords.obj (ordinal 0)))
            (wordObject hΦ (moduleWords.obj (ordinal 0)))),
          IsWordInsertion F N₀ hΦ X' w' e' ∧ u'.edge = (underlyingFamilies S.monoidal Δ[1]).app _
            u.edge ∧
            IsAdjointableArrow S.objectsProj u ∧ e ≫ (wordValues hΦ).map (barOver.map f).op =
              HomotopyCategory.homMk u'.toTruncated ≫ e') :
    IsAdjointableArrow S.objectsProj ((nerve.edgeMk f.op).map Y) := by
  have hq : IsCoCartesianFibration S.objectsProj := isCoCartesianFibration_catElementsProj _
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.families.total :=
    have := S.families.3.isCoCartesianFibration.1
    quasicategory_of_innerFibration S.families.proj
  have : Quasicategory S.V :=
    have := S.isSymmetricMonoidal.isCoCartesianFibration.1
    quasicategory_of_innerFibration S.proj
  have : Quasicategory (underlying S.proj : SSet.{1}) :=
    have := S.isSymmetricMonoidal.isCoCartesianFibration.1
    quasicategory_fibre S.proj _
  let J := underlyingFamilies S.monoidal Δ[1]
  let I := Edge (CoherentNerve.vertexOf CatFamily.empty.{0})
    (N₀.app (op ⦋0⦌) (nerveEquiv.symm (op (firstWords.obj X))))
  choose e he using fun i : I => exists_wordInsertion F hΦ hΦ' hN X (w := i.edge)
    ((congrArg (CatInftyTimes.proj.app _) i.src_eq).trans (ComposableArrows.ext₀ rfl)) i.tgt_eq
  choose v v' hv hv' hva using fun i : I => (he i).exists_arrow hΦ' hN hq' ha
    (barFold_proj h₀ h₁ hH X) (hH _).2
  have key (i : I) : ∃ g : Edge a (Y.app _ (nerveEquiv.symm (op X'))),
      Nonempty (Edge.CompStruct (v i) ((nerve.edgeMk f.op).map Y) g) ∧
        IsAdjointableArrow S.objectsProj g := by
    obtain ⟨w₂, e₂, u, u', h₂, hu, hua, hc⟩ := hact (he i)
    obtain ⟨z, z', hz, hz', hza⟩ := h₂.exists_arrow hΦ' hN hq' ha
      (barFold_proj h₀ h₁ hH X') (hH _).2
    obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
      (E := (ihom (Δ[1] : SSet.{1})).obj (underlying S.proj : SSet.{1}))
      (HomotopyCategory.homMk u.toTruncated ≫ HomotopyCategory.homMk z.toTruncated)
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff u z g).2 hg.symm
    have t := s.map J
    let g' : Edge (wordObject hΦ (moduleWords.obj (ordinal 0))) (J.app _ _) :=
      (g.map J).ofEq ha rfl
    refine ⟨g, nonempty_compStruct_of_classes (hv i) (g' := ((nerve.edgeMk f.op).map Y).map J) rfl
      (k' := g') rfl ?_, IsAdjointableArrow.comp hq hq' hua hza s⟩
    have e₁ : HomotopyCategory.homMk u'.toTruncated ≫ HomotopyCategory.homMk z'.toTruncated =
        HomotopyCategory.homMk g'.toTruncated := (TwoCells.nonempty_compStruct_iff u' z' g').1
      ⟨Edge.CompStruct.mk t.simplex (t.d₂.trans hu.symm) (t.d₀.trans hz.symm) t.d₁⟩
    refine Eq.trans ?_ e₁
    refine (congrArg (· ≫ _) (hv' i)).trans ((Category.assoc _ _ _).trans
      ((congrArg (e i ≫ ·) (barFold_naturality h₀ h₁ f)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hc).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) hz'.symm))))))
  choose g s hga using key
  refine IsAdjointableArrow.of_comp hq hq' (fun i => (s i).some) hva hga fun k hk ht => ?_
  refine isCartesianEdge_of_arrows hΦ' hN h₀ h₁ hH ha
    (fun i => ⟨e i, v' i, he i, hv i, hv' i⟩) ?_ fun i => ?_
  · have h : S.objectsProj.app _ (SSet.yonedaEquiv k) =
    (SSet.evalAt (K := Δ[1]) (underlying S.proj : SSet.{1}) (stdSimplex.obj₀Equiv.symm 1)).app _
        ((nerve.edgeMk f.op).map Y).edge := by
      rw [← SSet.yonedaEquiv_comp, hk, yonedaEquiv_ι₁_prismOf]
    rw [δ_naturality_apply, h, ← δ_naturality_apply, Edge.src_eq]
    rfl
  · obtain ⟨t, ht, h0, h2, h1⟩ := ht i
    refine ⟨t, h0, ?_, h2, h1⟩
    rw [δ_naturality_apply, ht, yonedaEquiv_ι₁_prismOf, ← δ_naturality_apply, (s i).some.d₂]

end Bar

end Supplements

end
