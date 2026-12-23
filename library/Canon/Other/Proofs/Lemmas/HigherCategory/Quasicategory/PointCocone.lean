import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PairingLift
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd

/-!
# Cocones on a point

A cocone on a diagram indexed by a point in a quasicategory is a colimit cocone as soon as its
edge is an equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

universe u

namespace SSet

variable {K X : SSet.{u}} {F : K ⟶ X}

open Classical in
/-- Over a point, a cocone whose edge is an equivalence is a colimit cocone. -/
theorem isColimitCocone_ofHomotopy_of_isTerminal [Quasicategory X] (hK : IsTerminal K)
    {x : X _⦋0⦌} (H : Homotopy F (const x)) (k : K _⦋0⦌) (hk : IsEquivalenceEdge_o (H.track k)) :
    IsColimitCocone_o (coconeSpace_o.ofHomotopy H) := by
  intro m φ hφ
  have hu : ∀ {l : SimplexCategoryᵒᵖ} (a b : K.obj l), a = b := fun {l} a b ↦
    yonedaEquiv.symm.injective (hK.hom_ext _ _)
  let kc : ∀ l : SimplexCategoryᵒᵖ, K.obj l := fun l ↦
    K.map (SimplexCategory.const l.unop ⦋0⦌ 0).op k
  let val : ∀ l : SimplexCategoryᵒᵖ,
      (∂Δ[m + 1] : SSet.{u}).obj l → (Δ[1] : SSet.{u}).obj l → X.obj l := fun l b e ↦
    (φ.app l b).hom.app l ((kc l, stdSimplex.objEquiv.symm (𝟙 l.unop)), e)
  have hval : ∀ {l l' : SimplexCategoryᵒᵖ} (a : l ⟶ l') b e,
      X.map a (val l b e) = val l' ((∂Δ[m + 1] : SSet.{u}).map a b)
          ((Δ[1] : SSet.{u}).map a e) := by
    intro l l' a b e
    dsimp only [val]
    rw [NatTrans.naturality_apply φ a b]
    refine (NatTrans.naturality_apply (φ.app l b).hom a _).symm.trans
      (congrArg ((φ.app l b).hom.app l') (Prod.ext (Prod.ext (hu _ _) ?_) rfl))
    refine stdSimplex.objEquiv.injective ?_
    change a.unop ≫ 𝟙 _ = 𝟙 _ ≫ a.unop
    simp
  have hval₀ : ∀ {l : SimplexCategoryᵒᵖ} b (e : (Δ[1] : SSet.{u}).obj l),
      e ∈ (Λ[0 + 1, (0 : Fin 1).castSucc] : (Δ[1] : SSet.{u}).Subcomplex).obj l →
        val l b e = F.app l (kc l) := by
    intro l b e he
    have hr : ∀ i, stdSimplex.asOrderHom e i = 0 := fun i ↦ by
      by_contra h
      refine he (Set.eq_univ_of_forall fun j ↦ ?_)
      fin_cases j
      · exact Or.inr rfl
      · exact Or.inl ⟨i, Fin.eq_one_of_ne_zero _ h⟩
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (φ.app l b).hom_zero l)
        ((kc l, stdSimplex.objEquiv.symm (𝟙 l.unop)) : (K ⊗ stdSimplex.obj l.unop).obj l))
    refine congrArg ((φ.app l b).hom.app l) (Prod.ext rfl (stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))))
    exact hr i
  let f : ((Λ[0 + 1, (0 : Fin 1).castSucc] : (Δ[1] : SSet.{u}).Subcomplex).unionProd
      ∂Δ[m + 1] : SSet.{u}) ⟶ X :=
    { app := fun l ↦ ↾fun z ↦
        if h : z.1.2 ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj l then
          val l ⟨z.1.2, h⟩ z.1.1 else F.app l (kc l)
      naturality := fun l l' a ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨e, b⟩, hz⟩ ↦ by
        change (dite _ _ _ : X.obj l') = X.map a (dite _ _ _)
        have hF : X.map a (F.app l (kc l)) = F.app l' (kc l') :=
          (NatTrans.naturality_apply F a _).symm.trans (congrArg (F.app l') (hu _ _))
        by_cases h : b ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj l
        · refine (dif_pos (Subfunctor.map _ a h)).trans (Eq.trans ?_
            (congrArg (X.map a) (dif_pos h)).symm)
          exact (hval a ⟨b, h⟩ e).symm
        · have he := (hz.resolve_left fun h' ↦ h h'.2).1
          refine Eq.trans ?_ ((congrArg (X.map a) (dif_neg h)).trans hF).symm
          split_ifs
          · exact hval₀ _ _ (Subfunctor.map _ a he)
          · rfl }
  let P := prodStdSimplex.pairingCore.{u} (0 : Fin 1) (m + 1)
  let v₀ : (Δ[m + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hP : ∀ (s : P.ι) y (_ : y = P.type₁ s)
      (hy : S.IsUniquelyCodimOneFace (P.type₂ s).toS y.toS),
      hy.index rfl ≠ Fin.last _ ∧ (hy.index rfl = 0 →
        ∀ g : (⦋1⦌ : SimplexCategory) ⟶ ⦋(P.type₂ s).dim + 1⦌,
          (g.toOrderHom 0 : ℕ) = 0 → (g.toOrderHom 1 : ℕ) = 1 →
            (Δ[1] ⊗ Δ[m + 1] : SSet.{u}).map g.op (y.cast hy.dim_eq).simplex =
              (stdSimplex.objMk₁ 1, (Δ[m + 1] : SSet.{u}).σ 0 v₀)) := by
    rintro s _ rfl hy
    have hi : hy.index rfl = s.index.castSucc := P.isUniquelyCodimOneFace_index s
    refine ⟨hi ▸ s.index.castSucc_ne_last, fun h g hg₀ hg₁ ↦ ?_⟩
    obtain ⟨x, d, hd, l, hl⟩ := s
    obtain rfl : l = 0 := Fin.castSucc_eq_zero_iff.1 (hi.symm.trans h)
    have e₀ : g.toOrderHom 0 = (0 : Fin (d + 1)).castSucc := Fin.ext hg₀
    have e₁ : g.toOrderHom 1 = (0 : Fin (d + 1)).succ := Fin.ext hg₁
    have hb : (x.cast hd).simplex.2 (0 : Fin (d + 1)).castSucc = 0 := by
      obtain ⟨i, hi⟩ := prodStdSimplex.pairingCore.mem_range_right x hd 0
      exact Fin.le_zero_iff.1 ((stdSimplex.monotone_apply _ (Fin.zero_le i)).trans_eq hi)
    refine Prod.ext ?_ ?_ <;> ext i : 1 <;> fin_cases i
    · exact (congrArg _ e₀).trans hl.simplex_fst_castSucc
    · exact (congrArg _ e₁).trans hl.simplex_fst_succ
    · exact (congrArg _ e₀).trans hb
    · exact (congrArg _ e₁).trans (hl.simplex_snd_succ.trans hb)
  have : InnerFibration (terminal.from X) := (quasicategory_iff_innerFibration X).1 inferInstance
  have hv₀ : v₀ ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj _ :=
    (boundaryVertexZero m).2
  have hmem : (stdSimplex.objMk₁ 1, (Δ[m + 1] : SSet.{u}).σ 0 v₀) ∈
      ((Λ[0 + 1, (0 : Fin 1).castSucc] : (Δ[1] : SSet.{u}).Subcomplex).unionProd
        ∂Δ[m + 1]).obj (op ⦋1⦌) :=
    Or.inl ⟨trivial, Subfunctor.map _ _ hv₀⟩
  have hedge : IsEquivalenceEdge_o (Edge.mk' (f.app _ ⟨_, hmem⟩)) := by
    refine isEquivalenceEdge_of_edge_eq (e := H.track k) ?_ hk
    refine Eq.symm ((dif_pos (Subfunctor.map _ _ hv₀)).trans ?_)
    refine (congrArg (fun c : CoconeSimplex F (op ⦋1⦌) ↦ c.hom.app _
      ((kc (op ⦋1⦌), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)), stdSimplex.objMk₁ 1))
      ((NatTrans.naturality_apply φ (SimplexCategory.σ 0).op (boundaryVertexZero m)).trans
        (congrArg ((coconeSpace_o F).map (SimplexCategory.σ 0).op) hφ))).trans ?_
    exact congrArg (H.h.app _) (Prod.ext (hu _ _) rfl)
  obtain ⟨G, hG, -⟩ := Subcomplex.Pairing.exists_lift
    (hasEquivalenceHornFillers (S := X)).lifts_from P.pairing
    (fun z ↦ Or.inl ⟨trivial, by rw [boundary_obj_eq_univ 0 (m + 1)]; trivial⟩)
    f (terminal.from _) (terminal.hom_ext _ _)
    (fun z ↦ by
      obtain ⟨s, rfl⟩ := P.equivII.surjective z
      exact (hP s _ (P.type₁_pairing s).symm (P.pairing.isUniquelyCodimOneFace _)).1)
    (fun z hz g hg₀ hg₁ ↦ by
      obtain ⟨s, rfl⟩ := P.equivII.surjective z
      have he := (hP s _ (P.type₁_pairing s).symm (P.pairing.isUniquelyCodimOneFace _)).2 hz g
        hg₀ hg₁
      refine ⟨he.symm ▸ hmem, ?_⟩
      exact (congrArg (fun y ↦ IsEquivalenceEdge_o (Edge.mk' (f.app _ y)))
        (Subtype.ext he)).mpr hedge)
  let σ : CoconeSimplex F (op ⦋m + 1⦌) :=
    { apex := G.app _ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 1),
        stdSimplex.objEquiv.symm (𝟙 _))
      hom := lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ G
      hom_zero := by
        ext l ⟨q, a⟩
        have he : (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) :
            (Δ[1] : SSet.{u}).obj l) ∈ (Λ[0 + 1, (0 : Fin 1).castSucc] :
              (Δ[1] : SSet.{u}).Subcomplex).obj l :=
          fun h ↦ by
            rcases h.symm ▸ Set.mem_univ (1 : Fin 2) with ⟨i, hi⟩ | h
            · exact absurd hi Fin.zero_ne_one
            · exact absurd h Fin.zero_ne_one.symm
        refine Eq.trans (congrArg (G.app l) (Prod.ext ?_ rfl)) ((ConcreteCategory.congr_hom
          (NatTrans.congr_app hG l) ⟨(_, a), Or.inr ⟨he, trivial⟩⟩).trans ?_)
        · rfl
        · refine Eq.trans ?_ (congrArg (F.app l) (hu (kc l) q))
          change (dite _ _ _ : X.obj l) = _
          split_ifs with h
          · exact hval₀ _ _ he
          · rfl
      hom_one := by
        ext l ⟨q, a⟩
        refine Eq.trans ?_ (NatTrans.naturality_apply G (stdSimplex.objEquiv a).op _)
        refine congrArg (G.app l) (Prod.ext rfl ?_)
        exact stdSimplex.objEquiv.injective (Category.comp_id _).symm }
  refine ⟨yonedaEquiv.symm σ, ?_⟩
  ext l ⟨b, hb⟩
  have key : ∀ (l' : SimplexCategoryᵒᵖ) (q : K.obj l')
      (a : (stdSimplex.obj l.unop : SSet.{u}).obj l')
      (e : (Δ[1] : SSet.{u}).obj l'),
      G.app l' (e, (Δ[m + 1] : SSet.{u}).map (stdSimplex.objEquiv a).op b) =
        (φ.app l ⟨b, hb⟩).hom.app l' ((q, a), e) := by
    intro l' q a e
    let α : l ⟶ l' := (stdSimplex.objEquiv a).op
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hG l')
      ⟨(e, (Δ[m + 1] : SSet.{u}).map α b), Or.inl ⟨trivial, Subfunctor.map _ α hb⟩⟩).trans ?_
    change (dite _ _ _ : X.obj l') = _
    refine (dif_pos (Subfunctor.map _ α hb)).trans ?_
    dsimp only [val]
    rw [show φ.app l' ⟨_, _⟩ = (coconeSpace_o F).map α (φ.app l ⟨b, hb⟩) from
      NatTrans.naturality_apply φ α ⟨b, hb⟩]
    exact congrArg ((φ.app l ⟨b, hb⟩).hom.app l') (Prod.ext (Prod.ext (hu _ _)
      (stdSimplex.objEquiv.injective (show 𝟙 _ ≫ α.unop = _ from Category.id_comp _))) rfl)
  refine CoconeSimplex.ext ?_ ?_
  · refine ((NatTrans.naturality_apply G (stdSimplex.objEquiv b).op _).symm.trans
      (congrArg (G.app l) (Prod.ext rfl ?_))).trans
      ((key l (kc l) (stdSimplex.objEquiv.symm (𝟙 _))
        (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 1))).trans ?_)
    · rfl
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.app l ⟨b, hb⟩).hom_one l)
        ((kc l, stdSimplex.objEquiv.symm (𝟙 _)) : (K ⊗ stdSimplex.obj l.unop).obj l)).trans ?_
      exact X.map_id_apply _ _
  · ext l' ⟨⟨q, a⟩, e⟩
    exact key l' q a e

end SSet
