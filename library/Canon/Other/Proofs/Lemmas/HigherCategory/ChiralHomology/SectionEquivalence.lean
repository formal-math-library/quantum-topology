import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoiceShape
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Cylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Equivalence

/-!
# Equivalent sections along natural transformations

A section which sends the edges of a natural transformation to equivalences makes its
restrictions along the two functors equivalent; equivalent sections stay equivalent when pushed
along a natural transformation of indices.

## Main results

* `Canon.NerveSection.isEquivalentTo_of_natTrans`
* `Canon.NerveSection.IsEquivalentTo.pushAlong`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon

variable {C D I : Type} [SmallCategory C] [SmallCategory D] [SmallCategory I]
  {G : D ⥤ I} {F : I ⥤ SSet.{u}}

/-- A section whose edges along a natural transformation over identities are equivalences makes
its restrictions along the two functors equivalent. -/
theorem NerveSection.isEquivalentTo_of_natTrans (s : NerveSection (nerveMap G) F) {L R : C ⥤ D}
    (τ : L ⟶ R) {G₀ : C ⥤ I} (hG : Functor.uncurry.obj (ComposableArrows.mk₁ τ) ⋙ G =
      CategoryTheory.Prod.snd (Fin 2) C ⋙ G₀)
    (hτ : ∀ c, SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (s.app (m := op ⦋1⦌) (ComposableArrows.mk₁ (τ.app c)))))
    (t₀ : NerveSection (nerveMap G₀) F)
    (h₀ : ∀ {m : SimplexCategoryᵒᵖ} (σ : (nerve C).obj m),
      HEq (t₀.app σ) (s.app ((nerveMap L).app m σ)))
    (t₁ : ∀ {m : SimplexCategoryᵒᵖ} (σ : (nerve C).obj m),
      (F.obj (NerveSection.chain (nerveMap G₀) σ).right).obj m)
    (h₁ : ∀ {m : SimplexCategoryᵒᵖ} (σ : (nerve C).obj m),
      HEq (t₁ σ) (s.app ((nerveMap R).app m σ))) :
    t₀.IsEquivalentTo t₁ := by
  let U := Functor.uncurry.obj (ComposableArrows.mk₁ τ)
  let W : NerveSection (nerveMap (CategoryTheory.Prod.snd (Fin 2) C ⋙ G₀)) F :=
    s.restrictAlong U hG
  let ι : nerve C ⊗ (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2 × C) :=
    { app := fun m ↦ ↾fun x ↦ Functor.prod'
        (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv x.2)).toFunctor x.1 }
  let H : NerveSection (fst (nerve C) (Δ[1] : SSet.{0}) ≫ nerveMap G₀) F :=
    { app := fun {m} x ↦ W.app (ι.app m x)
      compat := fun {m m'} g x ↦ (W.pullback ι).compat g x }
  have happ : ∀ {m : SimplexCategoryᵒᵖ} (x : (nerve C ⊗ (Δ[1] : SSet.{0})).obj m),
      HEq (H.app x) (s.app ((nerveMap U).app m (ι.app m x))) :=
    fun {m} x ↦ s.restrictAlong_app U hG _
  have hL : Prod.sectR (0 : Fin 2) C ⋙ U = L :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Category.id_comp _)
  have hR : Prod.sectR (1 : Fin 2) C ⋙ U = R := sectR_one_uncurry_mk₁ τ
  refine ⟨H, fun {m} σ ↦ eq_of_heq ((happ _).trans ?_),
    fun {m} σ ↦ eq_of_heq ((happ _).trans ?_), fun c ↦ ?_⟩
  · refine HEq.trans ?_ (h₀ σ).symm
    refine NerveSection.app_heq s (Eq.trans ?_ (congrArg (fun P ↦ (nerveMap P).app m σ) hL))
    exact congrArg (fun P : ComposableArrows (Fin 2 × C) m.unop.len ↦ P ⋙ U)
      (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  · refine HEq.trans ?_ (h₁ σ).symm
    refine NerveSection.app_heq s (Eq.trans ?_ (congrArg (fun P ↦ (nerveMap P).app m σ) hR))
    exact congrArg (fun P : ComposableArrows (Fin 2 × C) m.unop.len ↦ P ⋙ U)
      (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  · have key : ∀ {x : (nerve D).obj (op ⦋1⦌)} {y : (nerve D).obj (op ⦋1⦌)}, x = y →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) y)) →
        ∀ (Z : I) (z : (F.obj Z) _⦋1⦌), Z = (NerveSection.chain (nerveMap G) x).right →
          HEq z (s.app x) → SSet.IsEquivalenceEdge_o (SSet.Edge.mk' z) := by
      rintro x _ rfl hy Z z rfl hz
      cases hz
      exact hy
    refine key ?_ (hτ (show ComposableArrows C 0 from c).left) _ _ ?_ (happ _)
    · refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans (congrArg (τ.app _ ≫ ·) ?_) ((Category.comp_id _).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
      exact (congrArg R.map ((show ComposableArrows C 0 from c).map_id _)).trans (R.map_id _)
    · exact congrArg (fun P : Fin 2 × C ⥤ I ↦
        (P.obj ((1 : Fin 2), (show ComposableArrows C 0 from c).left))) hG.symm

/-- Equivalent sections stay equivalent pushed along a natural transformation. -/
theorem NerveSection.IsEquivalentTo.pushAlong {J : Type} [SmallCategory J] {G₀ : C ⥤ J}
    {K : J ⥤ I} {s : NerveSection (nerveMap G₀) (K ⋙ F)}
    {t : ∀ {m : SimplexCategoryᵒᵖ} (σ : (nerve C).obj m),
      ((K ⋙ F).obj (NerveSection.chain (nerveMap G₀) σ).right).obj m}
    (h : s.IsEquivalentTo t) {G' : C ⥤ I} (η : G₀ ⋙ K ⟶ G') :
    (NerveSection.pushAlong s η).IsEquivalentTo fun {m} σ ↦
      (F.map (η.app (show ComposableArrows C m.unop.len from σ).right)).app m (t σ) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  refine ⟨{
    app := fun {m} x ↦
      (F.map (η.app (show ComposableArrows C m.unop.len from x.1).right)).app m (H.app x)
    compat := fun {d d'} g x ↦ ?_ }, fun σ ↦ congrArg _ (h₀ σ), fun σ ↦ congrArg _ (h₁ σ),
    fun c ↦ SSet.isEquivalenceEdge_mk'_app (hH c) _⟩
  let σ : ComposableArrows C d.unop.len := x.1
  refine (Eq.trans ?_ (congrArg ((F.map (η.app σ.right)).app d') (H.compat g x))).trans
    (NatTrans.naturality_apply (F.map (η.app σ.right)) g (H.app x))
  have h := η.naturality (σ.map (homOfLE (Fin.le_last (g.unop.toOrderHom (Fin.last d'.unop.len)))))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) d') _).symm.trans
    ((congrArg (fun u ↦ (F.map u).app d' _) ?_).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) d') _))
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
    (h.symm.trans (congrArg (fun u ↦ K.map u ≫ _) (Category.id_comp _).symm))

end Canon
