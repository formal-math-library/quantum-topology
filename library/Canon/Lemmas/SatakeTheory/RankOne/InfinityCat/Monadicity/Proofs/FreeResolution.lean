import Canon.Lemmas.InfinityCat.ColimitVertexMove
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Monadicity.Comonadic
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Monadicity.Proofs.ComparisonMonadic

/-!
# Resolutions by free and by cofree objects

When a functor `G` with left adjoint `F` is monadic, every object is the colimit of a simplicial
object with values `F x` which `G` carries to a colimit: the bar resolution, moved along the
comparison with modules.  Dually, when `F` is comonadic, every object is a limit, preserved by
`F`, of objects `G x`.

See more: Lurie, *Higher algebra*, Proposition 4.7.3.14 and Theorem 4.7.3.5.

## Main results

* `InfinityCat.Adjunction.exists_colimit_of_free`
* `InfinityCat.Adjunction.exists_limit_of_cofree`: the form used to compare comonadic adjunctions.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.Adjunction

open SatakeTheory.RankOne _root_.InfinityCat
open _root_.InfinityCat.Monadicity SatakeTheory.RankOne.InfinityCat.Monadicity

attribute [local instance] Adjunction.quasicategory_obj

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- **Every object of a monadic functor is a preserved colimit of free objects.** -/
theorem exists_colimit_of_free (adj : InfinityCat.Adjunction F G) (hcons : IsConservative G.hom)
    (hsplit : ∀ V : SimplicialObjectIn D.obj, IsGSplit G.hom V → HasPreservedRealization G.hom V)
    (y : D.obj _⦋0⦌) :
    ∃ h : NDelta.{u} 1 ⊗ Δ[1] ⟶ D.obj, InfinityCat.IsColimitCocone h y ∧
      InfinityCat.IsColimitCocone (h ≫ G.hom) (G.hom.app _ y) ∧
        ∀ k : (NDelta.{u} 1) _⦋0⦌, ∃ x : C.obj _⦋0⦌, (ι₀ ≫ h).app _ k = F.hom.app _ x ∧
          ∀ Y : Set (C.obj _⦋0⦌),
            (∀ {a b} (f : Edge a b), C.obj.IsInvertibleEdge f.edge → (a ∈ Y ↔ b ∈ Y)) →
            (∀ z ∈ Y, (F.hom ≫ G.hom).app _ z ∈ Y) → G.hom.app _ y ∈ Y →
              G.hom.app _ (F.hom.app _ x) ∈ Y := by
  have hM := quasicategory_monadModules adj.monad
  let K := adj.comparison
  let U := monadModulesForget C.obj adj.monad
  have hU : K ≫ U = G.hom := adj.comparison_forget
  have hK : IsEquivalence K := adj.isEquivalence_comparison hcons hsplit
  obtain ⟨-, -, g, hgK, hKg⟩ := id hK
  obtain ⟨h₀, hh₀, hsplit₀, hval⟩ := exists_freeResolution adj.monad (K.app _ y)
  have hiso : ∀ {a b : D.obj _⦋0⦌} (e : Edge a b), InfinityCat.IsInvertibleEdge e →
      IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := fun e he =>
    (SSet.isInvertibleEdge_iff_isIso_homMk e).1 ((isInvertibleEdge_iff_edge e).1 he)
  let d : NDelta.{u} 1 ⟶ monadModules C.obj adj.monad := ι₀ ≫ h₀
  -- the values are comparisons of free objects
  have hfree : ∀ k, ∃ (x : C.obj _⦋0⦌) (e : Edge (F.hom.app _ x) (g.app _ (d.app _ k))),
      InfinityCat.IsInvertibleEdge e := fun k => by
    obtain ⟨x, e, he, -⟩ := hval k
    obtain ⟨e', η, η₁, -, -, ⟨s⟩, hη₁⟩ := adj.exists_free_comparison x
    obtain ⟨m, hm⟩ := (isUniversalArrow_monadModulesForget η η₁ s hη₁).exists_isInvertibleEdge he
    obtain ⟨a, ha⟩ : ∃ a : Edge (F.hom.app _ x) (g.app _ (K.app _ (F.hom.app _ x))),
        InfinityCat.IsInvertibleEdge a := hgK.exists_edge _
    obtain ⟨b, hb⟩ := exists_isInvertibleEdge_of_iso
      (@asIso _ _ _ _ _ (hiso a ha) ≪≫
        @asIso _ _ _ _ _ (hiso (m.map g) (hm.map g)))
    exact ⟨x, b, hb⟩
  choose x e he using hfree
  obtain ⟨B, hB, hBe⟩ := exists_areNaturallyEquivalent_of_vertices (d ≫ g)
    (fun k => F.hom.app _ (x k)) e he
  have hBK : AreNaturallyEquivalent (B ≫ K) d := by
    refine (hBe.comp_right K).trans ?_
    simpa only [Category.assoc, Category.comp_id] using hKg.comp_left d
  have hBs : IsGSplit G.hom B := by
    refine IsSplitSimplicialObject.of_areNaturallyEquivalent hsplit₀ ?_
    rw [← hU, ← Category.assoc]
    exact hBK.comp_right U
  obtain ⟨c, z, hc₀, hc, hcG⟩ := hsplit B hBs
  obtain ⟨hz, -⟩ := id hc
  have hcK : InfinityCat.IsColimitCocone (c ≫ K) (K.app _ z) :=
    (hK.isColimitCocone_comp_iff hz).2 hc
  obtain ⟨i⟩ := areNaturallyEquivalent_iff_nonempty_iso.1 hBK
  obtain ⟨j⟩ := hcK.nonempty_iso_of_isIso hh₀ (by rw [← Category.assoc, hc₀]) rfl i
  obtain ⟨m, hm⟩ := exists_isInvertibleEdge_of_iso j
  obtain ⟨a, ha⟩ : ∃ a : Edge z (g.app _ (K.app _ z)), InfinityCat.IsInvertibleEdge a :=
    hgK.exists_edge _
  obtain ⟨a', ha'⟩ : ∃ a : Edge (g.app _ (K.app _ y)) y, InfinityCat.IsInvertibleEdge a :=
      hgK.symm_of_quasicategory.exists_edge _
  obtain ⟨v, hv⟩ := exists_isInvertibleEdge_of_iso
    (@asIso _ _ _ _ _ (hiso a ha) ≪≫
      @asIso _ _ _ _ _ (hiso (m.map g) (hm.map g)) ≪≫
      @asIso _ _ _ _ _ (hiso a' ha'))
  obtain ⟨h, hh, hhy⟩ := hc.exists_of_invertible_edge v hv
  refine ⟨h, hhy, hc.comp_of_comp hcG hh hhy, fun k => ⟨x k, by rw [hh, hc₀, hB],
    fun Y hY hT hy => ?_⟩⟩
  obtain ⟨-, -, -, hmem⟩ := hval k
  have hd : U.app _ (d.app _ k) ∈ Y := hmem Y hY
    (fun z hz => by rw [adj.monadEndofunctor_monad]; exact hT z hz)
    (by rw [← NatTrans.comp_app_apply, hU]; exact hy)
  obtain ⟨t, ht⟩ : ∃ t : Edge (U.app _ (K.app _ (g.app _ (d.app _ k)))) (U.app _ (d.app _ k)),
      InfinityCat.IsInvertibleEdge t := by
    obtain ⟨a, ha⟩ : ∃ a : Edge (K.app _ (g.app _ (d.app _ k))) (d.app _ k),
      InfinityCat.IsInvertibleEdge a := hKg.exists_edge _
    exact ⟨a.map U, ha.map U⟩
  have ht' := (hY t ((isInvertibleEdge_iff_edge t).1 ht)).2 hd
  rw [← NatTrans.comp_app_apply, hU] at ht'
  exact (hY ((e k).map G.hom) ((isInvertibleEdge_iff_edge _).1 ((he k).map G.hom))).2 ht'

/-- **Every object of a comonadic functor is a preserved limit of cofree objects.** -/
theorem exists_limit_of_cofree (adj : InfinityCat.Adjunction F G) (hcons : IsConservative F.hom)
    (htot : ∀ V : CosimplicialObjectIn C.obj, IsFSplit F.hom V →
      HasPreservedTotalization F.hom V)
    (y : C.obj _⦋0⦌) :
    ∃ (K : SSet.{u}) (c : K ⊗ Δ[1] ⟶ C.obj.op),
      InfinityCat.IsColimitCocone c (opObjEquiv.symm y) ∧
      InfinityCat.IsColimitCocone (c ≫ opFunctor.map F.hom) (opObjEquiv.symm (F.hom.app _ y)) ∧
      ∀ k : K _⦋0⦌, ∃ x, opObjEquiv ((ι₀ ≫ c).app _ k) = G.hom.app _ x ∧
        ∀ Y : Set (D.obj _⦋0⦌),
          (∀ {a b} (f : Edge a b), D.obj.IsInvertibleEdge f.edge → (a ∈ Y ↔ b ∈ Y)) →
          (∀ z ∈ Y, (G.hom ≫ F.hom).app _ z ∈ Y) → F.hom.app _ y ∈ Y →
            F.hom.app _ (G.hom.app _ x) ∈ Y := by
  obtain ⟨hcons', hsplit'⟩ := (comonadic_conditions_iff_opposite F.hom).1 ⟨hcons, htot⟩
  obtain ⟨c, hc, hcF, hx⟩ := adj.op.exists_colimit_of_free hcons' hsplit' (opObjEquiv.symm y)
  refine ⟨_, c, hc, hcF, fun k => ?_⟩
  obtain ⟨x, hx, hmem⟩ := hx k
  refine ⟨opObjEquiv x, congrArg opObjEquiv hx, fun Y hY hT hy =>
    hmem {a | opObjEquiv a ∈ Y} (fun {a b} f hf => ?_) (fun z hz => hT _ hz) hy⟩
  let f' : Edge (X := D.obj) (opObjEquiv b) (opObjEquiv a) := Edge.mk (opObjEquiv f.edge)
    ((congrArg opObjEquiv (op_δ D.obj 0 f.edge)).symm.trans (congrArg opObjEquiv f.tgt_eq))
    ((congrArg opObjEquiv (op_δ D.obj 1 f.edge)).symm.trans (congrArg opObjEquiv f.src_eq))
  exact (hY f' ((isInvertibleEdge_iff_edge f').1 ((isInvertibleEdge_opEdge_iff f').1
    (isInvertibleEdge_of_edge_eq (f := f) rfl ((isInvertibleEdge_iff_edge f).2 hf))))).symm

end SatakeTheory.RankOne.InfinityCat.Adjunction
