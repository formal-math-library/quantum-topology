import Canon.Other.Proofs.HigherCategory.Morita.Monoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectivelyFibrantLines
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.SplitOuter

/-!
# Underlying fold Segal spaces at the inner parts

An injectively fibrant `(k + n)`-uple simplicial space whose inner parts are `n`-uple Segal spaces
has an inner underlying fold space, which keeps the Segal condition and the contractible levels in
the first `k` directions.

## Main results

* `Canon.MultiSimplicialSpace.exists_inner_underlying`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.MultiSimplicialSpace

variable {k n : ℕ}

/-- Conjugating by isomorphisms keeps underlying fold Segal spaces. -/
theorem IsUnderlyingNFold.of_iso {U X U' X' : MultiSimplicialSpace.{u} n} {η : U ⟶ X}
    (h : IsUnderlyingNFold η) {ι : U' ⟶ X'} (e : U' ≅ U) (e' : X ≅ X')
    (w : ι = e.hom ≫ η ≫ e'.hom) : IsUnderlyingNFold ι := by
  subst w
  have hU' : IsInjectivelyFibrant U' := h.fibrant_source.of_diagramIso e.symm
  have hX' : IsInjectivelyFibrant X' := h.fibrant_target.of_diagramIso e'
  have he : IsLevelwiseWeakEquivalence e.hom := fun j ↦ .of_isIso (e.app j).hom
  have he' : IsLevelwiseWeakEquivalence e'.hom := fun j ↦ .of_isIso (e'.app j).hom
  refine ⟨h.isNFold.of_levelwise (fun j ↦ .of_isIso (e.app j).inv) hU'.kanComplex_obj, hU', hX',
    fun W hW ↦ ?_⟩
  rw [mapSpace.postcomp_comp, mapSpace.postcomp_comp]
  exact (mapSpace.isWeakEquivalence_postcomp_of_levelwise he hU' h.fibrant_source W).comp
    ((h.universal W hW).comp
      (mapSpace.isWeakEquivalence_postcomp_of_levelwise he' h.fibrant_target hX' W))

open MultiSimplex in
/-- An injectively fibrant `(k + n)`-uple simplicial space with `n`-uple Segal spaces as inner
parts has an inner underlying fold space, injectively fibrant and keeping the Segal condition and
contractibility of levels in the first `k` directions. -/
theorem exists_inner_underlying (X : MultiSimplicialSpace.{u} (k + n))
    (hX : IsInjectivelyFibrant X) (h : ∀ a, (X.innerPart a).IsNUpleSegalSpace)
    (hs : ∀ (i : Fin k) (m : MultiSimplex (k + n)), (X.direction (Fin.castAdd n i) m).IsSegalSpace)
    (hc : ∀ (i : Fin k) (m : MultiSimplex (k + n)), m (Fin.castAdd n i) = ⦋0⦌ →
      IsWeakEquivalence (terminal.from (X.obj (op m)))) :
    ∃ (U : MultiSimplicialSpace.{u} (k + n)) (ι : U ⟶ X),
      MultiSimplicialSpace.IsInnerUnderlyingNFold ι ∧ IsInjectivelyFibrant U ∧
      (∀ (i : Fin k) (m : MultiSimplex (k + n)),
        (U.direction (Fin.castAdd n i) m).IsSegalSpace) ∧
      ∀ (i : Fin k) (m : MultiSimplex (k + n)), m (Fin.castAdd n i) = ⦋0⦌ →
        IsWeakEquivalence (terminal.from (U.obj (op m))) := by
  let E := splitOuterOp k n
  let Y := E.inverse ⋙ X
  have hY : IsInjectivelyFibrant Y := hX.comp_equivalence E.symm
  let ρ : E.functor ⋙ Y ≅ X := Functor.isoWhiskerRight E.unitIso.symm X
  let σ (a : MultiSimplex k) : (innerIncl a).op ⋙ E.functor ≅
      Prod.sectR (op a) (MultiSimplex n)ᵒᵖ :=
    Functor.isoWhiskerRight (NatIso.op (innerInclSplitIso a)).symm
      (prodOpEquiv (MultiSimplex k)).functor ≪≫
        NatIso.ofComponents (fun _ ↦ Iso.refl _)
          fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
  let τ (i : Fin k) (m : MultiSimplex (k + n)) :
      (directionFunctor (Fin.castAdd n i) m).op ⋙ E.functor ≅
        (directionFunctor i ((outerProj k n).obj m)).op ⋙
          Prod.sectL _ (op ((innerProj k n).obj m)) :=
    Functor.isoWhiskerRight (NatIso.op (directionSplitIso i m)).symm
      (prodOpEquiv (MultiSimplex k)).functor ≪≫
        NatIso.ofComponents (fun _ ↦ Iso.refl _)
          fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
  let γ (a : MultiSimplex k) : Prod.sectR (op a) (MultiSimplex n)ᵒᵖ ⋙ Y ≅ X.innerPart a :=
    Functor.isoWhiskerRight (σ a).symm Y ≪≫ Functor.isoWhiskerLeft (innerIncl a).op ρ
  obtain ⟨U₀, η, hU₀, hη, hl, hp, -⟩ := vertexProducts.exists_underlying hY fun d ↦
    (h d.unop).of_levelwise (F := (γ d.unop).inv) (fun j ↦ .of_isIso ((γ d.unop).app j).inv)
      fun _ ↦ hY.kanComplex_obj _
  have hline : ∀ (i : Fin k) (o : MultiSimplex k) (v : (MultiSimplex n)ᵒᵖ),
      SimplicialSpace.IsSegalSpace ((directionFunctor i o).op ⋙ Prod.sectL _ v ⋙ Y) :=
    fun i o v ↦ by
    obtain ⟨b⟩ := v
    let l := (joinIndex k n).obj (o, b)
    let e : X.direction (Fin.castAdd n i) l ≅ (directionFunctor i ((outerProj k n).obj l)).op ⋙
        Prod.sectL _ (op ((innerProj k n).obj l)) ⋙ Y :=
      Functor.isoWhiskerLeft (directionFunctor (Fin.castAdd n i) l).op ρ.symm ≪≫
        Functor.isoWhiskerRight (τ i l) Y
    have := (hs i l).of_levelwise (F := e.hom) (fun j ↦ .of_isIso (e.app j).hom)
      fun _ ↦ hY.kanComplex_obj _
    rwa [outerProj_joinIndex, innerProj_joinIndex] at this
  refine ⟨E.functor ⋙ U₀, Functor.whiskerLeft E.functor η ≫ ρ.hom, fun a ↦ ?_,
    hU₀.comp_equivalence E, fun i m ↦ ?_, fun i m hm ↦ ?_⟩
  · refine (hη (op a)).of_iso (Functor.isoWhiskerRight (σ a) U₀) (γ a)
      (NatTrans.ext (funext fun b ↦ ?_))
    change η.app (E.functor.obj ((innerIncl a).op.obj b)) ≫ _ =
      U₀.map ((σ a).hom.app b) ≫ η.app ((Prod.sectR (op a) _).obj b) ≫
        Y.map ((σ a).inv.app b) ≫ ρ.hom.app ((innerIncl a).op.obj b)
    rw [η.naturality_assoc, ← Y.map_comp_assoc, Iso.hom_inv_id_app, Y.map_id, Category.id_comp]
    rfl
  · let e : (directionFunctor i ((outerProj k n).obj m)).op ⋙
          Prod.sectL _ (op ((innerProj k n).obj m)) ⋙ U₀ ≅
        MultiSimplicialSpace.direction (E.functor ⋙ U₀) (Fin.castAdd n i) m :=
      Functor.isoWhiskerRight (τ i m).symm U₀
    exact (hl _ (hline i _) _).of_levelwise (F := e.hom) (fun j ↦ .of_isIso (e.app j).hom)
      fun _ ↦ hU₀.kanComplex_obj _
  · refine hp (op ((outerProj k n).obj m)) (fun v ↦ ?_) (op ((innerProj k n).obj m))
    exact hc i ((joinIndex k n).obj ((outerProj k n).obj m, v.unop))
      ((congrFun (outerProj_joinIndex ((outerProj k n).obj m) v.unop) i).trans hm)

end Canon.MultiSimplicialSpace
