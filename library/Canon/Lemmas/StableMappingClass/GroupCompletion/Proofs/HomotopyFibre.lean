import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.PathFibration
import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.UniqueLifts
import Canon.Lemmas.StableMappingClass.GroupCompletion.WeakEquivalence
import Canon.Lemmas.TangleGeneral.Fibration.Anodyne

/-!
# Group completion

Let a map of bisimplicial sets have unique lifts from the last vertex, as the nerve of the
categories of elements of presheaves on a simplicial category has over the nerve of the category.
If its diagonal has a weakly contractible source, its vertex parts in degree zero are trivial in
homology and the edges act by isomorphisms in homology, then the fibre over a vertex of degree
zero has the homology of the loop space of the diagonal of the target.

## Main results

* `StableMappingClass.GroupCompletion.exists_isHomologyIso_hoPullback`: the group completion
  theorem.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex)
open HigherCat CobordismProgram.Descent CobordismProgram.Bisimplicial

namespace StableMappingClass.GroupCompletion

variable {W Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

/-- For a Kan fibration and a map with weakly contractible source, the base change of the map along
the fibration is the homotopy fibre product of the two in any replacement by Kan complexes. -/
theorem isWeakEquivalence_hoPullback_lift_of_contractible {Q X Y : SSet.{u}} (t : Q ⟶ X)
    [Fibration t] (p : Y ⟶ X) (hY : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from Y))
    (y : Δ[0] ⟶ Y) {Q' Y' X' : SSet.{u}} [SSet.KanComplex Q'] [SSet.KanComplex Y']
    [SSet.KanComplex X'] {i : Q ⟶ Q'} (hi : IsWeakEquivalence i) {i' : Y ⟶ Y'}
    (hi' : IsWeakEquivalence i') {j : X ⟶ X'} (hj : IsWeakEquivalence j) {f : Q' ⟶ X'}
    {f' : Y' ⟶ X'} (w : i ≫ f = t ≫ j) (w' : i' ≫ f' = p ≫ j)
    (h : (toBase t p ≫ i) ≫ f = (toSource t p ≫ i') ≫ f') :
    IsWeakEquivalence (hoPullback.lift h) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : Mono y := (SSet.stdSimplex.isTerminalObj₀.isSplitMono_from y).mono
  have hy : IsWeakEquivalence y := hY.of_comp_right (by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (y ≫ _) (𝟙 _)]
    exact isWeakEquivalence_id _)
  have hρ : IsWeakEquivalence (reindex (a := p) y rfl t ≫ swap p t) :=
    ((isSharp_of_fibration t).isWeakEquivalence_reindex_of_anodyne y rfl
      (TangleGeneral.anodyneExtensions_of_isWeakEquivalence hy)).comp
        (isWeakEquivalence_of_bijective _ (swap_bijective p t))
  have hl := (isSharp_of_fibration t).isWeakEquivalence_hoPullback_lift (y ≫ p) hi hj w
  have hg : ((y ≫ p) ≫ j) ≫ 𝟙 X' = (y ≫ i') ≫ f' := by
    rw [Category.comp_id, Category.assoc, Category.assoc, w']
  have hf : f ≫ 𝟙 X' = 𝟙 Q' ≫ f := by simp
  refine hρ.of_comp_left ?_
  convert hl.comp (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id Q')
    (hy.comp hi') (isWeakEquivalence_id X') hf hg) using 1
  rw [hoPullback.lift_map, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ ?_ ?_
  · rw [Category.comp_id]
    rfl
  · ext l z
    rfl

/-- **Group completion.** Let a map of bisimplicial sets have unique lifts from the last vertex,
let the source of its diagonal be weakly contractible, let the vertex parts in degree zero be
trivial in homology and let the lifts of each edge map to the fibre over its source by an
isomorphism in homology. Then over a field the fibre over the image of a vertex of degree zero
maps by an isomorphism in homology to the loop space of the diagonal of the target, computed in a
weakly equivalent Kan complex. -/
theorem exists_isHomologyIso_hoPullback {k : Type u} [Field k] {α : W ⟶ Z}
    (hα : LiftsUniquely α)
    (hbase : VertexTrivial (fun {K : SSet.{u}} (A C : K.Subcomplex) => IsHomologyTrivial k A C)
      (α.app (op ⦋0⦌)))
    (hedge : ∀ f : Δ[0] ⟶ Z.obj (op ⦋1⦌), IsHomologyIso k (pairMap (q := α.app _)
      (q' := α.app _) (W.map (SimplexCategory.δ 1).op) (Z.map (SimplexCategory.δ 1).op)
      (α.naturality _) f))
    (hW : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (diag.obj W)))
    (e : Δ[0] ⟶ W.obj (op ⦋0⦌)) {X' : SSet.{u}} [SSet.KanComplex X'] {j : diag.obj Z ⟶ X'}
    (hj : IsWeakEquivalence j) :
    ∃ ζ : (baseChange.complex (e ≫ α.app (op ⦋0⦌)) (α.app (op ⦋0⦌)) : SSet.{u}) ⟶
        hoPullback ((e ≫ α.app (op ⦋0⦌)) ≫ vertexToDiag Z ≫ j)
          ((e ≫ α.app (op ⦋0⦌)) ≫ vertexToDiag Z ≫ j),
      IsHomologyIso k ζ := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  let c := e ≫ α.app (op ⦋0⦌)
  let b := c ≫ vertexToDiag Z
  let g := c ≫ vertexToDiag Z ≫ j
  let y := e ≫ vertexToDiag W
  have hyb : y ≫ diag.map α = b := by
    rw [Category.assoc, vertexToDiag_naturality, ← Category.assoc]
  obtain ⟨Q, t, q₀, ht, hq, hq₀, hQ⟩ :=
    exists_fibration_homologyTrivial_fibre k (diag.map α) (vertexTrivial_diag hα hbase hedge) b
  have h₁ : IsHomologyIso k (fibreToDiag α c ≫ reindex q₀ hq (diag.map α)) :=
    (IsHomologyIso.of_bijective (bijective_fibreToDiag hα c)).comp
      ((isHomologyTrivial_over_range_iff _ _ q₀ (injective_point q₀) hq).1 hQ)
  obtain ⟨Q', i, f, hif, hi, hf⟩ := CobordismProgram.exists_anodyne_fibration (t ≫ j)
  obtain ⟨Y', i', f', hif', hi', hf'⟩ := CobordismProgram.exists_anodyne_fibration (diag.map α ≫ j)
  have : SSet.KanComplex Q' := CobordismProgram.kanComplex_of_fibration f
  have : SSet.KanComplex Y' := CobordismProgram.kanComplex_of_fibration f'
  have w : (toBase t (diag.map α) ≫ i) ≫ f = (toSource t (diag.map α) ≫ i') ≫ f' := by
    rw [Category.assoc, hif, Category.assoc, hif', ← Category.assoc, ← Category.assoc,
      ← (CobordismProgram.Descent.isPullback t (diag.map α)).w]
  have hΛ := isWeakEquivalence_hoPullback_lift_of_contractible t (diag.map α) hW y
    (IsWeakEquivalence.of_anodyneExtensions hi) (IsWeakEquivalence.of_anodyneExtensions hi') hj
    hif hif' w
  have hyw : IsWeakEquivalence y := hW.of_comp_right (by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (y ≫ _) (𝟙 _)]
    exact isWeakEquivalence_id _)
  have hg₁ : g ≫ 𝟙 X' = (q₀ ≫ i) ≫ f := by
    rw [Category.comp_id, Category.assoc, hif, ← Category.assoc, hq, Category.assoc]
  have hg₂ : g ≫ 𝟙 X' = (y ≫ i') ≫ f' := by
    rw [Category.comp_id, Category.assoc, hif', ← Category.assoc, hyb, Category.assoc]
  have hμ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (hq₀.comp (IsWeakEquivalence.of_anodyneExtensions hi))
    (hyw.comp (IsWeakEquivalence.of_anodyneExtensions hi')) (isWeakEquivalence_id X') hg₁ hg₂
  have := kanComplex_hoPullback g g
  have := kanComplex_hoPullback f f'
  obtain ⟨ν, hν₁, hν₂⟩ := hμ.exists_homotopyInverse
  have hν : IsWeakEquivalence ν := isWeakEquivalence_of_homotopyInverse _ _ hν₂ hν₁
  refine ⟨(fibreToDiag α c ≫ reindex q₀ hq (diag.map α)) ≫ hoPullback.lift w ≫ ν, ?_⟩
  exact h₁.comp (IsHomologyIso.comp (isHomologyIso_of_isWeakEquivalence hΛ)
    (isHomologyIso_of_isWeakEquivalence hν))

end StableMappingClass.GroupCompletion
