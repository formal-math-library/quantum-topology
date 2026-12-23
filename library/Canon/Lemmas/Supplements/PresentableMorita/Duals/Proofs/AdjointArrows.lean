import Canon.CobordismGeneral.Algebras.Proofs.NamedReflection
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.CartesianSquares
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SegalFamily

/-!
# Maps of simplicial infinity-categories and adjoint arrows

A map of simplicial infinity-categories keeps the arrows with a right adjoint.  If it is an
equivalence on every level, then it also detects them.

## Main results

* `Supplements.HasRightAdjointArrow.map`
* `Supplements.HasRightAdjointArrow.of_map`
* `Supplements.isIso_of_edgeClass_eq`: whether an arrow of a simplicial space is invertible
  depends only on the component of the underlying point.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open HigherCat InfinityCat CobordismGeneral.Algebras
open CobordismLow.DimensionTwo.DualPart (isInvertible_of_isIso_arrow)
open AdditionalLemmas.SegalCompletion (classifyingFunctor)

noncomputable section

namespace Supplements

section Invertible

variable {X : SimplicialObject SSet.{u}}

/-- An arrow is invertible if its underlying component is that of an invertible arrow. -/
theorem isIso_of_edgeClass_eq (hX : ∀ n : ℕ, SSet.KanComplex (X _⦋n⦌)) {v w : HoArrow X}
    (h : v.edgeClass = w.edgeClass) (hv : v.IsIso) : w.IsIso := by
  obtain ⟨x, y, c⟩ := v
  obtain ⟨x', y', c'⟩ := w
  obtain ⟨t, rfl⟩ := c.mk_surjective
  obtain ⟨t', rfl⟩ := c'.mk_surjective
  have hi := (isInvertible_congr_of_π₀_mk_eq hX (((SSet.mapπ₀_mk _ t).symm.trans h).trans
    (SSet.mapπ₀_mk _ t'))).1 (isInvertible_of_isIso_arrow hX t hv)
  obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, e⟩ :=
    mapSpace.exists_eq_pathPoint X (SSet.yonedaEquiv.symm t')
  have ha : (hoPullback.fst _ _).app (op ⦋0⦌) t' = a := by
    have h' : SSet.yonedaEquiv.symm t' ≫ hoPullback.fst _ _ = SSet.const a :=
      (congrArg (· ≫ hoPullback.fst _ _) e).trans (hoPullback.mk_fst ..)
    exact (congrArg ((hoPullback.fst _ _).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ t').symm).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv h').trans
        (SSet.yonedaEquiv_const a)))
  obtain ⟨⟨g, hg⟩, k, hk⟩ := (isInvertible_iff_pathPoint X hX a p q hp₀ hp₁ hq₀ hq₁).1
    ((congrArg (IsInvertible X) ha).mp hi)
  rw [← e, Equiv.apply_symm_apply] at hg hk
  exact ⟨⟨⟨_, _, g⟩, _, _, _, _, _, _, hg, rfl, rfl, rfl⟩,
    ⟨_, _, k⟩, _, _, _, _, _, _, hk, rfl, rfl, rfl⟩

end Invertible

variable {Φ Ψ : SimplicialObject SSet.{u}} (F : Φ ⟶ Ψ)

/-- A map of simplicial infinity-categories acts on the spaces of chains. -/
abbrev chainsMap : chains Φ ⟶ chains Ψ :=
  Functor.whiskerRight F classifyingFunctor

/-- The image of the point of a simplex. -/
theorem chainsMap_chainPoint {k : ℕ} (x : Φ _⦋k⦌ _⦋0⦌) :
    (((chainsMap F).app (op ⦋k⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (chainPoint x) =
      chainPoint ((F.app (op ⦋k⦌)).app (op ⦋0⦌) x) :=
  Subtype.ext (AdditionalLemmas.InfinityTwo.homValue_ext fun _ _ y =>
    (NatTrans.naturality_apply (F.app (op ⦋k⦌)) (SSet.stdSimplex.objEquiv y).op x))

/-- The ends of the image of a morphism of arrows. -/
theorem map_chainsMap_map_δ (η : HoArrow (chains Φ _⦋1⦌)) (i : Fin 2) :
    (η.map ((chainsMap F).app (op ⦋1⦌))).map ((chains Ψ).δ i) =
      (η.map ((chains Φ).δ i)).map ((chainsMap F).app (op ⦋0⦌)) :=
  HoArrow.map_map_op (chainsMap F) (SimplexCategory.δ i) η

/-- Maps keep 2-morphisms. -/
theorem IsTwoMorphism.map {η : HoArrow (chains Φ _⦋1⦌)} (h : IsTwoMorphism η) :
    IsTwoMorphism (η.map ((chainsMap F).app (op ⦋1⦌))) :=
  ⟨map_chainsMap_map_δ F η 1 ▸ h.1.map _, map_chainsMap_map_δ F η 0 ▸ h.2.map _⟩

/-- Maps of simplicial infinity-categories keep left adjoints. -/
theorem HasRightAdjointArrow.map {f : Φ _⦋1⦌ _⦋0⦌} (h : HasRightAdjointArrow f) :
    HasRightAdjointArrow ((F.app (op ⦋1⦌)).app (op ⦋0⦌) f) := by
  obtain ⟨ω, η, ε, hω, hη, hε, hf⟩ := h
  refine ⟨_, _, _, hω.map (chainsMap F), hη.map F, hε.map F, ?_⟩
  rw [edgeOf_map, ← chainsMap_chainPoint, ← SSet.mapπ₀_mk, hf, SSet.mapπ₀_mk]

section Reflection

variable {F} (hF : ∀ k, IsEquivalence (F.app k))

include hF

/-- The spaces of chains are Kan complexes. -/
theorem kanComplex_chains (a b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((chains Φ).obj a).obj b) ∧ SSet.KanComplex (((chains Ψ).obj a).obj b) := by
  obtain ⟨_, _, -⟩ := hF a
  exact ⟨(AdditionalLemmas.InfinityTwo.isCompleteSegalSpace_classifyingDiagram _).1.1 b.unop.len,
    (AdditionalLemmas.InfinityTwo.isCompleteSegalSpace_classifyingDiagram _).1.1 b.unop.len⟩

/-- Equivalences on every level detect left adjoints. -/
theorem HasRightAdjointArrow.of_map {f : Φ _⦋1⦌ _⦋0⦌}
    (h : HasRightAdjointArrow ((F.app (op ⦋1⦌)).app (op ⦋0⦌) f)) : HasRightAdjointArrow f := by
  obtain ⟨ω', η', ε', hω', hη', hε', hf⟩ := h
  have kΦ a b := (kanComplex_chains hF a b).1
  have kΨ a b := (kanComplex_chains hF a b).2
  have w (a b) : IsWeakEquivalence (((chainsMap F).app a).app b) :=
    isWeakEquivalence_coreMap_ihom_map (hF a) _
  obtain ⟨c, hc⟩ := (w (op ⦋4⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk ω')
  obtain ⟨ω, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨η₁, ε₁, h₁, eη, eε⟩ := exists_unitCounitCellOf_of_π₀_eq kΨ hc.symm hω'
  have rows (a) : ReflectsArrows ((chainsMap F).app a) :=
    .of_isWeakEquivalence (kΦ a) (kΨ a) (w a)
  obtain ⟨η, ε, h₂, rfl, rfl⟩ := exists_unitCounitCellOf_of_map (chainsMap F) (rows _) (rows _) h₁
  have two {η : HoArrow (chains Φ _⦋1⦌)} {η' : HoArrow (chains Ψ _⦋1⦌)}
      (e : HoArrow.edgeClass (η.map ((chainsMap F).app (op ⦋1⦌))) = HoArrow.edgeClass η')
      (h : IsTwoMorphism η') : IsTwoMorphism η := by
    have key (i : Fin 2) (hi : (η'.map ((chains Ψ).δ i)).IsIso) :
        (η.map ((chains Φ).δ i)).IsIso := by
      refine .of_map ((chainsMap F).app (op ⦋0⦌)) (kΦ _) (kΨ _) (w _)
        (isIso_of_edgeClass_eq (fun n => kΨ _ (op ⦋n⦌)) ?_ hi)
      rw [← map_chainsMap_map_δ, edgeClass_map, edgeClass_map, e]
    exact ⟨key 1 h.1, key 0 h.2⟩
  refine ⟨ω, η, ε, h₂, two eη hη', two eε hε', (w (op ⦋1⦌) (op ⦋0⦌)).bijective_mapπ₀.1 ?_⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, chainsMap_chainPoint, ← edgeOf_map, ← hf]
  exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) hc).trans (SSet.mapπ₀_mk _ _))

end Reflection

end Supplements

end
