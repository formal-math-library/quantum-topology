/-
Cells between maps of algebras as modifications.
-/
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Functors.TransformationDiagrams
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.ModificationDiagrams
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.DiscreteCells

/-!
# Cells between maps of algebras as modifications

A map between algebras with `n` compatible multiplications in the rows of a bicategory is a
transformation between their diagrams.  A cell between two such maps with fixed ends is a
modification between their transformations that is an identity over the sides.

## Main results

* `PrTensor.AlgebraPoints.exists_curry_chainDiagram_eq`: the modification of a cell.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial SSet MonoidalCategory Opposite Bicategory Published2.DuskinNerve
open CartesianMonoidalCategory (fst)
open InfinityCat HigherCat HigherCat.Bridge
open ComparisonTheorems.TCPresentation hiding IsUnitCell exists_edge_of_diagram
open ComparisonTheorems.TCPresentation.Diagrams (restrictFunctor restrictMap)

namespace PrTensor.AlgebraPoints

section Modifications

variable {B : Type v} [Bicategory.{w, w'} B] {S : SSet.{u}} {X Y : Diagrams S B} {σ τ : X ⟶ Y}

/-- A diagram of chains that is constant over a map is so after a map of the lengths. -/
theorem comap_reindex_eq {S' S₀ : SSet.{u}} {l l' : SimplexCategory} {f : l' ⟶ l}
    {D : Diagram S (Chains B l)} {D' : Diagram S (Chains B l')} (hD : Chains.reindex f D = D')
    {φ : S' ⟶ S} {V : Diagram S₀ B} {ψ : S' ⟶ S₀}
    (h : D.comap φ = (Chains.constDiagram l V).comap ψ) :
    D'.comap φ = Chains.constDiagram l' (V.comap ψ) := by
  subst hD
  exact congrArg (Chains.reindex f) h

/-- A diagram of chains of length one that is constant at the ends is that of a modification between
the transformations at its places. -/
theorem exists_curry_eq_of_eval {D : Diagram (S ⊗ Δ[1]) (Chains B ⦋1⦌)}
    (hσ : curry (Chains.eval 0 D) = arrowDiagram σ) (hτ : curry (Chains.eval 1 D) = arrowDiagram τ)
    (h : ∀ p, ∃ V : Diagram S B, D.comap (inclAt S (stdSimplex.obj₀Equiv.symm p)) =
      Chains.constDiagram ⦋1⦌ V) :
    ∃ u : σ ⟶ τ, curry D = arrowDiagram (Chains.ofChain (ComposableArrows.mk₁ u)) := by
  obtain ⟨V, hV⟩ := h 0
  obtain ⟨V', hV'⟩ := h 1
  obtain rfl : V = X.as := (congrArg (Chains.eval 0) hV).symm.trans ((comap_ι₀_eq
    (Chains.eval 0 D)).trans (congrArg (fun W => (W.obj (stdSimplex.obj₀Equiv.symm 0)).as) hσ))
  obtain rfl : V' = Y.as := (congrArg (Chains.eval 0) hV').symm.trans ((comap_ι₁_eq
    (Chains.eval 0 D)).trans (congrArg (fun W => (W.obj (stdSimplex.obj₀Equiv.symm 1)).as) hσ))
  obtain ⟨F, hF⟩ := Chains.exists_curry_eq_ofChain hV hV'
  obtain ⟨σ', τ', u, rfl⟩ := ComposableArrows.mk₁_surjective F
  obtain rfl : σ' = σ := Supplements.arrowDiagram_injective
    ((Supplements.curry_eval_of_curry hF 0).symm.trans hσ)
  obtain rfl : τ' = τ := Supplements.arrowDiagram_injective
    ((Supplements.curry_eval_of_curry hF 1).symm.trans hτ)
  exact ⟨u, hF⟩

/-- A modification is an identity over the parts of the shape over which its diagram is a constant
chain. -/
theorem exists_restrictFunctor_map_eq {D : Diagram (S ⊗ Δ[1]) (Chains B ⦋1⦌)} {u : σ ⟶ τ}
    (hD : curry D = arrowDiagram (Chains.ofChain (ComposableArrows.mk₁ u))) {A : SSet.{u}}
    {g : A ⟶ S} {V : Diagram (A ⊗ Δ[1]) B}
    (h : D.comap (g ▷ Δ[1]) = Chains.constDiagram ⦋1⦌ V) :
    ∃ h, (restrictFunctor g X Y).map u = eqToHom h := by
  have hV (i : Fin 2) : (Chains.eval i D).comap (g ▷ Δ[1]) = V := congrArg (Chains.eval i) h
  have key {ρ ρ' : X ⟶ Y} {M M' : Diagram (S ⊗ Δ[1]) B} (hM : curry M = arrowDiagram ρ)
      (hM' : curry M' = arrowDiagram ρ') (h : M.comap (g ▷ Δ[1]) = M'.comap (g ▷ Δ[1])) :
      restrictMap g ρ = restrictMap g ρ' := by
    refine Supplements.arrowDiagram_injective ?_
    rw [← restrictDiagram_arrowDiagram, ← restrictDiagram_arrowDiagram, ← hM, ← hM',
      ← curry_comap_whiskerRight, ← curry_comap_whiskerRight, h]
  have h₀ : restrictMap g σ = restrictMap g τ := key (Supplements.curry_eval_of_curry hD 0)
    (Supplements.curry_eval_of_curry hD 1) ((hV 0).trans (hV 1).symm)
  refine ⟨h₀, Diagrams.modification_ext fun a => ?_⟩
  have h₁ := (Chains.comap_eq_constDiagram_iff hD g hV).1 h a
  refine Eq.trans ?_ (Diagrams.eqToHom_app h₀ a).symm
  have h₂ := congr_arg_heq (fun F : ComposableArrows _ 1 => F.map' 0 1) h₁
  exact eq_of_heq (h₂.trans (eqToHom_heq_id_dom _ _ _).symm)

end Modifications

variable {B : Type v} [Bicategory.{w, w'} B] {n : ℕ} {K : Fin (n + 1 + 1) → SimplexCategory}
  {I : Fin n → SimplexCategory} {X : NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)}
  (j : X ⟶ (rowsAmbient (rows B) n).obj (1 : ℕ)) (γ : I ≅ algebraIndex K) (δ : ⦋1⦌ ≅ mapLength K)
  (ε : ⦋1⦌ ≅ chainLength K) {H : SSet.{max v w w'}} {m : H ⟶ X.obj (op K)}
  (hm : IsCellInclusion X m)

/-- The diagram of a cell between two maps of algebras. -/
def chainDiagram (y : (X.obj (op K)) _⦋0⦌) :
    Diagram (NDelta.over.{max v w w'} I ⊗ Δ[1]) (Chains B ⦋1⦌) :=
  Chains.reindex ε.hom (pointDiagram j (shapeIso γ δ).hom y)

/-- The diagrams at the places of a cell between two maps are those of its ends. -/
theorem mapDiagram_map_eq_eval {K₀ : Fin (n + 1 + 1) → SimplexCategory}
    {I₀ : Fin n → SimplexCategory} {b₀ : SimplexCategory} {γ : I ≅ algebraIndex K}
    {δ : ⦋1⦌ ≅ mapLength K} {ε : ⦋1⦌ ≅ chainLength K} {γ₀ : I₀ ≅ algebraIndex K₀}
    {δ₀ : b₀ ≅ mapLength K₀} {u : K₀ ⟶ K} {f : I₀ ⟶ I} {g : b₀ ⟶ ⦋1⦌}
    (hf : f ≫ γ.hom = γ₀.hom ≫ (initFunctor n).map ((takeFunctor (n + 1) 1).map u))
    (hg : g ≫ δ.hom = δ₀.hom ≫ (takeFunctor (n + 1) 1).map u (Fin.last n)) {i : Fin 2}
    (hi : ε.hom.toOrderHom i = ((dropFunctor (n + 1) 1).map u 0).toOrderHom 0)
    (y : (X.obj (op K)) _⦋0⦌) : mapDiagram j γ₀ δ₀ ((X.map u.op).app _ y) =
      (Chains.eval i (chainDiagram j γ δ ε y)).comap (shapeMap f ⊗ₘ SSet.stdSimplex.map g) := by
  have h {S : SSet.{max v w w'}} (D : Diagram S (Chains B (chainLength K))) :
      Chains.eval i (Chains.reindex ε.hom D) =
        Chains.eval (((dropFunctor (n + 1) 1).map u 0).toOrderHom 0) D := by
    rw [← hi]
    rfl
  exact (eval_pointDiagram_map j (shapeMap_comp_eq hf hg) y 0).trans
    (congrArg (Diagram.comap _) (h _)).symm

include hm

/-- A cell with fixed ends between two maps of algebras is a modification between their
transformations that is an identity over the sides. -/
theorem exists_curry_chainDiagram_eq (z : H _⦋0⦌)
    {D : Diagram (NDelta.over.{max v w w'} I ⊗ Δ[1]) (Chains B ⦋1⦌)}
    (hD : chainDiagram j γ δ ε (m.app _ z) = D) {A A' : Diagrams (NDelta.over.{max v w w'} I) B}
    {σ τ : A ⟶ A'} (hσ : curry (Chains.eval 0 D) = arrowDiagram σ)
    (hτ : curry (Chains.eval 1 D) = arrowDiagram τ) :
    ∃ u : σ ⟶ τ, curry D = arrowDiagram (Chains.ofChain (ComposableArrows.mk₁ u)) ∧
      ∀ i, I i ≠ ⦋0⦌ → ∀ ⦃I' : Fin n → SimplexCategory⦄ (f : I' ⟶ I), IsSide i f →
        ∃ h, (restrictFunctor (shapeMap f) A A').map u = eqToHom h := by
  obtain ⟨u, hu⟩ := exists_curry_eq_of_eval hσ hτ fun p => by
    obtain ⟨V, hV⟩ := exists_comap_inclAt_eq j γ δ
      (hm.hasDegenerateEnds _ (mapLength_ne_zero δ) z) p
    exact ⟨V, comap_reindex_eq hD (ψ := 𝟙 _) hV⟩
  refine ⟨u, hu, fun i hi I' f hf => ?_⟩
  obtain ⟨V, hV⟩ := exists_comap_pointDiagram_eq j γ δ (hm.hasDegenerateEnds i.castSucc.castSucc
    (fun h => hi ((SimplexCategory.skeletal ⟨Pi.isoApp γ i⟩).trans h)) z) f hf.1
  exact exists_restrictFunctor_map_eq hu (comap_reindex_eq hD hV)

end PrTensor.AlgebraPoints
