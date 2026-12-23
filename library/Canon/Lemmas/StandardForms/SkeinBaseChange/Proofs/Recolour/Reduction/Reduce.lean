/-
Recolouring of loose data reduced to coherent data by pairs.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.RecolourGraph
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Reduction.Glue

/-!
# Recolouring reduced to coherent data

A change of colours of coherent data by pairs with scaled coupons gives one of all loose data:
the ribbons are cut at their middles, where coupons are put in, and in either colours the new
graph has the value of the old one.

## Main results

* `StandardForms.SkeinBaseChange.map_eq_map_of_cut`: middles of value one may be left out.
* `StandardForms.SkeinBaseChange.prod_smul_eq_recolour_of_coherent`: the reduction.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists RibbonDiagramB
open LatticeConjectures.Skein RibbonSkein
open scoped ContDiff Manifold

universe v u w

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] {k : Type w} [CommRing k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {W : Type*} [AddCommGroup W] [Module k W] {f : InManifold C o → W}
  {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} {S : Shape C}
  {sgn : Fin S.graph.ribbons → Bool}

/-- Expressions of value one at the middles of cut ribbons may be left out. -/
theorem map_eq_map_of_cut (hθ : TensorCat.IsRibbon θ) (hf : IsRegionInvariant k θ univ f)
    (hψ : IsSpaceChart o ψ N) (hS : S.IsLoose) (hN : shapePoints S ⊆ N)
    (B : MiddleBoxes S sgn N) {K : (cutGraph S.graph).Colouring C} {K₀ : S.graph.Colouring C}
    (hr : ∀ i, K.ribbon i = K₀.ribbon (pieceRibbon _ (pieceAt S.graph i)))
    (hc : ∀ c, Arrow.mk (K.coupon c) = Arrow.mk (K₀.coupon c))
    (D : ∀ r, RibbonDiagramB C (.of (K₀.ribbon r, S.graph.dir r == sgn r))
      (.of (K₀.ribbon r, S.graph.dir r == sgn r)))
    (hD : ∀ r, eval θ (D r) = 𝟙 _) {T₀ T₁ : InManifold C o}
    (h₀ : T₀.figure = RibbonGraphB.Figure.image I ψ
      (shapeFigure (Shape.mk S.graph K₀ S.strand S.framing S.plaque)))
    (h₁ : T₁.figure = RibbonGraphB.Figure.image I ψ
      (shapeFigure (cutShape B K) ⊔ ⨆ r, (D r).figure.map (B.box r))) :
    f T₁ = f T₀ := by
  have hcol : ∀ r e, K.ribbon (midBase S.graph (r, e)).1 =
      if (e != sgn r) then K₀.ribbon r else K₀.ribbon r := fun r e =>
    (hr _).trans ((congrArg K₀.ribbon (pieceRibbon_midBase S.graph (r, e))).trans (ite_self _).symm)
  have hout := isOuter_cutShape B hS (K := K) hcol
  have hNK := shapePoints_cutShape_subset B hS (K := K) hN
  obtain ⟨Φ, hΦ⟩ := hf.exists_multilinearMap (hψ := hψ) (hσ := B.isBoxes) (hσN := B.range_box)
    (hS := hout) (hN := hNK) hθ (subset_univ _) fun _ => subset_univ _
  have e₁ : T₁ = boxGraph hψ B.isBoxes B.range_box hout hNK D :=
    InManifold.ext_figure (h₁.trans (figure_boxGraph D).symm)
  have e₀ : T₀ = boxGraph hψ B.isBoxes B.range_box hout hNK
      fun r => RibbonDiagramB.id (.of (K₀.ribbon r, S.graph.dir r == sgn r)) := by
    refine InManifold.ext_figure (h₀.trans ?_)
    rw [figure_boxGraph, ← figure_cutShape_sup B hS hr hc]
    rfl
  rw [e₁, e₀, hΦ, hΦ]
  exact congrArg Φ (funext fun r => (hD r).trans (eval_id _ _).symm)

/-- A product of scalars that act injectively acts injectively. -/
theorem injective_prod_smul {ι : Type*} [Fintype ι] {s : ι → k}
    (hs : ∀ i, Function.Injective fun x : W => s i • x) :
    Function.Injective fun x : W => (∏ i, s i) • x := by
  classical
  suffices h : ∀ t : Finset ι, Function.Injective fun x : W => (∏ i ∈ t, s i) • x from h _
  intro t
  induction t using Finset.induction_on with
  | empty => simp [Function.Injective]
  | insert i t hi ih =>
    intro x y h
    simp only [Finset.prod_insert hi, mul_smul] at h
    exact ih (hs i h)

/-- **Recolouring reduced to coherent data.** If coherent data by pairs with scaled coupons change
their colours with the two products of scalars, then all loose data change their colours along
pairs of maps with scalar composites. -/
theorem prod_smul_eq_recolour_of_coherent
    (hcore : ∀ {S₂ : Shape (ColourPair C k)}, S₂.IsLoose → shapePoints S₂ ⊆ N → IsCoherent S₂ →
      (∀ c, ColourPair.IsScaled (Arrow.mk (S₂.colouring.coupon c))) →
      ∀ {T : InManifold (ColourPair C k) o},
        T.figure = RibbonGraphB.Figure.image I ψ (shapeFigure S₂) →
        (∏ c, (Arrow.mk (S₂.colouring.coupon c)).right.scalar) •
            f (mapGraph ColourPair.isStrictOnObjects_fst T) =
          (∏ c, (Arrow.mk (S₂.colouring.coupon c)).hom.weight) •
            f (mapGraph ColourPair.isStrictOnObjects_snd T))
    (hθ : TensorCat.IsRibbon θ) (hf : IsRegionInvariant k θ univ f) (hψ : IsSpaceChart o ψ N)
    (hS : S.IsLoose) (hN : shapePoints S ⊆ N) (K : S.graph.Colouring C)
    (u : ∀ r, S.colouring.ribbon r ⟶ K.ribbon r) (v : ∀ r, K.ribbon r ⟶ S.colouring.ribbon r)
    (s : Fin S.graph.ribbons → k) (huv : ∀ r, u r ≫ v r = s r • 𝟙 _)
    (hvu : ∀ r, v r ≫ u r = s r • 𝟙 _) (hs : ∀ r, Function.Injective fun x : W => s r • x)
    (a : Fin S.graph.coupons → k)
    (ha : ∀ c, baseMap S.graph v u c false ≫ S.colouring.coupon c ≫ baseMap S.graph u v c true =
      a c • K.coupon c)
    {T T' : InManifold C o} (hT : T.figure = RibbonGraphB.Figure.image I ψ (shapeFigure S))
    (hT' : T'.figure = RibbonGraphB.Figure.image I ψ
      (shapeFigure (Shape.mk S.graph K S.strand S.framing S.plaque))) :
    (∏ r with S.graph.annular r = false, s r) • f T = (∏ c, a c) • f T' := by
  obtain ⟨B⟩ := exists_middleBoxes hS (cutSense S.graph) hψ.isOpen hN
  obtain ⟨S₂, hloose, hN₂, hcoh, hsc, hright, hweight, ⟨D₁, hD₁, hfig₁⟩, D₂, hD₂, hfig₂⟩ :=
    exists_coherentCut K u v s huv hvu θ hS hN B ha
  have h := hcore hloose hN₂ hcoh hsc (figure_looseGraph hψ hloose hN₂)
  have e₁ : f (mapGraph ColourPair.isStrictOnObjects_fst (looseGraph hψ hloose hN₂)) = f T := by
    refine map_eq_map_of_cut hθ hf hψ hS hN B
      (K := mapColouring ColourPair.isStrictOnObjects_fst (cutColouring K u v s huv hvu a))
      (K₀ := S.colouring) (fun i => rfl) (fun c => ?_)
      D₁ hD₁ hT ?_
    · exact (mapColouring_arrow _ _ c).trans
        ((Assembly.arrow_mk_eqToHom _ _ _).trans (Assembly.arrow_mk_eqToHom _ _ _))
    · rw [figure_mapGraph, figure_looseGraph, mapFigure_image, hfig₁]
  have e₂ : f (mapGraph ColourPair.isStrictOnObjects_snd (looseGraph hψ hloose hN₂)) = f T' := by
    refine map_eq_map_of_cut hθ hf hψ hS hN B
      (K := mapColouring ColourPair.isStrictOnObjects_snd (cutColouring K u v s huv hvu a))
      (K₀ := K) (fun i => rfl) (fun c => ?_) D₂ hD₂ hT' ?_
    · exact (mapColouring_arrow _ _ c).trans
        ((Assembly.arrow_mk_eqToHom _ _ _).trans (Assembly.arrow_mk_eqToHom _ _ _))
    · rw [figure_mapGraph, figure_looseGraph, mapFigure_image, hfig₂]
  rw [e₁, e₂, hright, hweight] at h
  have hsplit : (∏ r, if S.graph.annular r then s r else s r * s r) =
      (∏ r, s r) * ∏ r with S.graph.annular r = false, s r := by
    rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => by cases S.graph.annular r <;> simp
  rw [hsplit, mul_comm (∏ c, a c), mul_smul, mul_smul] at h
  exact injective_prod_smul hs h

end StandardForms.SkeinBaseChange

end
