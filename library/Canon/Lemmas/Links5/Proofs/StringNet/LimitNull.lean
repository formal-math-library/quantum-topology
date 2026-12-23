/-
Limits of a local function at a null combination of topological graphs.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.CommonPicture
import Canon.Lemmas.Links5.Proofs.StringNet.LimitIsotopy
import Canon.Lemmas.Links5.Proofs.StringNet.PictureOutside
import Canon.Lemmas.Links5.Proofs.StringNet.PLPictures
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.PictureLegs

/-!
# Limits at a null combination

The limits of a local function of piecewise-linear graphs at the topological graphs of a null
combination, with the coefficients, add up to zero: the topological graphs are moved to
piecewise-linear ones that form a null combination.

## Main results

* `Links5.StringNet.IsLocal.sum_isLimit_eq_zero`: null combinations of topological graphs.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation GraphData ColouredGraph)
open BordismPresentation.StringNets (IsUnitCentral)
open Canon.StringNet (SlicedNet IsEmbeddedSquare unitSquare openUnitSquare)

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U W W' F F' O : Set S}

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C] {X : Type*}
  [AddCommGroup X] [Module k X] {f : ColouredGraph C σ U → X}

attribute [local instance] PivotalCategoryB.toOther

/-- **The limits of a local function at a null combination** of topological graphs add up to
zero. -/
theorem IsLocal.sum_isLimit_eq_zero (hC : IsUnitCentral C) (hf : IsLocal k W f) (hU : IsOpen U)
    (hW : IsOpen W) (hUF : U ⊆ W ∪ interior F) (hF : IsClosed F) (hF' : IsClosed F')
    (hFF : F ⊆ interior F') (hO : IsOpen O) (hFO : F' ⊆ O) (hW' : IsOpen W') (hWU : W' ⊆ U)
    (hWW : W' ⊆ W) (hWO : Disjoint W' O) {n : ℕ} {x : Fin n → k}
    {G : Fin n → Canon.StringNet.ColouredGraph (topOrientation σ) U
      (∅ : Canon.StringNet.BoundaryValue S C)} {D : Fin n → GraphData C S}
    (hD : ∀ i, (G i).toGraphData = topData (D i)) (hDO : ∀ i, IsPLIn σ U O (D i))
    {L : List (C × Bool)} {h : Fin n → ℂ → S} {N : Fin n → SlicedNet C L}
    (hh : ∀ i, IsEmbeddedSquare (topOrientation σ) W' (h i))
    (hp : ∀ i, (G i).Presents (h i) (N i))
    (hside : ∀ i j, EqOn (h i) (h j) (unitSquare \ openUnitSquare))
    (himage : ∀ i j, h i '' unitSquare = h j '' unitSquare)
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h i '' unitSquare))
    (hv : ∑ i, x i • (N i).value = 0) {c : Fin n → X} (hc : ∀ i, IsLimit F f (D i) (c i)) :
    ∑ i, x i • c i = 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  obtain ⟨g, Q, hg, hGQ, hQ, hQa⟩ := exists_isPicture hW' hWU ⟨0, hn⟩ hh hp hside himage ha
  replace hGQ := fun i => (hGQ i).mono (F' := O) (disjoint_right.1 hWO)
  choose DQ hDQ using fun i => exists_eq_topData (Q i).toGraphData
  have hDQO : ∀ i, IsPLIn σ U O (DQ i) := fun i =>
    (hDO i).of_isIsotopicRel hO (hD i) (hDQ i) (hGQ i)
  obtain ⟨Γ, Q', hiso, hΓ, hΓa⟩ := exists_pl_pictures hU ⟨0, hn⟩ (hg.mono hWU) hDQ hQ
    (fun i j => agreeOutside_squeeze (hQ i) (hQ j) (hQa i j)) hF' hO hFO hDQO
  choose DQ' hDQ' using fun i => exists_eq_topData (Q' i).toGraphData
  -- the limits are the values at the piecewise-linear graphs
  have hFO' : F ⊆ O := (hFF.trans interior_subset).trans hFO
  have hcΓ : ∀ i, f (Γ i) = c i := fun i => by
    have h1 := hf.isLimit_of_isIsotopicRel hC hU hW hF hUF hO hFO' (hD i) (hDQ i) (hDO i) (hGQ i)
      (hc i)
    have h2 := (hDQO i).mono (interior_subset.trans hFO)
    have h3 := hf.isLimit_of_isIsotopicRel hC hU hW hF hUF isOpen_interior hFF (hDQ i) (hDQ' i) h2
      ((hiso i).1.mono interior_subset) h1
    exact (hf.isLimit_of_isIsotopicRel hC hU hW hF hUF isOpen_interior hFF (hDQ' i) rfl
      (h2.of_isIsotopicRel isOpen_interior (hDQ i) (hDQ' i) ((hiso i).1.mono interior_subset))
      ((hiso i).2.mono interior_subset) h3).eq
  obtain ⟨Lg, θ, hθ⟩ := exists_hasValue_of_presents hC σ U L
  have h0 : ∑ i, x i • ((N i).value ≫ θ) = 0 := by
    simp_rw [← Linear.smul_comp, ← Preadditive.sum_comp, hv, Limits.zero_comp]
  simpa only [hcΓ] using hf.null (isEmbeddedDisc_squeeze (hg.mono hWW)) (fun i =>
    hθ (Γ i) _ (N i) (isEmbeddedDisc_squeeze (hg.mono hWU)) (hΓ i)) hΓa h0

end Links5.StringNet
