/-
Labels of the two seamed trees and the slide of the renumbered right tree.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.GluedLabels
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SeamedSlides
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SpineRenumber

/-!
# The labels of both seamed trees

Glued paths on the two seamed trees, whose circles are cut alike, give labels on the right tree
and new labels for both slides.  With them the right tree renumbers, keeping the value of a band
along its spine, and its second path slides between.

## Main results

* `exists_seamed_labels`: the labels.
* `exists_slidBand_renumbered`: the renumbered right tree and its slide.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open Set Function Manifold TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open BordismB Oriented Oriented.CobBicat BordismPresentation.Model PlanarDomain
open ShortProofs.TuraevViro TuraevViro.Surfaces
open scoped Manifold ContDiff ComplexConjugate unitInterval

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ιm : BordismB.carrier m → ℂ} {ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ}
  {ιL : BordismB.carrier (leftTree m) → ℂ} {ιR : BordismB.carrier (rightTree m) → ℂ}
  {reversed : Bool} {κ : Type}
  {p : κ → (circle.sum ((circle.sum circle).sum circle).reverse).carrier} {N : ℕ}

/-- **The labels of the seamed trees.**  The vertices of the left tree are their own labels; the
right tree gets labels which agree with them on the circles and the third path and are monotone
along the steps of its paths, and both slides get new labels. -/
theorem exists_seamed_labels (hM : IsTreeModels m ιm ιC ιL ιR) (hN : 2 ≤ N)
    {T : SurfaceTriangulation reversed (seamedLeft m).bendIn p}
    {T₂ : SurfaceTriangulation reversed (seamedRight m).bendIn p}
    {φ : Fin T.triangulation.numVertices → Fin T₂.triangulation.numVertices}
    (hφ : SurfaceTriangulation.IsCircleMap T T₂ φ)
    {v : Fin 3 → Fin (N + N + 1 + 1) → Fin T.triangulation.numVertices}
    {w : Fin 3 → Fin (N + N + 1 + 1) → Fin T₂.triangulation.numVertices}
    (hv : ∀ l, Function.Injective (v l)) (hw : ∀ l, Function.Injective (w l))
    {α : Fin 3 → ℝ → (seamedLeft m).carrier} {β : Fin 3 → ℝ → (seamedRight m).carrier}
    (hαv : ∀ l,
      IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph (v l) (α l))
    (hβw : ∀ l,
      IsPathCurve (L := T₂.triangulation.complex) T₂.triangulation.toHomeomorph (w l) (β l))
    (hα : ∀ l, IsLowerArc (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144)
      ((seamedLeft m).outCollar (halfLineMk 0, (1 : Circle))) (leftMark m l) (α l))
    (hβ : ∀ l, IsLowerArc (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
      ((seamedRight m).outCollar (halfLineMk 0, (1 : Circle))) (rightMark m l) (β l))
    (hv₁ : ∀ c : Fin (N + N), v 1 c.castSucc.succ ∉ range (v 2))
    (hw₀ : ∀ c : Fin (N + N), w 0 c.castSucc.succ ∉ range (w 2)) (hw₀' : w 0 0 = w 2 0)
    (hshared : ∀ c : Fin (N + N + 1 + 1), (c : ℕ) ≤ N + 1 → w 1 c = w 2 c)
    (hw₁ : ∀ c : Fin (N + N), N + 1 ≤ (c : ℕ) → w 1 c.castSucc.succ ∉ range (w 2))
    (hupv : ∀ l (c : Fin (N + N + 1)),
      v l c.castSucc < v l c.succ ↔ (c : ℕ) + 1 ≠ N ∧ (c : ℕ) + 1 ≠ N + N + 1)
    (hupw : ∀ l (c : Fin (N + N + 1)),
      w l c.castSucc < w l c.succ ↔ (c : ℕ) + 1 ≠ N ∧ (c : ℕ) + 1 ≠ N + N + 1) :
    (∀ l, φ (v l 0) = w l 0) ∧ (∀ l, φ (v l (Fin.last _)) = w l (Fin.last _)) ∧
    ∃ (ρ : Fin T₂.triangulation.numVertices → ℕ) (z : Fin (N + N) → ℕ), Function.Injective ρ ∧
      (∀ i, T.OnCircles {i} → ρ (φ i) = i) ∧ (∀ c, ρ (w 2 c) = v 2 c) ∧
      (∀ c : Fin (N + N), ρ (w 0 c.castSucc.succ) = z c) ∧
      StrictMonoOn ρ {x | T₂.OnCircles {x}} ∧
      (Function.Injective z ∧
        (∀ c, z c ∉ range (Fin.val : Fin T.triangulation.numVertices → ℕ)) ∧
        Function.Injective (fun c : Fin (N + N) => (v 1 c.castSucc.succ : ℕ)) ∧
        ∀ c : Fin (N + N), (v 1 c.castSucc.succ : ℕ) ∉ range ρ) ∧
      ∀ a b, (T₂.OnCircles {a} ∧ T₂.OnCircles {b}) ∨
        (∃ l, ∃ c : Fin (N + N + 1), (a = w l c.castSucc ∧ b = w l c.succ) ∨
          (b = w l c.castSucc ∧ a = w l c.succ)) → (a < b ↔ ρ a < ρ b) := by
  obtain ⟨hstart, hlast⟩ := circleMap_treePaths hφ hαv hβw hα hβ
  refine ⟨hstart, hlast, exists_tree_labels hφ hv hw (fun l c => ?_) (fun l c => ?_) hstart hlast
    hv₁ hw₀ hw₀' (j := N + 1) (by omega) hshared hw₁
    (up := fun c => (c : ℕ) + 1 ≠ N ∧ (c : ℕ) + 1 ≠ N + N + 1)
    ⟨by simp; omega, by simp; omega⟩ ⟨by simp; omega, by simp; omega⟩ (fun h => h.2 (by simp))
    (hupv 2) hupw⟩
  · exact (hα l).onCircles_iff (S := (seamedLeft m).bendIn) (rimPoints_seamedLeft_eq hM)
      (mem_rimPoints_of_eq_one (outCollar_zero_of_isAxialModel (isAxialModel_seamedLeft hM) 1))
      ((mem_rimPoints_seamedLeft_iff hM _).2 (Or.inl (by fin_cases l <;> exact ⟨_, rfl⟩)))
      (hαv l) c
  · exact (hβ l).onCircles_iff (S := (seamedRight m).bendIn) (rimPoints_seamedRight_eq hM)
      (mem_rimPoints_of_eq_one (outCollar_zero_of_isAxialModel (isAxialModel_seamedRight hM) 1))
      ((mem_rimPoints_seamedRight_iff hM _).2 (Or.inl (by fin_cases l <;> exact ⟨_, rfl⟩)))
      (hβw l) c

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  {Y : ι → Center C}
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {Rm : Type} [Finite Rm] [Nonempty Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι'']
  {idx : ι'' → ι} {V : Type*} [LinearOrder V] [Infinite V] {ΓV : Set (V × V)} {jV : Rm → V × V}
  {q : ι → (circle.sum ((circle.sum circle).sum circle).reverse).carrier}
  {S₀ : BordismB (ClosedOrientedManifold.empty 1)
    (circle.sum ((circle.sum circle).sum circle).reverse)}
  {T₀ : SurfaceTriangulation false S₀ q}
  {F₀ : (∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}
  {L n : ℕ} {z : Fin n → V}

open Classical in
/-- **The right tree renumbered and slid.**  For labels monotone on the circles and along the
steps, some renumbering has monotone labels and the spine, the paths and the value, and its second
path slides between to a chord with any labels off the surface. -/
theorem exists_slidBand_renumbered [Nonempty ι] [T2Space (seamedRight m).carrier]
    [PreconnectedSpace (seamedRight m).carrier] (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree)
    (hM : IsTreeModels m ιm ιC ιL ιR) {W : TwoBordism S₀ (seamedRight m).bendIn}
    {T : SurfaceTriangulation false (seamedRight m).bendIn q}
    {ρ : Fin T.triangulation.numVertices → V} (hρ : Function.Injective ρ)
    (hcirc : StrictMonoOn ρ {a | T.OnCircles {a}})
    (hfull : IsFullSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hΓV : ∀ e ∈ ΓV, e.1 ∈ ρ '' {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x} ∧
      e.2 ∈ ρ '' {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x})
    {v : Fin 3 → Fin (L + 1 + 1) → Fin T.triangulation.numVertices}
    (hv : ∀ l, Function.Injective (v l))
    (hve : ∀ l (a : Fin (L + 1)),
      ∃ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV ∧
        d.1 = (v l a.castSucc, v l a.succ))
    (hcov : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV →
      (∃ l, ∃ a : Fin (L + 1),
        ({d.1.1, d.1.2} : Finset _) = {v l a.castSucc, v l a.succ}) ∨
      T.OnCircles {d.1.1, d.1.2})
    {α : Fin 3 → ℝ → (seamedRight m).carrier}
    (hαv : ∀ l,
      IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph (v l) (α l))
    (hord : ∀ a b, (T.OnCircles {a} ∧ T.OnCircles {b}) ∨
      (∃ l, ∃ c : Fin (L + 1), (a = v l c.castSucc ∧ b = v l c.succ) ∨
        (b = v l c.castSucc ∧ a = v l c.succ)) → (a < b ↔ ρ a < ρ b))
    (hα : ∀ l, IsLowerArc (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
      ((seamedRight m).outCollar (halfLineMk 0, (1 : Circle))) (rightMark m l) (α l))
    (hmark : ∀ l, (ιR ∘ seamedRightMap m) (rightMark m l) =
        ((rightCentres l + 1 / 144 : ℝ) : ℂ) ∧
      rightMark m l ∈ rimPoints (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144)
    (hbranch : ∀ l, l ≠ 1 → l ≠ 0 → rightCentres l + 1 / 144 ∈ Ioo (rightCentres 1 + 1 / 144) 1 ∧
      ∃ t ∈ Ico (0 : ℝ) 1, MapsTo (α l) (Icc 0 t) (α 1 '' Icc 0 1) ∧
        ∀ s ∈ Ioo t 1, α l s ∉ α 1 '' Icc 0 1)
    (happ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α 0 s ≠ α 1 t)
    (hn : 0 < n) (hz : Function.Injective z) (hzw : ∀ l, z l ∉ range ρ)
    (h : HasBandValue W T₀ Y r D Sh idx ΓV jV F₀ T ρ) :
    ∃ (T' : SurfaceTriangulation false (seamedRight m).bendIn q)
      (τ : Fin T.triangulation.numVertices ≃ Fin T'.triangulation.numVertices),
      SurfaceTriangulation.IsCircleMap T T' τ ∧ StrictMono (ρ ∘ τ.symm) ∧
      HasBandValue W T₀ Y r D Sh idx ΓV jV F₀ T' (ρ ∘ τ.symm) ∧
      IsFullSpine T'.closure.toMap (range Sum.inl)
        (labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex (ρ ∘ τ.symm) ΓV) ∧
      IsSphereSpine T'.closure.toMap (range Sum.inl)
        (labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex (ρ ∘ τ.symm) ΓV) ∧
      (∀ l, Function.Injective (τ ∘ v l)) ∧
      (∀ l, IsPathCurve (L := T'.triangulation.complex) T'.triangulation.toHomeomorph
        (τ ∘ v l) (α l)) ∧
      ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U)
        (π : U → Fin T'.triangulation.numVertices) (w : List U),
        rimImage π w = {x | OnSpine T'.closure.toMap
          (labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex (ρ ∘ τ.symm) ΓV)
            x} ∧
        (∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c) ∧
        (pairEdges _ (sides (w.map π)) =
          labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex (ρ ∘ τ.symm) ΓV ∧
        ∃ E : Finset (Finset U), Disc w E ∧ IsImmersed π w E ∧
          ∀ s, s ∈ T'.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ E, s ⊆ t.image π) ∧
        HasSlidChord (S := (seamedRight m).bendIn) (HasBandValue W T₀ Y r D Sh idx ΓV jV F₀) T'
          (ρ ∘ τ.symm) π w (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
          ((seamedRight m).outCollar (halfLineMk 0, (1 : Circle))) (rightMark m)
          (fun l => τ ∘ v l) α 1 z := by
  have : PreconnectedSpace (seamedRight m).bendIn.carrier :=
    inferInstanceAs (PreconnectedSpace (seamedRight m).carrier)
  have : T2Space (seamedRight m).bendIn.carrier :=
    inferInstanceAs (T2Space (seamedRight m).carrier)
  obtain ⟨T', τ, hτ, hρ', h', hfull', hs', hΓV', hve', hcov', hαv'⟩ :=
    exists_renumbered_paths Y r D hD hρ hcirc hfull hs hΓV (fun _ => L.succ_pos) hve hcov hαv
      hord h
  have hvτ : ∀ l, Function.Injective (τ ∘ v l) := fun l => τ.injective.comp (hv l)
  exact ⟨T', τ, hτ, hρ', h', hfull', hs', hvτ, hαv',
    exists_slidBand_seamedRight hD hT₀ hM hρ' hfull' hs' hΓV' hvτ hve' hcov' hαv' hα hmark
      hbranch happ hn hz (fun l hl => hzw l (range_comp_subset_range _ _ hl)) h'⟩

end ShortProofs.TuraevViroExtended

end
