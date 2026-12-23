/-
The graph invariant of a modular category, with the components of the link coloured by the sum of
all simple objects.
-/
import Canon.DGGPR.Proofs.Local.PresentedExpression
import Canon.DGGPR.StateSpace.Proofs.Closed.Parts
import Canon.Lemmas.ReshetikhinTuraev.Proofs.VertexColours
import Canon.ReshetikhinTuraev.GraphTQFT

/-!
# The graph invariant with the Kirby object

Let `K` be the sum of the simple objects of a modular category and `ξ : K ⟶ K` the sum of the
projections to them, each times the dimension.  The invariant of a closed 3-manifold with a ribbon
graph is read from one coloured ribbon graph of the 3-sphere: each component of the link has the
colour `K` and one vertex coloured by `ξ`.

## Main definitions

* `ReshetikhinTuraev.IsWithVertices`: a diagram with a vertex on each of some ribbons.

## Main results

* `ReshetikhinTuraev.isGraphInvariant_iff_kirbyObject`.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram Metric
open DefectTQFT.RT
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace ReshetikhinTuraev

/-- The diagram `W` is the diagram `Λ` with a vertex coloured by `ξ` on each of its ribbons `κ j`,
which have the colour `K`: there are disjoint squares through which the ribbons `κ j` run upwards,
and on them the ribbon gives way to a coupon coloured by `ξ`. -/
def IsWithVertices {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {A B : Boundary C} (Λ : Diagram A B) {m : ℕ} (κ : Fin m → Fin Λ.graph.ribbons) {K : C}
    (ξ : K ⟶ K) (W : Diagram A B) : Prop :=
  ∃ (s : Fin m → ℝ × ℝ → ℝ × ℝ × ℝ) (x : Fin m → Bool → ℝ), Λ.HasChords s x (fun _ => K) ∧
    (∀ j, (fun q => s j (chord (x j false) (x j true) q)) '' Icc 0 1 ⊆
      Λ.strand (κ j) '' Icc 0 1) ∧
    W.figure = Λ.figure.vertices s x (fun _ => Arrow.mk ξ) univ

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {m : ℕ}
  {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin m → Fin Λ.graph.ribbons}

/-- **The value with vertices** is the sum over the colours of the annuli by simple objects. -/
theorem eval_eq_sum_of_isWithVertices (hθ : TensorCat.IsModular k θ)
    (hκ : Function.Injective κ) (hann : ∀ j, Λ.graph.annular (κ j) = true)
    {ι : Type*} [Fintype ι] {X : ι → C} (b : Limits.Bicone X) (t : ι → k)
    {W : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hW : IsWithVertices Λ κ (∑ i, t i • b.π i ≫ b.ι i) W)
    {G : RibbonDiagramB C .unit .unit} (hG : W.IsPresentedBy G) {y : k}
    (hy : RibbonDiagramB.eval θ G = y • 𝟙 (𝟙_ C)) {F : (Fin m → ι) → k}
    (hF : ∀ col, ∃ Λ' G', Λ.IsRecolouring κ (fun j => X (col j)) Λ' ∧ Λ'.IsPresentedBy G' ∧
      RibbonDiagramB.eval θ G' = F col • 𝟙 (𝟙_ C)) :
    y = ∑ col, (∏ j, t (col j)) * F col := by
  have := hθ.1.1.monoidalPreadditiveB
  have := hθ.1.1.monoidalLinear
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := hθ.1.1.unit_end
  obtain ⟨s, x, h, hs, hfig⟩ := hW
  let e : (Boundary.empty : Boundary C).evalObj ≅ 𝟙_ C :=
    RibbonDiagramB.rowEval FreeMonoidalCategory.unit
  have he (c : k) : e.hom ≫ (c • 𝟙 (𝟙_ C)) ≫ e.inv = c • 𝟙 _ := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  have hval {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
      {E : RibbonDiagramB C .unit .unit} (hE : D.IsPresentedBy E) {c : k}
      (hc : RibbonDiagramB.eval θ E = c • 𝟙 (𝟙_ C)) :
      D.presentedVal hθ.1.2 Boundary.isCentred_empty Boundary.isCentred_empty = c • 𝟙 _ :=
    (presentedVal_of_isPresentedBy hθ.1.2 hE).trans
      ((congrArg (fun f => e.hom ≫ f ≫ e.inv) hc).trans (he c))
  choose Wr hWr using fun col : Fin m → ι =>
    h.exists_figure_eq (fun j => b.π (col j) ≫ b.ι (col j)) finite_univ
  choose Λ' G' hΛ' hG' hF' using hF
  have key := h.presentedVal_eq_sum hθ.1.2 Boundary.isCentred_empty Boundary.isCentred_empty
    (t := t) (g := fun _ i => b.π i ≫ b.ι i) hfig hWr
  have hcol (col : Fin m → ι) :
      (Wr col).presentedVal hθ.1.2 Boundary.isCentred_empty Boundary.isCentred_empty =
        F col • 𝟙 _ :=
    (presentedVal_eq_of_retract hθ
      (fun j => ⟨b.ι (col j), b.π (col j), Limits.bicone_ι_π_self b _⟩) hκ hann h hs (hWr col)
      (hΛ' col)).trans (hval (hG' col) (hF' col))
  rw [hval hG hy] at key
  simp only [hcol, smul_smul, ← Finset.sum_smul] at key
  rw [← he, ← he, cancel_epi, cancel_mono] at key
  have ha (c : k) : algebraMap k (End (𝟙_ C)) c = c • 𝟙 (𝟙_ C) := Algebra.algebraMap_eq_smul_one c
  exact hu.1 ((ha _).trans (key.trans (ha _).symm))

/-- A diagram with vertices on given annuli exists. -/
theorem exists_isWithVertices {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {A B : Boundary C} (Λ : Diagram A B) {m : ℕ}
    {κ : Fin m → Fin Λ.graph.ribbons} (hκ : Function.Injective κ)
    (hdir : ∀ j, Λ.graph.dir (κ j) = true) {K : C} (hK : ∀ j, Λ.colouring.ribbon (κ j) = K)
    (ξ : K ⟶ K) : ∃ W, IsWithVertices Λ κ ξ W := by
  obtain ⟨s, x, h, hs⟩ := Λ.exists_hasChords hκ hdir
  simp only [hK] at h
  obtain ⟨W, hW⟩ := h.exists_figure_eq (fun _ => ξ) finite_univ
  exact ⟨W, s, x, h, hs, hW⟩

section Invariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {D : k}

/-- **The graph invariant with the Kirby object.**  Let `K = b.pt` be an object with all simple
objects as summands, for instance their direct sum.  The invariant of a closed 3-manifold with a
ribbon graph `T` is `δ^(n-σ) D^(-m-1) F(L ∪ T)`, where every component of the surgery link `L` is
coloured by `K` and has one vertex, coloured by the sum `ξ` of the projections to the simple objects
times their dimensions. -/
theorem isGraphInvariant_iff_kirbyObject [hf : Fintype (TensorCat.SimpleClass C)]
    (b : Limits.Bicone fun i : TensorCat.SimpleClass C => i.out) {T : InManifold C o} {n : ℤ}
    {z : k} : IsGraphInvariant k θ D T n z ↔
      (TensorCat.IsModular k θ ∧ ∀ X : C, Simple X → IsSimpleObject k X) ∧
        D ^ 2 = TensorCat.premodularDim k θ ∧
        ∃ (m : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
          (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
          (Λ W : Diagram (Boundary.empty : Boundary C) Boundary.empty)
          (κ : Fin m → Fin Λ.graph.ribbons) (G : RibbonDiagramB C .unit .unit) (y : k),
          CGP.IsSurgeryPresentation Tb φ Λ κ T ∧
          IsWithVertices Λ κ (∑ i, TensorCat.ribbonScalarDim k θ i.out • b.π i ≫ b.ι i) W ∧
          W.IsPresentedBy G ∧ RibbonDiagramB.eval θ G = y • 𝟙 (𝟙_ C) ∧
          z = anomalyFactor k θ D n * (surgeryFactor k θ D ((L.linkingMatrix fun j =>
            (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature m * y) := by
  have hscalar (hθ : TensorCat.IsModular k θ) (G : RibbonDiagramB C .unit .unit) :
      RibbonDiagramB.eval θ G =
        TensorCat.endScalar k (RibbonDiagramB.eval θ G : 𝟙_ C ⟶ 𝟙_ C) • 𝟙 (𝟙_ C) :=
    (TensorCat.endScalar_smul_id_eq hθ.1.1.unit_end _).symm
  constructor
  · rintro ⟨hθ, hD, inst, m, L, Tb, φ, Λ, κ, F, hΛ, hF, hz⟩
    obtain rfl := Subsingleton.elim inst hf
    have hann : ∀ j, Λ.graph.annular (κ j) = true := fun j => (hΛ.2.2.1 j).1
    let Λ₁ := Λ.recolourAnnuli hann fun _ => b.pt
    let κ₁ : Fin m → Fin Λ₁.graph.ribbons := κ
    obtain ⟨W, hW⟩ := exists_isWithVertices Λ₁ (κ := κ₁) hΛ.2.1 (fun j => (hΛ.2.2.1 j).2.1)
      (Λ.annuliColours_apply hΛ.2.1 fun _ => b.pt)
      (∑ i, TensorCat.ribbonScalarDim k θ i.out • b.π i ≫ b.ι i)
    obtain ⟨G, hG⟩ := W.exists_isPresentedBy_expression
    refine ⟨hθ, hD, m, L, Tb, φ, Λ₁, W, κ₁, G, _, hΛ.recolourAnnuli fun _ => b.pt, hW, hG,
      hscalar hθ.1 G, ?_⟩
    rw [hz, eval_eq_sum_of_isWithVertices (κ := κ₁) hθ.1 hΛ.2.1 hann b _ hW hG (hscalar hθ.1 G)
      fun col => ?_]
    obtain ⟨Λ', G', hΛ', h⟩ := hF col
    exact ⟨Λ', G', isRecolouring_of_isRecolouring (Λ.figure_recolourAnnuli hΛ.2.1 hann _)
      (fun _ => rfl) hΛ', h⟩
  · rintro ⟨hθ, hD, m, L, Tb, φ, Λ, W, κ, G, y, hΛ, hW, hG, hy, hz⟩
    have hann : ∀ j, Λ.graph.annular (κ j) = true := fun j => (hΛ.2.2.1 j).1
    choose Λ' hΛ' using fun col : Fin m → TensorCat.SimpleClass C =>
      Λ.exists_isRecolouring_of_annular κ hΛ.2.1 hann fun j => (col j).out
    choose G' hG' using fun col => (Λ' col).exists_isPresentedBy_expression
    have hF (col : Fin m → TensorCat.SimpleClass C) : ∃ Λ' G',
        Λ.IsRecolouring κ (fun j => (col j).out) Λ' ∧ Λ'.IsPresentedBy G' ∧
          RibbonDiagramB.eval θ G' = _ • 𝟙 (𝟙_ C) :=
      ⟨Λ' col, G' col, hΛ' col, hG' col, hscalar hθ.1 _⟩
    refine ⟨hθ, hD, inferInstance, m, L, Tb, φ, Λ, κ, _, hΛ, hF, ?_⟩
    rw [hz, eval_eq_sum_of_isWithVertices hθ.1 hΛ.2.1 hann b _ hW hG hy hF]

end Invariant

end ReshetikhinTuraev

end
