import Canon.Topology.ManifoldGraph.Basic

/-!
# Embeddings of labelled graphs given cell by cell

A labelled embedding of graphs in manifolds is built from a smooth embedding of the manifolds
that carries each cell of the first graph along a cell of the second and whose image is, on the
second graph, an open set.  The identity is the first case.  The file also gives the empty graph
and records that a graph with boundary in the isotopy class of a graph without vertices and cells
has empty support.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H₁ H₂ : Type*}
  [TopologicalSpace H₁] [TopologicalSpace H₂] {I₁ : ModelWithCorners ℝ E H₁}
variable {I₂ : ModelWithCorners ℝ E H₂} {M₁ : Type*} {M₂ : Type*}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
variable {Λ : Type*} {τ : Λ → Λ}

namespace ManifoldGraph

/-- A topological embedding `j` that maps the first graph, less its external vertices, onto the
part of the second graph in an open set restricts to an open map between the two supports. -/
theorem isOpenMap_restrict_of_isEmbedding {Γ₁ : ManifoldGraph I₁ M₁} {Γ₂ : ManifoldGraph I₂ M₂}
    {j : M₁ → M₂} (hj : IsEmbedding j)
    (hmaps : MapsTo j (Γ₁.support \ Γ₁.extVertices) Γ₂.support) {W : Set M₂} (hW : IsOpen W)
    (hWs : W ∩ Γ₂.support = j '' (Γ₁.support \ Γ₁.extVertices)) :
    IsOpenMap (hmaps.restrict j (Γ₁.support \ Γ₁.extVertices) Γ₂.support) := by
  intro U hU
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨O', hO', rfl⟩ := hj.isInducing.isOpen_iff.1 hO
  have himg : hmaps.restrict j (Γ₁.support \ Γ₁.extVertices) Γ₂.support ''
      (Subtype.val ⁻¹' (j ⁻¹' O')) = Subtype.val ⁻¹' (O' ∩ W) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, (hWs.symm.subset (mem_image_of_mem j x.2)).1⟩
    · rintro ⟨hyO, hyW⟩
      obtain ⟨x, hx, hxy⟩ := hWs.subset ⟨hyW, y.2⟩
      exact ⟨⟨x, hx⟩, by simpa [hxy] using hyO, Subtype.ext hxy⟩
  rw [himg]
  exact (hO'.inter hW).preimage continuous_subtype_val

end ManifoldGraph

namespace LabeledManifoldGraph

open ManifoldGraph

/-- The labelled embedding, with the identity on labels, whose map is a smooth embedding `j` of
the manifolds that carries the first graph into the second, each cell along a cell with the same
label, and maps the first graph less its external vertices onto the part of the second graph in
an open set `W`. -/
def Embedding.ofCells {Γ₁ : LabeledManifoldGraph I₁ M₁ Λ τ} {Γ₂ : LabeledManifoldGraph I₂ M₂ Λ τ}
    (j : M₁ → M₂) (hj : Manifold.IsSmoothEmbedding I₁ I₂ ∞ j)
    (hmaps : MapsTo j Γ₁.support Γ₂.support) {W : Set M₂} (hW : IsOpen W)
    (hWs : W ∩ Γ₂.support = j '' (Γ₁.support \ Γ₁.extVertices))
    (hcell : ∀ c, ∃ c' s, ∃ f : ℝ → ℝ,
      (if s then StrictAntiOn f (Γ₁.dom c) else StrictMonoOn f (Γ₁.dom c)) ∧
        MapsTo f (Γ₁.dom c) (Γ₂.dom c') ∧ (∀ t ∈ Γ₁.dom c, j (Γ₁.path c t) = Γ₂.path c' (f t)) ∧
        ∀ b, Γ₂.label c' (b ^^ s) = Γ₁.label c b) : Γ₁.Embedding Γ₂ where
  toFun := j
  isSmoothEmbedding := hj
  mapsTo := hmaps
  isOpenMap := isOpenMap_restrict_of_isEmbedding hj.isEmbedding _ hW hWs
  labelMap := Function.Embedding.refl Λ
  map_cell := hcell

/-- The identity of a manifold in which points are closed, as a labelled embedding of a graph in
itself. -/
def Embedding.refl [T1Space M₁] [IsManifold I₁ ∞ M₁] (Γ : LabeledManifoldGraph I₁ M₁ Λ τ) :
    Γ.Embedding Γ :=
  Embedding.ofCells id Manifold.IsSmoothEmbedding.id (mapsTo_id _)
    (W := Γ.extVerticesᶜ) (Γ.finite_V.subset inter_subset_left).isClosed.isOpen_compl
    (by rw [image_id, inter_comm]; rfl)
    fun c => ⟨c, false, id, fun _ _ _ _ h => h, fun _ ht => ht, fun _ _ => rfl,
      fun b => congrArg (Γ.label c) (Bool.xor_false b)⟩

/-- The empty graph in a manifold, as a graph with boundary: no vertex, no edge, no loop. -/
def WithBoundary.empty (I : ModelWithCorners ℝ E H₁) (M₁ : Type*) [TopologicalSpace M₁]
    [ChartedSpace H₁ M₁] (hτ : Function.Involutive τ) (β : M₁ → Λ) :
    WithBoundary I M₁ τ ∅ β where
  V := ∅
  finite_V := finite_empty
  nE := 0
  nC := 0
  edge := Fin.elim0
  loop := Fin.elim0
  contMDiffOn_edge i := i.elim0
  mfderivWithin_edge_ne_zero i := i.elim0
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i := i.elim0
  cell_notMem c := c.elim (fun i => i.elim0) fun j => j.elim0
  cell_inj c := c.elim (fun i => i.elim0) fun j => j.elim0
  valence_ne_two _ hv := False.elim hv
  valence_ext _ hv := False.elim hv
  label c := c.elim (fun i => i.elim0) fun j => j.elim0
  involutive := hτ
  label_not c := c.elim (fun i => i.elim0) fun j => j.elim0
  ext_eq := empty_inter _
  label_outward i := i.elim0

/-- The support of the empty graph is empty. -/
theorem WithBoundary.support_empty (I : ModelWithCorners ℝ E H₁) (M₁ : Type*)
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] (hτ : Function.Involutive τ) (β : M₁ → Λ) :
    (WithBoundary.empty I M₁ hτ β).support = ∅ := by
  have hempty : IsEmpty (Fin (WithBoundary.empty I M₁ hτ β).nE ⊕
      Fin (WithBoundary.empty I M₁ hτ β).nC) :=
    ⟨fun c => c.elim (fun i => i.elim0) fun j => j.elim0⟩
  rw [ManifoldGraph.support, iUnion_of_empty, union_empty]
  rfl

/-- In a graph whose isotopy class is that of a graph with no vertex, edge or loop, there is
nothing: its support is empty. -/
theorem WithBoundary.support_eq_empty_of_quot_eq {I : ModelWithCorners ℝ E H₁} {B : Set M₁}
    {β : M₁ → Λ} {Γ Γ' : WithBoundary I M₁ τ B β}
    (h : Quot.mk (fun Δ Δ' : WithBoundary I M₁ τ B β ↦ Δ.Isotopic Δ'.toLabeledManifoldGraph) Γ' =
      Quot.mk _ Γ) (hV : Γ.V = ∅) (hE : Γ.nE = 0) (hC : Γ.nC = 0) : Γ'.support = ∅ := by
  have key : ∀ Δ Δ' : WithBoundary I M₁ τ B β, Δ.Isotopic Δ'.toLabeledManifoldGraph →
      (Δ.V = ∅ ∧ Δ.nE = 0 ∧ Δ.nC = 0) = (Δ'.V = ∅ ∧ Δ'.nE = 0 ∧ Δ'.nC = 0) := by
    rintro Δ Δ' ⟨h, -⟩
    have hcard := Fintype.card_congr h.σ
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    have hVV : Δ.V = ∅ ↔ Δ'.V = ∅ := by rw [← h.image_V, image_eq_empty]
    exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨hVV.1 h1, by omega, by omega⟩,
      fun ⟨h1, h2, h3⟩ => ⟨hVV.2 h1, by omega, by omega⟩⟩
  obtain ⟨hV', hE', hC'⟩ : Γ'.V = ∅ ∧ Γ'.nE = 0 ∧ Γ'.nC = 0 :=
    (congrArg (Quot.lift _ key) h).mpr ⟨hV, hE, hC⟩
  have hempty : IsEmpty (Fin Γ'.nE ⊕ Fin Γ'.nC) :=
    ⟨fun c => by rcases c with i | i <;> exact absurd i.2 (by omega)⟩
  rw [ManifoldGraph.support, hV', iUnion_of_empty, union_empty]

end LabeledManifoldGraph
