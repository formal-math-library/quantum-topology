/-
Removing a cell from a complex is a move of Balsam and Kirillov on a cobordism with its darts.
-/
import Canon.Lemmas.TuraevViro.CellMoves.Realisation
import Canon.Lemmas.TuraevViro.CellMoves.VertexDeletion
import Canon.Lemmas.TuraevViro.CellMoves.FaceDeletion
import Canon.Lemmas.TuraevViro.CylinderCells.CylinderCut

/-!
# The moves inside a cobordism by its darts

When a 2-cell, an edge or a vertex inside is removed from the darts of a combinatorial cobordism,
the two cobordisms are related by a move of Balsam and Kirillov.

## Main results

* `TuraevViro.DartComplex.IsFaceDeletion.isErasure`
* `TuraevViro.DartComplex.IsEdgeDeletion.isErasure`
* `TuraevViro.DartComplex.IsVertexDeletion.isErasure`
-/

namespace TuraevViro

open Function Equiv CombinatorialMapB

namespace CellGluing

/-- A function of the darts that is kept by the two permutations depends on the 3-cell alone. -/
theorem apply_eq_of_fst_eq (G : CellGluing) {β : Type*} {φ : (Σ p, G.Dart p) → β}
    (h : ∀ x, φ (G.flip x) = φ x) (h' : ∀ x, φ (G.rot x) = φ x) {x y : Σ p, G.Dart p}
    (e : x.1 = y.1) : φ x = φ y := by
  obtain ⟨p, x⟩ := x
  obtain ⟨q, y⟩ := y
  obtain rfl : p = q := e
  have h₁ := ((hasGenus_zero_iff _).1 (G.hasGenus_sphere p)).2.1
  have h₂ : Perm.SameCycle.setoid (G.sphere p).rot ⊔ Perm.SameCycle.setoid (G.sphere p).flip ≤
      Setoid.ker fun x => φ ⟨p, x⟩ :=
    sup_le (fun _ _ hxy => apply_eq_of_sameCycle (f := (G.sphere p).rot)
      (g := fun x => φ ⟨p, x⟩) (fun x => h' ⟨p, x⟩) hxy) fun _ _ hxy => apply_eq_of_sameCycle
        (f := (G.sphere p).flip) (g := fun x => φ ⟨p, x⟩) (fun x => h ⟨p, x⟩) hxy
  rw [h₁] at h₂
  exact h₂ (x := x) (y := y) trivial

theorem nonempty_dart (G : CellGluing) (p : G.Cell) : Nonempty (G.Dart p) :=
  ((hasGenus_zero_iff _).1 (G.hasGenus_sphere p)).1

/-- The 3-cells of two gluings correspond when there is a map of the darts between them. -/
theorem exists_sigma_map {G G' : CellGluing} {j : (Σ p, G'.Dart p) → Σ p, G.Dart p}
    (h₁ : ∀ x, (j (G'.flip x)).1 = (j x).1) (h₂ : ∀ x, (j (G'.rot x)).1 = (j x).1)
    {ψ : (Σ p, G.Dart p) → G'.Cell} (hψ : ∀ x, ψ (j x) = x.1) (hψf : ∀ x, ψ (G.flip x) = ψ x)
    (hψr : ∀ x, ψ (G.rot x) = ψ x) (hj : ∀ z : Σ p, G.Dart p, ∃ x, (j x).1 = z.1) :
    ∃ (σ : G'.Cell ≃ G.Cell) (ι : ∀ p, G'.Dart p → G.Dart (σ p)), Sigma.map σ ι = j := by
  choose z hz using fun p => exists_true_iff_nonempty.2 (G.nonempty_dart p)
  choose z' hz' using fun p => exists_true_iff_nonempty.2 (G'.nonempty_dart p)
  let σ : G'.Cell ≃ G.Cell :=
    { toFun := fun p => (j ⟨p, z' p⟩).1
      invFun := fun q => ψ ⟨q, z q⟩
      left_inv := fun p => (G.apply_eq_of_fst_eq hψf hψr (x := ⟨_, z _⟩) (y := j ⟨p, z' p⟩)
        rfl).trans (hψ _)
      right_inv := fun q => by
        obtain ⟨x, hx⟩ := hj ⟨q, z q⟩
        have h₃ : ψ ⟨q, z q⟩ = x.1 :=
          (G.apply_eq_of_fst_eq hψf hψr (x := ⟨q, z q⟩) (y := j x) hx.symm).trans (hψ x)
        exact (G'.apply_eq_of_fst_eq (φ := fun x => (j x).1) h₁ h₂ (x := ⟨_, z' _⟩) h₃).trans hx }
  have hσ : ∀ p (x : G'.Dart p), ∃ y : G.Dart (σ p), j ⟨p, x⟩ = ⟨σ p, y⟩ := fun p x => by
    have h₃ : (j ⟨p, x⟩).1 = σ p :=
      G'.apply_eq_of_fst_eq (φ := fun x => (j x).1) h₁ h₂ (y := ⟨p, z' p⟩) rfl
    rw [← h₃]
    exact ⟨_, rfl⟩
  choose ι hι using hσ
  exact ⟨σ, ι, funext fun x => (hι x.1 x.2).symm⟩

theorem faceOf_eq_iff (G : CellGluing) {x y : Σ p, G.Dart p} :
    G.faceOf x = G.faceOf y ↔ G.step.SameCycle x y := by
  constructor
  · intro h
    obtain ⟨p, x⟩ := x
    obtain ⟨q, y⟩ := y
    obtain rfl : p = q := congrArg Sigma.fst h
    exact (Perm.sameCycle_iff_of_embedding (f := G.step) (ι := Sigma.mk p) (fun _ => rfl)
      sigma_mk_injective x y).2
      (((G.sphere p).face_eq_iff x y).1 (eq_of_heq (Sigma.mk.inj h).2))
  · refine apply_eq_of_sameCycle (g := G.faceOf) fun x => congrArg (Sigma.mk x.1) ?_
    exact ((G.sphere x.1).face_eq_iff _ _).2 (Perm.sameCycle_apply_left.2 (.refl _ _))

namespace HasDarts

variable {X X' : Type*} {A : DartComplex X} {G : CellGluing} {κ : (Σ p, G.Dart p) → X}
  (h : G.HasDarts A κ)
include h

theorem faceOf_eq_iff {x y : Σ p, G.Dart p} :
    G.faceOf x = G.faceOf y ↔ A.step.SameCycle (κ x) (κ y) := by
  rw [CellGluing.faceOf_eq_iff]
  exact (Perm.sameCycle_iff_of_embedding (fun x => (h.step_apply x).symm) h.injective x y).symm

theorem cell_eq {x y : Σ p, G.Dart p} (hxy : x.1 = y.1) : A.cell (κ x) = A.cell (κ y) := by
  refine G.apply_eq_of_fst_eq (φ := fun x => A.cell (κ x)) (fun x => ?_) (fun x => ?_) hxy
  · rw [h.flip_apply, A.cell_flip]
  · obtain ⟨x, rfl⟩ := G.step.surjective x
    rw [G.rot_step, h.flip_apply, h.step_apply, A.cell_flip, A.cell_step]

/-- The darts that are kept when a complex changes. -/
theorem exists_map {A' : DartComplex X'} {G' : CellGluing} {κ' : (Σ p, G'.Dart p) → X'}
    (h' : G'.HasDarts A' κ') {ι : X' → X} (hι : ∀ x, ι x ∈ A.outer ↔ x ∈ A'.outer) :
    ∃ j : (Σ p, G'.Dart p) → Σ p, G.Dart p, (∀ x, κ (j x) = ι (κ' x)) ∧
      ∀ y, y ∈ Set.range j ↔ κ y ∈ Set.range ι := by
  choose j hj using fun x => h.exists_eq ((hι (κ' x)).not.2 (h'.notMem_outer x))
  refine ⟨j, hj, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (hj x).symm⟩
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := h'.exists_eq ((hι z).not.1 (hz ▸ h.notMem_outer y))
    exact ⟨x, h.injective ((hj x).trans hz)⟩

end HasDarts

end CellGluing

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {W W' : CombinatorialCobordism N₁ N₂} {X X' : Type*} {A : DartComplex X} {A' : DartComplex X'}
  {κ : (Σ p, W.manifold.Dart p) → X} {out : D₁ ⊕ D₂ → X}
  {κ' : (Σ p, W'.manifold.Dart p) → X'} {out' : D₁ ⊕ D₂ → X'} {ι : X' → X} {d : X}

/-- Two darts run along one edge of the manifold if they do so in the complex. -/
theorem CombinatorialCobordism.HasDarts.edgeOf_eq_iff (hW : W.HasDarts A κ out)
    {x y : Σ p, W.manifold.Dart p} :
    W.manifold.toCellGluing.edgeOf x = W.manifold.toCellGluing.edgeOf y ↔
      A.edge (κ x) = A.edge (κ y) := by
  constructor
  · exact CombinatorialThreeManifold.apply_eq_of_edgeOf_eq (φ := fun x => A.edge (κ x))
      (fun x => by rw [hW.flip_apply, A.edge_flip])
      fun x hx => by rw [hW.glue_apply x hx, A.edge_glue]
  · intro hxy
    have key : ∀ x, ∃ e : W.manifold.toCellGluing.MEdge,
        (∀ d, κ d = x → e = W.manifold.toCellGluing.edgeOf d) ∧
        ∀ y, out y = x → e = W.manifold.toCellGluing.edgeOf (W.side y).1 := fun x => by
      by_cases hx : x ∈ A.outer
      · obtain ⟨y, rfl⟩ := hW.range_out ▸ hx
        refine ⟨W.manifold.toCellGluing.edgeOf (W.side y).1,
          fun d hd => absurd hx (hd ▸ hW.toCellGluing.notMem_outer d), fun y' hy => ?_⟩
        rw [hW.out_injective hy]
      · obtain ⟨d, rfl⟩ := hW.toCellGluing.exists_eq hx
        refine ⟨W.manifold.toCellGluing.edgeOf d, fun d' hd => ?_,
          fun y hy => absurd (hW.range_out ▸ ⟨y, hy⟩) hx⟩
        rw [hW.injective hd]
    choose g hg hg' using key
    have h₁ := DartComplex.apply_eq_of_edge_eq (φ := g) (fun x => ?_) (fun x => ?_) hxy
    · rwa [hg _ _ rfl, hg _ _ rfl] at h₁
    · by_cases hx : x ∈ A.outer
      · obtain ⟨y, rfl⟩ := hW.range_out ▸ hx
        rw [hW.flip_out, hg' _ _ rfl, hg' _ _ rfl,
          W.manifold.edgeOf_eq_of_eqvGen (W.flip_class y), W.manifold.edgeOf_flip]
      · obtain ⟨d, rfl⟩ := hW.toCellGluing.exists_eq hx
        rw [← hW.flip_apply, hg _ _ rfl, hg _ _ rfl, W.manifold.edgeOf_flip]
    · by_cases hx : x ∈ A.outer
      · obtain ⟨y, rfl⟩ := hW.range_out ▸ hx
        rw [hW.glue_out, hg' _ _ rfl, hg _ _ rfl]
      · obtain ⟨d, rfl⟩ := hW.toCellGluing.exists_eq hx
        by_cases hd : W.manifold.toCellGluing.IsInterior d
        · rw [← hW.glue_apply d hd, hg _ _ rfl, hg _ _ rfl, W.manifold.edgeOf_glue hd]
        · obtain ⟨y, hy⟩ := W.side.surjective ⟨d, hd⟩
          obtain rfl : (W.side y).1 = d := congrArg Subtype.val hy
          rw [hW.glue_side, hg' _ _ rfl, hg _ _ rfl]

variable [Finite X] (hW : W.HasDarts A κ out) (hW' : W'.HasDarts A' κ' out')
  (hι : ∀ y, ι (out' y) = out y)
include hW hW' hι

omit [Finite X] in
/-- A map that respects the two sides of the 2-cells, on the 3-cells and on the boundary. -/
theorem CombinatorialCobordism.HasDarts.map_glue (hO : ∀ x, ι x ∈ A.outer ↔ x ∈ A'.outer)
    (hglue : ∀ x, ι (A'.glue x) = A.glue (ι x))
    {j : (Σ p, W'.manifold.Dart p) → Σ p, W.manifold.Dart p} (hj : ∀ x, κ (j x) = ι (κ' x)) :
    (∀ x, j (W'.manifold.glue x) = W.manifold.glue (j x)) ∧
      ∀ y, j (W'.side y).1 = (W.side y).1 := by
  refine ⟨fun x => ?_, fun y => hW.injective ?_⟩
  · have hi : W.manifold.toCellGluing.IsInterior (j x) ↔ W'.manifold.toCellGluing.IsInterior x := by
      rw [hW.toCellGluing.isInterior_iff, hW'.toCellGluing.isInterior_iff, hj, ← hglue, hO]
    by_cases hx : W'.manifold.toCellGluing.IsInterior x
    · refine hW.injective ?_
      rw [hj, hW'.glue_apply x hx, hglue, hW.glue_apply _ (hi.2 hx), hj]
    · rw [not_not.1 hx, not_not.1 (hi.not.2 hx)]
  · rw [hj, ← hW'.glue_out, hglue, hι, hW.glue_out]

/-- **Removing a 2-cell** is the move M3. -/
theorem DartComplex.IsFaceDeletion.isErasure (h : A.IsFaceDeletion A' ι d) : W.IsErasure W' := by
  obtain ⟨j, hj, hjr⟩ := hW.toCellGluing.exists_map hW'.toCellGluing h.mem_outer_iff
  obtain ⟨d, rfl⟩ := hW.toCellGluing.exists_eq h.notMem_outer
  have hd : W.manifold.toCellGluing.IsInterior d :=
    (hW.toCellGluing.isInterior_iff d).2 h.glue_notMem_outer
  have hgl := hW.glue_apply d hd
  have hf : ∀ {x : Σ p, W.manifold.Dart p}, W.manifold.toCellGluing.faceOf x =
      W.manifold.toCellGluing.faceOf d → A.step.SameCycle (κ d) (κ x) := fun hx =>
    (hW.toCellGluing.faceOf_eq_iff.1 hx).symm
  obtain ⟨hjg, hjs⟩ := hW.map_glue hW' hι h.mem_outer_iff h.glue_apply hj
  refine .face (ι := j) (d := d) {
    fst_glue_ne := fun e => h.cell_ne (hgl ▸ hW.toCellGluing.cell_eq e)
    injOn_vertexOf := fun x hx y hy hxy => hW.injective (h.vertex_injOn (hf hx) (hf hy)
      ((hW.toCellGluing.vertexOf_eq_iff hW.eq_of_sameCycle).1 hxy))
    injOn_edgeOf := fun x hx y hy hxy => hW.injective (h.edge_injOn (hf hx) (hf hy)
      (hW.edgeOf_eq_iff.1 hxy))
    injective := fun x y hxy => hW'.injective (h.injective (by rw [← hj, ← hj, hxy]))
    mem_range_iff := fun x => by
      rw [hjr, h.mem_range_iff, ← hgl, Perm.sameCycle_comm, ← hW.toCellGluing.faceOf_eq_iff,
        Perm.sameCycle_comm, ← hW.toCellGluing.faceOf_eq_iff]
    glue_apply := hjg
    step_apply := fun x => hW.injective (by
      rw [hj, hW'.step_apply, h.step_apply, hW.step_apply, hj])
    flip_apply := fun x hx => hW.injective (by
      rw [hjr, hW.flip_apply, hj] at hx
      rw [hj, hW'.flip_apply, h.flip_apply _ hx, hW.flip_apply, hj])
    flip_apply_of_notMem := fun x hx => hW.injective (by
      have hx' := (hjr _).not.1 hx
      have hx'' := (hW.toCellGluing.isInterior_iff _).2
        (h.notMem_outer_of_notMem ((h.glue_mem_range_iff _).not.2 hx'))
      rw [hW.flip_apply, hj] at hx'
      rw [hj, hW'.flip_apply, h.flip_apply_of_notMem _ hx', hW.flip_apply, hW.glue_apply _ hx'',
        hW.flip_apply, hj]) } hjs

/-- **Removing an edge** inside is the move M2. -/
theorem DartComplex.IsEdgeDeletion.isErasure (h : A.IsEdgeDeletion A' ι d) : W.IsErasure W' := by
  have hout : ∀ x ∉ Set.range ι, x ∉ A.outer := fun x hx hx' => by
    rw [← hW.range_out] at hx'
    obtain ⟨y, rfl⟩ := hx'
    exact hx ⟨_, hι y⟩
  have hd : d ∉ Set.range ι := (h.notMem_range_iff d).2 (.inl rfl)
  obtain ⟨j, hj, hjr⟩ := hW.toCellGluing.exists_map hW'.toCellGluing h.mem_outer_iff
  obtain ⟨d, rfl⟩ := hW.toCellGluing.exists_eq (hout d hd)
  have hin : ∀ x ∉ Set.range j, W.manifold.toCellGluing.IsInterior x := fun x hx =>
    (hW.toCellGluing.isInterior_iff x).2 (hout _ (by rwa [h.glue_mem_range_iff, ← hjr]))
  obtain ⟨hjg, hjs⟩ := hW.map_glue hW' hι h.mem_outer_iff h.glue_apply hj
  have hjf : ∀ x, j (W'.manifold.toCellGluing.flip x) = W.manifold.toCellGluing.flip (j x) :=
    fun x => hW.injective (by rw [hj, hW'.flip_apply, h.flip_apply, hW.flip_apply, hj])
  have hr₁ : ∀ x, W.manifold.toCellGluing.rot (j x) ∈ Set.range j →
      j (W'.manifold.toCellGluing.rot x) = W.manifold.toCellGluing.rot (j x) := fun x hx => by
    rw [hjr, hW.toCellGluing.rot_apply, hj] at hx
    exact hW.injective (by rw [hj, hW'.toCellGluing.rot_apply, h.rot_apply _ hx,
      hW.toCellGluing.rot_apply, hj])
  have hr₂ : ∀ x, W.manifold.toCellGluing.rot (j x) ∉ Set.range j →
      j (W'.manifold.toCellGluing.rot x) =
        W.manifold.toCellGluing.rot (W.manifold.toCellGluing.rot (j x)) := fun x hx => by
    rw [hjr, hW.toCellGluing.rot_apply, hj] at hx
    exact hW.injective (by rw [hj, hW'.toCellGluing.rot_apply, h.rot_apply_of_notMem _ hx,
      hW.toCellGluing.rot_apply, hW.toCellGluing.rot_apply, hj])
  have hK : ∀ x ∉ Set.range j, W.manifold.toCellGluing.rot x ∈ Set.range j := fun x hx => by
    rw [hjr] at hx ⊢
    rw [hW.toCellGluing.rot_apply]
    exact h.rot_mem hx
  have hinj : Injective j := fun x y hxy => hW'.injective (h.injective (by rw [← hj, ← hj, hxy]))
  have hnr : ∀ {x}, x ∉ Set.range j ↔ κ x = κ d ∨ κ x = A.flip (κ d) ∨ κ x = A.glue (κ d) ∨
      κ x = A.flip (A.glue (κ d)) := by
    intro x
    rw [hjr, h.notMem_range_iff]
  have hf : ∀ x ∉ Set.range j, ∀ y ∉ Set.range j, A.step.SameCycle (κ x) (κ y) → y = x :=
    fun x hx y hy hxy => hW.injective (h.eq_of_sameCycle (hnr.1 hx) (hnr.1 hy) hxy)
  obtain ⟨x₀, -⟩ := hK d ((hjr d).not.2 hd)
  have : Nonempty W'.manifold.Cell := ⟨x₀.1⟩
  obtain ⟨ψ, hψ, -, hψr, hψf⟩ := exists_comp_eq_of_edges hinj hjf hK hr₁ hr₂
    (fun x hx y hy hxy => by
      rw [← apply_mem_range_iff hjf] at hx hy
      refine W.manifold.toCellGluing.flip.injective (hf _ hx _ hy (sameCycle_map
        (φ := fun z => κ (W.manifold.toCellGluing.flip z)) (p := fun _ => True) (fun _ => .rfl)
        (fun z _ => ?_) hxy trivial))
      obtain ⟨w, hw⟩ := W.manifold.toCellGluing.step.surjective (W.manifold.toCellGluing.flip z)
      rw [Perm.mul_apply, ← hw, CellGluing.rot_step, W.manifold.flip_flip', hW.step_apply,
        Perm.sameCycle_apply_left]) (β := W'.manifold.Cell) Sigma.fst
  replace hψr := hψr fun x => rfl
  replace hψf := hψf fun x => rfl
  obtain ⟨σ, i, hσ⟩ := CellGluing.exists_sigma_map (j := j) (ψ := ψ) (fun x => by rw [hjf]; rfl)
    (fun x => by
      by_cases hx : W.manifold.toCellGluing.rot (j x) ∈ Set.range j
      · rw [hr₁ x hx]
        rfl
      · rw [hr₂ x hx]
        rfl) hψ (fun x => by rw [← hψr, hψf]) hψr fun z => by
      by_cases hz : z ∈ Set.range j
      · obtain ⟨x, rfl⟩ := hz
        exact ⟨x, rfl⟩
      · obtain ⟨x, hx⟩ := hK z hz
        exact ⟨x, (congrArg Sigma.fst hx).trans rfl⟩
  have hd' := hin d ((hjr d).not.2 hd)
  have hgl := hW.glue_apply d hd'
  have hσj : ∀ p x, j ⟨p, x⟩ = ⟨σ p, i p x⟩ := fun p x => (congrFun hσ ⟨p, x⟩).symm
  have hσi := fun p => sigma_mk_injective (β := W.manifold.Dart) (i := σ p)
  have hσr : ∀ {p} {y : W.manifold.Dart (σ p)}, y ∈ Set.range (i p) ↔
      (⟨σ p, y⟩ : Σ p, W.manifold.Dart p) ∈ Set.range j := by
    intro p y
    rw [← hσ, CombinatorialThreeManifold.IsSubdivision.mem_range_iff]
  refine .edge (τ := σ) (ι := i) (d := d) {
    sphere := fun p =>
      { injective := fun x y hxy => sigma_mk_injective (hinj (by rw [hσj, hσj, hxy]))
        flip_apply := fun x => hσi p (by
          rw [← hσj]
          exact (hjf ⟨p, x⟩).trans (by rw [hσj]; rfl))
        rot_apply := fun x hx => hσi p (by
          rw [hσr] at hx
          rw [← hσj]
          exact (hr₁ ⟨p, x⟩ (by rwa [hσj])).trans (by rw [hσj]; rfl))
        rot_apply_of_notMem := fun x hx => hσi p (by
          rw [hσr] at hx
          rw [← hσj]
          exact (hr₂ ⟨p, x⟩ (by rwa [hσj])).trans (by rw [hσj]; rfl))
        vert_ne := fun y hy hy' => by
          rw [hσr, hnr] at hy
          refine h.vertex_flip_ne hy ?_
          rw [← hW.flip_apply]
          exact (hW.toCellGluing.vertexOf_eq_iff hW.eq_of_sameCycle).1
            (congrArg (fun v => Quot.mk _ (⟨σ p, v⟩ : Σ p, W.manifold.Vertex p)) hy'.symm)
        face_injOn := fun x hx y hy hxy => by
          rw [Set.mem_compl_iff, hσr] at hx hy
          exact hσi p (hf _ hy _ hx (hW.toCellGluing.faceOf_eq_iff.1
            (congrArg (Sigma.mk _) hxy.symm))) }
    glue_apply := fun x => by rw [hσ, hjg]
    isInterior := hd'
    glue_flip := hW.injective (by
      rw [hW.glue_apply _ (hin _ ((apply_mem_range_iff hjf d).not.2 ((hjr d).not.2 hd))),
        hW.flip_apply, hW.flip_apply, hgl, h.glue_flip])
    glue_ne := fun e => h.flip_ne_glue (.inl rfl) (by rw [← hgl, e, hW.flip_apply])
    notMem_range_iff := fun y => by
      rw [hσ, hnr, ← hgl, ← hW.flip_apply, ← hW.flip_apply, hW.injective.eq_iff,
        hW.injective.eq_iff, hW.injective.eq_iff, hW.injective.eq_iff] } fun y => by rw [hσ, hjs]

omit [Finite X] in
/-- **Removing a vertex** inside is the move M1. -/
theorem DartComplex.IsVertexDeletion.isErasure [Finite X'] (h : A.IsVertexDeletion A' ι d) :
    W.IsErasure W' := by
  have hout : ∀ x ∉ Set.range ι, x ∉ A.outer := fun x hx hx' => by
    rw [← hW.range_out] at hx'
    obtain ⟨y, rfl⟩ := hx'
    exact hx ⟨_, hι y⟩
  have hd : d ∉ Set.range ι := fun hd => (h.mem_range_iff d).1 hd rfl
  obtain ⟨j, hj, hjr⟩ := hW.toCellGluing.exists_map hW'.toCellGluing h.mem_outer_iff
  have hinj : Injective j := fun x y hxy => hW'.injective (h.injective (by rw [← hj, ← hj, hxy]))
  have hjrot : ∀ x, j (W'.manifold.toCellGluing.rot x) = W.manifold.toCellGluing.rot (j x) :=
    fun x => hW.injective (by
      rw [hj, hW'.toCellGluing.rot_apply, h.rot_apply, hW.toCellGluing.rot_apply, hj])
  have hrr : ∀ x ∉ Set.range j, W.manifold.toCellGluing.rot (W.manifold.toCellGluing.rot x) = x :=
    fun x hx => hW.injective (by
      rw [hW.toCellGluing.rot_apply, hW.toCellGluing.rot_apply, h.rot_rot _ ((hjr x).not.1 hx)])
  have hjf : ∀ x, W.manifold.toCellGluing.flip (j x) ∈ Set.range j ↔
      A.flip (ι (κ' x)) ∈ Set.range ι := fun x => by rw [hjr, hW.flip_apply, hj]
  have hf : ∀ x ∉ Set.range j, W.manifold.toCellGluing.flip x ∈ Set.range j := fun x hx => by
    rw [hjr, hW.flip_apply]
    exact h.flip_mem _ ((hjr x).not.1 hx)
  have hf₁ : ∀ x, W.manifold.toCellGluing.flip (j x) ∈ Set.range j →
      j (W'.manifold.toCellGluing.flip x) = W.manifold.toCellGluing.flip (j x) := fun x hx =>
    hW.injective (by rw [hj, hW'.flip_apply, h.flip_apply _ ((hjf x).1 hx), hW.flip_apply, hj])
  have hf₂ : ∀ x, W.manifold.toCellGluing.flip (j x) ∉ Set.range j →
      j (W'.manifold.toCellGluing.flip x) = W.manifold.toCellGluing.flip
        (W.manifold.toCellGluing.rot (W.manifold.toCellGluing.flip (j x))) := fun x hx =>
    hW.injective (by
      rw [hj, hW'.flip_apply, h.flip_apply_eq ((hjf x).not.1 hx), hW.flip_apply,
        hW.toCellGluing.rot_apply, hW.flip_apply, hj])
  obtain ⟨d, rfl⟩ := hW.toCellGluing.exists_eq (hout d hd)
  obtain ⟨x₀, hx₀⟩ := hf d ((hjr d).not.2 hd)
  have hx₀' : A.flip (ι (κ' x₀)) ∉ Set.range ι := by
    rwa [← hj, hx₀, hW.flip_apply, A.flip_flip]
  have hside : ∀ y, ι (A'.glue (out' y)) = A.glue (out y) := fun y => by
    rw [← h.glue_flip, hW'.flip_out, hι, ← hW.flip_out, A.flip_flip]
  have : Nonempty W'.manifold.Cell := ⟨x₀.1⟩
  obtain ⟨ψ, hψ, hψr, hψf⟩ := exists_comp_eq_of_vertices hinj W.manifold.flip_flip' hjrot hf hf₁ hf₂
    (u := Sigma.fst) (fun _ => rfl) fun _ => rfl
  obtain ⟨σ, i, hσ⟩ := CellGluing.exists_sigma_map (j := j) (ψ := ψ) (fun x => by
      by_cases hx : W.manifold.toCellGluing.flip (j x) ∈ Set.range j
      · rw [hf₁ x hx]
        rfl
      · rw [hf₂ x hx]
        rfl) (fun x => by rw [hjrot]; rfl) hψ hψf hψr fun z => by
      by_cases hz : z ∈ Set.range j
      · obtain ⟨x, rfl⟩ := hz
        exact ⟨x, rfl⟩
      · obtain ⟨x, hx⟩ := hf z hz
        exact ⟨x, (congrArg Sigma.fst hx).trans rfl⟩
  have hσj : ∀ p x, j ⟨p, x⟩ = ⟨σ p, i p x⟩ := fun p x => (congrFun hσ ⟨p, x⟩).symm
  have hσi := fun p => sigma_mk_injective (β := W.manifold.Dart) (i := σ p)
  have hσr : ∀ {p} {y : W.manifold.Dart (σ p)}, y ∈ Set.range (i p) ↔
      (⟨σ p, y⟩ : Σ p, W.manifold.Dart p) ∈ Set.range j := by
    intro p y
    rw [← hσ, CombinatorialThreeManifold.IsSubdivision.mem_range_iff]
  refine .vertex (τ := σ) (ι := i) (e := W'.manifold.toCellGluing.edgeOf x₀) {
    sphere := fun p =>
      { injective := fun x y hxy => sigma_mk_injective (hinj (by rw [hσj, hσj, hxy]))
        rot_apply := fun x => hσi p (by
          rw [← hσj]
          exact (hjrot ⟨p, x⟩).trans (by rw [hσj]; rfl))
        rot_rot := fun y hy => hσi p (hrr ⟨σ p, y⟩ (hσr.not.1 hy))
        rot_ne := fun y hy e => h.rot_ne ((hjr ⟨σ p, y⟩).not.1 (hσr.not.1 hy)) (by
          rw [← hW.toCellGluing.rot_apply]
          exact congrArg (fun y => κ ⟨σ p, y⟩) e)
        flip_mem := fun y hy => by
          rw [hσr] at hy ⊢
          exact hf _ hy
        flip_apply := fun x hx => hσi p (by
          rw [hσr] at hx
          rw [← hσj]
          exact (hf₁ ⟨p, x⟩ (by rwa [hσj])).trans (by rw [hσj]; rfl))
        flip_apply_of_notMem := fun x hx => hσi p (by
          rw [hσr] at hx
          rw [← hσj]
          exact (hf₂ ⟨p, x⟩ (by rwa [hσj])).trans (by rw [hσj]; rfl)) }
    isInterior_iff := fun x => by
      rw [hσ, hW.toCellGluing.isInterior_iff, hW'.toCellGluing.isInterior_iff, hj,
        ← A.step_mem_iff, ← A'.step_mem_iff, ← h.mem_outer_iff]
      exact iff_of_eq (congrArg (· ∉ A.outer) (h.turn_apply _).symm)
    glue_flip := fun x hx => hW.injective (by
      have h₁ := h.glue_flip (κ' x)
      rw [← hW'.flip_apply, ← hj, ← hW.flip_apply, ← hW'.glue_apply x hx, ← hj] at h₁
      rw [hσ, hW.glue_apply _ ((hW.toCellGluing.isInterior_iff _).2 (by
        rw [h₁]
        exact hW.toCellGluing.notMem_outer _)), h₁]) } (fun y => ?_) (fun x => ?_) ?_
  · rw [hσ]
    exact hW.injective (by rw [hj, ← hW'.glue_out, hside, hW.glue_out])
  · rw [hσ, hjf, hW'.edgeOf_eq_iff]
    exact ⟨fun hx => h.edge_eq hx hx₀', fun e => (h.flip_mem_iff_of_edge_eq e).not.2 hx₀'⟩
  · rintro ⟨z, hz, hz'⟩
    obtain ⟨y, hy⟩ := W'.side.surjective ⟨z, hz⟩
    obtain rfl : (W'.side y).1 = z := congrArg Subtype.val hy
    refine (h.flip_mem_iff_of_edge_eq (hW'.edgeOf_eq_iff.1 hz')).not.2 hx₀' ?_
    rw [← hW'.glue_out, hside, ← hι]
    exact (h.around_mem_range_iff _).2 ⟨_, rfl⟩

end TuraevViro
