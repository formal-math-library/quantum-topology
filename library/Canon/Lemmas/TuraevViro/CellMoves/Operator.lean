/-
The operator of a cobordism depends on its darts alone.
-/
import Canon.Lemmas.TuraevViro.CellMoves.Erasure
import Canon.Lemmas.TuraevViro.CylinderCells.PolytopeDecomposition
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.Isomorphism

/-!
# The operator by the darts

Two combinatorial cobordisms with the same darts are the same up to the names of their cells, and
then they have the same operators.

## Main results

* `TuraevViro.CombinatorialCobordism.IsRenaming.isOperator_iff`
* `TuraevViro.CombinatorialCobordism.HasDarts.isRenaming`
-/

universe w v u

namespace TuraevViro.CombinatorialCobordism

open CategoryTheory MonoidalCategory TensorCat StringNet Function

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {W W' : CombinatorialCobordism N₁ N₂}

/-- **The operator does not depend on the names of the cells.** -/
theorem IsRenaming.isOperator_iff (h : W.IsRenaming W')
    {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
    {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}
    (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
    {f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂} :
    W.IsOperator k r Dg f ↔ W'.IsOperator k r Dg f := by
  obtain ⟨j, hjf, hjs, hjg, hjo⟩ := h
  have he : ∀ x, j.symm (j x) = x := j.symm_apply_apply
  have hjrot : ∀ x, j (W.manifold.toCellGluing.rot x) = W'.manifold.toCellGluing.rot (j x) :=
    fun x => by
      obtain ⟨x, rfl⟩ := W.manifold.toCellGluing.step.surjective x
      rw [CellGluing.rot_step, hjf, hjs, CellGluing.rot_step]
  obtain ⟨σ, i, hσ⟩ := CellGluing.exists_sigma_map (j := j) (ψ := fun x => (j.symm x).1)
    (fun x => by rw [hjf]; rfl) (fun x => by rw [hjrot]; rfl) (fun x => congrArg Sigma.fst (he x))
    (fun x => by
      obtain ⟨x, rfl⟩ := j.surjective x
      rw [← hjf, he, he]
      rfl) (fun x => by
      obtain ⟨x, rfl⟩ := j.surjective x
      rw [← hjrot, he, he]
      rfl) fun z => (j.surjective z).imp fun _ => congrArg Sigma.fst
  have hσj : ∀ p x, j ⟨p, x⟩ = ⟨σ p, i p x⟩ := fun p x => (congrFun hσ ⟨p, x⟩).symm
  have hσi := fun p => sigma_mk_injective (β := W'.manifold.Dart) (i := σ p)
  have hσr : ∀ {p} (y : W'.manifold.Dart (σ p)), y ∈ Set.range (i p) := by
    intro p y
    rw [← CombinatorialThreeManifold.IsSubdivision.mem_range_iff, hσ]
    exact j.surjective _
  refine (isOperator_iff_of_forall_flip_mem (σ := σ) (ι := i) {
    sphere := fun p =>
      { injective := fun x y hxy => sigma_mk_injective (j.injective (by rw [hσj, hσj, hxy]))
        rot_apply := fun x => hσi p (by
          rw [← hσj]
          exact (hjrot ⟨p, x⟩).trans (by rw [hσj]; rfl))
        rot_rot := fun y hy => absurd (hσr y) hy
        rot_ne := fun y hy => absurd (hσr y) hy
        flip_mem := fun y _ => hσr _
        flip_apply := fun x _ => hσi p (by
          rw [← hσj]
          exact (hjf ⟨p, x⟩).trans (by rw [hσj]; rfl))
        flip_apply_of_notMem := fun x hx => absurd (hσr _) hx }
    isInterior_iff := fun x => by
      rw [hσ, CellGluing.IsInterior, ← hjg, j.injective.ne_iff]
      rfl
    glue_flip := fun x _ => by rw [hσ, ← hjf, W.manifold.flip_flip', hjg] }
    (fun x => by rw [hσ, hjo]) (fun x => by rw [hσ]; exact j.surjective _) k r Dg).symm

/-- **Cobordisms with isomorphic darts** are the same up to the names of their cells. -/
theorem HasDarts.isRenaming {X X' : Type*} {A : DartComplex X} {A' : DartComplex X'}
    {κ : (Σ p, W.manifold.Dart p) → X} {out : D₁ ⊕ D₂ → X}
    {κ' : (Σ p, W'.manifold.Dart p) → X'} {out' : D₁ ⊕ D₂ → X'} {ι : X' → X}
    (hW : W.HasDarts A κ out) (hW' : W'.HasDarts A' κ' out') (hι : Bijective ι)
    (hflip : ∀ x, ι (A'.flip x) = A.flip (ι x)) (hstep : ∀ x, ι (A'.step x) = A.step (ι x))
    (hglue : ∀ x, ι (A'.glue x) = A.glue (ι x)) (hout : ∀ y, ι (out' y) = out y) :
    W'.IsRenaming W := by
  have hO : ∀ x, ι x ∈ A.outer ↔ x ∈ A'.outer := fun x => by
    rw [← hW.range_out, ← hW'.range_out]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, hι.1 ((hout y).trans hy)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, (hout y).symm⟩
  obtain ⟨j, hj, hjr⟩ := hW.toCellGluing.exists_map hW'.toCellGluing hO
  obtain ⟨hjg, hjo⟩ := hW.map_glue hW' hout hO hglue hj
  exact ⟨.ofBijective j ⟨fun x y hxy => hW'.injective (hι.1 (by rw [← hj, ← hj, hxy])),
      fun y => (hjr y).2 (hι.2 _)⟩,
    fun x => hW.injective ((hj _).trans (by
      rw [hW'.flip_apply, hflip, hW.flip_apply, ← hj]
      rfl)),
    fun x => hW.injective ((hj _).trans (by
      rw [hW'.step_apply, hstep, hW.step_apply, ← hj]
      rfl)), hjg, hjo⟩

end TuraevViro.CombinatorialCobordism
