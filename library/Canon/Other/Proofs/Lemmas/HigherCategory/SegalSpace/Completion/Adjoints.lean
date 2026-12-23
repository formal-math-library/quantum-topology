import Canon.Other.Proofs.HigherCategory.SegalSpace.Completion
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.CellAdjoints
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClosedComponents

/-!
# Adjoints along completions

Chosen components of a completion which contain the image and are closed under restriction and
under the Segal condition are all components. So every object of a completion lies in the
component of an image, and every cell has adjoints as soon as the images have and adjoints are
closed under composition.
-/

open CategoryTheory Simplicial Opposite

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} {X Y Z : MultiSimplicialSpace.{0} n} {η : X ⟶ Z}

/-- A completion followed by a levelwise weak equivalence into an injectively fibrant space is a
completion. -/
theorem IsCompletion.comp_levelwise {f : X ⟶ Y} (hf : IsCompletion f) {r : Y ⟶ Z}
    (hr : IsLevelwiseWeakEquivalence r) (hZ : IsInjectivelyFibrant Z) : IsCompletion (f ≫ r) where
  isNFold := hf.isNFold
  isComplete := hf.isComplete.of_levelwise hr hZ.kanComplex_obj
  universal W hW hW' := by
    rw [mapSpace.precomp_comp]
    exact (mapSpace.isWeakEquivalence_precomp_of_levelwise hr hW').comp (hf.universal W hW hW')

/-- Chosen components of an injectively fibrant completion which are closed under restriction and
composition of halves and contain the image are all components. -/
theorem IsCompletion.mem_of_map (hη : IsCompletion η) (hZ : IsInjectivelyFibrant Z)
    (Q : ClosedComponents Z) (hQ : Q.IsSegalClosed)
    (h : ∀ k x, SSet.π₀.mk ((η.app k).app (op ⦋0⦌) x) ∈ Q.carrier k.unop) (k : MultiSimplex n)
    (c : SSet.π₀ (Z.obj (op k))) : c ∈ Q.carrier k := by
  obtain ⟨u, hu⟩ := Q.exists_comp_ι η h
  have hW := Q.isCompleteNFoldSegalSpace_space hZ hη.isComplete hQ
  obtain ⟨d, hd⟩ := (hη.universal _ hW (Q.isInjectivelyFibrant_space hZ)).bijective_mapπ₀.2
    (SSet.π₀.mk (mapSpace.ofHom u))
  obtain ⟨φ, rfl⟩ := d.mk_surjective
  obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective φ
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hd
  have hg : SSet.π₀.mk (mapSpace.ofHom (g ≫ Q.ι)) = SSet.π₀.mk (mapSpace.ofHom (𝟙 Z)) := by
    refine (hη.universal Z hη.isComplete hZ).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom,
      ← Category.assoc, mapSpace.π₀_mk_ofHom_comp_right hd Q.ι, hu, Category.comp_id]
  obtain ⟨x, rfl⟩ := c.mk_surjective
  obtain ⟨H, h₀, h₁⟩ := mapSpace.exists_homotopy_of_π₀_eq hZ hg
  have := (IsHomotopic.of_homotopy (H.app (op k)) (h₀ (op k)) (h₁ (op k))).π₀_mk_eq x
  rw [show ((𝟙 Z : Z ⟶ Z).app (op k)).app (op ⦋0⦌) x = x from rfl] at this
  rw [← this]
  exact π₀_mk_mem_of_componentsSubcomplex (Q.carrier k) ((g.app (op k)).app _ x)

/-- Every object of an injectively fibrant completion lies in the component of an image. -/
theorem IsCompletion.exists_object (hη : IsCompletion η) (hZ : IsInjectivelyFibrant Z)
    (z : Z.Object) :
    ∃ x : X.Object, SSet.π₀.mk (Object.map η x) = SSet.π₀.mk z := by
  let P : Unit → Set (SSet.π₀ (Z.obj (op (MultiSimplex.zero n)))) := fun _ ↦
    Set.range (SSet.mapπ₀ (η.app (op (MultiSimplex.zero n))))
  let Q := ClosedComponents.ofShapes (fun _ : Unit ↦ MultiSimplex.zero n) P
  have hQ : Q.IsSegalClosed :=
    ClosedComponents.isSegalClosed_ofShapes (fun _ _ ↦ Nat.zero_le _)
      fun _ _ h ↦ absurd (congrArg SimplexCategory.len h) Nat.zero_ne_one
  have := hη.mem_of_map hZ Q hQ (fun k x _ θ ↦ ⟨SSet.π₀.mk ((X.map θ.op).app _ x), by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, η.naturality,
      NatTrans.comp_app_apply]⟩) _ (SSet.π₀.mk z) () (𝟙 _)
  rw [op_id, Z.map_id, SSet.mapπ₀_id_apply] at this
  obtain ⟨c, hc⟩ := this
  obtain ⟨x, rfl⟩ := c.mk_surjective
  exact ⟨x, by rwa [SSet.mapπ₀_mk] at hc⟩

/-- The entries of the index of `k`-morphisms. -/
theorem cell_apply : ∀ (k : ℕ) {n : ℕ} (i : Fin n),
    MultiSimplex.cell k n i = if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌
  | 0, _, i => (if_neg (Nat.not_lt_zero _)).symm
  | k + 1, 0, i => i.elim0
  | k + 1, n + 1, i => by
    cases i using Fin.cases with
    | zero => exact (if_pos (Nat.succ_pos k)).symm
    | succ j =>
      refine (cell_apply k j).trans ?_
      simp [Fin.val_succ]

/-- A property of cells which holds at all images, is constant on components and is closed under
composition along triangles holds at all cells of an injectively fibrant completion. -/
theorem IsCompletion.forall_cell (hη : IsCompletion η) (hZ : IsInjectivelyFibrant Z)
    (P : ∀ k, (Z.obj (op (MultiSimplex.cell k n))) _⦋0⦌ → Prop)
    (congr : ∀ {k c c'}, SSet.π₀.mk c = SSet.π₀.mk c' → P k c → P k c')
    (comp : ∀ k i (h : MultiSimplex.cell k n i = ⦋1⦌)
      (d : (Z.obj (op ((directionFunctor i (MultiSimplex.cell k n)).obj ⦋2⦌))) _⦋0⦌),
      P k ((Z.map (ClosedComponents.triangleEdge h 2).op).app _ d) →
      P k ((Z.map (ClosedComponents.triangleEdge h 0).op).app _ d) →
      P k ((Z.map (ClosedComponents.triangleEdge h 1).op).app _ d))
    (h : ∀ k x, P k ((η.app (op (MultiSimplex.cell k n))).app _ x)) (k : ℕ)
    (c : (Z.obj (op (MultiSimplex.cell k n))) _⦋0⦌) : P k c := by
  let S : ∀ k, Set (SSet.π₀ (Z.obj (op (MultiSimplex.cell k n)))) := fun k ↦
    {d | ∀ z, SSet.π₀.mk z = d → P k z}
  let Q := ClosedComponents.ofShapes (fun k ↦ MultiSimplex.cell k n) S
  have hS : ∀ {k} {z}, P k z → SSet.π₀.mk z ∈ S k := fun {k z} hz _ e ↦ congr e.symm hz
  have hQ : Q.IsSegalClosed := by
    refine ClosedComponents.isSegalClosed_ofShapes (fun k i ↦ ?_) fun k i hi d h₂ h₀ ↦ ?_
    · rw [cell_apply]
      split_ifs <;> simp
    · obtain ⟨d, rfl⟩ := d.mk_surjective
      rw [SSet.mapπ₀_mk] at h₂ h₀ ⊢
      exact hS (comp k i hi d (h₂ _ rfl) (h₀ _ rfl))
  have := hη.mem_of_map hZ Q hQ (fun j x k θ ↦ by
    rw [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
      show η.app j ≫ Z.map θ.op = X.map θ.op ≫ η.app _ from (η.naturality θ.op).symm,
      NatTrans.comp_app_apply]
    exact hS (h k _)) _ (SSet.π₀.mk c) k (𝟙 _)
  rw [op_id, Z.map_id, SSet.mapπ₀_id_apply] at this
  exact this c rfl

end Canon.MultiSimplicialSpace
