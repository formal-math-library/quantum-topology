import Canon.QuantumTeichmuller.InnerChekhovFock
import Canon.Lemmas.QuantumTeichmuller.FlipEquiv
import Canon.Lemmas.QuantumTorus.FractionFieldRestrict

/-!
# The coordinate changes on the inner edges

The Chekhov–Fock algebra on the inner edges of an ideal triangulation `T` is the quantum torus of
the sublattice of the weights carried by the inner edges, so that its skew field of fractions
embeds in the skew field of fractions of the Chekhov–Fock algebra of `T`
(`FareySet.IdealTriangulation.innerHom`). This file proves that the coordinate changes of the
diagonal exchanges and of the re-indexings preserve these subfields, and defines the
homomorphisms that they induce on the inner edges.

## Main definitions and results

* `FareySet.IdealTriangulation.IsFlip.isInnerEdge`, `IsFlip.isInnerEdge_iff`,
  `isInnerEdge_reindex_iff`: the exchanged edge is an inner edge, and a diagonal exchange or a
  re-indexing does not change which edges are inner edges.
* `FareySet.IdealTriangulation.innerExtend`: the extension by zero of a weight on the inner
  edges.
* `FareySet.IdealTriangulation.innerHom`: the embedding of the skew field of fractions on the
  inner edges.
* `FareySet.IdealTriangulation.innerFlipHom`, `FareySet.IdealTriangulation.innerReindexHom`: the
  coordinate changes of a diagonal exchange and of a re-indexing on the inner edges.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

section Inner

variable {T T' : IdealTriangulation G p cusp ι} {i : ι}

/-- A diagonal exchange in the edge `i` does not change which of the other edges are inner
edges. -/
theorem IsFlip.isInnerEdge_iff_of_ne (hf : T.IsFlip T' i) {h : ι} (hh : h ≠ i) :
    T.IsInnerEdge h ↔ T'.IsInnerEdge h := by
  unfold IsInnerEdge
  refine forall₂_congr fun a b => ?_
  rw [hf.2 s(a, b) h hh]

/-- The edge `h` of the re-indexed triangulation is an inner edge exactly when the edge `α h` of
the triangulation is one. -/
theorem isInnerEdge_reindex_iff (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (h : ι) :
    (T.reindex α).IsInnerEdge h ↔ T.IsInnerEdge (α h) := by
  unfold IsInnerEdge
  refine forall₂_congr fun a b => ?_
  rw [label_reindex_eq_some_iff]

/-- An edge in which a diagonal exchange takes place is an inner edge: it is the diagonal of a
square. -/
theorem IsFlip.isInnerEdge [IsFareyAction G C] (hf : T.IsFlip T' i) : T.IsInnerEdge i := by
  intro a b hab
  obtain ⟨v₁, v₃, hq, -, -⟩ := hf.exists_isLiftedSquare hab
  exact ⟨v₃, (sbtw_trans_right hq.2.1 hq.1.cyclic_right).cyclic_right⟩

/-- A diagonal exchange does not change which edges are inner edges. -/
theorem IsFlip.isInnerEdge_iff [IsFareyAction G C] (hf : T.IsFlip T' i) (h : ι) :
    T.IsInnerEdge h ↔ T'.IsInnerEdge h := by
  by_cases hh : h = i
  · subst hh
    exact ⟨fun _ => hf.symm.isInnerEdge, fun _ => hf.isInnerEdge⟩
  · exact hf.isInnerEdge_iff_of_ne hh

end Inner

section Lattice

variable (T : IdealTriangulation G p cusp ι)

/-- The extension by zero of a weight on the inner edges of a triangulation to a weight on all
its edges. -/
noncomputable def innerExtend : ({i : ι // T.IsInnerEdge i} → ℤ) →+ (ι → ℤ) :=
  AddMonoidHom.mk' (fun a => Function.extend Subtype.val a 0)
    (fun a b => by rw [← Function.extend_add, add_zero])

/-- The extension by zero has the given weight on an inner edge. -/
theorem innerExtend_apply (a : {i : ι // T.IsInnerEdge i} → ℤ) (i : ι) (hi : T.IsInnerEdge i) :
    T.innerExtend a i = a ⟨i, hi⟩ :=
  Subtype.val_injective.extend_apply a 0 ⟨i, hi⟩

/-- The extension by zero vanishes on a boundary edge. -/
theorem innerExtend_apply_of_not (a : {i : ι // T.IsInnerEdge i} → ℤ) {i : ι}
    (hi : ¬ T.IsInnerEdge i) : T.innerExtend a i = 0 :=
  Function.extend_apply' _ _ _ (by rintro ⟨⟨j, hj⟩, rfl⟩; exact hi hj)

/-- The extension by zero is injective. -/
theorem innerExtend_injective : Function.Injective T.innerExtend := by
  intro a b h
  funext ⟨i, hi⟩
  have h2 := congrFun h i
  rwa [innerExtend_apply, innerExtend_apply] at h2

/-- A weight that vanishes on the boundary edges is the extension by zero of a weight on the
inner edges. -/
theorem exists_innerExtend_eq {x : ι → ℤ} (hx : ∀ i, ¬ T.IsInnerEdge i → x i = 0) :
    ∃ a, T.innerExtend a = x := by
  refine ⟨fun i => x i.1, ?_⟩
  ext j
  by_cases hj : T.IsInnerEdge j
  · rw [innerExtend_apply _ _ j hj]
  · rw [innerExtend_apply_of_not _ _ hj, hx j hj]

/-- The extension by zero of the basis weight of an inner edge is the basis weight of that
edge. -/
theorem innerExtend_single [DecidableEq ι] (i : ι) (hi : T.IsInnerEdge i) :
    T.innerExtend (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1) = Pi.single i 1 := by
  ext j
  by_cases hj : T.IsInnerEdge j
  · rw [innerExtend_apply _ _ j hj, Pi.single_apply, Pi.single_apply]
    simp only [Subtype.mk.injEq]
  · rw [innerExtend_apply_of_not _ _ hj, Pi.single_apply, if_neg]
    rintro rfl
    exact hj hi

/-- The edge form on the inner edges is the edge form of the extensions by zero. -/
theorem edgeFormInner_apply [Fintype ι] (a b : {i : ι // T.IsInnerEdge i} → ℤ) :
    T.edgeFormInner a b = T.edgeForm (T.innerExtend a) (T.innerExtend b) :=
  rfl

end Lattice

section Algebra

open Skein Skein.QuantumTorus

variable [Fintype ι] {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- The embedding of the skew field of fractions of the Chekhov–Fock algebra on the inner edges
of a triangulation in the skew field of fractions of its Chekhov–Fock algebra, sending the
generator of an inner edge to the generator of that edge. -/
noncomputable def innerHom (T : IdealTriangulation G p cusp ι) :
    FractionField R q T.edgeFormInner →ₐ[R] FractionField R q T.edgeForm :=
  FractionField.mapLattice T.innerExtend (fun _ _ => rfl) T.innerExtend_injective

/-- The embedding sends the monomial of a weight on the inner edges to the monomial of its
extension by zero. -/
theorem innerHom_toFractionField_e (T : IdealTriangulation G p cusp ι)
    (a : {i : ι // T.IsInnerEdge i} → ℤ) :
    innerHom q T (toFractionField q T.edgeFormInner (e q T.edgeFormInner a)) =
      toFractionField q T.edgeForm (e q T.edgeForm (T.innerExtend a)) :=
  FractionField.mapLattice_toFractionField_e _ _ _ a

/-- The embedding of the skew field of fractions on the inner edges is injective. -/
theorem innerHom_injective (T : IdealTriangulation G p cusp ι) :
    Function.Injective (innerHom (R := R) q T) :=
  FractionField.mapLattice_injective _ _ _

/-- The embedding sends the generator of an inner edge to the generator of that edge. -/
theorem innerHom_innerFractionGen [DecidableEq ι] (T : IdealTriangulation G p cusp ι) (i : ι)
    (hi : T.IsInnerEdge i) :
    innerHom q T (T.innerFractionGen q i hi) = T.fractionGen q i := by
  unfold innerFractionGen fractionGen InnerChekhovFock.gen ChekhovFock.gen
  rw [innerHom_toFractionField_e, innerExtend_single]

/-- The monomial of a weight that vanishes on the boundary edges lies in the skew field of
fractions on the inner edges. -/
theorem toFractionField_e_mem_range_innerHom (T : IdealTriangulation G p cusp ι) {x : ι → ℤ}
    (hx : ∀ i, ¬ T.IsInnerEdge i → x i = 0) :
    toFractionField q T.edgeForm (e q T.edgeForm x) ∈ (innerHom (R := R) q T).range := by
  obtain ⟨a, rfl⟩ := T.exists_innerExtend_eq hx
  exact ⟨_, innerHom_toFractionField_e q T a⟩

/-- The coordinate change of a re-indexing maps the skew field of fractions on the inner edges
of the re-indexed triangulation into that of the triangulation. -/
theorem reindexHom_innerHom_mem_range (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (y : FractionField R q (T.reindex α).edgeFormInner) :
    reindexHom q T α (innerHom q (T.reindex α) y) ∈ (innerHom (R := R) q T).range := by
  have key := FractionField.map_mem_range_of_closure (D₀ := FractionField R q T.edgeFormInner)
    (D := FractionField R q T.edgeForm) (innerHom q T)
    ((reindexHom q T α).comp (innerHom q (T.reindex α))) Set.univ AddSubgroup.closure_univ
    (fun a _ => ?_) y
  · exact key
  rw [AlgHom.comp_apply, innerHom_toFractionField_e, isMonomial_reindexHom q T α]
  refine toFractionField_e_mem_range_innerHom q T fun j hj => ?_
  rw [reindexMap_apply]
  refine (T.reindex α).innerExtend_apply_of_not a fun h => hj ?_
  have h2 := (T.isInnerEdge_reindex_iff α _).1 h
  rwa [Equiv.apply_symm_apply] at h2

/-- The coordinate change of a re-indexing on the inner edges: the homomorphism induced by the
coordinate change of the re-indexing on the skew fields of fractions on the inner edges. -/
noncomputable def innerReindexHom (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) :
    FractionField R q (T.reindex α).edgeFormInner →ₐ[R] FractionField R q T.edgeFormInner :=
  AlgHom.restrictAlong (A₀ := FractionField R q (T.reindex α).edgeFormInner)
    (A := FractionField R q (T.reindex α).edgeForm) (B₀ := FractionField R q T.edgeFormInner)
    (B := FractionField R q T.edgeForm) (innerHom q (T.reindex α)) (innerHom q T)
    (innerHom_injective q T) (reindexHom q T α) (reindexHom_innerHom_mem_range q T α)

/-- The coordinate change of a re-indexing on the inner edges is the restriction of the
coordinate change of the re-indexing. -/
theorem innerHom_innerReindexHom (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (y : FractionField R q (T.reindex α).edgeFormInner) :
    innerHom q T (innerReindexHom q T α y) = reindexHom q T α (innerHom q (T.reindex α) y) :=
  AlgHom.restrictAlong_spec (A₀ := FractionField R q (T.reindex α).edgeFormInner)
    (A := FractionField R q (T.reindex α).edgeForm) (B₀ := FractionField R q T.edgeFormInner)
    (B := FractionField R q T.edgeForm) _ _ _ _ _ y

variable [DecidableEq ι] {T T' : IdealTriangulation G p cusp ι} {i : ι}

/-- The coordinate change of a diagonal exchange maps the skew field of fractions on the inner
edges of the second triangulation into that of the first. -/
theorem flipHom_innerHom_mem_range [IsFareyAction G C] (hf : T.IsFlip T' i)
    (y : FractionField R q T'.edgeFormInner) :
    flipHom q hf (innerHom q T' y) ∈ (innerHom (R := R) q T).range := by
  have key := FractionField.map_mem_range_of_closure (D₀ := FractionField R q T.edgeFormInner)
    (D := FractionField R q T.edgeForm) (innerHom q T)
    ((flipHom q hf).comp (innerHom q T')) Set.univ AddSubgroup.closure_univ (fun a _ => ?_) y
  · exact key
  rw [AlgHom.comp_apply, innerHom_toFractionField_e, isMutation_flipHom q hf]
  refine (innerHom q T).range.mul_mem ?_ ?_
  · rw [← innerExtend_single T i hf.isInnerEdge, ← innerHom_toFractionField_e,
      ← FractionField.map_dilogRatio]
    exact ⟨_, rfl⟩
  · refine toFractionField_e_mem_range_innerHom q T fun j hj => ?_
    have hji : j ≠ i := fun h => hj (h ▸ hf.isInnerEdge)
    rw [T.flipMap_apply_of_ne hji]
    exact T'.innerExtend_apply_of_not a fun h => hj ((hf.isInnerEdge_iff_of_ne hji).2 h)

/-- The coordinate change of a diagonal exchange on the inner edges: the homomorphism induced by
the coordinate change of the diagonal exchange on the skew fields of fractions on the inner
edges. -/
noncomputable def innerFlipHom [IsFareyAction G C] (hf : T.IsFlip T' i) :
    FractionField R q T'.edgeFormInner →ₐ[R] FractionField R q T.edgeFormInner :=
  AlgHom.restrictAlong (A₀ := FractionField R q T'.edgeFormInner)
    (A := FractionField R q T'.edgeForm) (B₀ := FractionField R q T.edgeFormInner)
    (B := FractionField R q T.edgeForm) (innerHom q T') (innerHom q T) (innerHom_injective q T)
    (flipHom q hf) (flipHom_innerHom_mem_range q hf)

/-- The coordinate change of a diagonal exchange on the inner edges is the restriction of the
coordinate change of the diagonal exchange. -/
theorem innerHom_innerFlipHom
    [IsFareyAction G C] (hf : T.IsFlip T' i) (y : FractionField R q T'.edgeFormInner) :
    innerHom q T (innerFlipHom q hf y) = flipHom q hf (innerHom q T' y) :=
  AlgHom.restrictAlong_spec (A₀ := FractionField R q T'.edgeFormInner)
    (A := FractionField R q T'.edgeForm) (B₀ := FractionField R q T.edgeFormInner)
    (B := FractionField R q T.edgeForm) _ _ _ _ _ y

end Algebra

end IdealTriangulation

end FareySet
