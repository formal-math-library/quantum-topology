/-
The string-net spaces of extended surfaces under the elementary moves of cell decompositions.
-/
import Canon.StringNet.ExtendedClosedSpace
import Canon.Lemmas.StringNet.EdgeErasureLift
import Canon.Lemmas.StringNet.ExtendedCrossRelations
import Canon.Lemmas.StringNet.ExtendedEdgeLoops
import Canon.Lemmas.StringNet.ExtendedRebase
import Canon.Lemmas.StringNet.ExtendedVertexPassing

/-!
# The string-net space of an extended surface under the moves of cell decompositions

A bijection between the spaces of coloured graphs of two cell decompositions of an extended
surface that carries the loops around the vertices of the one to the loops around the vertices
of the other carries the relations that fill the vertices in to each other, and so induces an
isomorphism of the string-net spaces. For the erasure of an edge between two ordinary 2-cells
this shows that the string-net space of an extended surface does not depend on that edge. A
surjection that also removes the loops around one further vertex, whose operator `B_p` kills its
kernel, induces such an isomorphism too: so a vertex of valency two that is no marked point may
be erased.

## Main results

* `StringNet.extendedCrossRelations_eq_iSup_range`: the relations that fill the vertices in are
  spanned by the images of the operators `1 - B_p`.
* `StringNet.map_extendedCrossRelations_of_comp_extendedLoops`: a surjection that carries loops
  to loops carries the relations onto the relations.
* `StringNet.nonempty_linearEquiv_extendedClosedSpace_eraseEdge`: erasing an edge between two
  ordinary 2-cells does not change the string-net space of an extended surface.
* `StringNet.nonempty_linearEquiv_extendedClosedSpace_eraseVertex`: erasing a vertex of valency
  two that is no marked point does not change it either.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}

/-- The relations that fill the vertices of an extended surface in are spanned by the images
of the operators `1 - B_p` of the vertices `p`. -/
theorem extendedCrossRelations_eq_iSup_range (hbase : ∀ f, M.face (base f) = f) :
    extendedCrossRelations k C M o base Y =
      ⨆ p : V, LinearMap.range (1 - extendedPlaquette k (C := C) M o base Y p) := by
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  refine le_antisymm (fun x hx => ?_) (iSup_le fun p => ?_)
  · rw [← ker_noncommProd_extendedPlaquette k o base Y hbase] at hx
    have h := sub_noncommProd_apply_mem (extendedPlaquette k (C := C) M o base Y)
      (⨆ p : V, LinearMap.range (1 - extendedPlaquette k (C := C) M o base Y p)) Finset.univ
      (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q)
      (fun p _ y => Submodule.mem_iSup_of_mem p ⟨y, rfl⟩) x
    rwa [LinearMap.mem_ker.1 hx, sub_zero] at h
  · rintro _ ⟨x, rfl⟩
    exact sub_extendedPlaquette_apply_mem_extendedCrossRelations k M o base Y hbase p x

variable (τ : extendedSpace k C M o base Y →ₗ[k] extendedSpace k C M' o' base' Y')

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- A map of the spaces of coloured graphs of extended surfaces that carries the loops around a
vertex `p` to the loops around a vertex `p'` carries the operator `B_p` to `B_{p'}`. -/
theorem comp_extendedPlaquette_eq_extendedPlaquette_comp (p : V) (p' : V')
    (h : ∀ X : C, τ ∘ₗ extendedLoops k M o base Y (loopAt p X) =
      extendedLoops k M' o' base' Y' (loopAt p' X) ∘ₗ τ) :
    τ ∘ₗ extendedPlaquette k M o base Y p = extendedPlaquette k M' o' base' Y' p' ∘ₗ τ := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  refine LinearMap.ext fun x => ?_
  have hx : ∀ X : C, τ (extendedLoops k M o base Y (loopAt p X) x) =
      extendedLoops k M' o' base' Y' (loopAt p' X) (τ x) := fun X => LinearMap.congr_fun (h X) x
  unfold extendedPlaquette
  simp only [finsum_eq_sum_of_fintype, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum, hx]

/-- A surjection between the spaces of coloured graphs of two extended surfaces that carries
the loops around the vertices of the one to the loops around the vertices of the other carries
the relations that fill the vertices in onto those relations. -/
theorem map_extendedCrossRelations_of_comp_extendedLoops (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M'.face (base' f) = f) (e : V' ≃ V) (hsurj : Function.Surjective τ)
    (h : ∀ (p' : V') (X : C), τ ∘ₗ extendedLoops k M o base Y (loopAt (e p') X) =
      extendedLoops k M' o' base' Y' (loopAt p' X) ∘ₗ τ) :
    (extendedCrossRelations k C M o base Y).map τ =
      extendedCrossRelations k C M' o' base' Y' := by
  rw [extendedCrossRelations_eq_iSup_range k hbase, extendedCrossRelations_eq_iSup_range k hbase',
    Submodule.map_iSup, ← e.iSup_comp]
  refine iSup_congr fun p' => ?_
  have hp := comp_extendedPlaquette_eq_extendedPlaquette_comp k τ (e p') p' (h p')
  rw [← LinearMap.range_comp]
  have hr : τ ∘ₗ (1 - extendedPlaquette k M o base Y (e p')) =
      (1 - extendedPlaquette k M' o' base' Y' p') ∘ₗ τ := by
    rw [LinearMap.comp_sub, LinearMap.sub_comp, hp]
    rfl
  rw [hr, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hsurj)]

/-- A map of the spaces of coloured graphs of extended surfaces that removes a loop around a
vertex `p` at the price of the dimension of its colour does not distinguish a vector from its
image under `B_p`. -/
theorem comp_extendedPlaquette_eq_self (p : V)
    (h : ∀ X : C, τ ∘ₗ extendedLoops k M o base Y (loopAt p X) =
      PivotalCategoryB.scalarDim k X • τ) :
    τ ∘ₗ extendedPlaquette k M o base Y p = τ := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hD := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
  rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at hD
  refine LinearMap.ext fun x => ?_
  have hx : ∀ X : C, τ (extendedLoops k M o base Y (loopAt p X) x) =
      PivotalCategoryB.scalarDim k X • τ x := fun X => LinearMap.congr_fun (h X) x
  unfold extendedPlaquette
  simp only [finsum_eq_sum_of_fintype, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum, hx, smul_smul, ← Finset.sum_smul, ← sq]
  rw [inv_mul_cancel₀ hD, one_smul]

/-- A surjection between the spaces of coloured graphs of two extended surfaces, the vertices of
the first being those of the second and one more vertex `v`, that carries loops to loops,
removes the loops around `v` and has a kernel killed by `B_v`: the vectors that it sends to the
relations that fill the vertices in are these relations. -/
theorem comap_extendedCrossRelations_of_comp_extendedLoops (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M'.face (base' f) = f) (j : V' → V) (v : V)
    (hj : ∀ p, p = v ∨ ∃ p', j p' = p) (hsurj : Function.Surjective τ)
    (h : ∀ (p' : V') (X : C), τ ∘ₗ extendedLoops k M o base Y (loopAt (j p') X) =
      extendedLoops k M' o' base' Y' (loopAt p' X) ∘ₗ τ)
    (hv : ∀ X : C, τ ∘ₗ extendedLoops k M o base Y (loopAt v X) =
      PivotalCategoryB.scalarDim k X • τ)
    (hker : LinearMap.ker τ ≤ LinearMap.ker (extendedPlaquette k M o base Y v)) :
    (extendedCrossRelations k C M' o' base' Y').comap τ =
      extendedCrossRelations k C M o base Y := by
  have hmap : (extendedCrossRelations k C M o base Y).map τ =
      extendedCrossRelations k C M' o' base' Y' := by
    rw [extendedCrossRelations_eq_iSup_range k hbase,
      extendedCrossRelations_eq_iSup_range k hbase', Submodule.map_iSup]
    have hr : ∀ p', τ ∘ₗ (1 - extendedPlaquette k M o base Y (j p')) =
        (1 - extendedPlaquette k M' o' base' Y' p') ∘ₗ τ := fun p' => by
      rw [LinearMap.comp_sub, LinearMap.sub_comp,
        comp_extendedPlaquette_eq_extendedPlaquette_comp k τ (j p') p' (h p')]
      rfl
    refine le_antisymm (iSup_le fun p => ?_) (iSup_le fun p' => ?_)
    · rcases hj p with rfl | ⟨p', rfl⟩
      · rw [← LinearMap.range_comp, LinearMap.comp_sub,
          comp_extendedPlaquette_eq_self k τ _ hv]
        simp [Module.End.one_eq_id]
      · rw [← LinearMap.range_comp, hr,
          LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hsurj)]
        exact le_iSup (fun q => LinearMap.range (1 - extendedPlaquette k M' o' base' Y' q)) p'
    · refine le_trans (le_of_eq ?_) (le_iSup _ (j p'))
      rw [← LinearMap.range_comp, hr,
        LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hsurj)]
  rw [← hmap, Submodule.comap_map_eq, sup_eq_left]
  intro x hx
  have hm := sub_extendedPlaquette_apply_mem_extendedCrossRelations k M o base Y hbase v x
  rwa [LinearMap.mem_ker.1 (hker hx), sub_zero] at hm

/-- **Erasing an edge between two ordinary 2-cells does not change the string-net space of an
extended surface.** Let the edge of the dart `d` of `M` be erased, the new 2-cell being an
ordinary one, and let every other 2-cell of `M` keep its boundary value and the first side that
it has in `M'`. Then the string-net spaces of the two extended surfaces are isomorphic, for any
first sides of the 2-cells of `M'`. -/
theorem nonempty_linearEquiv_extendedClosedSpace_eraseEdge {ι : D' → D} {d : D}
    (h : M.IsEdgeErasure M' ι d) (o : Orientation M)
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) (Y' : F' → Option (Center C))
    (hY : Y' (h.faceMap (M.face d)) = none) :
    Nonempty (extendedClosedSpace k C M o
        ⟨splitFirstSide h base'.1, face_splitFirstSide h base'.2⟩ (fun f => Y' (h.faceMap f))
          ≃ₗ[k] extendedClosedSpace k C M' (restrictOrientation h o) base' Y') := by
  have hc := eraseCompatible_split_merged h base'.2 o
  have hdisc : ∀ f, Y' f ≠ none → mergedFirstSide h base'.1 f = base'.1 f := by
    intro f hf
    rw [mergedFirstSide, if_neg fun hh => hf (by rw [hh, hY])]
  obtain ⟨T, -⟩ := exists_extendedClosed_equiv_rebase k (restrictOrientation h o)
    (base := mergedFirstSide h base'.1) (base' := base'.1)
    (fun f => (face_mergedFirstSide h base'.2 f).trans (base'.2 f).symm) hdisc
  exact ⟨(Submodule.Quotient.equiv _ _
      (LinearEquiv.ofBijective (extendedEraseEdgeNet k hc hY)
        (bijective_extendedEraseEdgeNet k hc hY))
      (map_extendedCrossRelations_of_comp_extendedLoops k _ (face_splitFirstSide h base'.2)
        (face_mergedFirstSide h base'.2) h.vertEquiv
        (bijective_extendedEraseEdgeNet k hc hY).2
        (extendedEraseEdgeNet_comp_extendedLoops_loopAt k hc hY))).trans T⟩

/-- **Erasing a vertex of valency two that is no marked point does not change the string-net
space of an extended surface.** Let the vertex of the dart `d` of `M` be erased, and let every
2-cell of `M` keep its boundary value, the orientations of the edges and the first sides being
those that `M'` gives. Then the string-net spaces of the two extended surfaces are isomorphic. -/
theorem nonempty_linearEquiv_extendedClosedSpace_eraseVertex {ι : D' → D} {d : D}
    (h : M.IsVertexErasure M' ι d) (o' : Orientation M')
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) (Y' : F' → Option (Center C)) :
    Nonempty (extendedClosedSpace k C M (liftOrientation h o')
        ⟨liftBase h base'.2, face_liftBase h base'.2⟩
        (fun f => Y' ((firstSideFace h base'.2).symm f)) ≃ₗ[k]
      extendedClosedSpace k C M' o' base' Y') := by
  have hY : ∀ f', Y' ((firstSideFace h base'.2).symm (M.face (ι (base'.1 f')))) = Y' f' :=
    fun f' => congrArg Y' ((firstSideFace h base'.2).symm_apply_apply f')
  have hj : ∀ p : V, p = M.vert d ∨ ∃ p', h.vertMap p' = p := fun p => by
    by_cases hp : p = M.vert d
    · exact Or.inl hp
    · have hmem : p ∈ Set.range h.vertMap := by
        rw [h.range_vertMap]
        exact hp
      exact Or.inr hmem
  have ho := liftOrientation_apply h o'
  have hb := liftBase_face h base'.2
  let τ := extendedEraseVertexNet k (C := C) h ho hb base'.2
    (Y := fun f => Y' ((firstSideFace h base'.2).symm f)) hY
  have hsurj : Function.Surjective τ := surjective_extendedEraseVertexNet k h ho hb base'.2 hY
  have hcomap := comap_extendedCrossRelations_of_comp_extendedLoops k τ
    (face_liftBase h base'.2) base'.2 h.vertMap (M.vert d) hj hsurj
    (extendedEraseVertexNet_comp_extendedLoops_loopAt_vertMap k h ho hb base'.2 hY)
    (extendedEraseVertexNet_comp_extendedLoops_loopAt_vert k h ho hb base'.2 hY IsFusion.unit_end)
    (ker_extendedEraseVertexNet_le_ker_extendedPlaquette k h ho hb base'.2 hY)
  exact ⟨(Submodule.quotEquivOfEq _ _ (by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ, hcomap])).trans
    (LinearMap.quotKerEquivOfSurjective
      ((extendedCrossRelations k C M' o' base'.1 Y').mkQ ∘ₗ τ)
      ((Submodule.mkQ_surjective _).comp hsurj))⟩

end StringNet
