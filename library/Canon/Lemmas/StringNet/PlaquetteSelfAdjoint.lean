import Canon.Lemmas.CombinatorialMap.VertexReduction
import Canon.Lemmas.StringNet.EdgeMoveUnitary
import Canon.Lemmas.StringNet.ReorientUnitary
import Canon.Lemmas.StringNet.StateTransport
import Canon.Lemmas.StringNet.TransitionConnect
import Canon.Lemmas.StringNet.VertexMoveFixed
import Canon.Lemmas.StringNet.VertexPassing

/-!
# The plaquette operators are self-adjoint

In a unitary fusion category with the spherical structure of its dagger the operator `B_p` of
every vertex of every cell decomposition, carried to the state space with the positive square
roots of the dimensions, is self-adjoint. For a vertex of valency two it is the addition of the
vertex after its erasure, which is `E† E`; the erasure of an edge is unitary and commutes with
`B_p`, and the erasure of another vertex has its adjoint as a right inverse.

## Main results

* `StringNet.plaquetteSelfAdjoint`: the operator of every vertex is self-adjoint.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory
open scoped ComplexConjugate

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]

/-- The operator of the vertex `p`, read in the state space by the map to string nets with the
weights `r`, is self-adjoint. -/
def IsSelfAdjointPlaquette (r : SimpleClass C → ℂ) {D V E F : Type t} [Finite D] [Fintype F]
    (M : CombinatorialMapB D V E F) (o : Orientation M) (base : F → D) (p : V) : Prop :=
  ∀ x x' y y' : labelSumSpace ℂ C M o base,
    weightedDualGraphMap ℂ M o base r x' =
      plaquette ℂ M o base p (weightedDualGraphMap ℂ M o base r x) →
    weightedDualGraphMap ℂ M o base r y' =
      plaquette ℂ M o base p (weightedDualGraphMap ℂ M o base r y) →
    stateInner x' y = stateInner x y'

variable (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)
  (r : SimpleClass C → ℂ) (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim ℂ i.out)
  (hreal : ∀ i, conj (r i) = r i) (hdual : ∀ i, r (SimpleClass.dual ℂ i) = r i)
  (Dg : ℂ) (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out ^ 2)
  (hDg : conj Dg = Dg)

include hr in
omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsSpherical C] [DaggerCategory C]
  [IsCStarFusion C] in
/-- The roots are not zero. -/
theorem root_ne_zero (i : SimpleClass C) : r i ≠ 0 := fun hri => by
  have h := hr i
  rw [hri, zero_pow two_ne_zero] at h
  exact scalarDim_ne_zero_of_simple ℂ ‹_› i.out h.symm

section Move

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] [Fintype F] [Fintype F']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

include hU hdual in
omit [Fintype F'] in
/-- Self-adjointness does not depend on the orientation and the first sides. -/
theorem IsSelfAdjointPlaquette.of_choices {o o' : Orientation M} {base base' : F → D}
    (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M.face (base' f) = f) {p : V}
    (h : IsSelfAdjointPlaquette r M o base p) : IsSelfAdjointPlaquette r M o' base' p := by
  have hb : ∀ f, M.face (base f) = M.face (base' f) := fun f => (hbase f).trans (hbase' f).symm
  let T := stateReorientRebase ℂ (C := C) o o' hb
  have hT : ∀ x z, stateInner (T x) (T z) = stateInner x z := fun x z =>
    (stateInner_stateRebase hU hb _ _).trans (stateInner_stateReorient hU hbase x z)
  have hG : ∀ z, weightedDualGraphMap ℂ M o' base' r (T z) =
      reorientRebase ℂ o o' hb (weightedDualGraphMap ℂ M o base r z) := fun z =>
    LinearMap.congr_fun (weightedDualGraphMap_comp_stateReorientRebase ℂ o o' hb r hdual) z
  intro x x' y y' hx hy
  obtain ⟨x, rfl⟩ := T.surjective x
  obtain ⟨x', rfl⟩ := T.surjective x'
  obtain ⟨y, rfl⟩ := T.surjective y
  obtain ⟨y', rfl⟩ := T.surjective y'
  have hp : ∀ z : space ℂ C M o base, reorientRebase ℂ o o' hb (plaquette ℂ M o base p z) =
      plaquette ℂ M o' base' p (reorientRebase ℂ o o' hb z) := fun z =>
    (congrArg _ (reorient_plaquette o o' base p z)).trans (rebase_plaquette ℂ o' hb p _)
  rw [hG, hG, ← hp, (reorientRebase ℂ o o' hb).injective.eq_iff] at hx hy
  rw [hT, hT]
  exact h x x' y y' hx hy

include hU hr hreal in
/-- Self-adjointness is kept by the erasure of an edge in both directions. -/
theorem isSelfAdjointPlaquette_edge_iff (h : M.IsEdgeErasure M' ι d) (x : D')
    {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
    (hc : EraseCompatible M M' ι d o o' base base') :
    IsSelfAdjointPlaquette r M o base (M.vert (ι x)) ↔
      IsSelfAdjointPlaquette r M' o' base' (M'.vert x) := by
  classical
  obtain ⟨-, ho, hd, hd', hbase', hbase⟩ := hc
  let T := weightedEraseEdge ℂ h ho hd hd' hbase hbase' r
  let U := weightedAddEdge ℂ h ho hd hd' hbase hbase' r
  let τ := eraseEdgeNet ℂ C h ho hd hd' hbase hbase'
  have hinner : ∀ a b, stateInner (T a) (T b) = stateInner a b :=
    stateInner_weightedEraseEdge hU h ho hd hd' hbase hbase' r hr hreal
  have hTU : ∀ z, T (U z) = z :=
    LinearMap.congr_fun (weightedEraseEdge_comp_weightedAddEdge ℂ h ho hd hd' hbase hbase' r hr)
  have hG : ∀ z, weightedDualGraphMap ℂ M' o' base' r (T z) =
      τ (weightedDualGraphMap ℂ M o base r z) :=
    LinearMap.congr_fun (weightedDualGraphMap_comp_weightedEraseEdge ℂ h ho hd hd' hbase hbase' r)
  have hp : ∀ u, τ (plaquette ℂ M o base (M.vert (ι x)) u) =
      plaquette ℂ M' o' base' (M'.vert x) (τ u) := fun u =>
    LinearMap.congr_fun (comp_plaquette_eq_plaquette_comp ℂ τ (M.vert (ι x)) (M'.vert x)
      fun X => by
        rw [← h.vertEquiv_vert x]
        exact eraseEdgeNet_comp_loops_loopAt ℂ h ho hd hd' hbase hbase' _ X) u
  constructor
  · intro hM a a' b b' ha hb
    have lift : ∀ a a', weightedDualGraphMap ℂ M' o' base' r a' =
        plaquette ℂ M' o' base' (M'.vert x) (weightedDualGraphMap ℂ M' o' base' r a) →
        weightedDualGraphMap ℂ M o base r (U a') =
          plaquette ℂ M o base (M.vert (ι x)) (weightedDualGraphMap ℂ M o base r (U a)) := by
      intro a a' ha
      refine (bijective_eraseEdgeNet ℂ C h ho hd hd' hbase hbase').1 ?_
      rw [← hG, hTU, hp, ← hG, hTU, ha]
    have key := hM (U a) (U a') (U b) (U b') (lift a a' ha) (lift b b' hb)
    rwa [← hinner, ← hinner (U a), hTU, hTU, hTU, hTU] at key
  · intro hM' a a' b b' ha hb
    have key := hM' (T a) (T a') (T b) (T b') (by rw [hG, hG, ha, hp]) (by rw [hG, hG, hb, hp])
    rwa [hinner, hinner] at key

include hU hr hreal hD hDg in
/-- Self-adjointness descends along the erasure of another vertex. -/
theorem IsSelfAdjointPlaquette.eraseVertex (h : M.IsVertexErasure M' ι d) (x : D')
    {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f)
    (hM : IsSelfAdjointPlaquette r M o base (M.vert (ι x))) :
    IsSelfAdjointPlaquette r M' o' base' (M'.vert x) := by
  classical
  let T := weightedEraseVertex ℂ h ho hbase hbase' r Dg
  let U := weightedAddVertex ℂ h ho hbase hbase' r Dg
  let τ := eraseVertexNetOfCompatible ℂ (C := C) h ho hbase hbase'
  have hadj : IsStateAdjoint T U :=
    isStateAdjoint_weightedEraseVertex hU h ho hbase hbase' r hreal Dg hDg
  have hTU : ∀ z, T (U z) = z :=
    LinearMap.congr_fun (weightedEraseVertex_comp_weightedAddVertex ℂ h ho hbase hbase' r hr Dg hD)
  have hG : ∀ z, weightedDualGraphMap ℂ M' o' base' r (T z) =
      Dg⁻¹ • τ (weightedDualGraphMap ℂ M o base r z) :=
    LinearMap.congr_fun (weightedDualGraphMap_comp_weightedEraseVertex ℂ h ho hbase hbase' r hr Dg)
  have hp : ∀ u, τ (plaquette ℂ M o base (M.vert (ι x)) u) =
      plaquette ℂ M' o' base' (M'.vert x) (τ u) := fun u =>
    LinearMap.congr_fun (comp_plaquette_eq_plaquette_comp ℂ τ (M.vert (ι x)) (M'.vert x)
      fun X => by
        rw [← h.vertMap_vert x]
        exact eraseVertexNetOfCompatible_comp_loops_loopAt_vertMap ℂ h ho hbase hbase' _ X) u
  have hinj := (bijective_weightedDualGraphMap ℂ M' o' base' hbase' r (root_ne_zero r hr)).1
  have hsurj := (bijective_weightedDualGraphMap ℂ M o base
    (face_base_of_compatible h hbase hbase') r (root_ne_zero r hr)).2
  intro a a' b b' ha hb
  have lift : ∀ a a', weightedDualGraphMap ℂ M' o' base' r a' =
      plaquette ℂ M' o' base' (M'.vert x) (weightedDualGraphMap ℂ M' o' base' r a) →
      ∃ c, weightedDualGraphMap ℂ M o base r c =
          plaquette ℂ M o base (M.vert (ι x)) (weightedDualGraphMap ℂ M o base r (U a)) ∧
        T c = a' := fun a a' ha => by
    obtain ⟨c, hc⟩ := hsurj
      (plaquette ℂ M o base (M.vert (ι x)) (weightedDualGraphMap ℂ M o base r (U a)))
    refine ⟨c, hc, hinj ?_⟩
    rw [ha, hG, hc, hp, ← map_smul, ← hG, hTU]
  obtain ⟨ca, hca, rfl⟩ := lift a a' ha
  obtain ⟨cb, hcb, rfl⟩ := lift b b' hb
  rw [hadj, hM (U a) ca (U b) cb hca hcb, hadj.symm]

include hU hr hreal hD hDg in
/-- The operator of a vertex that can be erased is self-adjoint. -/
theorem isSelfAdjointPlaquette_vert (h : M.IsVertexErasure M' ι d) {o : Orientation M}
    {o' : Orientation M'} {base : F → D} {base' : F' → D'} (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) :
    IsSelfAdjointPlaquette r M o base (M.vert d) := by
  classical
  let T := weightedEraseVertex ℂ h ho hbase hbase' r Dg
  let U := weightedAddVertex ℂ h ho hbase hbase' r Dg
  have hbaseM := face_base_of_compatible h hbase hbase'
  have hadj : IsStateAdjoint T U :=
    isStateAdjoint_weightedEraseVertex hU h ho hbase hbase' r hreal Dg hDg
  have hDg0 : Dg ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hD
    exact PivotalCategoryB.categoryDim_out_ne_zero ℂ (C := C) hD.symm
  -- the operator of the vertex is the addition after the erasure
  have key : ∀ a a', weightedDualGraphMap ℂ M o base r a' =
      plaquette ℂ M o base (M.vert d) (weightedDualGraphMap ℂ M o base r a) → a' = U (T a) := by
    intro a a' ha
    refine (bijective_weightedDualGraphMap ℂ M o base hbaseM r (root_ne_zero r hr)).1 ?_
    have hTU : T (U (T a)) = T a := LinearMap.congr_fun
      (weightedEraseVertex_comp_weightedAddVertex ℂ h ho hbase hbase' r hr Dg hD) (T a)
    have hG : ∀ z, weightedDualGraphMap ℂ M' o' base' r (T z) =
        Dg⁻¹ • eraseVertexNetOfCompatible ℂ h ho hbase hbase'
          (weightedDualGraphMap ℂ M o base r z) :=
      LinearMap.congr_fun
        (weightedDualGraphMap_comp_weightedEraseVertex ℂ h ho hbase hbase' r hr Dg)
    have hsame := (hG (U (T a))).symm.trans ((congrArg _ hTU).trans (hG a))
    replace hsame := smul_right_injective _ (inv_ne_zero hDg0) hsame
    have hker := ker_eraseVertexNetOfCompatible_le_ker_plaquette (C := C) ℂ h ho hbase hbase'
      (LinearMap.mem_ker.2 (show eraseVertexNetOfCompatible ℂ h ho hbase hbase'
        (weightedDualGraphMap ℂ M o base r (U (T a)) - weightedDualGraphMap ℂ M o base r a) = 0 by
          rw [map_sub, hsame, sub_self]))
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hker
    have hfix : plaquette ℂ M o base (M.vert d) (weightedDualGraphMap ℂ M o base r (U (T a))) =
        weightedDualGraphMap ℂ M o base r (U (T a)) := by
      have hB := LinearMap.congr_fun
        (weightedDualGraphMap_comp_weightedAddVertex ℂ h ho hbase hbase' r hr Dg hD) (T a)
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hB
      rw [hB, map_smul]
      exact congrArg _ (LinearMap.congr_fun
        (isIdempotentElem_plaquette ℂ M o base hbaseM (M.vert d)) _)
    rw [ha, ← hker, hfix]
  intro a a' b b' ha hb
  rw [key a a' ha, key b b' hb, hadj.symm, hadj]

end Move

include hU hr hreal hdual hD hDg in
/-- **The operator of every vertex is self-adjoint.** -/
theorem plaquetteSelfAdjoint {D V E F : Type t} [Finite D] [Fintype F]
    (M : CombinatorialMapB D V E F) (o : Orientation M) (base : F → D)
    (hbase : ∀ f, M.face (base f) = f) (p : V) : IsSelfAdjointPlaquette r M o base p := by
  classical
  revert o base
  suffices ∀ [Fintype F] (o : Orientation M) (base : F → D), (∀ f, M.face (base f) = f) →
      IsSelfAdjointPlaquette r M o base p from fun o base => this o base
  refine CombinatorialMapB.vertex_induction
    (P := fun {D V E F} [Finite D] M p => ∀ [Fintype F] (o : Orientation M) (base : F → D),
      (∀ f, M.face (base f) = f) → IsSelfAdjointPlaquette r M o base p) ?_ ?_ ?_ M p
  · intro D V E F D' V' E' F' _ _ M M' ι d h x
    have : Finite F := Finite.of_surjective _ M.face_surjective
    have : Finite F' := Finite.of_surjective _ M'.face_surjective
    let _ : Fintype F := Fintype.ofFinite F
    let _ : Fintype F' := Fintype.ofFinite F'
    constructor
    · intro hM _ o' base' hbase'
      obtain ⟨⟨o⟩, -⟩ := nonempty_orientation_and_firstSides M
      have hc := eraseCompatible_split_merged h hbase' o
      refine IsSelfAdjointPlaquette.of_choices hU r hdual (o := restrictOrientation h o)
        (face_mergedFirstSide h hbase') hbase' ?_
      exact (isSelfAdjointPlaquette_edge_iff hU r hr hreal h x hc).1
        (hM o _ (face_splitFirstSide h hbase'))
    · intro hM' _ o base hbase
      obtain ⟨-, ⟨⟨base', hbase'⟩⟩⟩ := nonempty_orientation_and_firstSides M'
      have hc := eraseCompatible_split_merged h hbase' o
      refine IsSelfAdjointPlaquette.of_choices hU r hdual (o := o)
        (face_splitFirstSide h hbase') hbase ?_
      exact (isSelfAdjointPlaquette_edge_iff hU r hr hreal h x hc).2
        (hM' _ _ (face_mergedFirstSide h hbase'))
  · intro D V E F D' V' E' F' _ _ M M' ι d h x hM _ o' base' hbase'
    have : Finite F := Finite.of_surjective _ M.face_surjective
    let _ : Fintype F := Fintype.ofFinite F
    exact IsSelfAdjointPlaquette.eraseVertex hU r hr hreal Dg hD hDg h x
      (liftOrientation_apply h o') (liftBase_face h hbase') hbase'
      (hM _ _ (face_liftBase h hbase'))
  · intro D V E F D' V' E' F' _ _ M M' ι d h _ o base hbase
    have : Finite F' := Finite.of_surjective _ M'.face_surjective
    let _ : Fintype F' := Fintype.ofFinite F'
    obtain ⟨⟨o'⟩, ⟨⟨base', hbase'⟩⟩⟩ := nonempty_orientation_and_firstSides M'
    refine IsSelfAdjointPlaquette.of_choices hU r hdual (o := liftOrientation h o')
      (face_liftBase h hbase') hbase ?_
    exact isSelfAdjointPlaquette_vert hU r hr hreal Dg hD hDg h (liftOrientation_apply h o')
      (liftBase_face h hbase') hbase'

end StringNet
