/-
The state sum of one labelling of a complex and of the same complex with other numbers.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RenumberFamilies
import Canon.Lemmas.StateSum.Swap
import Canon.Lemmas.TensorNetwork.OpenNetwork

/-!
# Renumbering the vertices of a state sum

The tetrahedra of a labelled complex form a network of vectors and covectors on its triangles.
Renumbering the vertices changes the dual bases on the triangles and nothing else, so the sums
over the states agree, for any linear forms on the free legs.

## Main definitions

* `mapLabels`: the labels of the renumbered complex.
* `legState`, `legState'`: the dual bases on a triangle before and after.
* `legForm`: a linear form on a free leg.

## Main results

* `sum_prod_renumber`: the two sums agree.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat StateSum TensorNetwork PreAbstractSimplicialComplex
open ShortProofs.TuraevViroRelative (StateIndex stateIndex stateRank)
open TuraevViro (label modelBasis)
open TuraevViro.RelativeComplex (LabelledState)
open TuraevViro.DiscClosure (State)

namespace ShortProofs.TuraevViroExtended

/-- Two increasing triples with the same members are equal. -/
theorem triple_eq_of_set_eq {V : Type*} [LinearOrder V] {a b c p q r : V} (hab : a < b)
    (hbc : b < c) (hpq : p < q) (hqr : q < r) (h : ({p, q, r} : Set V) = {a, b, c}) :
    p = a ∧ q = b ∧ r = c := by
  have h1 := Set.ext_iff.1 h p
  have h2 := Set.ext_iff.1 h q
  have h3 := Set.ext_iff.1 h r
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, true_iff] at h1 h2 h3
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl, rfl⟩ | order

/-- Two injective families with the same members differ by a permutation. -/
theorem exists_perm_comp {V : Type*} [DecidableEq V] {n : ℕ} {u v : Fin n → V}
    (hv : Function.Injective v) (h : Finset.univ.image v = Finset.univ.image u) :
    ∃ τ : Equiv.Perm (Fin n), v = u ∘ τ := by
  have hex : ∀ i, ∃ j, u j = v i := fun i => by
    have hi := Finset.mem_image_of_mem v (Finset.mem_univ i)
    rw [h] at hi
    simpa using hi
  choose τ hτ using hex
  have hinj : Function.Injective τ := fun i j hij => hv (by rw [← hτ i, ← hτ j, hij])
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj), funext fun i => (hτ i).symm⟩

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

variable {V : Type} [LinearOrder V] {V' : Type} [LinearOrder V'] (f : V ≃ V')
  (χ : V → V → SimpleClass C)

/-- The states of the renumbered complex, on the objects of the old one. -/
abbrev renumberedState (s' : V' → V' → V' → StateIndex k C) :
    ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → (modelEdges k χ).TriState x y z :=
  fun x y z h₁ h₂ h₃ => (renumberIso k f χ).push
    (statesComap (modelEdges k (renumberLabels k f χ)) f.injective
      (modelState k (renumberLabels k f χ) s') x y z h₁ h₂ h₃)

/-- They agree under the exchanges of corners. -/
theorem isEquivariant_renumberedState (s' : V' → V' → V' → StateIndex k C) :
    (modelEdges k χ).IsEquivariant (renumberedState k f χ s') :=
  (renumberIso k f χ).isEquivariant_push
    (isEquivariant_statesComap _ f.injective _ (isEquivariant_modelState k _ s'))

variable {m m' : ℕ} {L : PreAbstractSimplicialComplex (Fin m)} (f : Fin m ≃ Fin m')
  (ℓ : L.OrdEdge → SimpleClass C)

/-- The labels of the renumbered complex. -/
def mapLabels (e : (L.map f).OrdEdge) : SimpleClass C :=
  renumberLabels k f (edgeLabels k ℓ) e.1.1 e.1.2

/-- The triangle with the new numbers. -/
abbrev mapTri : L.OrdTriangle ≃ (L.map f).OrdTriangle :=
  ordTriangleEquivMap f.injective.injOn

/-- The dual bases of a triangle. -/
def legState (t : L.OrdTriangle) (i : State k ℓ t) :
    (modelEdges k (edgeLabels k ℓ)).TriState t.1.1 t.1.2.1 t.1.2.2 :=
  constState k (edgeLabels k ℓ) (stateIndex k ℓ t i) t.1.1 t.1.2.1 t.1.2.2 t.2.1.ne
    (t.2.1.trans t.2.2.1).ne t.2.2.1.ne

/-- The dual bases of the triangle with the new numbers, on the old objects. -/
def legState' (t : L.OrdTriangle) (j : State k (mapLabels k f ℓ) (mapTri f t)) :
    (modelEdges k (edgeLabels k ℓ)).TriState t.1.1 t.1.2.1 t.1.2.2 :=
  renumberedState k f (edgeLabels k ℓ) (fun _ _ _ => stateIndex k (mapLabels k f ℓ) (mapTri f t) j)
    t.1.1 t.1.2.1 t.1.2.2 t.2.1.ne (t.2.1.trans t.2.2.1).ne t.2.2.1.ne

open Classical in
/-- A linear form on a free leg: the pairing with a fixed state, on the vector if `vec` holds. -/
def legForm {a b c : Fin m} (vec : Prop) (cst t : (modelEdges k (edgeLabels k ℓ)).TriState a b c) :
    k :=
  if vec then scalarTraceForm k _ (t.1 ≫ cst.2) else scalarTraceForm k _ (cst.1 ≫ t.2)

omit [IsAlgClosed k] in
/-- On the vector side it is linear in the vector. -/
theorem isLinearMap_legForm_vec {a b c : Fin m} {vec : Prop} (h : vec)
    (cst : (modelEdges k (edgeLabels k ℓ)).TriState a b c) (y) :
    IsLinearMap k fun v => legForm k ℓ vec cst (v, y) := by
  simp only [legForm, if_pos h]
  exact ⟨fun u w => by simp, fun r u => by simp⟩

omit [IsAlgClosed k] in
/-- On the covector side it is linear in the covector. -/
theorem isLinearMap_legForm_not {a b c : Fin m} {vec : Prop} (h : ¬vec)
    (cst : (modelEdges k (edgeLabels k ℓ)).TriState a b c) (x) :
    IsLinearMap k fun w => legForm k ℓ vec cst (x, w) := by
  simp only [legForm, if_neg h]
  exact ⟨fun u w => by simp, fun r u => by simp⟩

/-- The three corners of the triangle with the new numbers. -/
theorem set_mapTri (t : L.OrdTriangle) :
    ({(mapTri f t).1.1, (mapTri f t).1.2.1, (mapTri f t).1.2.2} : Set (Fin m')) =
      {f t.1.1, f t.1.2.1, f t.1.2.2} := by
  have h := verts_ordTriangleEquivMap (f.injective.injOn (s := L.vertices)) t
  ext x
  simpa [OrdTriangle.verts, eq_comm] using Finset.ext_iff.1 h x

variable [Fintype (SimpleClass C)]

/-- The dual bases are dual. -/
theorem isDualPair_legState (t : L.OrdTriangle) :
    IsDualPair (tracePairing (scalarTraceForm k)
        ((modelEdges k (edgeLabels k ℓ)).obj t.1.1 t.1.2.2)
        ((modelEdges k (edgeLabels k ℓ)).obj t.1.2.1 t.1.2.2 ⊗
          (modelEdges k (edgeLabels k ℓ)).obj t.1.1 t.1.2.1))
      (fun i => (legState k ℓ t i).1) fun i => (legState k ℓ t i).2 := by
  have h := isDualPair_labelledState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
    (fun _ => traceDualOfIso k (Iso.refl _)) (edgeLabels k ℓ) (stateVec k) (stateCovec k)
    (isDualPair_stateVec k) (scalarTraceForm_cyclic k)
    (fun (i : StateIndex k C) _ _ _ => i) t.2.1.ne (t.2.1.trans t.2.2.1).ne t.2.2.1.ne
    fun _ _ _ _ _ _ => ⟨Equiv.refl _, fun _ => rfl⟩
  have hz : ∀ i : StateIndex k C, i.labels ≠ (ℓ t.edge0, ℓ t.edge1, ℓ t.edge2) →
      constState k (edgeLabels k ℓ) i t.1.1 t.1.2.1 t.1.2.2 t.2.1.ne (t.2.1.trans t.2.2.1).ne
        t.2.2.1.ne = 0 := fun i hi => by
    refine modelState_eq_zero k _ _ _ _ _ fun a b c hab hbc hset => ?_
    obtain ⟨rfl, rfl, rfl⟩ := triple_eq_of_set_eq t.2.1 t.2.2.1 hab hbc hset
    exact fun hl => hi (hl.trans (Prod.ext (edgeLabels_edge k ℓ t.edge0)
      (Prod.ext (edgeLabels_edge k ℓ t.edge1) (edgeLabels_edge k ℓ t.edge2))))
  exact isDualPair_restrict k h (fun i hi => congrArg Prod.fst (hz i hi))
    fun i hi => congrArg Prod.snd (hz i hi)

/-- So are those of the triangle with the new numbers. -/
theorem isDualPair_legState' (t : L.OrdTriangle) :
    IsDualPair (tracePairing (scalarTraceForm k)
        ((modelEdges k (edgeLabels k ℓ)).obj t.1.1 t.1.2.2)
        ((modelEdges k (edgeLabels k ℓ)).obj t.1.2.1 t.1.2.2 ⊗
          (modelEdges k (edgeLabels k ℓ)).obj t.1.1 t.1.2.1))
      (fun j => (legState' k f ℓ t j).1) fun j => (legState' k f ℓ t j).2 := by
  set χ' := renumberLabels k f (edgeLabels k ℓ)
  have hab := f.injective.ne t.2.1.ne
  have hac := f.injective.ne (t.2.1.trans t.2.2.1).ne
  have hbc := f.injective.ne t.2.2.1.ne
  have h := isDualPair_labelledState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
    (fun _ => traceDualOfIso k (Iso.refl _)) χ' (stateVec k) (stateCovec k)
    (isDualPair_stateVec k) (scalarTraceForm_cyclic k)
    (fun (i : StateIndex k C) _ _ _ => i) hab hac hbc fun _ _ _ _ _ _ => ⟨Equiv.refl _, fun _ => rfl⟩
  have hz : ∀ i : StateIndex k C, i.labels ≠ (mapLabels k f ℓ (mapTri f t).edge0,
      mapLabels k f ℓ (mapTri f t).edge1, mapLabels k f ℓ (mapTri f t).edge2) →
      constState k χ' i (f t.1.1) (f t.1.2.1) (f t.1.2.2) hab hac hbc = 0 := fun i hi => by
    refine modelState_eq_zero k _ _ _ _ _ fun a b c h₁ h₂ hset => ?_
    obtain ⟨rfl, rfl, rfl⟩ := triple_eq_of_set_eq (mapTri f t).2.1 (mapTri f t).2.2.1 h₁ h₂
      (hset.trans (set_mapTri f t).symm)
    exact hi
  exact (renumberIso k f (edgeLabels k ℓ)).isDualPair_push (scalarTraceForm_cyclic k)
    (isDualPair_restrict k h (fun i hi => congrArg Prod.fst (hz i hi))
      fun i hi => congrArg Prod.snd (hz i hi))

open Classical in
/-- The states of a labelled complex on all triples of vertices. -/
def triangleStates {p : ℕ} {K : PreAbstractSimplicialComplex (Fin p)} (z : LabelledState k C K)
    (a b c : Fin p) : StateIndex k C :=
  if h : a < b ∧ b < c ∧ {a, b, c} ∈ K.faces then stateIndex k z.1 ⟨(a, b, c), h⟩ (z.2 ⟨(a, b, c), h⟩)
  else Classical.arbitrary _

omit [Fintype (SimpleClass C)] in
/-- The state of a triangle. -/
theorem triangleStates_apply {p : ℕ} {K : PreAbstractSimplicialComplex (Fin p)}
    (z : LabelledState k C K) (t : K.OrdTriangle) :
    triangleStates k z t.1.1 t.1.2.1 t.1.2.2 = stateIndex k z.1 t (z.2 t) :=
  dif_pos t.2

variable (Q : Set (Fin 4 → Fin m)) (Q' : Set (Fin 4 → Fin m'))

/-- The vectors of a triangle on the old objects. -/
abbrev FaceVector (t : L.OrdTriangle) : Type v :=
  (modelEdges k (edgeLabels k ℓ)).obj t.1.1 t.1.2.2 ⟶
    (modelEdges k (edgeLabels k ℓ)).obj t.1.2.1 t.1.2.2 ⊗
      (modelEdges k (edgeLabels k ℓ)).obj t.1.1 t.1.2.1

/-- The covectors of a triangle on the old objects. -/
abbrev FaceCovector (t : L.OrdTriangle) : Type v :=
  (modelEdges k (edgeLabels k ℓ)).obj t.1.2.1 t.1.2.2 ⊗
      (modelEdges k (edgeLabels k ℓ)).obj t.1.1 t.1.2.1 ⟶
    (modelEdges k (edgeLabels k ℓ)).obj t.1.1 t.1.2.2

/-- The weight of a positive tetrahedron as a linear form. -/
def faceWeightPos (σ : L.OrdTetrahedron) :
    FaceVector k ℓ σ.face1 →ₗ[k] FaceVector k ℓ σ.face3 →ₗ[k]
      FaceCovector k ℓ σ.face0 →ₗ[k] FaceCovector k ℓ σ.face2 →ₗ[k] k :=
  posWeightₗ (scalarTraceForm k) ((modelEdges k (edgeLabels k ℓ)).obj σ.1.1 σ.1.2.1)
    ((modelEdges k (edgeLabels k ℓ)).obj σ.1.1 σ.1.2.2.1)
    ((modelEdges k (edgeLabels k ℓ)).obj σ.1.2.1 σ.1.2.2.1)
    ((modelEdges k (edgeLabels k ℓ)).obj σ.1.2.2.1 σ.1.2.2.2)
    ((modelEdges k (edgeLabels k ℓ)).obj σ.1.2.1 σ.1.2.2.2)
    ((modelEdges k (edgeLabels k ℓ)).obj σ.1.1 σ.1.2.2.2)

/-- The weight of a negative tetrahedron as a linear form. -/
def faceWeightNeg (σ : L.OrdTetrahedron) :
    FaceVector k ℓ σ.face0 →ₗ[k] FaceVector k ℓ σ.face2 →ₗ[k]
      FaceCovector k ℓ σ.face1 →ₗ[k] FaceCovector k ℓ σ.face3 →ₗ[k] k :=
  negWeightₗ (scalarTraceForm k) ((modelEdges k (edgeLabels k ℓ)).obj σ.1.1 σ.1.2.1)
    ((modelEdges k (edgeLabels k ℓ)).obj σ.1.1 σ.1.2.2.1)
    ((modelEdges k (edgeLabels k ℓ)).obj σ.1.2.1 σ.1.2.2.1)
    ((modelEdges k (edgeLabels k ℓ)).obj σ.1.2.2.1 σ.1.2.2.2)
    ((modelEdges k (edgeLabels k ℓ)).obj σ.1.2.1 σ.1.2.2.2)
    ((modelEdges k (edgeLabels k ℓ)).obj σ.1.1 σ.1.2.2.2)

open Classical in
/-- The weight of a tetrahedron as a form in vectors and covectors of its faces. -/
def tetraForm (σ : L.OrdTetrahedron) (x : ∀ t : L.OrdTriangle, FaceVector k ℓ t)
    (y : ∀ t : L.OrdTriangle, FaceCovector k ℓ t) : k :=
  TensorNetwork.weight (fun σ : L.OrdTetrahedron => σ.toFun ∈ Qᶜ) OrdTetrahedron.face0
    OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 (faceWeightPos k ℓ) (faceWeightNeg k ℓ)
    σ x y

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
open Classical in
/-- At the states of all orders it is their weight. -/
theorem tetraForm_eq_weightAt
    (T : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → (modelEdges k (edgeLabels k ℓ)).TriState x y z)
    (σ : L.OrdTetrahedron) :
    tetraForm k ℓ Q σ
        (fun t => (T t.1.1 t.1.2.1 t.1.2.2 t.2.1.ne (t.2.1.trans t.2.2.1).ne t.2.2.1.ne).1)
        (fun t => (T t.1.1 t.1.2.1 t.1.2.2 t.2.1.ne (t.2.1.trans t.2.2.1).ne t.2.2.1.ne).2) =
      (modelEdges k (edgeLabels k ℓ)).weightAt T (decide (σ.toFun ∈ Qᶜ)) σ.toFun
        σ.toFun_injective := by
  unfold tetraForm TensorNetwork.weight EdgeObjects.weightAt EdgeObjects.tetWeight faceWeightPos
    faceWeightNeg
  by_cases h : σ.toFun ∈ Qᶜ
  · rw [if_pos h, if_pos (decide_eq_true h)]
    rfl
  · rw [if_neg h, if_neg (by simp [h])]
    rfl

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
open Classical in
/-- It is linear in the vector of a face from which it takes a vector. -/
theorem isLinearMap_tetraForm_vector (σ : L.OrdTetrahedron) (t : L.OrdTriangle)
    (h : IsVectorSlot (fun σ : L.OrdTetrahedron => σ.toFun ∈ Qᶜ) OrdTetrahedron.face0
      OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t) (x : ∀ t, FaceVector k ℓ t)
    (y : ∀ t, FaceCovector k ℓ t) :
    IsLinearMap k fun v => tetraForm k ℓ Q σ (Function.update x t v) y :=
  isLinearMap_weight_update_vector (faceWeightPos k ℓ) (faceWeightNeg k ℓ)
    (fun σ => ⟨σ.face0_ne_face2, σ.face1_ne_face3⟩) σ t h x y

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
open Classical in
/-- It does not depend on the vector of any other triangle. -/
theorem tetraForm_update_vector_of_not (σ : L.OrdTetrahedron) (t : L.OrdTriangle)
    (h : ¬IsVectorSlot (fun σ : L.OrdTetrahedron => σ.toFun ∈ Qᶜ) OrdTetrahedron.face0
      OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t) (x : ∀ t, FaceVector k ℓ t)
    (y : ∀ t, FaceCovector k ℓ t) (v : FaceVector k ℓ t) :
    tetraForm k ℓ Q σ (Function.update x t v) y = tetraForm k ℓ Q σ x y :=
  weight_update_vector_of_not (faceWeightPos k ℓ) (faceWeightNeg k ℓ) σ t h x y v

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
open Classical in
/-- It is linear in the covector of a face from which it takes a covector. -/
theorem isLinearMap_tetraForm_covector (σ : L.OrdTetrahedron) (t : L.OrdTriangle)
    (h : IsCovectorSlot (fun σ : L.OrdTetrahedron => σ.toFun ∈ Qᶜ) OrdTetrahedron.face0
      OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t) (x : ∀ t, FaceVector k ℓ t)
    (y : ∀ t, FaceCovector k ℓ t) :
    IsLinearMap k fun v => tetraForm k ℓ Q σ x (Function.update y t v) :=
  isLinearMap_weight_update_covector (faceWeightPos k ℓ) (faceWeightNeg k ℓ)
    (fun σ => ⟨σ.face0_ne_face2, σ.face1_ne_face3⟩) σ t h x y

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
open Classical in
/-- It does not depend on the covector of any other triangle. -/
theorem tetraForm_update_covector_of_not (σ : L.OrdTetrahedron) (t : L.OrdTriangle)
    (h : ¬IsCovectorSlot (fun σ : L.OrdTetrahedron => σ.toFun ∈ Qᶜ) OrdTetrahedron.face0
      OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t) (x : ∀ t, FaceVector k ℓ t)
    (y : ∀ t, FaceCovector k ℓ t) (v : FaceCovector k ℓ t) :
    tetraForm k ℓ Q σ x (Function.update y t v) = tetraForm k ℓ Q σ x y :=
  weight_update_covector_of_not (faceWeightPos k ℓ) (faceWeightNeg k ℓ) σ t h x y v

open Classical in
/-- The weight of a tetrahedron of the states of a labelling. -/
theorem tetraForm_legState (s : ∀ t : L.OrdTriangle, State k ℓ t) (σ : L.OrdTetrahedron) :
    tetraForm k ℓ Q σ (fun t => (legState k ℓ t (s t)).1) (fun t => (legState k ℓ t (s t)).2) =
      (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Qᶜ
        (fun e => label k (ℓ e)) s σ := by
  let z : LabelledState k C L := ⟨ℓ, s⟩
  have hT : ∀ t : L.OrdTriangle, legState k ℓ t (s t) =
      modelState k (edgeLabels k ℓ) (triangleStates k z) t.1.1 t.1.2.1 t.1.2.2 t.2.1.ne
        (t.2.1.trans t.2.2.1).ne t.2.2.1.ne := fun t =>
    modelState_congr k _ _ _ _ fun a b c hab hbc hset => by
      obtain ⟨rfl, rfl, rfl⟩ := triple_eq_of_set_eq t.2.1 t.2.2.1 hab hbc hset
      exact (triangleStates_apply k z t).symm
  simp only [hT]
  rw [tetraForm_eq_weightAt k ℓ Q (modelState k (edgeLabels k ℓ) (triangleStates k z)) σ]
  refine Eq.trans ?_ (weightAt_eq_tetrahedronWeight k Qᶜ z σ (edgeLabels k ℓ) (triangleStates k z)
    (edgeLabels_edge k ℓ) (triangleStates_apply k z) 1 (decide (σ.toFun ∈ Qᶜ)) (by simp))
  rfl

variable (hQ' : (L.map f).IsOrientation Q')
  (hQQ' : ∀ w : Fin 4 → Fin m, Function.Injective w → Finset.univ.image w ∈ L.faces →
    (f ∘ w ∈ Q' ↔ w ∈ Q))

include hQ' hQQ'

open Classical in
/-- The weight of the tetrahedron with the new numbers. -/
theorem tetraForm_legState' (s' : ∀ t', State k (mapLabels k f ℓ) t') (σ : L.OrdTetrahedron) :
    tetraForm k ℓ Q σ (fun t => (legState' k f ℓ t (s' (mapTri f t))).1)
        (fun t => (legState' k f ℓ t (s' (mapTri f t))).2) =
      (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Q'ᶜ
        (fun e => label k (mapLabels k f ℓ e)) s'
        (ordTetrahedronEquivMap f.injective.injOn σ) := by
  let z : LabelledState k C (L.map f) := ⟨mapLabels k f ℓ, s'⟩
  set σ' := ordTetrahedronEquivMap (K := L) f.injective.injOn σ with hσ'
  have hT : ∀ t : L.OrdTriangle, legState' k f ℓ t (s' (mapTri f t)) =
      renumberedState k f (edgeLabels k ℓ) (triangleStates k z) t.1.1 t.1.2.1 t.1.2.2 t.2.1.ne
        (t.2.1.trans t.2.2.1).ne t.2.2.1.ne := fun t => by
    refine congrArg (renumberIso k f (edgeLabels k ℓ)).push
      (modelState_congr k _ _ _ _ fun a b c hab hbc hset => ?_)
    obtain ⟨rfl, rfl, rfl⟩ := triple_eq_of_set_eq (mapTri f t).2.1 (mapTri f t).2.2.1 hab hbc
      (hset.trans (set_mapTri f t).symm)
    exact (triangleStates_apply k z (mapTri f t)).symm
  obtain ⟨τ, hτ⟩ := exists_perm_comp (u := σ'.toFun) (f.injective.comp σ.toFun_injective) (by
    rw [← Finset.image_image, OrdTetrahedron.image_toFun, OrdTetrahedron.image_toFun]
    exact (verts_ordTetrahedronEquivMap _ σ).symm)
  simp only [hT]
  rw [tetraForm_eq_weightAt k ℓ Q (renumberedState k f (edgeLabels k ℓ) (triangleStates k z)) σ,
    (renumberIso k f (edgeLabels k ℓ)).weightAt_push_of_equivariant (scalarTraceForm_cyclic k)
      (isEquivariant_statesComap _ f.injective _ (isEquivariant_modelState k _ _)),
    weightAt_statesComap]
  have hmem : σ.verts ∈ L.faces := σ.verts_mem
  have hb : σ'.toFun ∈ Q'ᶜ ↔
      (decide (σ.toFun ∈ Qᶜ) ^^ decide (Equiv.Perm.sign τ = -1)) = true := by
    have h1 := hQ'.2.1 σ'.toFun σ'.toFun_injective
      (by rw [σ'.image_toFun]; exact σ'.verts_mem) τ
    rw [← hτ, hQQ' σ.toFun σ.toFun_injective (by rw [σ.image_toFun]; exact hmem)] at h1
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h] at h1 ⊢ <;> tauto
  refine Eq.trans ?_ (weightAt_eq_tetrahedronWeight k Q'ᶜ z σ'
    (renumberLabels k f (edgeLabels k ℓ)) (triangleStates k z) (fun _ => rfl)
    (triangleStates_apply k z) τ _ hb)
  congr 1

open Classical in
/-- **The sums over the states before and after a renumbering agree**, for any forms on free
legs that complete the tetrahedra to a closed network. -/
theorem sum_prod_renumber {A : Type*} [Fintype A] [Fintype L.OrdTriangle]
    [Fintype (L.map f).OrdTriangle] [Fintype L.OrdTetrahedron]
    [Fintype (L.map f).OrdTetrahedron] (α : A → L.OrdTriangle) (vec : A → Prop)
    (cst : ∀ a, (modelEdges k (edgeLabels k ℓ)).TriState (α a).1.1 (α a).1.2.1 (α a).1.2.2)
    (hv : ∀ t : L.OrdTriangle, ∃! n : L.OrdTetrahedron ⊕ A, Sum.elim
      (fun σ => IsVectorSlot (fun σ : L.OrdTetrahedron => σ.toFun ∈ Qᶜ) OrdTetrahedron.face0
        OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t)
      (fun a => α a = t ∧ vec a) n)
    (hc : ∀ t : L.OrdTriangle, ∃! n : L.OrdTetrahedron ⊕ A, Sum.elim
      (fun σ => IsCovectorSlot (fun σ : L.OrdTetrahedron => σ.toFun ∈ Qᶜ) OrdTetrahedron.face0
        OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t)
      (fun a => α a = t ∧ ¬ vec a) n) :
    ∑ s : ∀ t, State k ℓ t,
        (∏ σ, (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Qᶜ
          (fun e => label k (ℓ e)) s σ) *
        ∏ a, legForm k ℓ (vec a) (cst a) (legState k ℓ (α a) (s (α a))) =
      ∑ s' : ∀ t', State k (mapLabels k f ℓ) t',
        (∏ σ', (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Q'ᶜ
          (fun e => label k (mapLabels k f ℓ e)) s' σ') *
        ∏ a, legForm k ℓ (vec a) (cst a) (legState' k f ℓ (α a) (s' (mapTri f (α a)))) := by
  let O := modelEdges k (edgeLabels k ℓ)
  let X := FaceVector k ℓ
  let Y := FaceCovector k ℓ
  let g : L.OrdTetrahedron ⊕ A → (∀ t, X t) → (∀ t, Y t) → k :=
    Sum.elim (fun σ => tetraForm k ℓ Q σ)
      fun a x y => legForm k ℓ (vec a) (cst a) (x (α a), y (α a))
  have hX : ∀ t, ∃ n, (∀ x y, IsLinearMap k fun v => g n (Function.update x t v) y) ∧
      ∀ n', n' ≠ n → ∀ x y v, g n' (Function.update x t v) y = g n' x y := by
    intro t
    obtain ⟨n, hn, huniq⟩ := hv t
    refine ⟨n, fun x y => ?_, fun n' hn' x y v => ?_⟩
    · rcases n with σ | a
      · exact isLinearMap_tetraForm_vector k ℓ Q σ t hn x y
      · obtain ⟨rfl, hvec⟩ := hn
        convert isLinearMap_legForm_vec k ℓ hvec (cst a) (y (α a)) using 2 with v
        exact congrArg (fun v => legForm k ℓ (vec a) (cst a) (v, y (α a)))
          (Function.update_self _ _ _)
    · rcases n' with σ | a
      · exact tetraForm_update_vector_of_not k ℓ Q σ t (fun h => hn' (huniq (Sum.inl σ) h)) x y v
      · by_cases ha : α a = t
        · have hvec : ¬ vec a := fun h => hn' (huniq (Sum.inr a) ⟨ha, h⟩)
          simp only [g, Sum.elim_inr, legForm, if_neg hvec]
        · exact congrArg (fun v => legForm k ℓ (vec a) (cst a) (v, y (α a)))
            (Function.update_of_ne ha _ _)
  have hY : ∀ t, ∃ n, (∀ x y, IsLinearMap k fun w => g n x (Function.update y t w)) ∧
      ∀ n', n' ≠ n → ∀ x y w, g n' x (Function.update y t w) = g n' x y := by
    intro t
    obtain ⟨n, hn, huniq⟩ := hc t
    refine ⟨n, fun x y => ?_, fun n' hn' x y v => ?_⟩
    · rcases n with σ | a
      · exact isLinearMap_tetraForm_covector k ℓ Q σ t hn x y
      · obtain ⟨rfl, hvec⟩ := hn
        convert isLinearMap_legForm_not k ℓ hvec (cst a) (x (α a)) using 2 with v
        exact congrArg (fun v => legForm k ℓ (vec a) (cst a) (x (α a), v))
          (Function.update_self _ _ _)
    · rcases n' with σ | a
      · exact tetraForm_update_covector_of_not k ℓ Q σ t (fun h => hn' (huniq (Sum.inl σ) h)) x y v
      · by_cases ha : α a = t
        · have hvec : vec a := by_contra fun h => hn' (huniq (Sum.inr a) ⟨ha, h⟩)
          simp only [g, Sum.elim_inr, legForm, if_pos hvec]
        · exact congrArg (fun v => legForm k ℓ (vec a) (cst a) (x (α a), v))
            (Function.update_of_ne ha _ _)
  have h := sum_prod_factors_eq g hX hY
    (fun t : L.OrdTriangle => tracePairing (scalarTraceForm k) (O.obj t.1.1 t.1.2.2)
      (O.obj t.1.2.1 t.1.2.2 ⊗ O.obj t.1.1 t.1.2.1))
    (fun t i => (legState k ℓ t i).1) (fun t i => (legState k ℓ t i).2)
    (fun t j => (legState' k f ℓ t j).1) (fun t j => (legState' k f ℓ t j).2)
    (isDualPair_legState k ℓ) (isDualPair_legState' k f ℓ)
  simp only [Fintype.prod_sum_type, g, Sum.elim_inl, Sum.elim_inr, Prod.mk.eta,
    tetraForm_legState k ℓ Q] at h
  refine h.trans ?_
  let e := Equiv.piCongrLeft (fun t' => State k (mapLabels k f ℓ) t') (mapTri (L := L) f)
  refine Fintype.sum_equiv e _ _ fun j => ?_
  have he : ∀ t, e j (mapTri f t) = j t := fun t =>
    Equiv.piCongrLeft_apply_apply (fun t' => State k (mapLabels k f ℓ) t') (mapTri (L := L) f) j t
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun a _ => ?_)
  · refine Fintype.prod_equiv (ordTetrahedronEquivMap f.injective.injOn) _ _ fun σ => ?_
    refine Eq.trans ?_ (tetraForm_legState' k f ℓ Q Q' hQ' hQQ' (e j) σ)
    simp only [he]
  · rw [he]

end ShortProofs.TuraevViroExtended
