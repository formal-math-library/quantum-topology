import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.StringNet.StateInner
import Canon.Lemmas.Quantum.SchmidtSum
import Mathlib.Data.Fintype.Sigma

/-!
# Local data of the states of a cell decomposition and amplitudes across a cut

A basis vector of the state space of a cell decomposition, for an orthonormal frame `B` of the
vertex spaces, is a labelling of the edges with a frame index at every face. It is recorded by
local data at the faces: the labels of the sides of the face and the index. For a set `R` of
faces this splits the amplitudes of a functional into a matrix between the data on `R` and the
data on the other faces.

## Main definitions

* `StringNet.FaceData`: the labels of the sides of a face with a frame index.
* `StringNet.faceDataOf`: the local data of a labelling with indices.
* `StringNet.stateVec`: the basis vector of a labelling with indices.
* `StringNet.sideAmplitude`: the amplitudes as a matrix between the two sides of a cut.

## Main results

* `StringNet.exists_faceDataOf_eq_iff`: local data come from a labelling exactly when the two
  sides of every edge agree.
* `StringNet.stateInner_stateVec`, `StringNet.sum_stateInner_smul_stateVec`: the basis is
  orthonormal.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory
open scoped TensorProduct ComplexConjugate

namespace StringNet

section Data

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

open Classical in
/-- The word of the face `f` for labels given on its sides. -/
noncomputable def faceWord (f : F) (x : {d // M.face d = f} → SimpleClass C) : C :=
  listObj (fun d => if h : M.face d = f then signed (o.1 d) (x ⟨d, h⟩).out else 𝟙_ C)
    (walk M (base f))

variable (C) in
/-- The labels of the sides of a face with the index of a frame vector. -/
abbrev FaceData (f : F) : Type _ :=
  Σ x : {d // M.face d = f} → SimpleClass C, Fin (Module.finrank ℂ (𝟙_ C ⟶ faceWord M o base f x))

variable (C) in
/-- Local data on a set of faces. -/
abbrev SideData (R : Set F) : Type _ :=
  ∀ f : R, FaceData C M o base f.1

variable (C) in
/-- A labelling of the edges with the index of a frame vector at every face. -/
abbrev StateIndex : Type _ :=
  Σ l : E → SimpleClass C, ∀ f, Fin (Module.finrank ℂ
    (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f))

variable {M o base}

noncomputable instance [IsFusion ℂ C] (f : F) : Fintype (FaceData C M o base f) :=
  haveI := SimpleClass.finite_of_isFiniteAbelian ℂ C
  letI := Fintype.ofFinite ({d // M.face d = f} → SimpleClass C)
  inferInstance

noncomputable instance [IsFusion ℂ C] [Fintype F] : Fintype (StateIndex C M o base) :=
  haveI := SimpleClass.finite_of_isFiniteAbelian ℂ C
  haveI : Finite E := Finite.of_surjective _ M.edge_surjective
  letI := Fintype.ofFinite (E → SimpleClass C)
  letI : DecidableEq F := Classical.decEq F
  inferInstance

noncomputable instance (f : F) : DecidableEq (FaceData C M o base f) :=
  Classical.decEq _

omit [Linear ℂ C] in
/-- The word of a face whose sides carry the labels of their edges is its boundary word. -/
theorem faceWord_edge (hbase : ∀ f, M.face (base f) = f) (l : E → SimpleClass C) (f : F) :
    faceWord M o base f (fun d => l (M.edge d.1)) =
      boundaryWord M o base (fun e => (l e).out) f := by
  classical
  have hobj : ∀ {g g' : D → C} {L : List D},
      (∀ d ∈ L, g d = g' d) → listObj g L = listObj g' L := by
    intro g g' L h
    induction L with
    | nil => rfl
    | cons a L ih =>
      change g a ⊗ listObj g L = g' a ⊗ listObj g' L
      rw [h a List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem a hd)]
  exact hobj fun d hd => dif_pos ((mem_walk_base_iff M hbase f d).1 hd)

variable (hbase : ∀ f, M.face (base f) = f)

/-- The local data of a labelling with indices. -/
noncomputable def faceDataOf (p : StateIndex C M o base) (f : F) : FaceData C M o base f :=
  ⟨fun d => p.1 (M.edge d.1), Fin.cast
    (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W)) (faceWord_edge hbase p.1 f)).symm (p.2 f)⟩

/-- The label of a dart in local data at all faces. -/
def dartLabel (c : ∀ f, FaceData C M o base f) (d : D) : SimpleClass C :=
  (c (M.face d)).1 ⟨d, rfl⟩

/-- The label of a dart is the label at its face. -/
theorem dartLabel_eq (c : ∀ f, FaceData C M o base f) {f : F} (d : {d // M.face d = f}) :
    dartLabel c d.1 = (c f).1 d := by
  obtain ⟨d, rfl⟩ := d
  rfl

/-- Local data come from a labelling exactly when the two sides of every edge have one label. -/
theorem exists_faceDataOf_eq_iff (c : ∀ f, FaceData C M o base f) :
    (∃ p, faceDataOf hbase p = c) ↔ ∀ d, dartLabel c (M.flip d) = dartLabel c d := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨p, rfl⟩ d
    exact congrArg p.1 (M.edge_flip_eq d)
  let l : E → SimpleClass C := fun e => dartLabel c (Function.surjInv M.edge_surjective e)
  have hl : ∀ d, l (M.edge d) = dartLabel c d := fun d => by
    have hs : M.edge (Function.surjInv M.edge_surjective (M.edge d)) = M.edge d :=
      Function.surjInv_eq _ _
    rcases (M.edge_eq_iff d _).1 hs.symm with h' | h'
    · exact congrArg (dartLabel c) h'
    · exact (congrArg (dartLabel c) h').trans (h d)
  have hfst : ∀ f, (fun d : {d // M.face d = f} => l (M.edge d.1)) = (c f).1 := fun f =>
    funext fun d => (hl d.1).trans (dartLabel_eq c d)
  refine ⟨⟨l, fun f => Fin.cast (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W))
    ((congrArg (faceWord M o base f) (hfst f)).symm.trans (faceWord_edge hbase l f))) (c f).2⟩,
    funext fun f => ?_⟩
  exact Sigma.ext (hfst f) ((Fin.heq_ext_iff (congrArg
    (fun x => Module.finrank ℂ (𝟙_ C ⟶ faceWord M o base f x)) (hfst f))).2 rfl)

/-- The local data determine the labelling and the indices. -/
theorem faceDataOf_injective :
    Function.Injective (faceDataOf (C := C) (o := o) hbase) := by
  rintro ⟨l, i⟩ ⟨l', i'⟩ h
  obtain rfl : l = l' := funext fun e => by
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    exact congrFun (congrArg (fun c : ∀ f, FaceData C M o base f => dartLabel c) h) d
  refine Sigma.ext rfl (heq_of_eq (funext fun f => ?_))
  have hf := congrFun h f
  simp only [faceDataOf, Sigma.mk.injEq, heq_eq_eq, true_and] at hf
  exact Fin.cast_injective _ hf

end Data

section Vectors

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  {D V E F : Type t} [Finite D] [Fintype F] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D} (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))

/-- The basis vector of a labelling with indices, for the frame `B`. -/
noncomputable def stateVec (p : StateIndex C M o base) : labelSumSpace ℂ C M o base :=
  labelIncl ℂ C M o base p.1 (labelTprod ℂ M o base p.1 fun f => B _ (p.2 f))

variable (hB : ∀ W i j, B W i ≫ dagger (B W j) = if i = j then 𝟙 (𝟙_ C) else 0)

omit [RightRigidCategory C] [IsCStarFusion C] in
include hB in
/-- The frame vectors are orthonormal. -/
theorem daggerInner_frame (W : C) (i j) :
    daggerInner (B W i) (B W j) = if i = j then 1 else 0 := by
  have := IsFusion.simple_unit ℂ C
  refine smul_id_injective ℂ (id_nonzero (𝟙_ C)) ?_
  dsimp only
  rw [← comp_dagger_eq_daggerInner_smul, hB, ite_smul, one_smul, zero_smul]

omit [RightRigidCategory C] [IsCStarFusion C] in
include hB in
/-- A morphism is the sum of its coefficients in the frame. -/
theorem sum_daggerInner_smul_frame {W : C} (u : 𝟙_ C ⟶ W) :
    ∑ i, daggerInner u (B W i) • B W i = u := by
  have := IsFusion.simple_unit ℂ C
  have : FiniteDimensional ℂ (𝟙_ C ⟶ W) := IsLocallyFinite.finite_hom (k := ℂ) (𝟙_ C) W
  have hli : LinearIndependent ℂ (B W) := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h := congrArg (fun v => daggerInner v (B W i)) hg
    simpa [daggerInner_sum_left, daggerInner_smul_left, daggerInner_frame B hB,
      daggerInner_zero_left] using h
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hli (Fintype.card_fin _)
  have hb : ⇑b = B W := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  conv_rhs => rw [← b.sum_repr u]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· • ·) ?_ (congrFun hb i).symm
  conv_lhs => rw [← b.sum_repr u]
  simp [hb, daggerInner_sum_left, daggerInner_smul_left, daggerInner_frame B hB]

include hB in
/-- The basis vectors are orthonormal. -/
theorem stateInner_stateVec (p q : StateIndex C M o base) [Decidable (p = q)] :
    stateInner (stateVec B p) (stateVec B q) = if p = q then 1 else 0 := by
  classical
  rw [stateVec, stateVec, stateInner_labelIncl_labelTprod]
  obtain ⟨l, i⟩ := p
  obtain ⟨l', i'⟩ := q
  by_cases hl : l = l'
  · subst hl
    rw [stateBra_labelIncl_self]
    simp only [daggerInner_frame B hB]
    by_cases hi : i = i'
    · subst hi
      simp
    · obtain ⟨f, hf⟩ := Function.ne_iff.1 hi
      rw [Finset.prod_eq_zero (Finset.mem_univ f) (if_neg hf), if_neg fun h => hi ?_]
      simpa using h
  · rw [stateBra_labelIncl_of_ne hl, if_neg fun h => hl (congrArg Sigma.fst h)]

include hB in
/-- A vector is the sum of its coefficients against the basis vectors. -/
theorem sum_stateInner_smul_stateVec (x : labelSumSpace ℂ C M o base) :
    ∑ p, stateInner x (stateVec B p) • stateVec B p = x := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  let _ := Fintype.ofFinite (E → SimpleClass C)
  let T : labelSumSpace ℂ C M o base →ₗ[ℂ] labelSumSpace ℂ C M o base :=
    ∑ p, (stateInnerLeft (stateVec B p)).smulRight (stateVec B p)
  have hT : T = LinearMap.id := by
    refine stateSpace_hom_ext fun l ψ => ?_
    simp only [T, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.id_apply]
    rw [Fintype.sum_sigma, Finset.sum_eq_single l]
    · have hψ : (fun f => ∑ a, daggerInner (ψ f) (B _ a) • B _ a) = ψ :=
        funext fun f => sum_daggerInner_smul_frame B hB (ψ f)
      conv_rhs => rw [← hψ]
      rw [MultilinearMap.map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MultilinearMap.map_smul_univ, map_smul]
      refine congrArg (· • _) ?_
      change stateInner _ (stateVec B _) = _
      rw [stateVec, stateInner_labelIncl_labelTprod]
      exact stateBra_labelIncl_self l _ _
    · intro l' _ hl
      refine Finset.sum_eq_zero fun i _ => ?_
      change stateInner _ (stateVec B _) • _ = 0
      rw [stateVec, stateInner_labelIncl_labelTprod, stateBra_labelIncl_of_ne (Ne.symm hl),
        zero_smul]
    · simp
  have := LinearMap.congr_fun hT x
  simpa [T, LinearMap.sum_apply, stateInner] using this

variable (hbase : ∀ f, M.face (base f) = f) (φ : labelSumSpace ℂ C M o base →ₗ[ℂ] ℂ)

/-- The conjugate value of the functional at the basis vector of local data, zero for data of
which the two sides of an edge differ. -/
noncomputable def dataAmplitude (c : ∀ f, FaceData C M o base f) : ℂ :=
  Function.extend (faceDataOf hbase) (fun p => conj (φ (stateVec B p))) 0 c

omit [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C] [Fintype F] in
/-- The amplitude of the data of a labelling with indices. -/
theorem dataAmplitude_faceDataOf (p : StateIndex C M o base) :
    dataAmplitude B hbase φ (faceDataOf hbase p) = conj (φ (stateVec B p)) :=
  (faceDataOf_injective hbase).extend_apply _ _ p

omit [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C] [Fintype F] in
/-- The amplitude of data of which the two sides of an edge differ is zero. -/
theorem dataAmplitude_of_not_exists {c : ∀ f, FaceData C M o base f}
    (hc : ¬ ∃ p, faceDataOf hbase p = c) : dataAmplitude B hbase φ c = 0 :=
  Function.extend_apply' _ _ _ hc

open Classical in
/-- The amplitudes as a matrix between the data on `R` and the data on the other faces. -/
noncomputable def sideAmplitude (R : Set F) :
    Matrix (SideData C M o base R) (SideData C M o base Rᶜ) ℂ :=
  Matrix.of fun a z => dataAmplitude B hbase φ
    ((Equiv.piEquivPiSubtypeProd (· ∈ R) _).symm (a, z))

end Vectors

end StringNet
