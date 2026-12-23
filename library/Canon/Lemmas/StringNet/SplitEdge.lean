import Canon.Lemmas.StringNet.DualGraphMap
import Canon.Lemmas.StringNet.LabelSum
import Canon.Lemmas.TensorCat.EndScalar
import Canon.StringNet.SplitEdgeSite
import Canon.TensorCat.UnitaryEquivalence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The nets of the split-edge model form a basis of the string-net space

A configuration of the Levin–Wen model with split links that has no defect is a labelling of the
links and an index of a frame vector at every vertex. For frames that are linearly independent
and dimensions that are positive, the string nets of these configurations form a basis of the
string-net space of the surface without the centres of the plaquettes, so every string net is the
net of exactly one combination of them.

## Main results

* `StringNet.netEquiv`: defect-free configurations as labellings with indices at the vertices.
* `StringNet.netBasis`: the basis of nets.
* `StringNet.existsUnique_netState`: every string net is the net of one combination.
-/

universe v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open scoped TensorProduct

/-- The vectors of the basis of a direct sum given by bases of the summands. -/
theorem dfinsupp_basis_apply {ι R : Type*} [DecidableEq ι] [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {η : ι → Type*}
    (b : ∀ i, Module.Basis (η i) R (M i)) (i : ι) (j : η i) :
    DFinsupp.basis b ⟨i, j⟩ = DFinsupp.single i (b i j) := by
  classical
  refine Module.Basis.apply_eq_iff.2 ?_
  refine (sigmaFinsuppLequivDFinsupp (N := R) R).injective ?_
  refine Eq.trans ?_ (sigmaFinsuppEquivDFinsupp_single _ _).symm
  simp [DFinsupp.basis]

section Index

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C]
  {D V E F : Type t} [Finite D] {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}

omit [RightRigidCategory C] in
/-- Frame vectors that are orthonormal for a dagger are linearly independent. -/
theorem linearIndependent_of_comp_dagger [IsFusion ℂ C] [DaggerCategory C] {W : C} {n : ℕ}
    (b : Fin n → (𝟙_ C ⟶ W))
    (hb : ∀ i j, b i ≫ dagger (b j) = if i = j then 𝟙 (𝟙_ C) else 0) :
    LinearIndependent ℂ b := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  have := IsFusion.simple_unit ℂ C
  have h := congrArg (· ≫ dagger (b i)) hg
  simp only [Preadditive.sum_comp, Linear.smul_comp, hb, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Limits.zero_comp] at h
  exact smul_id_injective ℂ (id_nonzero (𝟙_ C)) (h.trans (zero_smul ℂ (𝟙 (𝟙_ C))).symm)

variable [IsFusion ℂ C]

/-- The labels around a vertex of a configuration without defects are those of the links. -/
theorem IsNet.fst_eq {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s} (hc : IsNet c) (v : V) :
    (c (Sum.inr v)).1 = fun h => linkLabel c (Γ.edge h.1) :=
  funext fun h => (hc.2 v h).trans (hc.halfLabel_eq h.1)

variable (C Γ o first) in
/-- The index of a frame vector at every vertex for a labelling of the links. -/
abbrev NetIndex : Type _ :=
  Σ l : E → SimpleClass C, ∀ v, Fin (Module.finrank ℂ
    (𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v))

/-- The configuration of a labelling of the links with indices at the vertices. -/
noncomputable def configOfIndex (p : NetIndex C Γ o first) :
    ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s
  | Sum.inl h => ULift.up (p.1 (Γ.edge h))
  | Sum.inr v => ⟨fun h => p.1 (Γ.edge h.1),
      Fin.cast (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W)) (vertexWord_edge p.1 v)).symm
        (p.2 v)⟩

/-- The configuration of a labelling with indices has no defect. -/
theorem isNet_configOfIndex (p : NetIndex C Γ o first) : IsNet (configOfIndex p) :=
  ⟨fun _ h _ => congrArg p.1 ((Γ.edge_eq_iff (Γ.flip h) h).2 (Or.inr (Γ.flip_flip h).symm)),
    fun _ _ => rfl⟩

/-- The labels of the links of the configuration of a labelling are the labelling. -/
theorem linkLabel_configOfIndex (p : NetIndex C Γ o first) :
    linkLabel (configOfIndex p) = p.1 :=
  funext fun e => congrArg p.1 (Function.surjInv_eq Γ.edge_surjective e)

/-- The labelling and indices of a configuration without defects. -/
noncomputable def indexOfConfig (c : {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s // IsNet c}) :
    NetIndex C Γ o first :=
  ⟨linkLabel c.1, fun v => Fin.cast (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W))
    (vertexWord_eq_boundaryWord c.2 v)) (c.1 (Sum.inr v)).2⟩

variable (C Γ o first) in
/-- Configurations without defects are the labellings of the links with indices at the
vertices. -/
noncomputable def netEquiv :
    NetIndex C Γ o first ≃ {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s // IsNet c} where
  toFun p := ⟨configOfIndex p, isNet_configOfIndex p⟩
  invFun := indexOfConfig
  left_inv p := by
    refine Sigma.ext (linkLabel_configOfIndex p) (Function.hfunext rfl fun v w hvw => ?_)
    obtain rfl := eq_of_heq hvw
    refine (Fin.heq_ext_iff ?_).2 rfl
    rw [show (indexOfConfig ⟨configOfIndex p, isNet_configOfIndex p⟩).1 = p.1 from
      linkLabel_configOfIndex p]
  right_inv c := by
    refine Subtype.ext (funext fun s => ?_)
    rcases s with h | v
    · exact congrArg ULift.up (c.2.halfLabel_eq h).symm
    · exact Sigma.ext (c.2.fst_eq v).symm ((Fin.heq_ext_iff (by rw [c.2.fst_eq v]; rfl)).2 rfl)

omit [RightRigidCategory C] [IsFusion ℂ C] in
/-- A frame vector, moved along an equality of objects, is the frame vector there. -/
theorem frame_comp_eqToHom (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))
    {W W' : C} (h : W = W') (i : Fin (Module.finrank ℂ (𝟙_ C ⟶ W))) :
    B W i ≫ eqToHom h =
      B W' (Fin.cast (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W)) h) i) := by
  subst h
  simp

end Index

section Basis

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C]
  {D V E F : Type t} [Fintype D] [Fintype V] [Fintype E] [Fintype F]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}
  (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))

/-- The weight of a label: the positive square root of its dimension. -/
noncomputable def rootDim (i : SimpleClass C) : ℂ :=
  (Real.sqrt (PivotalCategoryB.scalarDim ℂ i.out).re : ℂ)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] in
/-- The roots of positive dimensions are not zero. -/
theorem rootDim_ne_zero {i : SimpleClass C} (h : 0 < (PivotalCategoryB.scalarDim ℂ i.out).re) :
    rootDim i ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 h)

/-- The basis of the summand of a labelling given by bases of the vertex spaces. -/
noncomputable def labelBasis (hB : ∀ W, LinearIndependent ℂ (B W)) (l : E → SimpleClass C) :
    Module.Basis (∀ v, Fin (Module.finrank ℂ
      (𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v))) ℂ
      (labelSpace ℂ C Γ.dual o (fun v => Γ.flip (first.1 v)) l) :=
  haveI : ∀ W : C, FiniteDimensional ℂ (𝟙_ C ⟶ W) := fun W =>
    IsLocallyFinite.finite_hom (k := ℂ) (𝟙_ C) W
  Basis.piTensorProduct fun _ =>
    basisOfLinearIndependentOfCardEqFinrank' _ (hB _) (Fintype.card_fin _)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [Fintype E] [Fintype F] in
/-- The basis vectors of a summand are the tensor products of frame vectors. -/
theorem labelBasis_apply (hB : ∀ W, LinearIndependent ℂ (B W)) (l : E → SimpleClass C) (i) :
    labelBasis (Γ := Γ) (o := o) (first := first) B hB l i =
      labelTprod ℂ Γ.dual o _ l fun v => B _ (i v) := by
  have : ∀ W : C, FiniteDimensional ℂ (𝟙_ C ⟶ W) := fun W =>
    IsLocallyFinite.finite_hom (k := ℂ) (𝟙_ C) W
  refine (Basis.piTensorProduct_apply _ i).trans ?_
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank']
  rfl

open Classical in
/-- The basis of the state space given by bases of the vertex spaces. -/
noncomputable def stateBasis (hB : ∀ W, LinearIndependent ℂ (B W)) :
    Module.Basis (NetIndex C Γ o first) ℂ
      (labelSumSpace ℂ C Γ.dual o fun v => Γ.flip (first.1 v)) :=
  DFinsupp.basis (labelBasis (Γ := Γ) (o := o) (first := first) B hB)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [Fintype F] in
/-- The basis vectors of the state space are the tensor products of frame vectors. -/
theorem stateBasis_apply (hB : ∀ W, LinearIndependent ℂ (B W)) (p : NetIndex C Γ o first) :
    stateBasis B hB p = labelIncl ℂ C Γ.dual o _ p.1
      (labelTprod ℂ Γ.dual o _ p.1 fun v => B _ (p.2 v)) := by
  classical
  obtain ⟨l, i⟩ := p
  rw [← labelBasis_apply B hB]
  refine (dfinsupp_basis_apply (labelBasis B hB) l i).trans ?_
  unfold labelIncl
  erw [DirectSum.lof_eq_of]
  dsimp only
  unfold DirectSum.of
  rw [DFinsupp.singleAddHom_apply]
  congr 1
  exact Subsingleton.elim _ _

/-- The basis of the string-net space given by the nets. -/
noncomputable def netBasis (hd : ∀ i : SimpleClass C, 0 < (PivotalCategoryB.scalarDim ℂ i.out).re)
    (hB : ∀ W, LinearIndependent ℂ (B W)) :
    Module.Basis {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s // IsNet c} ℂ
      (space ℂ C Γ.dual o fun v => Γ.flip (first.1 v)) :=
  ((stateBasis B hB).map (LinearEquiv.ofBijective
    (weightedDualGraphMap ℂ Γ.dual o _ rootDim) (bijective_weightedDualGraphMap ℂ Γ.dual o _
      (fun v => (congrArg Γ.vert (Γ.flip_flip (first.1 v))).trans (first.2 v)) rootDim
      fun i => rootDim_ne_zero (hd i)))).reindex (netEquiv C Γ o first)

omit [Fintype F] in
/-- The basis vectors are the nets. -/
theorem netBasis_apply (hd : ∀ i : SimpleClass C, 0 < (PivotalCategoryB.scalarDim ℂ i.out).re)
    (hB : ∀ W, LinearIndependent ℂ (B W))
    (c : {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s // IsNet c}) :
    netBasis B hd hB c = netState Γ o first B c.1 := by
  rw [netBasis, Module.Basis.reindex_apply, Module.Basis.map_apply, stateBasis_apply,
    LinearEquiv.ofBijective_apply, weightedDualGraphMap_labelIncl_labelTprod,
    finprod_eq_prod_of_fintype, netState, dif_pos c.2]
  refine congrArg₂ (· • ·) rfl (congrArg (mk ℂ Γ.dual o _ _) (funext fun v => ?_))
  exact (frame_comp_eqToHom B (vertexWord_eq_boundaryWord c.2 v) _).symm

open Classical in
omit [Fintype F] in
/-- Every string net is the net of exactly one combination of configurations without defects. -/
theorem existsUnique_netState
    (hd : ∀ i : SimpleClass C, 0 < (PivotalCategoryB.scalarDim ℂ i.out).re)
    (hB : ∀ W, LinearIndependent ℂ (B W))
    (x : space ℂ C Γ.dual o fun v => Γ.flip (first.1 v)) :
    ∃! a : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) → ℂ, (∀ c, ¬ IsNet c → a c = 0) ∧
      ∑ c, a c • netState Γ o first B c = x := by
  let b := netBasis B hd hB (Γ := Γ) (o := o) (first := first)
  have key : ∀ a : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) → ℂ,
      ∑ c, a c • netState Γ o first B c = ∑ c : {c // IsNet c}, a c.1 • b c := by
    intro a
    simp only [b, netBasis_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter fun c => IsNet c) (fun c => by simp)
      fun c => a c • netState Γ o first B c]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_).symm
    rw [Finset.mem_filter, not_and] at hc
    rw [netState, dif_neg (hc (Finset.mem_univ c)), smul_zero]
  refine ⟨fun c => if h : IsNet c then b.repr x ⟨c, h⟩ else 0, ⟨fun c hc => dif_neg hc, ?_⟩, ?_⟩
  · rw [key]
    refine (Finset.sum_congr rfl fun c _ => ?_).trans (b.sum_repr x)
    rw [dif_pos c.2]
  · rintro a ⟨ha, hs⟩
    funext c
    by_cases hc : IsNet c
    · rw [dif_pos hc, ← hs, key]
      exact (congrFun (b.repr_sum_self fun c => a c.1) ⟨c, hc⟩).symm
    · rw [dif_neg hc, ha c hc]

end Basis

end StringNet
