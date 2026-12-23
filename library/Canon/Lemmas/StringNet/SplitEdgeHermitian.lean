import Canon.Lemmas.StringNet.FaceConfig
import Canon.Lemmas.StringNet.PlaquetteColumn
import Canon.Lemmas.StringNet.PlaquetteSelfAdjoint
import Canon.Lemmas.StringNet.UnitaryDimension

/-!
# The plaquette terms of the split-edge model are Hermitian

In a unitary fusion category with the spherical structure of its dagger the dimensions of the
simple objects are positive, and for orthonormal bases of the vertex spaces the matrix of every
plaquette term of the Levin–Wen model with split links is Hermitian.

## Main results

* `StringNet.rootDim_sq`: the positive roots square to the dimensions.
* `StringNet.conj_plaquetteColumn`: the plaquette matrices are Hermitian.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory
open scoped ComplexConjugate ComplexOrder

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include hU in
/-- The positive roots square to the dimensions. -/
theorem rootDim_sq (i : SimpleClass C) :
    rootDim i ^ 2 = PivotalCategoryB.scalarDim ℂ i.out := by
  obtain ⟨h, him⟩ := Complex.pos_iff.1 (scalarDim_pos hU i)
  rw [rootDim, ← Complex.ofReal_pow, Real.sq_sqrt h.le]
  exact Complex.ext rfl him

omit [DaggerCategory C] [IsCStarFusion C] in
/-- The roots of dual classes agree. -/
theorem rootDim_dual (i : SimpleClass C) : rootDim (SimpleClass.dual ℂ i) = rootDim i := by
  obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso ℂ i (i.outᘁ : C)
  rw [rootDim, rootDim, PivotalCategoryB.scalarDim_eq_of_iso ℂ e,
    PivotalCategoryB.scalarDim_rightDual_of_isSpherical ℂ IsFusion.unit_end]

variable {D V E F : Type t} [Fintype D] [Fintype V] [Fintype E] [Fintype F]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}
  (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))
  (hB : ∀ W i j, B W i ≫ dagger (B W j) = if i = j then 𝟙 (𝟙_ C) else 0)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsSpherical C] [DaggerCategory C]
  [IsCStarFusion C] [Fintype F] [Fintype V] in
/-- The net of a configuration without defects is the image of its basis vector. -/
theorem weightedDualGraphMap_stateVec_indexOfConfig [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (c : {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s // IsNet c}) :
    weightedDualGraphMap ℂ Γ.dual o _ rootDim (stateVec B (indexOfConfig c)) =
      netState Γ o first B c.1 := by
  rw [stateVec, weightedDualGraphMap_labelIncl_labelTprod, finprod_eq_prod_of_fintype, netState,
    dif_pos c.2]
  refine congrArg₂ (· • ·) rfl (congrArg (mk ℂ Γ.dual o _ _) (funext fun v => ?_))
  exact (frame_comp_eqToHom B (vertexWord_eq_boundaryWord c.2 v) _).symm

omit [Fintype F] in
include hU hB in
/-- **The plaquette matrices are Hermitian.** -/
theorem conj_plaquetteColumn (p : F) (c c' : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) :
    conj (plaquetteColumn Γ o first B (scalarDim_re_pos hU)
      (fun W => linearIndependent_of_comp_dagger (B W) (hB W)) p c' c) = plaquetteColumn Γ o first B
        (scalarDim_re_pos hU)
      (fun W => linearIndependent_of_comp_dagger (B W) (hB W)) p c c' := by
  classical
  have hd := scalarDim_re_pos (C := C) hU
  have hli : ∀ W, LinearIndependent ℂ (B W) := fun W =>
    linearIndependent_of_comp_dagger (B W) (hB W)
  have hcol := sum_plaquetteColumn_smul_netState (Γ := Γ) (o := o) (first := first) B hd hli p
  -- outside the configurations without defects both entries vanish
  have hzero : ∀ c c' : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s, ¬ (IsNet c ∧ IsNet c') →
      plaquetteColumn Γ o first B hd hli p c c' = 0 := fun c c' h => by
    by_cases hc' : IsNet c'
    · have hc : ¬ IsNet c := fun hc => h ⟨hc, hc'⟩
      have h0 : netState Γ o first B c = 0 := dif_neg hc
      obtain ⟨h1, h2⟩ := hcol c
      rw [h0, map_zero] at h2
      exact congrFun (((existsUnique_netState B hd hli 0).unique ⟨h1, h2⟩
        ⟨fun _ _ => rfl, by simp⟩)) c'
    · exact (hcol c).1 c' hc'
  by_cases hcc : IsNet c ∧ IsNet c'
  swap
  · rw [hzero c c' hcc, hzero c' c fun h => hcc h.symm, map_zero]
  have hbase : ∀ v, Γ.dual.face (Γ.flip (first.1 v)) = v := fun v =>
    (congrArg Γ.vert (Γ.flip_flip (first.1 v))).trans (first.2 v)
  let G := weightedDualGraphMap ℂ Γ.dual o (fun v => Γ.flip (first.1 v)) (rootDim (C := C))
  let vec : {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s // IsNet c} →
      labelSumSpace ℂ C Γ.dual o (fun v => Γ.flip (first.1 v)) := fun a => stateVec B (indexOfConfig
        a)
  let img : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) →
      labelSumSpace ℂ C Γ.dual o (fun v => Γ.flip (first.1 v)) := fun c =>
    ∑ a : {c // IsNet c}, plaquetteColumn Γ o first B hd hli p c a.1 • vec a
  have himg : ∀ c : {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s // IsNet c},
      G (img c.1) = plaquette ℂ Γ.dual o _ p (G (vec c)) := fun c => by
    rw [weightedDualGraphMap_stateVec_indexOfConfig, ← (hcol c.1).2, map_sum]
    simp only [G, vec, map_smul, weightedDualGraphMap_stateVec_indexOfConfig]
    rw [← Finset.sum_subtype (Finset.univ.filter fun a => IsNet a) (fun a => by simp)
      fun a => plaquetteColumn Γ o first B hd hli p c.1 a • netState Γ o first B a]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
    rw [Finset.mem_filter, not_and] at ha
    rw [netState, dif_neg (ha (Finset.mem_univ a)), smul_zero]
  have hentry : ∀ (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) (a : {c // IsNet c}),
      stateInner (img c) (vec a) = plaquetteColumn Γ o first B hd hli p c a.1 := fun c a => by
    change stateInnerLeft (vec a) (img c) = _
    rw [map_sum, Finset.sum_eq_single a]
    · rw [map_smul, smul_eq_mul]
      change _ * stateInner (vec a) (vec a) = _
      rw [stateInner_stateVec B hB, if_pos rfl, mul_one]
    · intro b _ hb
      rw [map_smul, smul_eq_mul]
      change _ * stateInner (vec b) (vec a) = _
      rw [stateInner_stateVec B hB, if_neg fun h : indexOfConfig b = indexOfConfig a =>
        hb ((netEquiv C Γ o first).symm.injective h),
        mul_zero]
    · exact fun h => absurd (Finset.mem_univ a) h
  have hSA := plaquetteSelfAdjoint hU (rootDim (C := C)) (rootDim_sq hU)
    (fun i => Complex.conj_ofReal _) rootDim_dual
  obtain ⟨Dg, hDg, hreal⟩ : ∃ Dg : ℂ,
      Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out ^ 2 ∧ conj Dg = Dg := by
    have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
    let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
    refine ⟨(Real.sqrt (∑ i : SimpleClass C, (PivotalCategoryB.scalarDim ℂ i.out).re ^ 2) : ℂ),
      ?_, Complex.conj_ofReal _⟩
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Complex.ofReal_sum, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_pow,
      show ((PivotalCategoryB.scalarDim ℂ i.out).re : ℂ) = PivotalCategoryB.scalarDim ℂ i.out from
        Complex.ext rfl (Complex.pos_iff.1 (scalarDim_pos hU i)).2]
  have h := hSA Dg hDg hreal Γ.dual o _ hbase p (vec ⟨c, hcc.1⟩) (img c) (vec ⟨c', hcc.2⟩)
    (img c') (himg ⟨c, hcc.1⟩) (himg ⟨c', hcc.2⟩)
  rw [← conj_stateInner (img c') (vec ⟨c, hcc.1⟩), hentry c ⟨c', hcc.2⟩,
    hentry c' ⟨c, hcc.1⟩] at h
  exact h.symm

end StringNet
