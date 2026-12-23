import Canon.Lemmas.StringNet.DualPairSlide
import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.StringNet.CylinderCells

/-!
# The change of colours by the canonical elements of the trace pairings

Lemmas on `StringNet.project`, the change of the colours of the strands of a coloured graph dual
to a cell decomposition by the canonical element of the trace pairing on every strand.

## Main results

* `StringNet.project_eq_sum`: the change of colours may be computed with any dual pairs of
  families for the trace pairings.
* `StringNet.sum_prod_smul_graphClass_project`: in the string-net space, a coloured graph is the
  sum over the labellings `l` of the edges by simple objects of the graphs obtained from it by
  the change of colours to `l`, weighted by the products of the dimensions of the labels.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Function Autonomous TensorCat TensorNetwork StateSum
open scoped TensorProduct

section Sign

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The pair of identities acts on a signed strand as the identity. -/
@[simp]
theorem signedMap_id (b : Bool) (X : C) : signedMap b (𝟙 X) (𝟙 X) = 𝟙 (signed b X) := by
  cases b
  · exact rightAdjointMate_id
  · rfl

/-- The action of a pair of morphisms on a signed strand is the action on the strand on which
morphisms may act from either end, between the two identifications of these strands. -/
theorem signedToMixed_comp_mixedMap_comp_toSource (b : Bool) {X Y : C} (β : X ⟶ Y) (γ : Y ⟶ X) :
    signedToMixed b X ≫ mixedMap b β γ ≫ toSource b (𝟙 Y) = signedMap b β γ := by
  cases b
  · exact (Category.id_comp _).trans
      ((congrArg (fun m => γᘁ ≫ m) rightAdjointMate_id).trans (Category.comp_id _))
  · exact (Category.id_comp _).trans (Category.comp_id _)

end Sign

section Mixed

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

omit [PivotalCategoryB C] in
/-- The inverse of the identification with the module of the family bimodule, on a pure
tensor. -/
theorem toMixedSpace_symm_tprod (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶
      listObj (fun d => mixed (o.1 d) (X (M.edge d)) (X (M.edge d))) (walk M (base f))) :
    (toMixedSpace k M o base X).symm (PiTensorProduct.tprod k ψ) =
      PiTensorProduct.tprod k fun f =>
        ψ f ≫ listMap (fun d => toSource (o.1 d) (𝟙 (X (M.edge d)))) (walk M (base f)) :=
  PiTensorProduct.map_tprod _ _

omit [PivotalCategoryB C] in
/-- The composition of the vertex colours with a family of pairs of morphisms on the signed
strands is the action of the two families on the module of the family bimodule. -/
theorem map_rightComp_listMap_signedMap {X Y : E → C} (β : ∀ e, X e ⟶ Y e)
    (γ : ∀ e, Y e ⟶ X e) :
    PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C)
        (listMap (fun d => signedMap (o.1 d) (β (M.edge d)) (γ (M.edge d)))
          (walk M (base f)))) =
      (toMixedSpace k M o base Y).symm.toLinearMap ∘ₗ mixedSpaceMap k M o base γ β ∘ₗ
        (toMixedSpace k M o base X).toLinearMap := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun ψ => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, toMixedSpace_tprod, mixedSpaceMap_tprod, toMixedSpace_symm_tprod,
    Linear.rightComp_apply]
  congr 1
  funext f
  rw [Category.assoc, Category.assoc, ← listMap_comp, ← listMap_comp]
  congr 2
  funext d
  exact (signedToMixed_comp_mixedMap_comp_toSource _ _ _).symm

variable [MonoidalPreadditive C] [MonoidalLinear k C] (hbase : ∀ f, M.face (base f) = f)
include hbase

/-- The action of two families of morphisms on the spaces `StringNet.MixedSpace`, as a map that
is multilinear in the family acting on the positive sides of the edges and in the family acting
on the negative sides. -/
noncomputable def mixedSpaceMapMultilinear (a a' b b' : E → C) :
    MultilinearMap k (fun e => (b e ⟶ b' e))
      (MultilinearMap k (fun e => (a' e ⟶ a e))
        (MixedSpace k M o base a b →ₗ[k] MixedSpace k M o base a' b')) where
  toFun h :=
    { toFun := fun g => mixedSpaceMap k M o base g h
      map_update_add' := by
        intro _ g e x y
        exact mixedSpaceMap_add_left k M o base hbase _ e
          (fun e' he' => ⟨by rw [update_of_ne he', update_of_ne he'],
            by rw [update_of_ne he', update_of_ne he']⟩)
          (by rw [update_self, update_self, update_self])
      map_update_smul' := by
        intro _ g e c x
        exact mixedSpaceMap_smul_left k M o base hbase _ e c
          (fun e' he' => by rw [update_of_ne he', update_of_ne he'])
          (by rw [update_self, update_self]) }
  map_update_add' := by
    intro _ h e x y
    refine MultilinearMap.ext fun g => ?_
    exact mixedSpaceMap_add_right k M o base hbase _ e
      (fun e' he' => ⟨by rw [update_of_ne he', update_of_ne he'],
        by rw [update_of_ne he', update_of_ne he']⟩)
      (by rw [update_self, update_self, update_self])
  map_update_smul' := by
    intro _ h e c x
    refine MultilinearMap.ext fun g => ?_
    exact mixedSpaceMap_smul_right k M o base hbase _ e c
      (fun e' he' => by rw [update_of_ne he', update_of_ne he'])
      (by rw [update_self, update_self])

omit [PivotalCategoryB C] in
/-- The value of `StringNet.mixedSpaceMapMultilinear` on two families of morphisms. -/
@[simp]
theorem mixedSpaceMapMultilinear_apply {a a' b b' : E → C} (h : ∀ e, b e ⟶ b' e)
    (g : ∀ e, a' e ⟶ a e) :
    mixedSpaceMapMultilinear k M o base hbase a a' b b' h g = mixedSpaceMap k M o base g h :=
  rfl

/-- The class of a coloured graph on whose strands a family of pairs of morphisms
`β e : X e ⟶ Y e`, `γ e : Y e ⟶ X e` has acted is the class of the graph with the colours `X`
on which the composites `β e ≫ γ e` have acted at the positive ends of the strands. -/
theorem graphClass_mixedSpaceMap {X Y : E → C} (β : ∀ e, X e ⟶ Y e) (γ : ∀ e, Y e ⟶ X e)
    (x : MixedSpace k M o base X X) :
    graphClass k M o base Y (mixedSpaceMap k M o base γ β x) =
      graphClass k M o base X
        (mixedSpaceMap k M o base (fun e => 𝟙 (X e)) (fun e => β e ≫ γ e) x) := by
  have h1 : mixedSpaceMap k M o base γ β x =
      mixedSpaceMap k M o base γ (fun e => 𝟙 (Y e))
        (mixedSpaceMap k M o base (fun e => 𝟙 (X e)) β x) := by
    rw [← LinearMap.comp_apply, mixedSpaceMap_comp]
    simp only [Category.comp_id]
  have h2 : mixedSpaceMap k M o base (fun e => 𝟙 (X e)) (fun e => β e ≫ γ e) x =
      mixedSpaceMap k M o base (fun e => 𝟙 (X e)) γ
        (mixedSpaceMap k M o base (fun e => 𝟙 (X e)) β x) := by
    rw [← LinearMap.comp_apply, mixedSpaceMap_comp]
    simp only [Category.comp_id]
  rw [h1, h2]
  exact (graphCowedge (C := C) k M o base hbase).condition Y X γ
    (mixedSpaceMap k M o base (fun e => 𝟙 (X e)) β x)

end Mixed

section Project

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The two chosen families of morphisms are a dual pair for the trace pairing. -/
theorem isDualPair_traceBasis (X Y : C) :
    IsDualPair (tracePairing (scalarTraceForm k) X Y) (traceBasis k X Y) (traceDualBasis k X Y) :=
  Classical.choose_spec (Classical.choose_spec (exists_isDualPair_scalarTraceForm k ‹_› X Y))

variable (hbase : ∀ f, M.face (base f) = f)
include hbase

/-- The change of colours by the canonical elements of the trace pairings, on the modules of the
family bimodule: the sum over the chosen dual pairs of the action of the two families. -/
theorem project_eq_sum_mixedSpaceMap [Fintype E] [DecidableEq E] (X Y : E → C)
    {ι : E → Type*} [∀ e, Fintype (ι e)] (b : ∀ e, ι e → (X e ⟶ Y e))
    (b' : ∀ e, ι e → (Y e ⟶ X e))
    (hb : ∀ e, IsDualPair (tracePairing (scalarTraceForm k) (X e) (Y e)) (b e) (b' e)) :
    project k M o base X Y =
      (toMixedSpace k M o base Y).symm.toLinearMap ∘ₗ
        (∑ s : ∀ e, ι e, mixedSpaceMap k M o base (fun e => b' e (s e)) (fun e => b e (s e))) ∘ₗ
        (toMixedSpace k M o base X).toLinearMap := by
  have h := sum_dualPair_adjoint (fun e => tracePairing (scalarTraceForm k) (X e) (Y e))
    (fun e => tracePairing (scalarTraceForm k) (X e) (Y e))
    (mixedSpaceMapMultilinear k M o base hbase X Y X Y)
    (fun e => traceBasis k (X e) (Y e)) (fun e => traceDualBasis k (X e) (Y e)) b b'
    (fun e => isDualPair_traceBasis k (X e) (Y e)) hb (fun _ => LinearMap.id)
    (fun _ => LinearMap.id) (fun _ _ _ => rfl)
  simp only [LinearMap.id_apply, mixedSpaceMapMultilinear_apply] at h
  unfold project
  rw [finsum_eq_sum_of_fintype, ← h]
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_rightComp_listMap_signedMap k M o base (fun e => traceBasis k (X e) (Y e) (s e))
    (fun e => traceDualBasis k (X e) (Y e) (s e))]
  rfl

/-- The change of colours `StringNet.project` may be computed with any dual pairs of families
for the trace pairings of the morphisms `X e ⟶ Y e` with the morphisms `Y e ⟶ X e`. -/
theorem project_eq_sum [Fintype E] [DecidableEq E] (X Y : E → C) {ι : E → Type*}
    [∀ e, Fintype (ι e)] (b : ∀ e, ι e → (X e ⟶ Y e)) (b' : ∀ e, ι e → (Y e ⟶ X e))
    (hb : ∀ e, IsDualPair (tracePairing (scalarTraceForm k) (X e) (Y e)) (b e) (b' e)) :
    project k M o base X Y = ∑ s : ∀ e, ι e,
      PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
        (listMap (fun d => signedMap (o.1 d) (b (M.edge d) (s (M.edge d)))
            (b' (M.edge d) (s (M.edge d))))
          (walk M (base f))) := by
  rw [project_eq_sum_mixedSpaceMap k M o base hbase X Y b b' hb]
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_rightComp_listMap_signedMap k M o base (fun e => b e (s e)) (fun e => b' e (s e))]
  rfl

omit hbase in
omit [IsAlgClosed k] [IsFusion k C] in
/-- A dual pair of families for the trace pairing of the morphisms `X ⟶ Y` with the morphisms
`Y ⟶ X` is, in the other order, a dual pair for the trace pairing of the morphisms `Y ⟶ X` with
the morphisms `X ⟶ Y`. -/
theorem isDualPair_tracePairing_symm {X Y : C} {ι : Type*} [Fintype ι] {b : ι → (X ⟶ Y)}
    {b' : ι → (Y ⟶ X)} (h : IsDualPair (tracePairing (scalarTraceForm k) X Y) b b') :
    IsDualPair (tracePairing (scalarTraceForm k) Y X) b' b := by
  refine ⟨fun y => ?_, fun x => ?_⟩
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h.2 y)
    rw [tracePairing_apply, tracePairing_apply, scalarTraceForm_comp_comm]
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h.1 x)
    rw [tracePairing_apply, tracePairing_apply, scalarTraceForm_comp_comm]

/-- The completeness relation on every strand: the sum, over the labellings `l` of the edges by
classes of simple objects and over the choices of a member of the chosen dual pair of families
for the trace pairing of the morphisms `X e ⟶ (l e).out` with the morphisms `(l e).out ⟶ X e`,
of the action of the composites of the pairs on the positive ends of the strands, weighted by
the product of the dimensions of the labels, is the identity. -/
theorem sum_prod_smul_sum_mixedSpaceMap [Fintype E] [DecidableEq E] [Fintype (SimpleClass C)]
    (X : E → C) :
    ∑ l : E → SimpleClass C, (∏ e, PivotalCategoryB.scalarDim k (l e).out) •
        ∑ α : ∀ e, Fin (Module.finrank k (X e ⟶ (l e).out)),
          mixedSpaceMap k M o base (fun e => 𝟙 (X e))
            (fun e => traceBasis k (X e) (l e).out (α e) ≫
              traceDualBasis k (X e) (l e).out (α e)) =
      (LinearMap.id : MixedSpace k M o base X X →ₗ[k] MixedSpace k M o base X X) := by
  have hc : ∀ e, (∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out •
      ∑ i, traceBasis k (X e) a.out i ≫ traceDualBasis k (X e) a.out i) = 𝟙 (X e) := fun e =>
    sum_scalarDim_smul_sum_comp k ‹_› (X e) (fun a => traceDualBasis k (X e) a.out)
      (fun a => traceBasis k (X e) a.out)
      (fun a => isDualPair_tracePairing_symm k (isDualPair_traceBasis k (X e) a.out))
  have h1 := (mixedSpaceMapRight k M o base hbase X X X).map_sum
    (fun e (a : SimpleClass C) => PivotalCategoryB.scalarDim k a.out •
      ∑ i, traceBasis k (X e) a.out i ≫ traceDualBasis k (X e) a.out i)
  have h0 : (mixedSpaceMapRight k M o base hbase X X X fun e =>
      ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out •
        ∑ i, traceBasis k (X e) a.out i ≫ traceDualBasis k (X e) a.out i) = LinearMap.id := by
    rw [funext hc]
    exact mixedSpaceMap_id k M o base X X
  rw [← h0, h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MultilinearMap.map_smul_univ, MultilinearMap.map_sum]
  rfl

/-- **Completeness in the string-net space.** The class of a coloured graph is the sum, over
the labellings `l` of the edges by classes of simple objects, of the classes of the graphs
obtained from it by the change of colours to `l`, weighted by the product of the dimensions of
the labels. -/
theorem sum_prod_smul_graphClass_project [Fintype E] [DecidableEq E] [Fintype (SimpleClass C)]
    (X : E → C) (x : ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base X f)) :
    ∑ l : E → SimpleClass C, (∏ e, PivotalCategoryB.scalarDim k (l e).out) •
        graphClass k M o base (fun e => (l e).out)
          (toMixedSpace k M o base (fun e => (l e).out)
            (project k M o base X (fun e => (l e).out) x)) =
      graphClass k M o base X (toMixedSpace k M o base X x) := by
  have h := congrArg (fun T : MixedSpace k M o base X X →ₗ[k] MixedSpace k M o base X X =>
    graphClass k M o base X (T (toMixedSpace k M o base X x)))
    (sum_prod_smul_sum_mixedSpaceMap k M o base hbase X)
  simp only [LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [project_eq_sum_mixedSpaceMap k M o base hbase X (fun e => (l e).out)
    (fun e => traceBasis k (X e) (l e).out) (fun e => traceDualBasis k (X e) (l e).out)
    (fun e => isDualPair_traceBasis k (X e) (l e).out)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun α _ => graphClass_mixedSpaceMap k M o base hbase _ _ _

omit hbase in
/-- The change of colours between two different labellings of the edges by classes of simple
objects is zero. -/
theorem project_out_of_ne {l l' : E → SimpleClass C} (h : l ≠ l') :
    project k M o base (fun e => (l e).out) (fun e => (l' e).out) = 0 := by
  obtain ⟨e, he⟩ := Function.ne_iff.1 h
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  have hsub : Subsingleton ((l e).out ⟶ (l' e).out) := SimpleClass.homOrthogonal_out he
  have : IsEmpty (∀ e, Fin (Module.finrank k ((l e).out ⟶ (l' e).out))) :=
    isEmpty_pi.2 ⟨e, by rw [Module.finrank_zero_of_subsingleton]; exact Fin.isEmpty'⟩
  unfold project
  exact finsum_of_isEmpty _

omit hbase in
/-- For a simple object `S` of a pivotal fusion category, the identity of `S` and its multiple
by the inverse of the dimension of `S` are a dual pair for the trace pairing of the
endomorphisms of `S`. -/
theorem isDualPair_id_smul_id (S : C) [Simple S] :
    IsDualPair (tracePairing (scalarTraceForm k) S S) (fun _ : Unit => 𝟙 S)
      (fun _ : Unit => (PivotalCategoryB.scalarDim k S)⁻¹ • 𝟙 S) := by
  have hd : PivotalCategoryB.scalarDim k S ≠ 0 := scalarDim_ne_zero_of_simple k ‹_› S
  have hid : scalarTraceForm k S (𝟙 S) = PivotalCategoryB.scalarDim k S :=
    scalarTraceForm_id k (IsFusion.unit_end (k := k) (C := C)) S
  refine ⟨fun x => ?_, fun y => ?_⟩
  · obtain ⟨c, rfl⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k S inferInstance x
    rw [Fintype.sum_unique, tracePairing_apply, Linear.smul_comp, Category.id_comp, map_smul,
      map_smul, hid, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hd, mul_one]
  · obtain ⟨c, rfl⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k S inferInstance y
    rw [Fintype.sum_unique, tracePairing_apply, Category.id_comp, map_smul, hid, smul_eq_mul,
      smul_smul, mul_assoc, mul_inv_cancel₀ hd, mul_one]

/-- The change of colours from a labelling of the edges by classes of simple objects to itself
is the multiplication by the inverse of the product of the dimensions of the labels. -/
theorem project_out_self [Fintype E] [DecidableEq E] (l : E → SimpleClass C) :
    project k M o base (fun e => (l e).out) (fun e => (l e).out) =
      (∏ e, PivotalCategoryB.scalarDim k (l e).out)⁻¹ • LinearMap.id := by
  rw [project_eq_sum_mixedSpaceMap k M o base hbase _ _ (fun e (_ : Unit) => 𝟙 (l e).out)
    (fun e (_ : Unit) => (PivotalCategoryB.scalarDim k (l e).out)⁻¹ • 𝟙 (l e).out)
    (fun e => isDualPair_id_smul_id k (l e).out)]
  have h' : mixedSpaceMap k M o base
      (fun e => (PivotalCategoryB.scalarDim k (l e).out)⁻¹ • 𝟙 (l e).out)
      (fun e => 𝟙 (l e).out) =
      (∏ e, (PivotalCategoryB.scalarDim k (l e).out)⁻¹) • LinearMap.id := by
    have h := (mixedSpaceMapLeft k M o base hbase (fun e => (l e).out) (fun e => (l e).out)
      (fun e => (l e).out)).map_smul_univ (fun e => (PivotalCategoryB.scalarDim k (l e).out)⁻¹)
      (fun e => 𝟙 (l e).out)
    have h2 : mixedSpaceMapLeft k M o base hbase (fun e => (l e).out) (fun e => (l e).out)
        (fun e => (l e).out) (fun e => 𝟙 (l e).out) = LinearMap.id :=
      mixedSpaceMap_id k M o base (fun e => (l e).out) (fun e => (l e).out)
    rw [h2] at h
    exact h
  refine LinearMap.ext fun x => ?_
  simp only [Fintype.sum_unique, h', LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearEquiv.coe_coe, map_smul, LinearEquiv.symm_apply_apply,
    Finset.prod_inv_distrib]

end Project

end StringNet
