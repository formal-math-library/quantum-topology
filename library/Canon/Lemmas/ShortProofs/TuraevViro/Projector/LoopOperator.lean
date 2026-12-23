/-
The operator of a loop around a vertex on the state space of an extended surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.AnyCharacteristic

/-!
# The operators of loops on the state space

The state sum of the cylinder over an extended surface, with given colours of the vertical edges,
is an operator on the state space.  It corresponds to adding loops with these colours to the
string nets.  Hence the operators of the single vertices commute and their product in any order
is the operator of the cylinder.

## Main definitions

* `ShortProofs.TuraevViroExtended.loopOperator`: the state sum with given vertical colours.
* `ShortProofs.TuraevViroExtended.vertexOperator`: the operator of one vertex.

## Main results

* `ShortProofs.TuraevViroExtended.weightedMap_comp_loopOperator`: it adds loops.
* `ShortProofs.TuraevViroExtended.extendedStateSpaceMap_comp_loopOperator`: naturality.
* `ShortProofs.TuraevViroExtended.list_prod_vertexOperator`: the product over all vertices.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

open Classical in
/-- The state sum of the cylinder with the colours `a` on the vertical edges, without the factors
of the vertices and of these edges. -/
def loopOperator (Y : F → Option (Center C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (a : V → C) : extendedStateSpace k C M o base Y →ₗ[k] extendedStateSpace k C M o base Y :=
  DirectSum.toModule k (E → SimpleClass C) (extendedStateSpace k C M o base Y) fun l =>
    ∑ᶠ l' : E → SimpleClass C, (∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
      (discLabelIncl k M o base Y l' ∘ₗ
        discProject k M o base.1 Y (loopColour o a fun e => (l e).out) (fun e => (l' e).out) ∘ₗ
        discLoopsTensor k M o base.1 Y a fun e => (l e).out)

/-- The operator of the vertex `p`: its loop over all colours, with the weights of the colours
and of the vertex. -/
def vertexOperator (Y : F → Option (Center C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (p : V) : extendedStateSpace k C M o base Y →ₗ[k] extendedStateSpace k C M o base Y :=
  (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ •
    ∑ᶠ i : SimpleClass C,
      PivotalCategoryB.scalarDim k i.out • loopOperator k M o base Y r (loopAt p i.out)

variable (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsSpherical C] in
/-- The operator of loops on the summand of a labelling. -/
theorem loopOperator_discLabelIncl (Y : F → Option (Center C)) (a : V → C)
    (l : E → SimpleClass C)
    (y : ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))) :
    loopOperator k M o base Y r a (discLabelIncl k M o base Y l y) =
      (∑ᶠ l' : E → SimpleClass C, (∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
        (discLabelIncl k M o base Y l' ∘ₗ
          discProject k M o base.1 Y (loopColour o a fun e => (l e).out) (fun e => (l' e).out) ∘ₗ
          discLoopsTensor k M o base.1 Y a fun e => (l e).out)) y := by
  classical
  exact DirectSum.toModule_lof (M := fun l : E → SimpleClass C =>
    ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)))
    k l y

variable {Y Y' : F → Option (Center C)}

omit [IsSpherical C] in
/-- The operators of loops are natural in the colours of the discs. -/
theorem extendedStateSpaceMap_comp_loopOperator (h : ∀ f, DiscHom (Y f) (Y' f)) (a : V → C) :
    extendedStateSpaceMap k M o base h ∘ₗ loopOperator k M o base Y r a =
      loopOperator k M o base Y' r a ∘ₗ extendedStateSpaceMap k M o base h := by
  classical
  refine discLabelIncl_hom_ext k M o base Y fun l y => ?_
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite E
  rw [LinearMap.comp_apply, LinearMap.comp_apply, extendedStateSpaceMap_discLabelIncl,
    loopOperator_discLabelIncl, loopOperator_discLabelIncl]
  simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [extendedStateSpaceMap_discLabelIncl]
  congr 2
  exact (LinearMap.congr_fun (discWordMapTensor_comp_discProject k M o base.1 h _ _) _).trans
    (congrArg _ (LinearMap.congr_fun
      (discWordMapTensor_comp_discLoopsTensor k M o base.1 h _ _) y))

/-- The operator of a vertex is natural in the colours of the discs. -/
theorem extendedStateSpaceMap_comp_vertexOperator (h : ∀ f, DiscHom (Y f) (Y' f)) (p : V) :
    extendedStateSpaceMap k M o base h ∘ₗ vertexOperator k M o base Y r p =
      vertexOperator k M o base Y' r p ∘ₗ extendedStateSpaceMap k M o base h := by
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  refine LinearMap.ext fun x => ?_
  simp only [vertexOperator, finsum_eq_sum_of_fintype, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  exact LinearMap.congr_fun (extendedStateSpaceMap_comp_loopOperator k M o base r h _) x

omit [IsSpherical C] in
/-- The operator of loops adds loops to the string nets. -/
theorem weightedMap_comp_loopOperator (Y : F → Option (DrinfeldCenter C)) (a : V → C) :
    extendedWeightedDualGraphMap k M o base Y r.1 ∘ₗ loopOperator k M o base
        (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) r a =
      extendedLoops k M o base.1 Y a ∘ₗ extendedWeightedDualGraphMap k M o base Y r.1 := by
  classical
  have hπ : ∀ l x, extendedWeightedDualGraphMap k M o base Y r.1
      (discLabelIncl k M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) l x) =
        (∏ᶠ e, r.1 (l e)) • discGraphClass k M o base.1 Y (fun e => (l e).out) x :=
    fun l x => extendedWeightedDualGraphMap_discLabelIncl k M o base Y r.1 l x
  generalize extendedWeightedDualGraphMap k M o base Y r.1 = π at hπ ⊢
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite E
  have hr2 : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)
  refine discLabelIncl_hom_ext k M o base _ fun l x => ?_
  rw [LinearMap.comp_apply, loopOperator_discLabelIncl]
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul, hπ]
  rw [← discGraphClass_discLoopsTensor,
    ← sum_prod_smul_discGraphClass_discProject k M o base.1 base.2 Y
      (loopColour o a fun e => (l e).out)
      (discLoopsTensor k M o base.1 (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
        a (fun e => (l e).out) x),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  rw [Finset.prod_mul_distrib]
  simp only [← hr2, Finset.prod_pow]
  ring

/-- The operator of a vertex is carried to that of the string nets. -/
theorem weightedMap_comp_vertexOperator (Y : F → Option (DrinfeldCenter C)) (p : V) :
    extendedWeightedDualGraphMap k M o base Y r.1 ∘ₗ vertexOperator k M o base
        (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) r p =
      extendedPlaquette k M o base.1 Y p ∘ₗ extendedWeightedDualGraphMap k M o base Y r.1 := by
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  refine LinearMap.ext fun x => ?_
  simp only [vertexOperator, extendedPlaquette, finsum_eq_sum_of_fintype, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  exact LinearMap.congr_fun (weightedMap_comp_loopOperator k M o base r Y _) x

/-- Products of operators that a map carries to each other. -/
theorem comp_list_prod {R A B ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (g : A →ₗ[R] B) (f : ι → Module.End R A)
    (f' : ι → Module.End R B) (h : ∀ i, g ∘ₗ f i = f' i ∘ₗ g) :
    ∀ L : List ι, g ∘ₗ (L.map f).prod = (L.map f').prod ∘ₗ g
  | [] => rfl
  | i :: L => by
    simp only [List.map_cons, List.prod_cons, Module.End.mul_eq_comp]
    rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc, comp_list_prod g f f' h L,
      LinearMap.comp_assoc]

/-- **The operator of the cylinder is the product of the operators of its vertices**, in any
order. -/
theorem list_prod_vertexOperator
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (Z : F → Option (DrinfeldCenter C)) (L : List V) (hL : L.Nodup) (hmem : ∀ p, p ∈ L) :
    (L.map fun p => (vertexOperator k M o base Z r p :
        Module.End k (extendedStateSpace k C M o base Z))).prod =
      TuraevViro.cylinderOperator k M o base Z r := by
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hr0 : ∀ i : SimpleClass C, r.1 i ≠ 0 := fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2 i)
  let W : F → Option (DrinfeldCenter C) := fun f => (Z f).map fun X : DrinfeldCenter C => (ᘁX : DrinfeldCenter C)
  let Z' : F → Option (Center C) := fun f => (W f).map fun X => (Xᘁ : DrinfeldCenter C)
  -- for the double duals, through the string nets
  have key : (L.map fun p => (vertexOperator k M o base Z' r p :
      Module.End k (extendedStateSpace k C M o base Z'))).prod =
      TuraevViro.cylinderOperator k M o base Z' r := by
    have hπ := bijective_extendedWeightedDualGraphMap k M o base W r.1 hr0
    have h1 := comp_list_prod (extendedWeightedDualGraphMap k M o base W r.1)
      (fun p => vertexOperator k M o base Z' r p) (extendedPlaquette k (C := C) M o base.1 W)
      (weightedMap_comp_vertexOperator k M o base r W) L
    have h2 : (L.map (extendedPlaquette k (C := C) M o base.1 W)).prod =
        Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base.1 W)
          (fun p _ q _ _ => commute_extendedPlaquette k M o base.1 W p q) := by
      rw [← Finset.noncommProd_toFinset L (extendedPlaquette k (C := C) M o base.1 W)
        (fun p _ q _ _ => commute_extendedPlaquette k M o base.1 W p q) hL]
      exact Finset.noncommProd_congr
        (Finset.eq_univ_iff_forall.2 fun p => List.mem_toFinset.2 (hmem p)) (fun _ _ => rfl) _
    refine LinearMap.ext fun x => hπ.1 ?_
    refine (LinearMap.congr_fun h1 x).trans ?_
    rw [h2, noncommProd_plaquettes k M o base.1 W hdim]
    refine Eq.trans ?_ (LinearMap.congr_fun (weightedMap_comp_cylinder k M o base W r) x).symm
    simp only [finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.comp_apply]
  -- every colour is isomorphic to the dual of its dual
  have hY : ∀ f, (Z f = none ∧ Z' f = none) ∨
      ∃ y y' : Center C, Z f = some y ∧ Z' f = some y' ∧ Nonempty (y ≅ y') := by
    intro f
    have h := rel_map_leftDual_map_rightDual (Z f)
    rcases hf : Z f with _ | y
    · exact Or.inl ⟨rfl, by simp only [Z', W, hf]; rfl⟩
    · rw [hf] at h
      refine Or.inr ⟨y, _, rfl, by simp only [Z', W, hf]; rfl, ?_⟩
      cases h with
      | some he => exact he
  choose g g' hgg' hg'g using fun f => exists_discHom_inverse (hY f)
  have hid := extendedStateSpaceMap_comp_eq_id k M o base g g' hgg'
  have h1 := comp_list_prod (extendedStateSpaceMap k M o base g)
    (fun p => vertexOperator k M o base Z r p) (fun p => vertexOperator k M o base Z' r p)
    (extendedStateSpaceMap_comp_vertexOperator k M o base r g) L
  rw [key, ← extendedStateSpaceMap_comp_cylinder k M o base g r] at h1
  refine LinearMap.ext fun x => ?_
  have h2 := fun y => LinearMap.congr_fun hid y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
  exact (h2 _).symm.trans ((congrArg _ (LinearMap.congr_fun h1 x)).trans (h2 _))

end ShortProofs.TuraevViroExtended
