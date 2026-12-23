/-
The cylinder operator of an extended surface in any characteristic.
-/
import Canon.Lemmas.StringNet.ExtendedCylinderLoops
import Canon.Lemmas.StringNet.ExtendedCylinderIdempotent
import Canon.Lemmas.StringNet.ExtendedColourMap

/-!
# The cylinder operator in any characteristic

The library proves that the cylinder operator of an extended surface is a projector natural in the
colours over a field of characteristic zero, where the dimension of the category cannot vanish.
Here the same holds over every algebraically closed field, for a category of nonzero dimension.

## Main results

* `ShortProofs.TuraevViroExtended.extendedStateSpaceMap_comp_cylinder`: naturality in the colours.
* `ShortProofs.TuraevViroExtended.cylinder_comp_self`: the operator is idempotent.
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

section Plaquettes

variable (base : F → D) (Y : F → Option (Center C))
  (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)

omit [IsAlgClosed k] [IsSpherical C] in
include hdim in
/-- On an extended surface, the product of the plaquette operators of the vertices of a set
`s`, followed by the operator that adds loops coloured by the unit object, as a sum over the
colourings `κ` of the vertices by classes of simple objects: the loops around the vertices `v`
of `s` coloured by `κ v`, weighted by the dimensions of these colours. The colours of the
vertices outside `s` do not matter, and each of them is summed with total weight one. -/
theorem extendedLoops_unit_mul_noncommProd [Fintype V]
    [DecidableEq V] [Fintype (SimpleClass C)] (s : Finset V)
    (hs : (s : Set V).Pairwise fun p q =>
      Commute (extendedPlaquette k (C := C) M o base Y p) (extendedPlaquette k M o base Y q)) :
    extendedLoops k M o base Y (fun _ => 𝟙_ C) *
        s.noncommProd (extendedPlaquette k (C := C) M o base Y) hs =
      ∑ κ : V → SimpleClass C,
        ((∏ v ∈ s, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out) *
          ∏ v ∈ sᶜ, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out ^ 2) •
          extendedLoops k M o base Y (fun v => if v ∈ s then (κ v).out else 𝟙_ C) := by
  have hD : (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) ≠ 0 := by
    rwa [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at hdim
  have hone : ∑ j : SimpleClass C,
      (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
        PivotalCategoryB.scalarDim k j.out ^ 2 = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hD]
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, mul_one]
    simp only [Finset.prod_empty, one_mul, Finset.compl_empty, Finset.notMem_empty, if_false]
    rw [← Finset.sum_smul, ← Fintype.prod_sum (fun (_ : V) (j : SimpleClass C) =>
      (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
        PivotalCategoryB.scalarDim k j.out ^ 2)]
    simp only [hone, Finset.prod_const_one, one_smul]
  | insert p s hp ih =>
    have hs' : (s : Set V).Pairwise fun p q =>
        Commute (extendedPlaquette k (C := C) M o base Y p) (extendedPlaquette k M o base Y q) :=
      hs.mono fun _ => Finset.mem_insert_of_mem
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hp, ← mul_assoc,
      (commute_extendedLoops_unit_extendedPlaquette k M o base Y p).eq, mul_assoc, ih hs']
    -- the plaquette operator of `p` as a sum over the colours of the loop
    have hB : extendedPlaquette k (C := C) M o base Y p =
        ∑ j : SimpleClass C, ((∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
          PivotalCategoryB.scalarDim k j.out) • extendedLoops k M o base Y (loopAt p j.out) := by
      unfold extendedPlaquette
      simp only [finsum_eq_sum_of_fintype, Finset.smul_sum, smul_smul]
    rw [hB, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm,
      extendedLoops_loopAt_mul_extendedLoops_ite k M o base Y hp]
    -- both sides as sums over a colour and a colouring
    have hR : ∀ κ : V → SimpleClass C,
        ((∏ v ∈ insert p s, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out) *
          ∏ v ∈ (insert p s)ᶜ, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out ^ 2) •
          extendedLoops k M o base Y (fun v => if v ∈ insert p s then (κ v).out else 𝟙_ C) =
        ∑ j : SimpleClass C,
          (((∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k j.out ^ 2) *
          ((∏ v ∈ insert p s, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out) *
          ∏ v ∈ (insert p s)ᶜ, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out ^ 2)) •
          extendedLoops k M o base Y (fun v => if v ∈ insert p s then (κ v).out else 𝟙_ C) := by
      intro κ
      rw [← Finset.sum_smul, ← Finset.sum_mul, hone, one_mul]
    simp only [hR]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (V → SimpleClass C))),
      ← Finset.sum_product', ← Finset.sum_product']
    -- exchange the colour of the loop around `p` with the colour of `p` in the colouring
    refine Finset.sum_bij' (fun x _ => (x.2 p, Function.update x.2 p x.1))
      (fun x _ => (x.2 p, Function.update x.2 p x.1)) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _) (fun x _ => ?_) (fun x _ => ?_) (fun x _ => ?_)
    · simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
    · simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
    · obtain ⟨j, κ⟩ := x
      dsimp only
      congr 1
      have h1 : ∏ v ∈ insert p s, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (Function.update κ p j v).out =
          ((∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k j.out) *
          ∏ v ∈ s, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out := by
        rw [Finset.prod_insert hp, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun v hv => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hv hp)]
      have h2 : ∏ v ∈ (insert p s)ᶜ,
            (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (Function.update κ p j v).out ^ 2 =
          ∏ v ∈ (insert p s)ᶜ, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out ^ 2 :=
        Finset.prod_congr rfl fun v hv => by
          rw [Function.update_of_ne (by
            rintro rfl
            exact Finset.mem_compl.1 hv (Finset.mem_insert_self _ _))]
      have h3 : ∏ v ∈ sᶜ, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out ^ 2 =
          ((∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ p).out ^ 2) *
          ∏ v ∈ (insert p s)ᶜ, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out ^ 2 := by
        rw [Finset.compl_insert]
        exact (Finset.mul_prod_erase _ _ (Finset.mem_compl.2 hp)).symm
      rw [h1, h2, h3]
      ring

omit [IsAlgClosed k] [IsSpherical C] in
include hdim in
/-- **The product of the plaquette operators of all vertices of an extended surface** is the
sum, over the colourings `κ` of the vertices by classes of simple objects, of the operators
that add a loop coloured `κ v` around every vertex `v`, weighted by the product of the
dimensions of the colours and by the inverse of the sum of the squares of the dimensions of the
simple objects for every vertex. -/
theorem noncommProd_plaquettes [Fintype V] [DecidableEq V] :
    Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base Y)
        (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q) =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        ∑ᶠ κ : V → SimpleClass C, (∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) •
          extendedLoops k M o base Y (fun v => (κ v).out) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hmain := extendedLoops_unit_mul_noncommProd k (C := C) M o base Y hdim
    Finset.univ (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q)
  have hunit : extendedLoops k M o base Y (fun _ => 𝟙_ C) *
      Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base Y)
        (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q) =
      Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base Y)
        (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q) := by
    cases isEmpty_or_nonempty V with
    | inl hV =>
      rw [extendedLoops_eq_id_of_isEmpty]
      exact one_mul _
    | inr hV =>
      obtain ⟨p⟩ := hV
      have h := Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ p)
        (extendedPlaquette k (C := C) M o base Y)
        (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q)
      rw [← h, ← mul_assoc, extendedLoops_unit_mul_extendedPlaquette k M o base Y]
  rw [← hunit, hmain]
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, Finset.compl_univ,
    Finset.prod_empty, mul_one, Finset.mem_univ, if_true, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Finset.smul_sum, smul_smul, Nat.card_eq_fintype_card,
    Finset.card_empty, pow_zero]

include hdim in
/-- The plaquette operators are idempotent when the dimension of the category is not zero. -/
theorem isIdempotentElem_plaquettes (hbase : ∀ f, M.face (base f) = f) (p : V) :
    IsIdempotentElem (extendedPlaquette k (C := C) M o base Y p) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h : ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out * PivotalCategoryB.scalarDim k i.out =
      ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  have hD : ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2 ≠ 0 := by
    rwa [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at hdim
  have habs := extendedLoops_loopAt_mul_extendedPlaquette k M o base Y hbase p
  have hB : extendedPlaquette k (C := C) M o base Y p =
      (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ • ∑ i : SimpleClass C,
        PivotalCategoryB.scalarDim k i.out • extendedLoops k M o base Y (loopAt p i.out) := by
    unfold extendedPlaquette
    simp only [finsum_eq_sum_of_fintype]
  refine (congrArg (· * extendedPlaquette k (C := C) M o base Y p) hB).trans ?_
  simp only [smul_mul_assoc, Finset.sum_mul, habs, smul_smul]
  rw [← Finset.sum_smul, h, smul_smul, inv_mul_cancel₀ hD, one_smul]

end Plaquettes

variable (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- The cylinder operator on the summand of a labelling. -/
theorem cylinder_discLabelIncl (Y : F → Option (Center C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (l : E → SimpleClass C)
    (y : ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))) :
    TuraevViro.cylinderOperator k M o base Y r (discLabelIncl k M o base Y l y) =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        (∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
          ((∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) * ∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
            (discLabelIncl k M o base Y l' ∘ₗ
              discProject k M o base.1 Y (loopColour o (fun v => (κ v).out) fun e => (l e).out)
                (fun e => (l' e).out) ∘ₗ
              discLoopsTensor k M o base.1 Y (fun v => (κ v).out) fun e => (l e).out)) y := by
  classical
  exact congrArg (fun z : extendedStateSpace k C M o base Y =>
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V • z)
    (DirectSum.toModule_lof (M := fun l : E → SimpleClass C =>
    ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)))
    k l y)

variable {Y Y' : F → Option (Center C)}

/-- **The cylinder operator is natural in the colours of the embedded discs.**  Morphisms of
the Drinfeld centre between the colours of the embedded discs of an extended surface induce a
linear map between the state spaces that intertwines the cylinder operators. -/
theorem extendedStateSpaceMap_comp_cylinder (h : ∀ f, DiscHom (Y f) (Y' f))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    extendedStateSpaceMap k M o base h ∘ₗ TuraevViro.cylinderOperator k M o base Y r =
      TuraevViro.cylinderOperator k M o base Y' r ∘ₗ extendedStateSpaceMap k M o base h := by
  classical
  refine discLabelIncl_hom_ext k M o base Y fun l y => ?_
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype V := Fintype.ofFinite V
  rw [LinearMap.comp_apply, LinearMap.comp_apply, extendedStateSpaceMap_discLabelIncl,
    cylinder_discLabelIncl, cylinder_discLabelIncl, map_smul]
  congr 1
  simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun κ _ => ?_
  rw [extendedStateSpaceMap_discLabelIncl]
  congr 2
  exact (LinearMap.congr_fun (discWordMapTensor_comp_discProject k M o base.1 h _ _) _).trans
    (congrArg _ (LinearMap.congr_fun
      (discWordMapTensor_comp_discLoopsTensor k M o base.1 h _ _) y))

/-- The cylinder operator adds loops around the vertices, in any characteristic. -/
theorem weightedMap_comp_cylinder (Y : F → Option (DrinfeldCenter C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    extendedWeightedDualGraphMap k M o base Y r.1 ∘ₗ TuraevViro.cylinderOperator k M o base
        (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) r =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        ∑ᶠ κ : V → SimpleClass C, (∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) •
          (extendedLoops k M o base.1 Y (fun v => (κ v).out) ∘ₗ
            extendedWeightedDualGraphMap k M o base Y r.1) := by
  have hπ : ∀ l x, extendedWeightedDualGraphMap k M o base Y r.1
      (discLabelIncl k M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) l x) =
        (∏ᶠ e, r.1 (l e)) • discGraphClass k M o base.1 Y (fun e => (l e).out) x :=
    fun l x => extendedWeightedDualGraphMap_discLabelIncl k M o base Y r.1 l x
  generalize extendedWeightedDualGraphMap k M o base Y r.1 = π at hπ ⊢
  classical
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype V := Fintype.ofFinite V
  have hr2 : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)
  refine discLabelIncl_hom_ext k M o base _ fun l x => ?_
  rw [LinearMap.comp_apply, cylinder_discLabelIncl, map_smul,
    LinearMap.smul_apply]
  congr 1
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul, hπ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← discGraphClass_discLoopsTensor,
    ← sum_prod_smul_discGraphClass_discProject k M o base.1 base.2 Y
      (loopColour o (fun v => (κ v).out) fun e => (l e).out)
      (discLoopsTensor k M o base.1 (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
        (fun v => (κ v).out) (fun e => (l e).out) x),
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  rw [Finset.prod_mul_distrib]
  simp only [← hr2, Finset.prod_pow]
  ring


/-- The cylinder operator of an extended surface is idempotent, over every algebraically closed
field, when the dimension of the category is not zero. -/
theorem cylinder_comp_self
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (Z : F → Option (DrinfeldCenter C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    TuraevViro.cylinderOperator k M o base Z r ∘ₗ TuraevViro.cylinderOperator k M o base Z r =
      TuraevViro.cylinderOperator k M o base Z r := by
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hr0 : ∀ i : SimpleClass C, r.1 i ≠ 0 := fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2 i)
  let W : F → Option (DrinfeldCenter C) := fun f => (Z f).map fun X : DrinfeldCenter C => (ᘁX : DrinfeldCenter C)
  let Z' : F → Option (Center C) := fun f => (W f).map fun X => (Xᘁ : DrinfeldCenter C)
  -- the operator for the double duals
  have hidem : TuraevViro.cylinderOperator k M o base Z' r ∘ₗ
      TuraevViro.cylinderOperator k M o base Z' r = TuraevViro.cylinderOperator k M o base Z' r := by
    have hπ := bijective_extendedWeightedDualGraphMap k M o base W r.1 hr0
    have hA : extendedWeightedDualGraphMap k M o base W r.1 ∘ₗ
        TuraevViro.cylinderOperator k M o base Z' r =
        Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base.1 W)
          (fun p _ q _ _ => commute_extendedPlaquette k M o base.1 W p q) ∘ₗ
        extendedWeightedDualGraphMap k M o base W r.1 := by
      rw [weightedMap_comp_cylinder k M o base W r, noncommProd_plaquettes k M o base.1 W hdim]
      refine LinearMap.ext fun x => ?_
      simp only [finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply,
        LinearMap.comp_apply]
    have hP := isIdempotentElem_noncommProd (extendedPlaquette k (C := C) M o base.1 W)
      (isIdempotentElem_plaquettes k M o base.1 W hdim base.2) Finset.univ
      (fun p _ q _ _ => commute_extendedPlaquette k M o base.1 W p q)
    refine LinearMap.ext fun x => hπ.1 ?_
    have h1 := fun y => LinearMap.congr_fun hA y
    simp only [LinearMap.comp_apply] at h1 ⊢
    rw [h1, h1, ← Module.End.mul_apply, hP.eq]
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
  refine LinearMap.ext fun x => ?_
  have h1 := fun y => LinearMap.congr_fun (extendedStateSpaceMap_comp_cylinder k M o base g r) y
  have h2 := fun y => LinearMap.congr_fun hid y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 ⊢
  refine (h2 _).symm.trans ((congrArg _ ((h1 _).trans (congrArg _ (h1 x)))).trans
    ((congrArg _ ((LinearMap.congr_fun hidem _).trans (h1 x).symm)).trans (h2 _)))

end ShortProofs.TuraevViroExtended
