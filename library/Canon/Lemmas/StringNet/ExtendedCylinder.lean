import Canon.StringNet.Cylinder
import Canon.TuraevViro.Extended.Projector
import Canon.Lemmas.StringNet.ExtendedCylinderUnit

/-!
# The cylinder operator of an extended surface: discs coloured by the unit object

The cylinder operator of an extended surface (`TuraevViro.cylinderOperator`) is computed
here when every embedded disc is coloured by the unit object with a half-braiding that is a
scalar at the duals of the chosen simple objects: the operator is then a state sum over the
surface without discs, with the scalars of the crossings as additional weights of the colours
of the loops.

## Main statements

* `StringNet.cylinderOperator_discLabelIncl`: the cylinder operator on the summand of
  a labelling.
* `StringNet.exists_linearEquiv_comp_cylinderOperator_unit`: for discs coloured by the
  unit object of the Drinfeld centre the cylinder operator is the state-sum operator of the
  cylinder over the surface without discs.
* `StringNet.exists_linearEquiv_comp_cylinderOperator_roots`: two choices of square
  roots of the dimensions give conjugate cylinder operators.
* `StringNet.cylinderOperator_loopSphere_unitDisc`: on the sphere with one vertex, one
  edge and two faces the cylinder operator is a scalar.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

section Project

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- The cylinder operator is the weight of the vertices times an operator that sends a vector
with the labelling `l` to the sum, over the labellings `l'` of the top edges and the labellings
`κ` of the vertical edges, of its image under the prisms and the tubes, followed by the change
of the colours to `l'`, with the weights of the vertical edges and of the boundary edges. -/
theorem exists_cylinderOperator_eq_smul (Y : F → Option (Center C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    ∃ T : extendedStateSpace k C M o base Y →ₗ[k] extendedStateSpace k C M o base Y,
      TuraevViro.cylinderOperator k M o base Y r =
        (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V • T ∧
      ∀ (l : E → SimpleClass C)
        (y : ⨂[k] f : F, (𝟙_ C ⟶
          discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))),
        T (discLabelIncl k M o base Y l y) =
          (∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
            ((∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) * ∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
              (discLabelIncl k M o base Y l' ∘ₗ
                discProject k M o base.1 Y (loopColour o (fun v => (κ v).out) fun e => (l e).out)
                  (fun e => (l' e).out) ∘ₗ
                discLoopsTensor k M o base.1 Y (fun v => (κ v).out) fun e => (l e).out)) y := by
  classical
  exact ⟨_, rfl, fun l y => DirectSum.toModule_lof (M := fun l : E → SimpleClass C =>
    ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)))
    k l y⟩

/-- The cylinder operator on the summand of a labelling. -/
theorem cylinderOperator_discLabelIncl (Y : F → Option (Center C))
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
  obtain ⟨T, hT, hTl⟩ := exists_cylinderOperator_eq_smul k M o base Y r
  rw [hT, LinearMap.smul_apply, hTl]

/-- **Discs coloured by the unit object of the Drinfeld centre can be removed.**  For an
extended surface whose embedded discs are all coloured by the unit object of the Drinfeld
centre, the state space is the state space of the surface without discs, by an isomorphism
that carries the cylinder operator to the state-sum operator of the cylinder over the surface
without discs. -/
theorem exists_linearEquiv_comp_cylinderOperator_unit (Y : F → Option (Center C))
    (hY : ∀ f, Y f = none ∨ Y f = some (𝟙_ (Center C)))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    ∃ Φ : extendedStateSpace k C M o base Y ≃ₗ[k] stateSpace k C M o base,
      Φ.toLinearMap ∘ₗ TuraevViro.cylinderOperator k M o base Y r =
        weightedCylinderSum k M o base.1 r.1 ∘ₗ Φ.toLinearMap := by
  classical
  obtain ⟨b, rfl, hb⟩ : ∃ b : F → Option (HalfBraiding (𝟙_ C)),
      Y = (fun f => unitDisc (b f)) ∧
        ∀ (f : F) (i : SimpleClass C), IsCrossScalar k (b f) ((i.out)ᘁ) 1 := by
    refine ⟨fun f => (Y f).map fun _ => (𝟙_ (Center C)).2, funext fun f => ?_, fun f i => ?_⟩
    · show Y f = unitDisc ((Y f).map fun _ => (𝟙_ (Center C)).2)
      rcases hY f with h | h <;> rw [h] <;> rfl
    · show IsCrossScalar k ((Y f).map fun _ => (𝟙_ (Center C)).2) ((i.out)ᘁ) 1
      rcases hY f with h | h <;> rw [h]
      · exact rfl
      · exact isCrossScalar_tensorUnit k _
  obtain ⟨Φ, hΦ⟩ := exists_unitDisc_linearEquiv k M o base b
  refine ⟨Φ, discLabelIncl_hom_ext k M o base _ fun l y => ?_⟩
  have hfinF : Finite F := Finite.of_surjective M.face M.face_surjective
  obtain ⟨T, hT, hTl⟩ :=
    exists_cylinderOperator_eq_smul k M o base (fun f => unitDisc (b f)) r
  have h := unitDisc_apply_discLabelIncl k M o base b (fun _ _ => 1) hb _ T hTl Φ.toLinearMap hΦ
    l y
  simp only [finprod_one, mul_one] at h
  have h3 := toModule_apply_labelIncl k M o base.1
    (fun l : E → SimpleClass C => ∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
      ((∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) * ∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
        (labelIncl k C M o base.1 l' ∘ₗ
          project k M o base.1 (loopColour o (fun v => (κ v).out) fun e => (l e).out)
            (fun e => (l' e).out) ∘ₗ
          loopsTensor k M o base.1 (fun v => (κ v).out) fun e => (l e).out))
    l (unitDiscEquiv o base.1 b (fun e => (l e).out) y)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hT, LinearMap.smul_apply, map_smul]
  refine (congrArg (fun z => (∑ᶠ i : SimpleClass C,
    PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V • z) (h.trans h3.symm)).trans ?_
  exact congrArg (weightedCylinderSum k M o base.1 r.1) (hΦ l y).symm

omit [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsSpherical C] [IsFusion k C] in
/-- An automorphism of the state space of an extended surface that multiplies the summand of
every labelling `l` by the scalar `s l`, which is not zero. -/
theorem exists_linearEquiv_discLabelIncl_smul (Y : F → Option (Center C))
    (s : (E → SimpleClass C) → k) (hs : ∀ l, s l ≠ 0) :
    ∃ S : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o base Y,
      ∀ (l : E → SimpleClass C)
        (y : ⨂[k] f : F, (𝟙_ C ⟶
          discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))),
        S (discLabelIncl k M o base Y l y) = s l • discLabelIncl k M o base Y l y := by
  classical
  obtain ⟨S, hS⟩ := DirectSum.exists_linearEquiv_lof
    (fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base Y fun e => (l e).out)
    (fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base Y fun e => (l e).out)
    (Equiv.refl _) fun l => LinearEquiv.smulOfNeZero k _ (s l) (hs l)
  exact ⟨S, fun l y => (hS l y).trans (map_smul (discLabelIncl k M o base Y l) (s l) y)⟩

/-- **The choice of the square roots is harmless.**  For two choices `r` and `r'` of square
roots of the dimensions, the cylinder operators of an extended surface are conjugate by an
automorphism of the state space that multiplies the summand of every labelling by a sign. -/
theorem exists_linearEquiv_comp_cylinderOperator_roots (Y : F → Option (Center C))
    (r r' : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    ∃ S : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o base Y,
      (∀ (l : E → SimpleClass C)
        (y : ⨂[k] f : F, (𝟙_ C ⟶
          discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))),
        S (discLabelIncl k M o base Y l y) = discLabelIncl k M o base Y l y ∨
          S (discLabelIncl k M o base Y l y) = -discLabelIncl k M o base Y l y) ∧
      S.toLinearMap ∘ₗ TuraevViro.cylinderOperator k M o base Y r =
        TuraevViro.cylinderOperator k M o base Y r' ∘ₗ S.toLinearMap := by
  classical
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype V := Fintype.ofFinite V
  have hr : ∀ i, r.1 i ^ 2 = r'.1 i ^ 2 := fun i =>
    (sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)).trans
      (sq_eq_scalarDim_of_smul_id_eq_dim k (r'.2 i)).symm
  have hr0 : ∀ i : SimpleClass C, r.1 i ≠ 0 := fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2 i)
  have hr0' : ∀ i : SimpleClass C, r'.1 i ≠ 0 := fun i =>
    ne_zero_of_sq_smul_id_eq_dim k (r'.2 i)
  have hq : ∀ i, r.1 i / r'.1 i = 1 ∨ r.1 i / r'.1 i = -1 := fun i => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hr i) with h | h
    · exact Or.inl (by rw [h, div_self (hr0' i)])
    · exact Or.inr (by rw [h, neg_div, div_self (hr0' i)])
  let s : (E → SimpleClass C) → k := fun l => ∏ e, r.1 (l e) / r'.1 (l e)
  have hs : ∀ l, s l = 1 ∨ s l = -1 := fun l => by
    refine Finset.prod_induction _ (fun c : k => c = 1 ∨ c = -1) ?_ (Or.inl rfl)
      fun e _ => hq (l e)
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  have hs0 : ∀ l, s l ≠ 0 := fun l => by
    rcases hs l with h | h <;> rw [h] <;> simp
  obtain ⟨S, hS⟩ := exists_linearEquiv_discLabelIncl_smul k M o base Y s hs0
  refine ⟨S, fun l y => ?_, discLabelIncl_hom_ext k M o base Y fun l y => ?_⟩
  · rcases hs l with h | h
    · exact Or.inl (by rw [hS, h, one_smul])
    · exact Or.inr (by rw [hS, h, neg_smul, one_smul])
  · show S (TuraevViro.cylinderOperator k M o base Y r (discLabelIncl k M o base Y l y)) =
      TuraevViro.cylinderOperator k M o base Y r' (S (discLabelIncl k M o base Y l y))
    rw [hS, map_smul, cylinderOperator_discLabelIncl,
      cylinderOperator_discLabelIncl, map_smul, smul_comm (s l)]
    congr 1
    simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, map_sum, map_smul, Finset.smul_sum, hS, smul_smul]
    refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun κ _ => ?_
    congr 1
    rw [finprod_eq_prod_of_fintype (f := fun e => r.1 (l e) * r.1 (l' e)),
      finprod_eq_prod_of_fintype (f := fun e => r'.1 (l e) * r'.1 (l' e))]
    have key : (∏ e, r.1 (l e) * r.1 (l' e)) * s l' = s l * ∏ e, r'.1 (l e) * r'.1 (l' e) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      have h2 := hr (l' e)
      have h0 := hr0' (l e)
      have h0' := hr0' (l' e)
      field_simp
      rw [h2]
    rw [mul_assoc, key, mul_left_comm]

end Project

section LoopSphere

open CombinatorialMapB

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **The cylinder operator of the sphere with discs coloured by the unit object.**  On the
sphere with one vertex, one edge and two faces, each of the two faces an ordinary 2-cell or an
embedded disc coloured by the unit object with a half-braiding that is the scalar `c f i` at
the dual of the chosen object of the class `i`, the cylinder operator is the multiplication by
the sum over the classes `i` of `c 0 i * c 1 i` times the square of the dimension of `i`,
divided by the sum of the squares of the dimensions. -/
theorem cylinderOperator_loopSphere_unitDisc
    (b : Fin 2 → Option (HalfBraiding (𝟙_ C))) (c : Fin 2 → SimpleClass C → k)
    (hc : ∀ f i, IsCrossScalar k (b f) ((i.out)ᘁ) (c f i))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase
        (fun f => unitDisc (b f)) r =
      ((∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
        ∑ᶠ i : SimpleClass C, c 0 i * c 1 i * PivotalCategoryB.scalarDim k i.out ^ 2) •
          LinearMap.id := by
  classical
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)
  have hr0 : ∀ i : SimpleClass C, r.1 i ≠ 0 := fun i hri => by
    have h := hr i
    rw [hri, zero_pow two_ne_zero] at h
    exact scalarDim_ne_zero_of_simple k ‹_› i.out h.symm
  refine discLabelIncl_hom_ext k loopSphere loopSphereOrientation loopSphereBase _ fun l y => ?_
  obtain ⟨T, hT, hTl⟩ := exists_cylinderOperator_eq_smul k loopSphere
    loopSphereOrientation loopSphereBase (fun f => unitDisc (b f)) r
  have h := apply_discLabelIncl_loopSphere_unitDisc k b c hc r.1 r.1 r.1
    (fun i => by rw [← hr, sq]) hr0 (fun i => PivotalCategoryB.scalarDim k i.out)
    (fun l l' κ => (∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) *
      ∏ᶠ e, r.1 (l e) * r.1 (l' e))
    (fun l l' κ => by rw [finprod_unique, finprod_unique]; rfl) T hTl l y
  rw [hT, LinearMap.smul_apply, h, div_self (hr0 _), mul_one, smul_smul,
    Nat.card_eq_fintype_card, Fintype.card_fin, pow_one, LinearMap.smul_apply,
    LinearMap.id_apply]
  congr 2
  exact finsum_congr fun i => by ring

end LoopSphere

end StringNet
