import Canon.Lemmas.YangBaxter.PartialTrace
import Canon.Published3.YangBaxter.KauffmanBraiding
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The charge of a Kauffman braiding

The cup and the cap of a Kauffman braiding on `V` give an automorphism `μ` of `V`, the charge,
which compares the two ways of bending a strand back.  The partial trace of an operator `X` on
`V ⊗ V` against the charge is the operator of the diagram that closes the last strand of `X`, so
it is the kink value when `X` is the crossing.  The crossing commutes with `μ ⊗ μ`, because it is
equal to itself turned by a half turn.
-/

open TensorProduct

namespace Published3

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The cap on the first two of three factors, on pure tensors. -/
theorem capLeft_tmul (π : V ⊗[K] V →ₗ[K] K) (x y z : V) :
    capLeft π ((x ⊗ₜ y) ⊗ₜ z) = π (x ⊗ₜ y) • z := rfl

/-- The cap on the last two of three factors, on pure tensors. -/
theorem capRight_tmul (π : V ⊗[K] V →ₗ[K] K) (x y z : V) :
    capRight π ((x ⊗ₜ y) ⊗ₜ z) = π (y ⊗ₜ z) • x := rfl

/-- One of the two straightenings of a bent strand gives the other. -/
theorem capLeft_eq_of_capRight {π : V ⊗[K] V →ₗ[K] K} {c : V ⊗[K] V}
    (h : ∀ v, capRight π (c ⊗ₜ v) = v) (v : V) :
    capLeft π ((TensorProduct.assoc K V V V).symm (v ⊗ₜ c)) = v := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset c
  have h1 : ∀ v, ∑ i ∈ S, π (i.2 ⊗ₜ v) • i.1 = v := fun v => by
    have h2 := h v
    rw [hS, sum_tmul, map_sum] at h2
    exact h2
  have hfin : Module.Finite K V := by
    classical
    refine ⟨⟨S.image Prod.fst, eq_top_iff.2 fun v _ => ?_⟩⟩
    rw [← h1 v]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)))
  let B : V →ₗ[K] Module.Dual K V := (TensorProduct.mk K V V).flip.compr₂ π
  have hB : Function.Injective B := (injective_iff_map_eq_zero B).2 fun v hv => by
    rw [← h1 v]
    exact Finset.sum_eq_zero fun i _ => by
      rw [show π (i.2 ⊗ₜ v) = 0 from LinearMap.congr_fun hv i.2, zero_smul]
  have hB' : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := V)).symm).1 hB
  have h2 : ∀ w, π (capLeft π ((TensorProduct.assoc K V V V).symm (v ⊗ₜ c)) ⊗ₜ w) = π (v ⊗ₜ w) :=
    fun w => by
      nth_rewrite 2 [← h1 w]
      rw [hS, tmul_sum, map_sum, map_sum, sum_tmul, map_sum, tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.assoc_symm_tmul, capLeft_tmul, ← smul_tmul', map_smul, tmul_smul, map_smul,
        smul_eq_mul, smul_eq_mul, mul_comm]
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 (fun f => ?_) |> sub_eq_zero.1
  obtain ⟨w, rfl⟩ := hB' f
  change π ((_ - v) ⊗ₜ w) = 0
  rw [sub_tmul, map_sub, h2, sub_self]

/-- The operator `v ↦ ∑ π (v ⊗ b) a` of a cap `π` and of a tensor `c = ∑ a ⊗ b`. -/
noncomputable def chargeOf (π : V ⊗[K] V →ₗ[K] K) (c : V ⊗[K] V) : V →ₗ[K] V :=
  capRight π ∘ₗ (TensorProduct.comm K V V).toLinearMap.rTensor V ∘ₗ
    (TensorProduct.assoc K V V V).symm.toLinearMap ∘ₗ (TensorProduct.mk K V (V ⊗[K] V)).flip c

/-- The operator `chargeOf π c` for a pure tensor `c`. -/
theorem chargeOf_tmul (π : V ⊗[K] V →ₗ[K] K) (a b v : V) :
    chargeOf π (a ⊗ₜ b) v = π (v ⊗ₜ b) • a := rfl

/-- The operator `chargeOf π c` is additive in `c`. -/
theorem chargeOf_add (π : V ⊗[K] V →ₗ[K] K) (c c' : V ⊗[K] V) :
    chargeOf π (c + c') = chargeOf π c + chargeOf π c' := by
  simp only [chargeOf, map_add, LinearMap.comp_add]

/-- The operator `v ↦ ∑ π (a ⊗ v) b` of a cap `π` and of a tensor `c = ∑ a ⊗ b`. -/
noncomputable def chargeOfInv (π : V ⊗[K] V →ₗ[K] K) (c : V ⊗[K] V) : V →ₗ[K] V :=
  capLeft π ∘ₗ (TensorProduct.assoc K V V V).symm.toLinearMap ∘ₗ
    (TensorProduct.comm K V V).toLinearMap.lTensor V ∘ₗ
      (TensorProduct.assoc K V V V).toLinearMap ∘ₗ TensorProduct.mk K (V ⊗[K] V) V c

/-- The operator `chargeOfInv π c` for a pure tensor `c`. -/
theorem chargeOfInv_tmul (π : V ⊗[K] V →ₗ[K] K) (a b v : V) :
    chargeOfInv π (a ⊗ₜ b) v = π (a ⊗ₜ v) • b := rfl

/-- The operator `chargeOfInv π c` is additive in `c`. -/
theorem chargeOfInv_add (π : V ⊗[K] V →ₗ[K] K) (c c' : V ⊗[K] V) :
    chargeOfInv π (c + c') = chargeOfInv π c + chargeOfInv π c' := by
  simp only [chargeOfInv, map_add, LinearMap.comp_add]

/-- The cap of a vector with `chargeOf π c v`. -/
theorem cap_chargeOf (π : V ⊗[K] V →ₗ[K] K) (c : V ⊗[K] V) (v w : V) :
    π (w ⊗ₜ chargeOf π c v) =
      π (v ⊗ₜ capLeft π ((TensorProduct.assoc K V V V).symm (w ⊗ₜ c))) := by
  induction c using TensorProduct.induction_on with
  | zero => simp [chargeOf]
  | tmul a b =>
    rw [chargeOf_tmul, TensorProduct.assoc_symm_tmul, capLeft_tmul, tmul_smul, tmul_smul,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  | add c c' hc hc' =>
    rw [chargeOf_add, LinearMap.add_apply, tmul_add, map_add, hc, hc', tmul_add, map_add, map_add,
      tmul_add, map_add]

/-- The cap of `chargeOfInv π c v` with a vector. -/
theorem cap_chargeOfInv (π : V ⊗[K] V →ₗ[K] K) (c : V ⊗[K] V) (v w : V) :
    π (chargeOfInv π c v ⊗ₜ w) = π (capRight π (c ⊗ₜ w) ⊗ₜ v) := by
  induction c using TensorProduct.induction_on with
  | zero => simp [chargeOfInv]
  | tmul a b =>
    rw [chargeOfInv_tmul, capRight_tmul, ← smul_tmul', ← smul_tmul', map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_comm]
  | add c c' hc hc' =>
    rw [chargeOfInv_add, LinearMap.add_apply, add_tmul, map_add, hc, hc', add_tmul, map_add,
      add_tmul, map_add]

/-- The trace of an operator after `chargeOf π c` is the cap of `c` with the operator on its first
factor. -/
theorem trace_comp_chargeOf [FiniteDimensional K V] (π : V ⊗[K] V →ₗ[K] K) (c : V ⊗[K] V)
    (g : Module.End K V) :
    LinearMap.trace K V (g ∘ₗ chargeOf π c) = π (g.rTensor V c) := by
  induction c using TensorProduct.induction_on with
  | zero => simp [chargeOf]
  | tmul a b =>
    have h : g ∘ₗ chargeOf π (a ⊗ₜ b) =
        (π ∘ₗ (TensorProduct.mk K V V).flip b).smulRight (g a) :=
      LinearMap.ext fun v => by
        rw [LinearMap.comp_apply, chargeOf_tmul, map_smul]
        rfl
    rw [h, LinearMap.trace_smulRight]
    rfl
  | add c c' hc hc' =>
    rw [chargeOf_add, LinearMap.comp_add, map_add, hc, hc', map_add, map_add]

/-- The partial trace of `X` against `chargeOf π c` closes the last strand of `X` by `c` and
`π`. -/
theorem partialTraceRight_chargeOf [FiniteDimensional K V] (π : V ⊗[K] V →ₗ[K] K) (c : V ⊗[K] V)
    (X : Module.End K (V ⊗[K] V)) (v : V) :
    YangBaxter.partialTraceRight K V V (X ∘ₗ (chargeOf π c).lTensor V) v =
      capRight π (X.rTensor V ((TensorProduct.assoc K V V V).symm (v ⊗ₜ c))) := by
  induction X using YangBaxter.end_tensor_induction with
  | hmap f g =>
    rw [LinearMap.lTensor, ← TensorProduct.map_comp, LinearMap.comp_id,
      YangBaxter.partialTraceRight_map, LinearMap.smul_apply, trace_comp_chargeOf]
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add c c' hc hc' =>
      rw [map_add, map_add, add_smul, hc, hc', tmul_add, map_add, map_add, map_add]
  | hadd X Y hX hY =>
    rw [LinearMap.add_comp, map_add, LinearMap.add_apply, hX, hY, LinearMap.rTensor_add,
      LinearMap.add_apply, map_add]

namespace KauffmanBraiding

variable {q r : Kˣ} (D : KauffmanBraiding K V q r)

/-- The cap is nondegenerate in its second argument. -/
theorem eq_of_cap_left {x y : V} (h : ∀ w, D.cap (w ⊗ₜ x) = D.cap (w ⊗ₜ y)) : x = y := by
  rw [← D.capRight_cup x, ← D.capRight_cup y]
  generalize D.cup = c
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [capRight_tmul, capRight_tmul, h]
  | add c c' hc hc' => rw [add_tmul, add_tmul, map_add, map_add, hc, hc']

/-- The cap is nondegenerate in its first argument. -/
theorem eq_of_cap_right {x y : V} (h : ∀ w, D.cap (x ⊗ₜ w) = D.cap (y ⊗ₜ w)) : x = y := by
  rw [← D.capLeft_cup x, ← D.capLeft_cup y]
  generalize D.cup = c
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul, capLeft_tmul, capLeft_tmul, h]
  | add c c' hc hc' => rw [tmul_add, tmul_add, map_add, map_add, map_add, map_add, hc, hc']

/-- The cap exchanges its arguments up to the charge. -/
theorem cap_tmul_charge (v w : V) :
    D.cap (w ⊗ₜ chargeOf D.cap D.cup v) = D.cap (v ⊗ₜ w) := by
  rw [cap_chargeOf, D.capLeft_cup]

/-- The cap exchanges its arguments up to the inverse charge. -/
theorem cap_chargeInv_tmul (v w : V) :
    D.cap (chargeOfInv D.cap D.cup v ⊗ₜ w) = D.cap (w ⊗ₜ v) := by
  rw [cap_chargeOfInv, D.capRight_cup]

/-- The **charge** of a Kauffman braiding: the automorphism `μ` of `V` with
`π (w ⊗ μ v) = π (v ⊗ w)`. -/
noncomputable def charge : V ≃ₗ[K] V :=
  LinearEquiv.ofLinearMap (chargeOf D.cap D.cup) (chargeOfInv D.cap D.cup)
    (LinearMap.ext fun v => D.eq_of_cap_left fun w => by
      rw [LinearMap.comp_apply, D.cap_tmul_charge, D.cap_chargeInv_tmul, LinearMap.id_apply])
    (LinearMap.ext fun v => D.eq_of_cap_right fun w => by
      rw [LinearMap.comp_apply, D.cap_chargeInv_tmul, D.cap_tmul_charge, LinearMap.id_apply])

/-- The charge exchanges the arguments of the cap. -/
theorem cap_charge (v w : V) : D.cap (w ⊗ₜ D.charge v) = D.cap (v ⊗ₜ w) :=
  D.cap_tmul_charge v w

/-- The inverse of the crossing, by the skein relation. -/
theorem crossing_symm_apply (x : V ⊗[K] V) :
    D.crossing.symm x = D.crossing x - ((q : K) - (q : K)⁻¹) • (x - D.cap x • D.cup) := by
  rw [← D.skein x, sub_sub_cancel]

/-- The cap slides across a strand, on vectors. -/
theorem cap_slide_apply (x y v : V) :
    capRight D.cap (D.crossing (x ⊗ₜ y) ⊗ₜ v) =
      capLeft D.cap ((TensorProduct.assoc K V V V).symm (x ⊗ₜ D.crossing.symm (y ⊗ₜ v))) :=
  LinearMap.congr_fun D.cap_slide ((x ⊗ₜ y) ⊗ₜ v)

/-- The cap slides across a strand that goes the other way, on vectors. -/
theorem cap_slide_symm_apply (x y v : V) :
    capRight D.cap (D.crossing.symm (x ⊗ₜ y) ⊗ₜ v) =
      capLeft D.cap ((TensorProduct.assoc K V V V).symm (x ⊗ₜ D.crossing (y ⊗ₜ v))) := by
  have h : D.crossing (y ⊗ₜ v) = D.crossing.symm (y ⊗ₜ v) +
      ((q : K) - (q : K)⁻¹) • (y ⊗ₜ v - D.cap (y ⊗ₜ v) • D.cup) := by
    rw [← D.skein, add_sub_cancel]
  rw [D.crossing_symm_apply, h, sub_tmul, map_sub, D.cap_slide_apply, tmul_add, map_add, map_add,
    ← smul_tmul', tmul_smul, map_smul, map_smul, map_smul, sub_tmul, tmul_sub, map_sub, map_sub,
    map_sub, ← smul_tmul', tmul_smul, map_smul, map_smul, map_smul, D.capRight_cup, D.capLeft_cup,
    TensorProduct.assoc_symm_tmul, capRight_tmul, capLeft_tmul, sub_eq_add_neg, ← smul_neg,
    neg_sub]

/-- The crossing turned by a half turn is the crossing. -/
theorem cap_cap_crossing (x y z w : V) :
    D.cap (capRight D.cap (D.crossing (x ⊗ₜ y) ⊗ₜ z) ⊗ₜ w) =
      D.cap (x ⊗ₜ capLeft D.cap ((TensorProduct.assoc K V V V).symm
        (y ⊗ₜ D.crossing (z ⊗ₜ w)))) := by
  rw [D.cap_slide_apply, ← D.cap_slide_symm_apply]
  generalize D.crossing.symm (y ⊗ₜ z) = c
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.assoc_symm_tmul, capLeft_tmul, capRight_tmul, ← smul_tmul', tmul_smul,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  | add c c' hc hc' =>
    rw [tmul_add, map_add, map_add, add_tmul, map_add, hc, hc', add_tmul, map_add, tmul_add,
      map_add]

/-- A tensor is determined by its contractions with the cap in the first factor. -/
theorem eq_of_capLeft {ξ ζ : V ⊗[K] V}
    (h : ∀ v, capLeft D.cap ((TensorProduct.assoc K V V V).symm (v ⊗ₜ ξ)) =
      capLeft D.cap ((TensorProduct.assoc K V V V).symm (v ⊗ₜ ζ))) : ξ = ζ := by
  let T : V ⊗[K] V →ₗ[K] V ⊗[K] V →ₗ[K] V ⊗[K] V :=
    (TensorProduct.mk K (V ⊗[K] V) (V ⊗[K] V)).compr₂
      ((capLeft D.cap ∘ₗ (TensorProduct.assoc K V V V).symm.toLinearMap).lTensor V ∘ₗ
        (TensorProduct.assoc K V V (V ⊗[K] V)).toLinearMap)
  have h1 : ∀ ξ, T D.cup ξ = ξ := fun ξ => by
    induction ξ using TensorProduct.induction_on with
    | zero => rw [map_zero]
    | tmul p s =>
      have h2 : ∀ c : V ⊗[K] V, T c (p ⊗ₜ s) = capRight D.cap (c ⊗ₜ p) ⊗ₜ s := fun c => by
        induction c using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          rw [capRight_tmul, smul_tmul]
          rfl
        | add c c' hc hc' => rw [map_add, LinearMap.add_apply, hc, hc', add_tmul, map_add, add_tmul]
      rw [h2, D.capRight_cup]
    | add ξ ζ hξ hζ => rw [map_add, hξ, hζ]
  have h3 : ∀ c, T c ξ = T c ζ := fun c => by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact congrArg (fun v => a ⊗ₜ[K] v) (h b)
    | add c c' hc hc' => rw [map_add, LinearMap.add_apply, hc, hc', LinearMap.add_apply]
  rw [← h1 ξ, h3, h1]

/-- Two nested caps exchange their arguments up to the charge. -/
theorem cap_cap_map_charge (z w : V) (ξ : V ⊗[K] V) :
    D.cap (z ⊗ₜ capLeft D.cap ((TensorProduct.assoc K V V V).symm
        (w ⊗ₜ TensorProduct.map D.charge.toLinearMap D.charge.toLinearMap ξ))) =
      D.cap (capRight D.cap (ξ ⊗ₜ z) ⊗ₜ w) := by
  induction ξ using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul, capLeft_tmul, capRight_tmul,
      tmul_smul, map_smul, ← smul_tmul', map_smul, LinearEquiv.coe_coe, D.cap_charge, D.cap_charge,
      smul_eq_mul, smul_eq_mul, mul_comm]
  | add ξ ζ hξ hζ =>
    rw [map_add, tmul_add, map_add, map_add, tmul_add, map_add, hξ, hζ, add_tmul, map_add, add_tmul,
      map_add]

/-- Two nested caps exchange their arguments up to the charge, with the charge on the second
argument. -/
theorem cap_cap_charge (x y : V) (ξ : V ⊗[K] V) :
    D.cap (capRight D.cap (ξ ⊗ₜ D.charge x) ⊗ₜ D.charge y) =
      D.cap (x ⊗ₜ capLeft D.cap ((TensorProduct.assoc K V V V).symm (y ⊗ₜ ξ))) := by
  induction ξ using TensorProduct.induction_on with
  | zero => simp
  | tmul z w =>
    rw [TensorProduct.assoc_symm_tmul, capLeft_tmul, capRight_tmul, tmul_smul, map_smul,
      ← smul_tmul', map_smul, D.cap_charge, D.cap_charge, smul_eq_mul, smul_eq_mul, mul_comm]
  | add ξ ζ hξ hζ =>
    rw [add_tmul, map_add, add_tmul, map_add, hξ, hζ, tmul_add, map_add, map_add, tmul_add, map_add]

/-- The crossing commutes with the charge on both factors. -/
theorem crossing_comp_map_charge :
    D.crossing.toLinearMap ∘ₗ TensorProduct.map D.charge.toLinearMap D.charge.toLinearMap =
      TensorProduct.map D.charge.toLinearMap D.charge.toLinearMap ∘ₗ D.crossing.toLinearMap := by
  refine TensorProduct.ext' fun x y => D.eq_of_capLeft fun w => D.eq_of_cap_left fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, D.cap_cap_map_charge,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← D.cap_cap_crossing, D.cap_cap_charge,
    D.cap_cap_crossing]

/-- The inverse of the crossing on the cup. -/
theorem crossing_symm_cup : D.crossing.symm D.cup = (r : K) • D.cup := by
  rw [LinearEquiv.symm_apply_eq, map_smul, D.crossing_cup, smul_smul, mul_inv_cancel₀ r.ne_zero,
    one_smul]

/-- Two nested caps between two tensors. -/
noncomputable def nestedCap : V ⊗[K] V →ₗ[K] V ⊗[K] V →ₗ[K] K :=
  (TensorProduct.mk K (V ⊗[K] V) (V ⊗[K] V)).compr₂
    (D.cap ∘ₗ (capLeft D.cap ∘ₗ (TensorProduct.assoc K V V V).symm.toLinearMap).lTensor V ∘ₗ
      (TensorProduct.assoc K V V (V ⊗[K] V)).toLinearMap)

/-- Two nested caps on pure tensors. -/
theorem nestedCap_tmul_left (x y : V) (ξ : V ⊗[K] V) :
    D.nestedCap (x ⊗ₜ y) ξ =
      D.cap (x ⊗ₜ capLeft D.cap ((TensorProduct.assoc K V V V).symm (y ⊗ₜ ξ))) := rfl

/-- Two nested caps, the second tensor being pure. -/
theorem nestedCap_tmul_right (ξ : V ⊗[K] V) (z w : V) :
    D.nestedCap ξ (z ⊗ₜ w) = D.cap (capRight D.cap (ξ ⊗ₜ z) ⊗ₜ w) := by
  induction ξ using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [nestedCap_tmul_left, TensorProduct.assoc_symm_tmul, capLeft_tmul, capRight_tmul, tmul_smul,
      map_smul, ← smul_tmul', map_smul, smul_eq_mul]
  | add ξ ζ hξ hζ => rw [map_add, LinearMap.add_apply, hξ, hζ, add_tmul, map_add, add_tmul, map_add]

/-- The crossing is its own transpose for two nested caps. -/
theorem nestedCap_crossing (ξ ζ : V ⊗[K] V) :
    D.nestedCap (D.crossing ξ) ζ = D.nestedCap ξ (D.crossing ζ) := by
  have h : D.nestedCap ∘ₗ D.crossing.toLinearMap =
      (LinearMap.lcomp K K D.crossing.toLinearMap) ∘ₗ D.nestedCap := by
    refine TensorProduct.ext' fun x y => TensorProduct.ext' fun z w => ?_
    exact (D.nestedCap_tmul_right _ z w).trans (D.cap_cap_crossing x y z w)
  exact LinearMap.congr_fun (LinearMap.congr_fun h ξ) ζ

/-- Two nested caps of the cup and of a tensor are the cap of the tensor. -/
theorem nestedCap_cup (ξ : V ⊗[K] V) : D.nestedCap D.cup ξ = D.cap ξ := by
  have h : D.nestedCap D.cup = D.cap := TensorProduct.ext' fun z w => by
    rw [nestedCap_tmul_right, D.capRight_cup]
  rw [h]

/-- The cap of a crossing is a kink. -/
theorem cap_crossing (x : V ⊗[K] V) : D.cap (D.crossing x) = (r : K)⁻¹ * D.cap x := by
  rw [← D.nestedCap_cup, ← D.nestedCap_crossing, D.crossing_cup, map_smul, LinearMap.smul_apply,
    D.nestedCap_cup, smul_eq_mul]

variable [FiniteDimensional K V]

/-- The trace of the charge is the value of a closed loop. -/
theorem trace_charge : LinearMap.trace K V D.charge.toLinearMap = D.cap D.cup := by
  refine (trace_comp_chargeOf D.cap D.cup LinearMap.id).trans ?_
  rw [LinearMap.rTensor_id, LinearMap.id_apply]

/-- A positive kink is the scalar `r`: the partial trace of the crossing against the charge. -/
theorem partialTraceRight_crossing :
    YangBaxter.partialTraceRight K V V
      (D.crossing.toLinearMap ∘ₗ D.charge.toLinearMap.lTensor V) = (r : K) • LinearMap.id := by
  refine LinearMap.ext fun v => (partialTraceRight_chargeOf D.cap D.cup _ v).trans ?_
  have h := LinearMap.congr_fun D.cap_slide ((TensorProduct.assoc K V V V).symm (v ⊗ₜ D.cup))
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [h, YangBaxter.lTensorAssoc, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    D.crossing_symm_cup, tmul_smul, map_smul, map_smul, D.capLeft_cup]
  rfl

/-- A negative kink is the scalar `r⁻¹`: the partial trace of the inverse crossing against the
charge. -/
theorem partialTraceRight_crossing_symm :
    YangBaxter.partialTraceRight K V V
      (D.crossing.symm.toLinearMap ∘ₗ D.charge.toLinearMap.lTensor V) =
        (r : K)⁻¹ • LinearMap.id := by
  refine LinearMap.ext fun v => (partialTraceRight_chargeOf D.cap D.cup _ v).trans ?_
  have h : ∀ c : V ⊗[K] V, capRight D.cap (D.crossing.symm.toLinearMap.rTensor V
      ((TensorProduct.assoc K V V V).symm (v ⊗ₜ c))) =
        capLeft D.cap ((TensorProduct.assoc K V V V).symm (v ⊗ₜ D.crossing c)) := fun c => by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact D.cap_slide_symm_apply v a b
    | add c c' hc hc' =>
      rw [tmul_add, map_add, map_add, map_add, hc, hc', map_add, tmul_add, map_add, map_add]
  rw [h, D.crossing_cup, tmul_smul, map_smul, map_smul, D.capLeft_cup]
  rfl

end KauffmanBraiding

end Published3
