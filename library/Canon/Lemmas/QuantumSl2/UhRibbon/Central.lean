/-
The ribbon element of `U_h(sl₂)` is central.
-/
import Canon.Lemmas.QuantumSl2.UhRibbon.Intertwine

/-!
# The ribbon element of `U_h(sl₂)` is central

For the structure maps `S` of `U_h(sl₂)` let `r = ∑ β K S(α)` be `S.ribbonElement`.  Here we show
that `r` commutes with all of `U_h`, that `S r = K⁻¹ ∑ α S(β)`, and that `S r` and
`S.ribbonElementInv` are inverse to each other.

## Main results

* `QuantumSl2.UhRibbon.commute_ribbonElement`: `r` is central.
* `QuantumSl2.UhRibbon.ribbonElementInv_mul_antipode`: `S.ribbonElementInv` is the inverse of `S r`.
-/

noncomputable section

open PowerSeries

namespace QuantumSl2.UhRibbon

open CartanSeries StructureMaps

variable {n : ℕ} (S : HopfStructure)

/-! ### The Cartan generators -/

/-- `K K⁻¹ = 1`. -/
theorem K_mul_Kinv (i : Fin n) : (K i * Kinv i : TensorPower n) = 1 := by
  rw [K_eq_expElt, Kinv_eq_expElt, neg_div, expElt_mul_neg]

/-- `K⁻¹ K = 1`. -/
theorem Kinv_mul_K (i : Fin n) : (Kinv i * K i : TensorPower n) = 1 := by
  rw [K_eq_expElt, Kinv_eq_expElt, neg_div, expElt_mul_expElt, neg_add_cancel, expElt_zero]

/-- What commutes with `H` commutes with `K` and `K⁻¹`. -/
theorem commute_K {i : Fin n} {z : TensorPower n} (h : Commute z (gen i .H)) :
    Commute z (K i) ∧ Commute z (Kinv i) := by
  rw [K_eq_expElt, Kinv_eq_expElt]
  exact ⟨commute_expElt h _, commute_expElt h _⟩

/-- The antipode exchanges `K` and `K⁻¹`. -/
theorem antipode_K :
    (S.antipode (K 0)).unop = Kinv 0 ∧ (S.antipode (Kinv 0)).unop = K 0 := by
  have e : ∀ s, (S.antipode (expElt s (gen 0 .H : Uh))).unop = expElt (-s) (gen 0 .H) := fun s => by
    rw [map_expElt, S.antipode_H, ← expElt_neg, expElt, expElt,
      ← MulOpposite.coe_opLinearEquiv_symm ℚ⟦X⟧, ← LinearEquiv.coe_coe, Hadic.map_hsum]
    exact Hadic.hsum_congr _ fun k => by simp
  rw [K_eq_expElt, Kinv_eq_expElt, e, e, ← neg_div, neg_div, neg_neg]
  exact ⟨rfl, rfl⟩

/-! ### Extension from the generators -/

/-- Two linear maps that agree on the classes of words agree. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M]
    [IsHausdorff (Ideal.span {(X : ℚ⟦X⟧)}) M] {f g : TensorPower n →ₗ[ℚ⟦X⟧] M}
    (h : ∀ w, f (TensorPower.mk n (C w)) = g (TensorPower.mk n (C w))) : f = g := by
  refine LinearMap.ext fun t => ?_
  obtain ⟨p, rfl⟩ := TensorPower.mk_surjective t
  rw [← sub_eq_zero, ← LinearMap.sub_apply]
  refine (Hadic.isHausdorff_span_iff (X : ℚ⟦X⟧)).1 inferInstance _ fun N => ?_
  obtain ⟨p', hp'⟩ := Hadic.exists_sub_trunc_eq p N
  refine ⟨(f - g) (TensorPower.mk n p'), ?_⟩
  have hx : ∀ (k : ℕ) (q : (Words n)⟦X⟧),
      TensorPower.mk n (X ^ k * q) = (X : ℚ⟦X⟧) ^ k • TensorPower.mk n q := fun k q => by
    rw [map_mul, map_pow, TensorPower.mk_X, smul_pow, one_pow, smul_one_mul]
  rw [eq_add_of_sub_eq hp', map_add, map_sum, map_add, map_sum, hx, map_smul,
    Finset.sum_eq_zero (fun i _ => by
      rw [hx, map_smul, LinearMap.sub_apply, h, sub_self, smul_zero]), add_zero]

/-- A linear map that intertwines the images of the generators under two algebra homomorphisms
intertwines the images of every element. -/
theorem intertwine {M N : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] [AddCommGroup N]
    [Module ℚ⟦X⟧ N] [IsHausdorff (Ideal.span {(X : ℚ⟦X⟧)}) N]
    (φ : TensorPower n →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ M) (ψ : TensorPower n →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ N)
    (J : M →ₗ[ℚ⟦X⟧] N) (h : ∀ i g m, J (φ (gen i g) m) = ψ (gen i g) (J m)) (t : TensorPower n)
    (m : M) : J (φ t m) = ψ t (J m) := by
  have key : ∀ w m, J (φ (TensorPower.mk n (C w)) m) = ψ (TensorPower.mk n (C w)) (J m) := by
    intro w
    induction w using FreeAlgebra.induction with
    | grade0 c =>
      intro m
      have e : TensorPower.mk n (C (algebraMap ℚ (Words n) c)) =
          algebraMap ℚ⟦X⟧ (TensorPower n) (C c) := by
        rw [TensorPower.mk_apply, ← AlgHom.commutes (RingQuot.mkAlgHom ℚ⟦X⟧ _)]
        congr 1
        rw [RingHom.algebraMap_toAlgebra', map_C]
      rw [e, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
        Module.algebraMap_end_apply, map_smul]
    | grade1 x => exact h x.1 x.2
    | mul u v hu hv =>
      intro m
      rw [map_mul, map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hu, hv]
    | add u v hu hv =>
      intro m
      rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add,
        hu, hv]
  exact LinearMap.congr_fun (linearMap_ext (f := J.comp ((LinearMap.applyₗ m).comp φ.toLinearMap))
    (g := (LinearMap.applyₗ (J m)).comp ψ.toLinearMap) fun w => key w m) t

/-- An element that commutes with the generators of `U_h` is central. -/
theorem commute_of_commute_gen {z : Uh} (h : ∀ g, Commute z (gen 0 g)) (x : Uh) : Commute z x := by
  have := intertwine (Algebra.lmul ℚ⟦X⟧ Uh) (Algebra.lmul ℚ⟦X⟧ Uh) (LinearMap.mulLeft ℚ⟦X⟧ z)
    (fun i g m => by
      rw [Subsingleton.elim i 0]
      show z * (gen 0 g * m) = gen 0 g * (z * m)
      rw [← mul_assoc, (h g).eq, mul_assoc]) x 1
  simp only [LinearMap.mulLeft_apply, mul_one] at this
  have h' : z * (x * 1) = x * z := this
  rwa [mul_one] at h'

/-! ### The bimodule action -/

/-- The left factor acts on the left. -/
theorem bimod_gen_left (g : Generator) (y : Uh) : S.bimod (gen 0 g) y = gen 0 g * y := by
  rw [S.bimod_left]; rfl

/-- The right factor acts on the right through the antipode. -/
theorem bimod_gen_right (g : Generator) (y : Uh) :
    S.bimod (gen 1 g) y = y * (S.antipode (gen 0 g)).unop := by
  rw [S.bimod_right]; rfl

/-- The powers of left multiplication, summed, are multiplication by the exponential. -/
theorem expElt_apply (s : ℚ) (L : Module.End ℚ⟦X⟧ Uh) (y : Uh) :
    expElt s L y =
      Hadic.hsum (X : ℚ⟦X⟧) fun k => (C (s ^ k / k.factorial) : ℚ⟦X⟧) • (L ^ k) y := by
  exact Hadic.map_hsum (X : ℚ⟦X⟧) (LinearMap.applyₗ (R := ℚ⟦X⟧) y) _

/-- `K` in either factor of the bimodule action. -/
theorem bimod_K (y : Uh) :
    S.bimod (K 0) y = K 0 * y ∧ S.bimod (K 1) y = y * Kinv 0 ∧
      S.bimod (Kinv 0) y = Kinv 0 * y ∧ S.bimod (Kinv 1) y = y * K 0 := by
  have e0 : ∀ s, S.bimod (expElt s (gen 0 .H)) y = expElt s (gen 0 .H : Uh) * y := fun s => by
    rw [map_expElt (B' := Module.End ℚ⟦X⟧ Uh) S.bimod s, S.bimod_left, expElt_apply, expElt,
      Hadic.hsum_mul]
    exact Hadic.hsum_congr _ fun k => by
      rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, smul_mul_assoc]
  have e1 : ∀ s, S.bimod (expElt s (gen 1 .H)) y = y * expElt (-s) (gen 0 .H : Uh) := fun s => by
    rw [map_expElt (B' := Module.End ℚ⟦X⟧ Uh) S.bimod s, S.bimod_right, S.antipode_H,
      MulOpposite.unop_op, expElt_apply, ← expElt_neg,
      expElt, Hadic.mul_hsum]
    exact Hadic.hsum_congr _ fun k => by
      rw [LinearMap.pow_mulRight, LinearMap.mulRight_apply, mul_smul_comm]
  simp only [K_eq_expElt, Kinv_eq_expElt, e0, e1]
  norm_num [neg_div]

/-- Two factors of the completed tensor square differ. -/
theorem zero_ne_one : (0 : Fin 2) ≠ 1 := by decide

/-- Multiplication by a central element commutes with the bimodule action. -/
theorem bimod_mul_central {z : Uh} (hz : ∀ x, Commute z x) (t : TensorPower 2) (y : Uh) :
    S.bimod t (z * y) = z * S.bimod t y :=
  (intertwine S.bimod S.bimod (LinearMap.mulLeft ℚ⟦X⟧ z) (fun i g m => by
    fin_cases i
    · show z * S.bimod (gen 0 g) m = S.bimod (gen 0 g) (z * m)
      rw [bimod_gen_left, bimod_gen_left, ← mul_assoc, (hz _).eq, mul_assoc]
    · show z * S.bimod (gen 1 g) m = S.bimod (gen 1 g) (z * m)
      rw [bimod_gen_right, bimod_gen_right, mul_assoc]) t y).symm

/-! ### The ribbon element -/

/-- `∑ β y S(α)` as an operator, and its intertwining: a relation `x R = R x'` between elements
of the tensor square gives `x • r = R (x' • K)`. -/
theorem bimod_ribbonElement {x x' : TensorPower 2} (h : x * rMatrix 1 0 = rMatrix 1 0 * x') :
    S.bimod x S.ribbonElement = S.bimod (rMatrix 1 0) (S.bimod x' (K 0)) := by
  rw [HopfStructure.ribbonElement, ← Module.End.mul_apply, ← map_mul, h, map_mul,
    Module.End.mul_apply]

/-- `r` commutes with `H`. -/
theorem commute_ribbonElement_H : Commute S.ribbonElement (gen 0 .H) := by
  have h := bimod_ribbonElement S (commute_rMatrix_H (n := 2) zero_ne_one.symm).eq
  simp only [map_add, LinearMap.add_apply, bimod_gen_left, bimod_gen_right, S.antipode_H,
    MulOpposite.unop_op, mul_neg_t] at h
  rw [← map_add, ((commute_K (Commute.refl (gen 0 .H : Uh))).1).eq, neg_add_cancel, map_zero,
    neg_add_eq_zero] at h
  exact h

/-- `r` commutes with `E`. -/
theorem commute_ribbonElement_E : Commute S.ribbonElement (gen 0 .E) := by
  have cK := commute_K (commute_ribbonElement_H S)
  have h := bimod_ribbonElement S (rMatrix_intertwine_E (n := 2) zero_ne_one.symm)
  simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, bimod_gen_left,
    bimod_gen_right, (bimod_K S _).1, (bimod_K S _).2.1, S.antipode_E, MulOpposite.unop_op,
    mul_neg_t] at h
  have e : -(K 0 * (Kinv 0 * gen 0 .E)) + gen 0 .E * K 0 * Kinv 0 = (0 : Uh) := by
    rw [← mul_assoc, K_mul_Kinv, one_mul, mul_assoc, K_mul_Kinv, mul_one, neg_add_cancel]
  rw [← map_add, e, map_zero, ← mul_assoc S.ribbonElement, ← mul_assoc (K 0), ← mul_assoc (K 0),
    ← cK.1.eq, mul_assoc S.ribbonElement (K 0), K_mul_Kinv, mul_one, add_neg_eq_zero] at h
  exact h.symm

/-- `r` commutes with `F`. -/
theorem commute_ribbonElement_F : Commute S.ribbonElement (gen 0 .F) := by
  have cK := commute_K (commute_ribbonElement_H S)
  have h := bimod_ribbonElement S (rMatrix_intertwine_F (n := 2) zero_ne_one.symm)
  simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, bimod_gen_left,
    bimod_gen_right, (bimod_K S _).2.2.1, (bimod_K S _).2.2.2, S.antipode_F, MulOpposite.unop_op,
    mul_neg_t] at h
  have e : gen 0 .F * K 0 + -(Kinv 0 * (K 0 * (gen 0 .F * K 0))) = (0 : Uh) := by
    rw [← mul_assoc, Kinv_mul_K, one_mul, add_neg_cancel]
  rw [← map_add, e, map_zero, neg_add_eq_zero, ← mul_assoc] at h
  have h' := congrArg (· * Kinv 0) h
  simp only [mul_assoc, K_mul_Kinv, mul_one] at h'
  exact h'

/-- The ribbon element is central. -/
theorem commute_ribbonElement (x : Uh) : Commute S.ribbonElement x :=
  commute_of_commute_gen (fun g => by
    cases g
    · exact commute_ribbonElement_H S
    · exact commute_ribbonElement_E S
    · exact commute_ribbonElement_F S) x

/-! ### The image under the antipode -/

/-- The square of the antipode is conjugation by `K⁻¹` on the generators. -/
theorem antipode_antipode_gen (g : Generator) :
    (S.antipode (S.antipode (gen 0 g)).unop).unop = Kinv 0 * gen 0 g * K 0 := by
  cases g
  · rw [S.antipode_H, MulOpposite.unop_op, map_neg, S.antipode_H, MulOpposite.unop_neg,
      MulOpposite.unop_op, neg_neg, mul_assoc, ← ((commute_K (Commute.refl _)).1).eq.symm,
      ← mul_assoc, Kinv_mul_K, one_mul]
  · rw [S.antipode_E, MulOpposite.unop_op, map_neg, map_mul, MulOpposite.unop_neg,
      MulOpposite.unop_mul, (antipode_K S).2, S.antipode_E, MulOpposite.unop_op, neg_mul_t, neg_neg]
  · rw [S.antipode_F, MulOpposite.unop_op, map_neg, map_mul, MulOpposite.unop_neg,
      MulOpposite.unop_mul, (antipode_K S).1, S.antipode_F, MulOpposite.unop_op, mul_neg_t, neg_neg,
      mul_assoc]

/-- The exchange of the two factors of the tensor square. -/
def swapHom : TensorPower 2 →ₐ[ℚ⟦X⟧] TensorPower 2 :=
  TensorPower.lift (fun x => gen (Equiv.swap 0 1 x.1) x.2) (evalSeries_relations_eq_zero _
    (fun _ => gen_H_mul_gen_E _) (fun _ => gen_H_mul_gen_F _) (fun _ => gen_E_mul_gen_F _)
    fun _ _ h _ _ => commute_gen ((Equiv.injective _).ne h) _ _)

/-- The exchange on a generator. -/
theorem swapHom_gen (i : Fin 2) (g : Generator) :
    swapHom (gen i g) = gen (Equiv.swap 0 1 i) g :=
  TensorPower.lift_gen _ _ _ _

/-- The exchange sends `R₀₁` to `R₁₀`. -/
theorem swapHom_rMatrix : swapHom (rMatrix 0 1) = rMatrix 1 0 := by
  rw [rMatrix_eq, rMatrix_eq, map_mul, map_expElt, map_mul, swapHom_gen, swapHom_gen, theta, theta,
    ← AlgHom.toLinearMap_apply, Hadic.map_hsum, Equiv.swap_apply_left, Equiv.swap_apply_right]
  congr 1
  refine Hadic.hsum_congr _ fun m => ?_
  rw [AlgHom.toLinearMap_apply, map_smul, map_mul, map_pow, map_pow, swapHom_gen, swapHom_gen,
    Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- `y ↦ K S(y)`. -/
def twistMap : Uh →ₗ[ℚ⟦X⟧] Uh :=
  (LinearMap.mulLeft ℚ⟦X⟧ (K 0)).comp
    ((MulOpposite.opLinearEquiv ℚ⟦X⟧).symm.toLinearMap.comp S.antipode.toLinearMap)

/-- `K S` carries the action of the exchanged tensor to the action. -/
theorem twistMap_bimod (t : TensorPower 2) (y : Uh) :
    twistMap S (S.bimod (swapHom t) y) = S.bimod t (twistMap S y) :=
  intertwine (S.bimod.comp swapHom) S.bimod (twistMap S) (fun i g m => by
    fin_cases i
    · show K 0 * (S.antipode (S.bimod (swapHom (gen 0 g)) m)).unop =
        S.bimod (gen 0 g) (K 0 * (S.antipode m).unop)
      rw [swapHom_gen, Equiv.swap_apply_left, bimod_gen_right, bimod_gen_left, map_mul,
        MulOpposite.unop_mul, antipode_antipode_gen]
      simp only [← mul_assoc, K_mul_Kinv, one_mul]
    · show K 0 * (S.antipode (S.bimod (swapHom (gen 1 g)) m)).unop =
        S.bimod (gen 1 g) (K 0 * (S.antipode m).unop)
      rw [swapHom_gen, Equiv.swap_apply_right, bimod_gen_left, bimod_gen_right, map_mul,
        MulOpposite.unop_mul, mul_assoc]) t y

/-- `K S(r) = ∑ α S(β)`. -/
theorem K_mul_antipode_ribbonElement :
    K 0 * (S.antipode S.ribbonElement).unop = S.bimod (rMatrix 0 1) 1 := by
  have h := twistMap_bimod S (rMatrix 0 1) (K 0)
  rw [swapHom_rMatrix] at h
  simp only [twistMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe,
    MulOpposite.coe_opLinearEquiv_symm, LinearMap.mulLeft_apply, (antipode_K S).1,
    K_mul_Kinv] at h
  exact h

/-- The image of the ribbon element under the antipode is central. -/
theorem commute_antipode_ribbonElement (x : Uh) :
    Commute (S.antipode S.ribbonElement).unop x := by
  set z := (S.antipode S.ribbonElement).unop
  have h : ∀ y, Commute z (S.antipode y).unop := fun y =>
    ((commute_ribbonElement S y).map S.antipode).unop
  have hH : Commute z (gen 0 .H : Uh) := by
    have := h (gen 0 .H)
    rw [S.antipode_H, MulOpposite.unop_op] at this
    simpa only [neg_neg] using this.neg_right
  refine commute_of_commute_gen (fun g => ?_) x
  cases g
  · exact hH
  · have := h (gen 0 .E)
    rw [S.antipode_E, MulOpposite.unop_op] at this
    have h1 := (commute_K hH).1.mul_right this.neg_right
    rwa [neg_neg, ← mul_assoc, K_mul_Kinv, one_mul] at h1
  · have := h (gen 0 .F)
    rw [S.antipode_F, MulOpposite.unop_op] at this
    have h1 := this.neg_right.mul_right (commute_K hH).2
    rwa [neg_neg, mul_assoc, K_mul_Kinv, mul_one] at h1

/-- `∑ α S(β)` times the inverse `R⁻¹` gives `1`: `S.ribbonElementInv` is the inverse of `S r`. -/
theorem ribbonElementInv_mul_antipode :
    S.ribbonElementInv * (S.antipode S.ribbonElement).unop = 1 := by
  set z := (S.antipode S.ribbonElement).unop
  have hz := commute_antipode_ribbonElement S
  rw [← (hz _).eq, HopfStructure.ribbonElementInv, ← bimod_mul_central S hz, (hz _).eq,
    K_mul_antipode_ribbonElement, ← Module.End.mul_apply, ← map_mul,
    rMatrixInv_mul_rMatrix zero_ne_one, show S.bimod 1 = 1 from map_one _, Module.End.one_apply]

/-- The inverse ribbon element is central. -/
theorem commute_ribbonElementInv (x : Uh) : Commute S.ribbonElementInv x := by
  set z := (S.antipode S.ribbonElement).unop
  have h1 := ribbonElementInv_mul_antipode S
  have hz := commute_antipode_ribbonElement S
  have h2 : z * S.ribbonElementInv = 1 := (hz _).eq.trans h1
  calc S.ribbonElementInv * x = S.ribbonElementInv * x * (z * S.ribbonElementInv) := by
        rw [h2, mul_one]
    _ = S.ribbonElementInv * (z * x) * S.ribbonElementInv := by
        rw [show z * x = x * z from (hz x).eq]; simp only [mul_assoc]
    _ = x * S.ribbonElementInv := by rw [← mul_assoc _ z, h1, one_mul]

end QuantumSl2.UhRibbon

end
