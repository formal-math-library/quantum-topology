/-
The modules of finite rank over `U_h(sl₂)` as weight representations of the h-adic quantum group.
-/
import Canon.Lemmas.SharedLemmasB.HadicSlTwo.Weights
import Canon.Lemmas.QuantumGroup.HadicWeightRep
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Representation

/-!
# Two notions of a representation of `U_h(sl₂)`

A module of finite rank over `U_h(sl₂)` in the sense of Habiro, `QuantumSl2.FinRep`, has the scalars
`ℚ⟦X⟧`.  A weight representation `QuantumGroup.HadicWeightRep` of the h-adic quantum group has the
scalars `ℂ⟦X⟧`.  We take the Cartan subalgebra `ℂ` of `sl₂`, with the element `1` for `H`, the root
with the value `2` at `1`, and the form in which the root has square length one, so that
`q_i = exp (X / 2)`.

Then three operators on a free module `V` of finite rank over `ℚ⟦X⟧` are the operators of `H`, `E`,
`F` of a module over `U_h(sl₂)` exactly when their extensions to `ℂ⟦X⟧` are the operators of a
weight representation.

## Main results

* `SharedLemmasB.HadicSlTwo.exists_finRep_iff`: the comparison.
-/

open PowerSeries TensorProduct QuantumGroup QuantumGroup.HadicWeightRep QuantumSl2
  QuantumSl2.CartanSeries

noncomputable section

namespace SharedLemmasB.HadicSlTwo

/-- The simple root of `sl₂`, on the Cartan subalgebra `ℂ` with the element `1` for `H`. -/
def root (_ : Unit) : Module.Dual ℂ ℂ :=
  (2 : ℂ) • LinearMap.id

/-- The form on the dual of the Cartan subalgebra of `sl₂` with `(α, α) = 1`. -/
def form : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ) :=
  LinearMap.mk₂ ℂ (fun l m => l 1 * m 1 / 4) (fun l l' m => by rw [LinearMap.add_apply]; ring)
    (fun c l m => by rw [LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring)
    (fun l m m' => by rw [LinearMap.add_apply]; ring)
    fun c l m => by rw [LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- The form on two linear forms. -/
theorem form_apply (l m : Module.Dual ℂ ℂ) : form l m = l 1 * m 1 / 4 :=
  rfl

instance isCartanForm : IsCartanForm form root where
  isSymm := ⟨fun l m => by simp [form_apply, mul_comm]⟩
  linearIndependent := linearIndependent_unique_iff.2 fun h => by
    simpa [root] using LinearMap.congr_fun h 1
  root_self_ne_zero i := by simp [form_apply, root]
  exists_coroot i := exists_coroot_of_finiteDimensional form (by simp [form_apply, root])
  cartan_nonpos i j hij := absurd (Subsingleton.elim i j) hij

variable {V : Type*} [AddCommGroup V] [Module ℚ⟦X⟧ V]

/-- The scalars are extended coefficient by coefficient. -/
theorem algebraMap_eq_map : algebraMap ℚ⟦X⟧ ℂ⟦X⟧ = map (algebraMap ℚ ℂ) :=
  rfl

/-- The terms of the exponential series over the rational and over the complex numbers. -/
theorem algebraMap_exp_term (s : ℚ) (c : ℂ) (i : ℕ) :
    algebraMap ℚ⟦X⟧ ℂ⟦X⟧ (X ^ i) *
        (algebraMap ℚ⟦X⟧ ℂ⟦X⟧ (C (s ^ i / i.factorial)) * C (c ^ i)) =
      X ^ i * C (coeff i (rescale ((s : ℂ) * c) (exp ℂ))) := by
  rw [algebraMap_eq_map, map_pow, map_X, map_C, ← map_mul, coeff_rescale, coeff_exp]
  congr 2
  simp only [map_div₀, map_pow, map_natCast, eq_ratCast, map_one, mul_pow]
  ring

/-- The action of the Cartan subalgebra through the extension of `h`. -/
def cartanAction (h : Module.End ℚ⟦X⟧ V) :
    ℂ →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] Module.End ℂ⟦X⟧ (ℂ⟦X⟧ ⊗[ℚ⟦X⟧] V) where
  toFun x := (C x : ℂ⟦X⟧) • h.baseChange ℂ⟦X⟧
  map_add' x y := by rw [map_add, add_smul]
  map_smul' c x := by rw [smul_eq_mul, map_mul, mul_smul]

/-- The action of an element of the Cartan subalgebra. -/
theorem cartanAction_apply (h : Module.End ℚ⟦X⟧ V) (x : ℂ) :
    cartanAction h x = (C x : ℂ⟦X⟧) • h.baseChange ℂ⟦X⟧ :=
  rfl

/-- The element `H` acts by the extension of `h`. -/
theorem cartanAction_one (h : Module.End ℚ⟦X⟧ V) : cartanAction h 1 = h.baseChange ℂ⟦X⟧ := by
  rw [cartanAction_apply, map_one, one_smul]

/-- The commutators of the Cartan subalgebra with an eigenvector of `h` for the commutator. -/
theorem cartanAction_commutator {h b : Module.End ℚ⟦X⟧ V} {c : ℚ}
    (hb : h * b = b * h + (C c : ℚ⟦X⟧) • b) (x : ℂ) :
    cartanAction h x * b.baseChange ℂ⟦X⟧ - b.baseChange ℂ⟦X⟧ * cartanAction h x =
      (C ((c : ℂ) * x) : ℂ⟦X⟧) • b.baseChange ℂ⟦X⟧ := by
  have e := congrArg (LinearMap.baseChange ℂ⟦X⟧) hb
  rw [LinearMap.baseChange_add, LinearMap.baseChange_mul, LinearMap.baseChange_mul,
    LinearMap.baseChange_smul, algebra_compatible_smul ℂ⟦X⟧, algebraMap_eq_map, map_C,
    eq_ratCast] at e
  refine LinearMap.ext fun w => ?_
  have ew := LinearMap.congr_fun e w
  rw [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply] at ew
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, cartanAction_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ew, smul_add,
    add_sub_cancel_left, smul_smul, ← map_mul, mul_comm]

/-- The weight vectors are the eigenvectors of `h`. -/
theorem mem_weightSpace_cartanAction {h : Module.End ℚ⟦X⟧ V} {l : Module.Dual ℂ ℂ}
    {w : ℂ⟦X⟧ ⊗[ℚ⟦X⟧] V} :
    w ∈ weightSpace (cartanAction h) l ↔ h.baseChange ℂ⟦X⟧ w = (C (l 1) : ℂ⟦X⟧) • w := by
  rw [mem_weightSpace]
  refine ⟨fun hw => by simpa [cartanAction_apply] using hw 1, fun hw x => ?_⟩
  rw [cartanAction_apply, LinearMap.smul_apply, hw, smul_smul, ← map_mul]
  congr 2
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

variable [Module.Free ℚ⟦X⟧ V] [Module.Finite ℚ⟦X⟧ V]

/-- On an eigenvector of the extension of `h` to `ℂ⟦X⟧` with a constant eigenvalue the extension of
the exponential of `h` is the exponential series of the eigenvalue. -/
theorem baseChange_expElt_apply {h : Module.End ℚ⟦X⟧ V} {w : ℂ⟦X⟧ ⊗[ℚ⟦X⟧] V} {c : ℂ}
    (hw : h.baseChange ℂ⟦X⟧ w = (C c : ℂ⟦X⟧) • w) (s : ℚ) :
    (expElt s h).baseChange ℂ⟦X⟧ w = rescale ((s : ℂ) * c) (exp ℂ) • w := by
  have hM : IsHausdorff (Ideal.span {(X : ℂ⟦X⟧)}) (ℂ⟦X⟧ ⊗[ℚ⟦X⟧] V) := by
    have := Hadic.isAdicComplete_pi (X : ℂ⟦X⟧) (M := ℂ⟦X⟧)
      (Fin (Module.finrank ℂ⟦X⟧ (ℂ⟦X⟧ ⊗[ℚ⟦X⟧] V)))
    exact (Hadic.isAdicComplete_of_linearEquiv (X : ℂ⟦X⟧)
      (Module.finBasis ℂ⟦X⟧ (ℂ⟦X⟧ ⊗[ℚ⟦X⟧] V)).equivFun.symm).toIsHausdorff
  rw [← sub_eq_zero]
  refine (Hadic.isHausdorff_span_iff (X : ℂ⟦X⟧)).1 hM _ fun n => ?_
  obtain ⟨y, hy⟩ := Hadic.hsum_spec (X : ℚ⟦X⟧)
    (fun k => (C (s ^ k / k.factorial) : ℚ⟦X⟧) • h ^ k) n
  obtain ⟨r, hr⟩ := Hadic.exists_sub_trunc_eq (rescale ((s : ℂ) * c) (exp ℂ)) n
  rw [sub_eq_iff_eq_add] at hy hr
  refine ⟨y.baseChange ℂ⟦X⟧ w - r • w, ?_⟩
  rw [expElt, hy, hr]
  let ψ : Module.End ℚ⟦X⟧ V →ₗ[ℚ⟦X⟧] ℂ⟦X⟧ ⊗[ℚ⟦X⟧] V :=
    { toFun := fun T => T.baseChange ℂ⟦X⟧ w
      map_add' := fun T T' => by rw [LinearMap.baseChange_add, LinearMap.add_apply]
      map_smul' := fun a T => by rw [LinearMap.baseChange_smul, LinearMap.smul_apply]; rfl }
  have hpow : ∀ i, ψ (h ^ i) = (C (c ^ i) : ℂ⟦X⟧) • w := fun i => by
    induction i with
    | zero => simp [ψ]
    | succ i ih =>
      change (h ^ (i + 1)).baseChange ℂ⟦X⟧ w = _
      rw [pow_succ', LinearMap.baseChange_mul, Module.End.mul_apply]
      change h.baseChange ℂ⟦X⟧ (ψ (h ^ i)) = _
      rw [ih, map_smul, hw, smul_smul, ← map_mul, pow_succ]
  change ψ _ - _ = (X : ℂ⟦X⟧) ^ n • (ψ y - r • w)
  rw [map_add, map_smul, map_sum, add_smul, Finset.sum_smul]
  have hs : ∀ i, ψ ((X : ℚ⟦X⟧) ^ i • (C (s ^ i / i.factorial) : ℚ⟦X⟧) • h ^ i) =
      ((X : ℂ⟦X⟧) ^ i * C (coeff i (rescale ((s : ℂ) * c) (exp ℂ)))) • w := fun i => by
    rw [map_smul, map_smul, hpow, algebra_compatible_smul ℂ⟦X⟧ ((X : ℚ⟦X⟧) ^ i),
      algebra_compatible_smul ℂ⟦X⟧ (C (s ^ i / i.factorial) : ℚ⟦X⟧), smul_smul, smul_smul]
    rw [mul_assoc, algebraMap_exp_term]
  have hX : algebraMap ℚ⟦X⟧ ℂ⟦X⟧ (X ^ n) = X ^ n :=
    by rw [algebraMap_eq_map, map_pow, map_X]
  rw [Finset.sum_congr rfl fun i _ => hs i, algebra_compatible_smul ℂ⟦X⟧ ((X : ℚ⟦X⟧) ^ n), hX,
    add_sub_add_right_eq_sub, mul_smul, ← smul_sub]

variable {e f h : Module.End ℚ⟦X⟧ V}

/-- The module is the sum of the eigenspaces of `h` at the integers. -/
theorem iSup_ker_sub_eq_top (t : IsTriple e f h) :
    ⨆ m : ℤ, LinearMap.ker (h - algebraMap ℚ⟦X⟧ (Module.End ℚ⟦X⟧ V) (C (m : ℚ))) = ⊤ := by
  classical
  obtain ⟨S, hS⟩ := exists_aeval_eq_zero t
  have key : ∀ S : Finset ℤ, LinearMap.ker (Polynomial.aeval h
      (∏ m ∈ S, (Polynomial.X - Polynomial.C (C (m : ℚ) : ℚ⟦X⟧)))) ≤
        ⨆ m : ℤ, LinearMap.ker (h - algebraMap ℚ⟦X⟧ (Module.End ℚ⟦X⟧ V) (C (m : ℚ))) := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      intro v hv
      rw [Finset.prod_empty, map_one, LinearMap.mem_ker, Module.End.one_apply] at hv
      rw [hv]
      exact Submodule.zero_mem _
    | insert m S hm ih =>
      rw [Finset.prod_insert hm, ← Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime]
      · refine sup_le (le_trans (le_of_eq ?_) (le_iSup _ m)) ih
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      · refine IsCoprime.prod_right fun m' hm' => Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
        rw [← map_sub]
        refine IsUnit.map C (IsUnit.mk0 _ (sub_ne_zero.2 fun he => hm ?_))
        rwa [Int.cast_injective he]
  refine top_le_iff.1 (le_trans ?_ (key S))
  rw [hS, LinearMap.ker_zero]

/-- The extended module is the sum of its weight spaces. -/
theorem iSup_weightSpace_cartanAction (t : IsTriple e f h) :
    ⨆ l, weightSpace (cartanAction h) l = ⊤ := by
  refine top_le_iff.1 fun w _ => ?_
  induction w using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
  | tmul a v =>
    have hv : v ∈ ⨆ m : ℤ, LinearMap.ker
        (h - algebraMap ℚ⟦X⟧ (Module.End ℚ⟦X⟧ V) (C (m : ℚ))) :=
      iSup_ker_sub_eq_top t ▸ Submodule.mem_top
    refine Submodule.iSup_induction _
      (motive := fun v => a ⊗ₜ[ℚ⟦X⟧] v ∈ ⨆ l, weightSpace (cartanAction h) l) hv
      (fun m v hv => Submodule.mem_iSup_of_mem ((m : ℂ) • LinearMap.id)
        (mem_weightSpace_cartanAction.2 ?_)) (by rw [tmul_zero]; exact Submodule.zero_mem _)
      fun x y hx hy => by rw [tmul_add]; exact Submodule.add_mem _ hx hy
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at hv
    rw [LinearMap.baseChange_tmul, hv, ← smul_tmul, smul_tmul', algebra_compatible_smul ℂ⟦X⟧,
      algebraMap_eq_map, map_C]
    simp

/-- An operator with given values on the weight vectors. -/
theorem exists_apply_eq_smul {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    {H : ℂ → Module.End ℂ⟦X⟧ M} (hH : ⨆ l, weightSpace H l = ⊤) (c : Module.Dual ℂ ℂ → ℂ⟦X⟧) :
    ∃ T : Module.End ℂ⟦X⟧ M, ∀ l, ∀ v ∈ weightSpace H l, T v = c l • v := by
  classical
  have hI := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace H) hH
  refine ⟨DirectSum.toModule ℂ⟦X⟧ (Module.Dual ℂ ℂ) M
    (fun l => c l • (weightSpace H l).subtype) ∘ₗ (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun l => weightSpace H l) hI).symm.toLinearMap, fun l v hv => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have e : (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun l => weightSpace H l) hI).symm v =
      DirectSum.lof ℂ⟦X⟧ _ (fun l => weightSpace H l) l ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of (fun l => weightSpace H l) l ⟨v, hv⟩).symm
  rw [e, DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply]

/-- The exponential series of one half of a complex number. -/
theorem rescale_half (c : ℂ) : rescale (((1 / 2 : ℚ) : ℂ) * c) (exp ℂ) = hadicPow (c / 2) ∧
    rescale (((-1 / 2 : ℚ) : ℂ) * c) (exp ℂ) = hadicPow (-(c / 2)) :=
  ⟨congrArg (rescale · (exp ℂ)) (by push_cast; ring),
    congrArg (rescale · (exp ℂ)) (by push_cast; ring)⟩

/-- The difference `q_i - q_i⁻¹` is the scalar `v - v⁻¹`. -/
theorem hadicPow_half_sub : (hadicPow (1 / 2) : ℂ⟦X⟧) - (hadicPow (-(1 / 2)) : ℂ⟦X⟧) =
    algebraMap ℚ⟦X⟧ ℂ⟦X⟧ vDiff := by
  ext k
  change coeff k (rescale (1 / 2 : ℂ) (exp ℂ) - rescale (-(1 / 2) : ℂ) (exp ℂ)) = _
  rw [algebraMap_eq_map, coeff_map, vDiff, coeff_mk, map_sub, coeff_rescale, coeff_rescale,
    coeff_exp]
  simp
  ring

/-- The extension of `K - K⁻¹` on a weight vector. -/
theorem vDiff_smul_commutator_apply (t : IsTriple e f h) {l : Module.Dual ℂ ℂ}
    {w : ℂ⟦X⟧ ⊗[ℚ⟦X⟧] V} (hw : w ∈ weightSpace (cartanAction h) l) :
    algebraMap ℚ⟦X⟧ ℂ⟦X⟧ vDiff • (e.baseChange ℂ⟦X⟧ (f.baseChange ℂ⟦X⟧ w) -
      f.baseChange ℂ⟦X⟧ (e.baseChange ℂ⟦X⟧ w)) =
        (hadicPow (l 1 / 2) : ℂ⟦X⟧) • w - (hadicPow (-(l 1 / 2)) : ℂ⟦X⟧) • w := by
  have key := LinearMap.congr_fun (congrArg (LinearMap.baseChange ℂ⟦X⟧) (vDiff_smul_commutator t)) w
  rw [LinearMap.baseChange_smul, LinearMap.baseChange_sub, LinearMap.baseChange_sub,
    LinearMap.baseChange_mul, LinearMap.baseChange_mul, LinearMap.sub_apply,
    baseChange_expElt_apply (mem_weightSpace_cartanAction.1 hw),
    baseChange_expElt_apply (mem_weightSpace_cartanAction.1 hw)] at key
  refine Eq.trans ?_ (key.trans ?_)
  · rw [LinearMap.smul_apply, algebra_compatible_smul ℂ⟦X⟧]
    rfl
  · rw [(rescale_half _).1, (rescale_half _).2]

/-- The constant series `2` acts as the number. -/
theorem C_two_smul {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B] (x : B) : (C 2 : ℚ⟦X⟧) • x = 2 * x := by
  rw [map_ofNat, ofNat_smul_eq_nsmul, two_nsmul, two_mul]

/-- The images of the generators under an action of `U_h(sl₂)` satisfy the relations. -/
theorem isTriple_algHom (ρ : Uh →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ V) :
    IsTriple (ρ (gen 0 .E)) (ρ (gen 0 .F)) (ρ (gen 0 .H)) where
  h_mul_e := by
    rw [← map_mul, StructureMaps.gen_H_mul_gen_E, map_add, map_mul, ← C_two_smul, map_smul]
  h_mul_f := by
    rw [← map_mul, StructureMaps.gen_H_mul_gen_F, ← C_two_smul, map_neg, neg_smul, ← sub_eq_add_neg,
      ← map_mul, ← map_smul]
    exact map_sub ρ _ _
  e_mul_f := by
    rw [← map_mul, StructureMaps.gen_E_mul_gen_F, map_add, map_mul, map_smul, map_sinhQuot]

/-- Operators that satisfy the relations of the generators give an action of `U_h(sl₂)`. -/
theorem exists_algHom (t : IsTriple e f h) : ∃ ρ : Uh →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ V,
    ρ (gen 0 .E) = e ∧ ρ (gen 0 .F) = f ∧ ρ (gen 0 .H) = h := by
  let b : Fin 1 × Generator → Module.End ℚ⟦X⟧ V := fun x => match x.2 with
    | .H => h
    | .E => e
    | .F => f
  have hb : ∀ r ∈ relations 1, TensorPower.evalSeries b r = 0 :=
    StructureMaps.evalSeries_relations_eq_zero b
      (fun _ => t.h_mul_e.trans (by rw [C_two_smul]))
      (fun _ => t.h_mul_f.trans (by rw [map_neg, neg_smul, ← sub_eq_add_neg, C_two_smul]))
      (fun _ => t.e_mul_f)
      fun i j hij => absurd (Subsingleton.elim i j) hij
  exact ⟨TensorPower.lift b hb, TensorPower.lift_gen b hb 0 .E, TensorPower.lift_gen b hb 0 .F,
    TensorPower.lift_gen b hb 0 .H⟩

section Representation

variable {V : Type} [AddCommGroup V] [Module ℚ⟦X⟧ V] [Module.Free ℚ⟦X⟧ V]
  [Module.Finite ℚ⟦X⟧ V] {e f h : Module.End ℚ⟦X⟧ V}

/-- The operators of `K_μ` on the extended module. -/
theorem exists_torus (t : IsTriple e f h) :
    ∃ K : Module.Dual ℂ ℂ → Module.End ℂ⟦X⟧ (ℂ⟦X⟧ ⊗[ℚ⟦X⟧] V),
      ∀ μ l, ∀ v ∈ weightSpace (cartanAction h) l,
        K μ v = (hadicPow (pairing form l μ) : ℂ⟦X⟧) • v := by
  choose K hK using fun μ : Module.Dual ℂ ℂ =>
    exists_apply_eq_smul (iSup_weightSpace_cartanAction t)
      fun l => (hadicPow (pairing form l μ) : ℂ⟦X⟧)
  exact ⟨K, hK⟩

/-- **The weight representation of a module over `U_h(sl₂)`**: the extension of the scalars to
`ℂ⟦X⟧`. -/
def ofTriple (t : IsTriple e f h) : HadicWeightRep ⊤ form root where
  M := ℂ⟦X⟧ ⊗[ℚ⟦X⟧] V
  H := cartanAction h
  E _ := e.baseChange ℂ⟦X⟧
  F _ := f.baseChange ℂ⟦X⟧
  K := (exists_torus t).choose
  iSup_weightSpace := iSup_weightSpace_cartanAction t
  mem_of_weightSpace_ne_bot _ _ := AddSubgroup.mem_top _
  K_apply := (exists_torus t).choose_spec
  lie_H_E x i := (cartanAction_commutator t.h_mul_e x).trans (by simp [root])
  lie_H_F x i := (cartanAction_commutator t.h_mul_f x).trans (by
    simp only [root, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, Rat.cast_neg,
      Rat.cast_ofNat, neg_mul, map_neg]
    exact neg_smul (C (2 * x)) (f.baseChange ℂ⟦X⟧))
  lie_E_F i j := by
    rw [if_pos (Subsingleton.elim i j)]
    refine ext_of_iSup_weightSpace (iSup_weightSpace_cartanAction t) fun l w hw => ?_
    have h1 : form (root i) (root i) = 1 := by simp [form_apply, root]; norm_num
    rw [h1, hadicPow_half_sub, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sub_apply,
      (exists_torus t).choose_spec _ _ w hw, (exists_torus t).choose_spec _ _ w hw]
    have h2 : pairing form l (root i) = l 1 / 2 := by
      simp only [pairing, form_apply, root, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      ring
    rw [pairing_neg_right, h2]
    exact vDiff_smul_commutator_apply t hw
  serre_E i j hij := absurd (Subsingleton.elim i j) hij
  serre_F i j hij := absurd (Subsingleton.elim i j) hij

omit [Module.Finite ℚ⟦X⟧ V] in
/-- The extension of the scalars is faithful on operators. -/
theorem baseChange_injective {T T' : Module.End ℚ⟦X⟧ V}
    (hT : ∀ w, T.baseChange ℂ⟦X⟧ w = T'.baseChange ℂ⟦X⟧ w) : T = T' := by
  have : FaithfulSMul ℚ⟦X⟧ ℂ⟦X⟧ := (faithfulSMul_iff_algebraMap_injective _ _).2
    (map_injective _ (algebraMap ℚ ℂ).injective)
  exact LinearMap.baseChangeHom_injective ℚ⟦X⟧ V ℂ⟦X⟧ (LinearMap.ext hT)

omit [Module.Finite ℚ⟦X⟧ V] in
/-- A commutation relation with the Cartan element that holds after the extension of the scalars. -/
theorem mul_eq_of_equiv {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    (θ : ℂ⟦X⟧ ⊗[ℚ⟦X⟧] V ≃ₗ[ℂ⟦X⟧] M) {b : Module.End ℚ⟦X⟧ V} {h' b' : Module.End ℂ⟦X⟧ M}
    {c : ℚ} (hH : ∀ w, θ (h.baseChange ℂ⟦X⟧ w) = h' (θ w))
    (hb : ∀ w, θ (b.baseChange ℂ⟦X⟧ w) = b' (θ w))
    (hc : ∀ v, h' (b' v) - b' (h' v) = (C (c : ℂ) : ℂ⟦X⟧) • b' v) :
    h * b = b * h + (C c : ℚ⟦X⟧) • b :=
  baseChange_injective fun w => θ.injective (by
    rw [LinearMap.baseChange_mul, LinearMap.baseChange_add, LinearMap.baseChange_mul,
      LinearMap.baseChange_smul, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
      Module.End.mul_apply, map_add, hH, hb, hb, hH, sub_eq_iff_eq_add.1 (hc (θ w)), add_comm,
      algebra_compatible_smul ℂ⟦X⟧ (C c : ℚ⟦X⟧), map_smul, hb, algebraMap_eq_map, map_C,
      eq_ratCast])

/-- The commutator of the operators `E` and `F` of a weight representation on a weight vector. -/
theorem commutator_apply (W : HadicWeightRep ⊤ form root) {l : Module.Dual ℂ ℂ} {v : W.M}
    (hv : v ∈ weightSpace W.H l) :
    algebraMap ℚ⟦X⟧ ℂ⟦X⟧ vDiff • (W.E () (W.F () v) - W.F () (W.E () v)) =
      (hadicPow (l 1 / 2) : ℂ⟦X⟧) • v - (hadicPow (-(l 1 / 2)) : ℂ⟦X⟧) • v := by
  have key := LinearMap.congr_fun (W.lie_E_F () ()) v
  have h1 : form (root ()) (root ()) = 1 := by simp [form_apply, root]; norm_num
  have h2 : pairing form l (root ()) = l 1 / 2 := by
    simp only [pairing, form_apply, root, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring
  rw [h1, hadicPow_half_sub, if_pos rfl, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.sub_apply, W.K_apply _ l v hv, W.K_apply _ l v hv, pairing_neg_right, h2] at key
  exact key

/-- Operators whose extensions are those of a weight representation satisfy the relations of the
generators of `U_h(sl₂)`. -/
theorem isTriple_of_equiv (W : HadicWeightRep ⊤ form root) (θ : ℂ⟦X⟧ ⊗[ℚ⟦X⟧] V ≃ₗ[ℂ⟦X⟧] W.M)
    (hH : ∀ w, θ (h.baseChange ℂ⟦X⟧ w) = W.H 1 (θ w))
    (hE : ∀ w, θ (e.baseChange ℂ⟦X⟧ w) = W.E () (θ w))
    (hF : ∀ w, θ (f.baseChange ℂ⟦X⟧ w) = W.F () (θ w)) : IsTriple e f h where
  h_mul_e := mul_eq_of_equiv θ hH hE fun v => by
    have key := LinearMap.congr_fun (W.lie_H_E 1 ()) v
    simpa [root] using key
  h_mul_f := mul_eq_of_equiv θ hH hF fun v => by
    have key := LinearMap.congr_fun (W.lie_H_F 1 ()) v
    simpa [root] using key
  e_mul_f := by
    have key : vDiff • (e * f - f * e) = expElt (1 / 2) h - expElt (-1 / 2) h := by
      refine baseChange_injective fun w => ?_
      have hext : (vDiff • (e * f - f * e)).baseChange ℂ⟦X⟧ ∘ₗ θ.symm.toLinearMap =
          (expElt (1 / 2) h - expElt (-1 / 2) h).baseChange ℂ⟦X⟧ ∘ₗ θ.symm.toLinearMap := by
        refine ext_of_iSup_weightSpace W.iSup_weightSpace fun l v hv => θ.injective ?_
        have hw : h.baseChange ℂ⟦X⟧ (θ.symm v) = (C (l 1) : ℂ⟦X⟧) • θ.symm v := θ.injective (by
          rw [hH, map_smul, θ.apply_symm_apply, mem_weightSpace.1 hv])
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.baseChange_smul, LinearMap.baseChange_sub, LinearMap.baseChange_sub,
          LinearMap.baseChange_mul, LinearMap.baseChange_mul, LinearMap.smul_apply,
          LinearMap.sub_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
          baseChange_expElt_apply hw, baseChange_expElt_apply hw,
          algebra_compatible_smul ℂ⟦X⟧ vDiff, map_smul, map_sub, hE, hF, hF, hE, map_sub, map_smul,
          map_smul, θ.apply_symm_apply, commutator_apply W hv, (rescale_half _).1,
          (rescale_half _).2]
      simpa using LinearMap.congr_fun hext (θ w)
    have hne : vDiff ≠ 0 := UhRibbon.vDiff_ne_zero
    rw [← sub_eq_iff_eq_add']
    refine smul_right_injective _ hne (key.trans ?_)
    beta_reduce
    rw [smul_smul, UhRibbon.vDiff_mul_cartanScale, UhRibbon.X_smul_sinhQuot]

/-- **The two notions of a representation of `U_h(sl₂)` agree**: operators `h`, `e`, `f` on a free
module of finite rank over `ℚ⟦X⟧` are those of a module over `U_h(sl₂)` exactly when their
extensions to `ℂ⟦X⟧` are those of a weight representation. -/
theorem exists_finRep_iff :
    (∃ (U : FinRep.{0}) (θ : V ≃ₗ[ℚ⟦X⟧] U), (∀ v, θ (h v) = (gen 0 .H : Uh) • θ v) ∧
      (∀ v, θ (e v) = (gen 0 .E : Uh) • θ v) ∧ ∀ v, θ (f v) = (gen 0 .F : Uh) • θ v) ↔
    ∃ (W : HadicWeightRep ⊤ form root) (θ : ℂ⟦X⟧ ⊗[ℚ⟦X⟧] V ≃ₗ[ℂ⟦X⟧] W.M),
      (∀ w, θ (h.baseChange ℂ⟦X⟧ w) = W.H 1 (θ w)) ∧
      (∀ w, θ (e.baseChange ℂ⟦X⟧ w) = W.E () (θ w)) ∧
      ∀ w, θ (f.baseChange ℂ⟦X⟧ w) = W.F () (θ w) := by
  constructor
  · rintro ⟨U, θ, hH, hE, hF⟩
    let ρ : Uh →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ V :=
      (θ.symm.conjAlgEquiv ℚ⟦X⟧).toAlgHom.comp (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ U)
    have hρ (u : Uh) (b : Module.End ℚ⟦X⟧ V) (hb : ∀ v, θ (b v) = u • θ v) : ρ u = b :=
      LinearMap.ext fun v => θ.symm_apply_eq.2 (hb v).symm
    have t : IsTriple e f h := hρ _ e hE ▸ hρ _ f hF ▸ hρ _ h hH ▸ isTriple_algHom ρ
    exact ⟨ofTriple t, LinearEquiv.refl _ _, LinearMap.congr_fun (cartanAction_one h).symm,
      fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨W, θ, hH, hE, hF⟩
    obtain ⟨ρ, hρE, hρF, hρH⟩ := exists_algHom (isTriple_of_equiv W θ hH hE hF)
    let _ : Module Uh V := Module.compHom V ρ.toRingHom
    have : IsScalarTower ℚ⟦X⟧ Uh V := ⟨fun a u v => by
      change ρ (a • u) v = a • ρ u v
      rw [map_smul, LinearMap.smul_apply]⟩
    exact ⟨⟨V⟩, LinearEquiv.refl _ _, fun v => (LinearMap.congr_fun hρH v).symm,
      fun v => (LinearMap.congr_fun hρE v).symm, fun v => (LinearMap.congr_fun hρF v).symm⟩

end Representation

end SharedLemmasB.HadicSlTwo

end
