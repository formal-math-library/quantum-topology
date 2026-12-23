import Canon.Hopf.QuasiBialgebra

/-!
# Invariant endomorphisms of a quasi-Hopf algebra

Let `Q` be a quasi-bialgebra on `H` with an antipode `(S, α, β)`. The algebra `H` acts on its
`k`-linear endomorphisms by `h • f = ∑ h₁ * f (S h₂ * ·)`; this is the tensor product of the
regular representation with its dual. The invariant endomorphisms are exactly the maps
`y ↦ β * y * a` with `a` in `H`, and `a` is determined by the map
(`StandardForms.QuasiHopfIntegrals.conjTwo_comul_mulBetween`,
`StandardForms.QuasiHopfIntegrals.exists_mulBetween_eq`,
`StandardForms.QuasiHopfIntegrals.mulBetween_injective`).
-/

open TensorProduct

namespace StandardForms.QuasiHopfIntegrals

open Hopf

universe u v

set_option maxSynthPendingDepth 2

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

attribute [-simp] Algebra.coe_lmul_eq_mul

/-- The linear map sending `a ⊗ b` to `f ↦ L a * f * L (S b)`, with `L` left
multiplication. -/
noncomputable def conjTwo (S : H →ₗ[k] H) :
    H ⊗[k] H →ₗ[k] Module.End k (Module.End k H) :=
  LinearMap.mul' k (Module.End k (Module.End k H)) ∘ₗ TensorProduct.map
    (LinearMap.mul k (Module.End k H) ∘ₗ (Algebra.lmul k H).toLinearMap)
    ((LinearMap.mul k (Module.End k H)).flip ∘ₗ (Algebra.lmul k H).toLinearMap ∘ₗ S)

/-- The value of `conjTwo` on a pure tensor. -/
theorem conjTwo_tmul (S : H →ₗ[k] H) (a b : H) (f : Module.End k H) :
    conjTwo S (a ⊗ₜ[k] b) f = Algebra.lmul k H a * f * Algebra.lmul k H (S b) := by
  simp [conjTwo, mul_assoc]

/-- The map `conjTwo` is multiplicative. -/
theorem conjTwo_mul {S : H →ₗ[k] H} (hS : ∀ a b : H, S (a * b) = S b * S a) (z w : H ⊗[k] H)
    (f : Module.End k H) : conjTwo S (z * w) f = conjTwo S z (conjTwo S w f) := by
  induction z with
  | zero => simp
  | tmul a b =>
    induction w with
    | zero => simp
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, conjTwo_tmul, hS, map_mul, mul_assoc]
    | add w w' hw hw' => simp only [mul_add, map_add, LinearMap.add_apply, hw, hw']
  | add z z' hz hz' => simp only [add_mul, map_add, LinearMap.add_apply, hz, hz']

/-- The linear map `a ↦ (y ↦ x * y * a)`. -/
noncomputable def mulBetween (x : H) : H →ₗ[k] Module.End k H :=
  LinearMap.mul k (Module.End k H) (Algebra.lmul k H x) ∘ₗ (LinearMap.mul k H).flip

/-- The value of `mulBetween`. -/
@[simp]
theorem mulBetween_apply (x a y : H) : mulBetween (k := k) x a y = x * (y * a) := by
  simp [mulBetween, Algebra.coe_lmul_eq_mul]

/-- For a fixed endomorphism `f`, the linear map sending `(a ⊗ b) ⊗ c` to
`L a * f * L (S b * α * c)`. -/
noncomputable def endContract (S : H →ₗ[k] H) (α : H) (f : Module.End k H) :
    (H ⊗[k] H) ⊗[k] H →ₗ[k] Module.End k H :=
  LinearMap.mul' k (Module.End k H) ∘ₗ TensorProduct.map (LinearMap.applyₗ f ∘ₗ conjTwo S)
    ((Algebra.lmul k H).toLinearMap ∘ₗ LinearMap.mulLeft k α)

/-- The value of `endContract` on `w ⊗ c`. -/
theorem endContract_tmul (S : H →ₗ[k] H) (α : H) (f : Module.End k H) (w : H ⊗[k] H) (c : H) :
    endContract S α f (w ⊗ₜ[k] c) = conjTwo S w f * Algebra.lmul k H (α * c) := by
  simp [endContract]

/-- For a fixed endomorphism `f`, the linear map sending `((a ⊗ b) ⊗ c) ⊗ d` to
`L a * f * L (S b * α * c * β * S d)`. -/
noncomputable def endContractTwo (S : H →ₗ[k] H) (α β : H) (f : Module.End k H) :
    ((H ⊗[k] H) ⊗[k] H) ⊗[k] H →ₗ[k] Module.End k H :=
  LinearMap.mul' k (Module.End k H) ∘ₗ TensorProduct.map (endContract S α f)
    ((Algebra.lmul k H).toLinearMap ∘ₗ LinearMap.mulLeft k β ∘ₗ S)

/-- The value of `endContractTwo` on `Z ⊗ d`. -/
theorem endContractTwo_tmul (S : H →ₗ[k] H) (α β : H) (f : Module.End k H)
    (Z : (H ⊗[k] H) ⊗[k] H) (d : H) :
    endContractTwo S α β f (Z ⊗ₜ[k] d) =
      endContract S α f Z * Algebra.lmul k H (β * S d) := by
  simp [endContractTwo]

variable (Q : QuasiBialgebra k H) {S : H →ₗ[k] H} {α β : H} {f : Module.End k H}

/-- The maps `y ↦ β * y * a` are invariant. -/
theorem conjTwo_comul_mulBetween
    (hβ : ∀ a : H, mulInsertTwo LinearMap.id β S (Q.comul a) = Q.counit a • β) (h a : H) :
    conjTwo S (Q.comul h) (mulBetween β a) = Q.counit h • mulBetween β a := by
  have key : ∀ (z : H ⊗[k] H) (y : H),
      conjTwo S z (mulBetween β a) y = mulInsertTwo LinearMap.id β S z * y * a := by
    intro z y
    induction z with
    | zero => simp
    | tmul s t => simp [conjTwo_tmul, Algebra.coe_lmul_eq_mul, mul_assoc]
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, add_mul, hz, hz']
  ext y
  rw [key, hβ, LinearMap.smul_apply, mulBetween_apply, smul_mul_assoc, smul_mul_assoc, mul_assoc]

/-- An element `a` is determined by the map `y ↦ β * y * a`. -/
theorem mulBetween_injective (hmid : mulInsertThree LinearMap.id β S α LinearMap.id
    Q.associator.val = 1) : Function.Injective (mulBetween (k := k) β) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have key : ∀ z : (H ⊗[k] H) ⊗[k] H,
      mulInsertThree LinearMap.id β S α LinearMap.id z * a = 0 := by
    intro z
    induction z with
    | zero => simp
    | tmul w c =>
      induction w with
      | zero => simp
      | tmul s t =>
        have := LinearMap.congr_fun ha (S t * (α * c))
        simp only [mulBetween_apply, LinearMap.zero_apply, mul_assoc] at this
        simp [mul_assoc, this]
      | add w w' hw hw' => simp only [add_tmul, map_add, add_mul, hw, hw', add_zero]
    | add z z' hz hz' => simp only [map_add, add_mul, hz, hz', add_zero]
  simpa [hmid] using key Q.associator.val

/-- In `a ⊗ b ⊗ c ↦ L a * f * L (S b * α * c)`, left multiplication by `Δ` applied to the
second leg of `x` is left multiplication by the value of `ε` on that leg. -/
theorem endContract_comulLast_mul (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hα : ∀ a : H, mulInsertTwo S α LinearMap.id (Q.comul a) = Q.counit a • α) (x : H ⊗[k] H)
    (Z : (H ⊗[k] H) ⊗[k] H) :
    endContract S α f (comulLast H Q.comul x * Z) =
      Algebra.lmul k H (Algebra.TensorProduct.rid k k H
        (Algebra.TensorProduct.map (AlgHom.id k H) Q.counit x)) * endContract S α f Z := by
  have key : ∀ (p : H) (w : H ⊗[k] H) (a b c : H),
      endContract S α f ((Algebra.TensorProduct.assoc k k k H H H).symm (p ⊗ₜ[k] w) *
          ((a ⊗ₜ[k] b) ⊗ₜ[k] c)) =
        Algebra.lmul k H p * (Algebra.lmul k H a * f *
          Algebra.lmul k H (S b * mulInsertTwo S α LinearMap.id w * c)) := by
    intro p w a b c
    induction w with
    | zero => simp
    | tmul s t =>
      simp [endContract_tmul, conjTwo_tmul, Algebra.TensorProduct.tmul_mul_tmul, hS, map_mul, mul_assoc]
    | add w w' hw hw' => simp only [tmul_add, map_add, add_mul, mul_add, hw, hw']
  induction x with
  | zero => simp
  | tmul p q =>
    induction Z with
    | zero => simp
    | tmul w c =>
      induction w with
      | zero => simp
      | tmul a b =>
        rw [comulLast_tmul, key, hα]
        simp [endContract_tmul, conjTwo_tmul, map_mul, mul_assoc]
      | add w w' hw hw' => simp only [add_tmul, mul_add, map_add, hw, hw']
    | add Z Z' hZ hZ' => simp only [mul_add, map_add, hZ, hZ']
  | add x x' hx hx' => simp only [map_add, add_mul, hx, hx']

/-- For an invariant `f`, in `a ⊗ b ⊗ c ↦ L a * f * L (S b * α * c)`, right multiplication by
`Δ` applied to the first leg of `x` is right multiplication by the value of `ε` on that
leg. -/
theorem endContract_mul_map_comul (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hf : ∀ h : H, conjTwo S (Q.comul h) f = Q.counit h • f) (x : H ⊗[k] H)
    (Z : (H ⊗[k] H) ⊗[k] H) :
    endContract S α f (Z * Algebra.TensorProduct.map Q.comul (AlgHom.id k H) x) =
      endContract S α f Z * Algebra.lmul k H (Algebra.TensorProduct.lid k H
        (Algebra.TensorProduct.map Q.counit (AlgHom.id k H) x)) := by
  induction x with
  | zero => simp
  | tmul p q =>
    induction Z with
    | zero => simp
    | tmul w c =>
      simp [endContract_tmul, conjTwo_mul hS, hf, map_mul, mul_assoc]
    | add Z Z' hZ hZ' => simp only [add_mul, map_add, hZ, hZ']
  | add x x' hx hx' => simp only [map_add, mul_add, hx, hx']

/-- For an invariant `f`, in `a ⊗ b ⊗ c ⊗ d ↦ L a * f * L (S b * α * c * β * S d)`, right
multiplication by `Δ` applied to the first leg of `t` is right multiplication by `1 ⊗ 1 ⊗ t'`,
with `t'` the result of applying `ε` to the first leg of `t`. -/
theorem endContractTwo_mul_coface_one (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hf : ∀ h : H, conjTwo S (Q.comul h) f = Q.counit h • f)
    (t : (H ⊗[k] H) ⊗[k] H) (W : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) :
    endContractTwo S α β f (W * Algebra.TensorProduct.map
        (Algebra.TensorProduct.map Q.comul (AlgHom.id k H)) (AlgHom.id k H) t) =
      endContractTwo S α β f (W * inclLast (H ⊗[k] H) (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.lid k H).toAlgHom.comp
          (Algebra.TensorProduct.map Q.counit (AlgHom.id k H))) (AlgHom.id k H) t)) := by
  induction W with
  | zero => simp
  | tmul W d =>
    induction t with
    | zero => simp
    | tmul Y r =>
      induction Y with
      | zero => simp
      | tmul p q =>
        induction W with
        | zero => simp
        | tmul A c =>
          simp [inclLast_apply, endContractTwo_tmul, endContract_tmul, conjTwo_mul hS, hf,
            Algebra.TensorProduct.tmul_mul_tmul, map_mul, mul_assoc]
        | add W W' hW hW' => simp only [add_tmul, add_mul, map_add, hW, hW']
      | add Y Y' hY hY' => simp only [add_tmul, map_add, mul_add, hY, hY']
    | add t t' ht ht' => simp only [map_add, mul_add, ht, ht']
  | add W W' hW hW' => simp only [add_mul, map_add, hW, hW']

/-- In `a ⊗ b ⊗ c ⊗ d ↦ L a * f * L (S b * α * c * β * S d)`, right multiplication by `Δ`
applied to the last leg of `t` is right multiplication by `t' ⊗ 1 ⊗ 1`, with `t'` the result
of applying `ε` to the last leg of `t`. -/
theorem endContractTwo_mul_coface_three (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hβ : ∀ a : H, mulInsertTwo LinearMap.id β S (Q.comul a) = Q.counit a • β)
    (t : (H ⊗[k] H) ⊗[k] H) (W : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) :
    endContractTwo S α β f (W * comulLast (H ⊗[k] H) Q.comul t) =
      endContractTwo S α β f (W *
        (Algebra.TensorProduct.includeLeft : (H ⊗[k] H) ⊗[k] H →ₐ[k]
          ((H ⊗[k] H) ⊗[k] H) ⊗[k] H)
          ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H)
            (((Algebra.TensorProduct.rid k k (H ⊗[k] H)).toAlgHom.comp
              (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) Q.counit)) t))) := by
  have key : ∀ (P A w : H ⊗[k] H) (c d : H),
      endContractTwo S α β f (((A ⊗ₜ[k] c) ⊗ₜ[k] d) *
          (Algebra.TensorProduct.assoc k k k (H ⊗[k] H) H H).symm (P ⊗ₜ[k] w)) =
        conjTwo S (A * P) f *
          Algebra.lmul k H (α * c * mulInsertTwo LinearMap.id β S w * S d) := by
    intro P A w c d
    induction w with
    | zero => simp
    | tmul s t =>
      simp [endContractTwo_tmul, endContract_tmul, Algebra.TensorProduct.tmul_mul_tmul, hS,
        map_mul, mul_assoc]
    | add w w' hw hw' => simp only [tmul_add, map_add, add_mul, mul_add, hw, hw']
  induction W with
  | zero => simp
  | tmul W d =>
    induction W with
    | zero => simp
    | tmul A c =>
      induction t with
      | zero => simp
      | tmul P r =>
        rw [comulLast_tmul, key, hβ]
        simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.map_tmul,
          AlgHom.coe_id, id_eq, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.tmul_mul_tmul, endContractTwo_tmul, endContract_tmul, mul_one]
        simp [map_mul, mul_assoc]
      | add t t' ht ht' => simp only [map_add, mul_add, ht, ht']
    | add W W' hW hW' => simp only [add_tmul, add_mul, map_add, hW, hW']
  | add W W' hW hW' => simp only [add_mul, map_add, hW, hW']

/-- In `a ⊗ b ⊗ c ↦ L a * f * L (S b * α * c)`, left multiplication by `a ⊗ 1 ⊗ 1` is left
multiplication by `L a`. -/
theorem endContract_tmul_one_mul (hS : ∀ a b : H, S (a * b) = S b * S a) (hS₁ : S 1 = 1) (a : H)
    (Z : (H ⊗[k] H) ⊗[k] H) :
    endContract S α f (((a ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) * Z) =
      Algebra.lmul k H a * endContract S α f Z := by
  induction Z with
  | zero => simp
  | tmul w c =>
    simp [endContract_tmul, conjTwo_mul hS, conjTwo_tmul, hS₁,
      Algebra.TensorProduct.tmul_mul_tmul, map_mul, mul_assoc]
  | add Z Z' hZ hZ' => simp only [mul_add, map_add, hZ, hZ']

/-- In `a ⊗ b ⊗ c ⊗ d ↦ L a * f * L (S b * α * c * β * S d)`, left multiplication by `Δ`
applied to the second leg of `t` is left multiplication by `t' ⊗ 1 ⊗ 1 ⊗ t''`, with `t' ⊗ t''`
the result of applying `ε` to the second leg of `t`. -/
theorem endContractTwo_coface_two_mul (hS : ∀ a b : H, S (a * b) = S b * S a) (hS₁ : S 1 = 1)
    (hα : ∀ a : H, mulInsertTwo S α LinearMap.id (Q.comul a) = Q.counit a • α)
    (t : (H ⊗[k] H) ⊗[k] H) (W : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) :
    endContractTwo S α β f
        (Algebra.TensorProduct.map (comulLast H Q.comul) (AlgHom.id k H) t * W) =
      endContractTwo S α β f (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).comp
          (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)) (AlgHom.id k H)
        (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k H) Q.counit)) (AlgHom.id k H) t) * W) := by
  induction W with
  | zero => simp
  | tmul W d =>
    induction t with
    | zero => simp
    | tmul Y r =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
        Algebra.TensorProduct.tmul_mul_tmul, endContractTwo_tmul,
        endContract_comulLast_mul Q hS hα, AlgHom.coe_comp, Function.comp_apply,
        Algebra.TensorProduct.includeLeft_apply, endContract_tmul_one_mul hS hS₁]
      rfl
    | add t t' ht ht' => simp only [map_add, add_mul, ht, ht']
  | add W W' hW hW' => simp only [mul_add, map_add, hW, hW']

/-- The value of `endContractTwo` on `1 ⊗ t`. -/
theorem endContractTwo_coface_zero (t : (H ⊗[k] H) ⊗[k] H) :
    endContractTwo S α β f (Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
        (AlgHom.id k H) t) =
      f * Algebra.lmul k H (mulInsertThree S α LinearMap.id β S t) := by
  induction t with
  | zero => simp
  | tmul w c =>
    induction w with
    | zero => simp
    | tmul a b =>
      simp [endContractTwo_tmul, endContract_tmul, conjTwo_tmul, map_mul, mul_assoc]
    | add w w' hw hw' => simp only [add_tmul, map_add, mul_add, hw, hw']
  | add t t' ht ht' => simp only [map_add, mul_add, ht, ht']

/-- An invariant endomorphism is `y ↦ β * y * a` for some `a`, namely for
`a = ∑ x * f (S y * α * z)`, where `Φ = ∑ x ⊗ y ⊗ z`. -/
theorem exists_mulBetween_eq (hQ : Q.IsAntipode S α β)
    (hf : ∀ h : H, conjTwo S (Q.comul h) f = Q.counit h • f) :
    ∃ a : H, mulBetween β a = f := by
  obtain ⟨hS₁, hS, hα, hβ, -, houter⟩ := hQ
  set g := endContract S α f Q.associator.val with hg
  have hcomm : ∀ h : H, g * Algebra.lmul k H h = Algebra.lmul k H h * g := fun h => by
    have e := congrArg (endContract S α f) (Q.comul_associator h)
    rw [endContract_comulLast_mul Q hS hα, endContract_mul_map_comul Q hS hf, Q.comul_counit,
      Q.counit_comul] at e
    exact e.symm
  have hΦl := counit_first_associator Q.comul Q.counit Q.associator Q.counit_comul Q.comul_counit
    Q.pentagon Q.counit_associator
  have hΦr := counit_last_associator Q.comul Q.counit Q.associator Q.counit_comul Q.comul_counit
    Q.pentagon Q.counit_associator
  have e : Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
        (AlgHom.id k H) Q.associator⁻¹.val *
        comulLast (H ⊗[k] H) Q.comul Q.associator.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.map Q.comul (AlgHom.id k H))
          (AlgHom.id k H) Q.associator.val =
      Algebra.TensorProduct.map (comulLast H Q.comul) (AlgHom.id k H) Q.associator.val *
        Q.associator.val ⊗ₜ[k] (1 : H) := by
    rw [mul_assoc, Q.pentagon, ← mul_assoc, ← mul_assoc, ← map_mul, Units.inv_mul, map_one,
      one_mul]
  have h := congrArg (endContractTwo S α β f) e
  rw [endContractTwo_mul_coface_one Q hS hf, hΦl, map_one, mul_one,
    endContractTwo_mul_coface_three Q hS hβ, hΦr, map_one, map_one, mul_one,
    endContractTwo_coface_two_mul Q hS hS₁ hα, Q.counit_associator, map_one, one_mul,
    endContractTwo_coface_zero, houter, map_one, mul_one, endContractTwo_tmul, hS₁,
    mul_one] at h
  refine ⟨g 1, LinearMap.ext fun y => ?_⟩
  have hgy := LinearMap.congr_fun (hcomm (β * y)) 1
  simp only [Module.End.mul_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply_apply,
    mul_one] at hgy
  rw [mulBetween_apply, h, ← hg, Module.End.mul_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply_apply, hgy, mul_assoc]

end StandardForms.QuasiHopfIntegrals
