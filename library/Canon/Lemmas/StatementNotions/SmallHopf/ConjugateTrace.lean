/-
The quantum trace of a loop of a surface that is conjugated by the other loop of its handle.
-/
import Canon.Lemmas.FurtherTheory.CharacterVariety.MomentFamily
import Canon.Lemmas.Pivotal.Zigzag
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctional
import Canon.Lemmas.StatementNotions.SmallHopf.QuantumCoevaluation
import Canon.Lemmas.StatementNotions.SmallHopf.Ribbon

/-!
# The quantum trace of a conjugated loop

The loop `b` of a handle, inverted and conjugated by the loop `a`, has up to the inverse square of
the twist the quantum trace of the inverse of `b`.

## Main results

* `StatementNotions.SmallHopf.entriesOf_conj_quantumTrace`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open FurtherTheory.CharacterVariety
open ShortProofs.CharacterVariety.Model (dualObj dualPairing)

noncomputable section

namespace StatementNotions.SmallHopf

section Matrices

variable {k U B : Type*} [CommRing k] [AddCommGroup U] [Module k U] [Ring B] [Algebra k B]
  {X X' : Module.End k U ⊗[k] B}

/-- Left factors that agree after a linear functional. -/
theorem entriesOf_mul_eq_of_afterMap {e : U →ₗ[k] k} (h : afterMap B e X = afterMap B e X')
    (Y : Module.End k U ⊗[k] B) (w : U) :
    entriesOf (X * Y) (e ∘ₗ LinearMap.applyₗ w) = entriesOf (X' * Y) (e ∘ₗ LinearMap.applyₗ w) := by
  let L : (U →ₗ[k] k) ⊗[k] B →ₗ[k] B :=
    (TensorProduct.lid k B).toLinearMap ∘ₗ (LinearMap.applyₗ w).rTensor B
  have hL (Z : Module.End k U ⊗[k] B) :
      entriesOf Z (e ∘ₗ LinearMap.applyₗ w) = L (afterMap B e Z) := by
    induction Z with
    | zero => simp
    | tmul f b => rw [entriesOf_tmul]; rfl
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [hL, hL, afterMap_mul, afterMap_mul, h]

/-- Right factors that agree at a vector. -/
theorem entriesOf_mul_eq_of_beforeMap {f : k →ₗ[k] U} (h : beforeMap B f X = beforeMap B f X')
    (Y : Module.End k U ⊗[k] B) (e : U →ₗ[k] k) :
    entriesOf (Y * X) (e ∘ₗ LinearMap.applyₗ (f 1)) =
      entriesOf (Y * X') (e ∘ₗ LinearMap.applyₗ (f 1)) := by
  let L : (k →ₗ[k] U) ⊗[k] B →ₗ[k] B :=
    (TensorProduct.lid k B).toLinearMap ∘ₗ (e ∘ₗ LinearMap.applyₗ (1 : k)).rTensor B
  have hL (Z : Module.End k U ⊗[k] B) :
      entriesOf Z (e ∘ₗ LinearMap.applyₗ (f 1)) = L (beforeMap B f Z) := by
    induction Z with
    | zero => simp
    | tmul g b => rw [entriesOf_tmul]; rfl
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [hL, hL, beforeMap_mul, beforeMap_mul, h]

/-- A map that intertwines a matrix with itself commutes with it. -/
theorem commute_of_endIntertwines {f : Module.End k U} (h : EndIntertwines f X X) :
    Commute (f ⊗ₜ[k] (1 : B)) X := by
  have h1 (Z : Module.End k U ⊗[k] B) : afterMap B f Z = f ⊗ₜ[k] 1 * Z := by
    induction Z with
    | zero => simp
    | tmul g b => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl
    | add x y hx hy => rw [map_add, hx, hy, mul_add]
  have h2 (Z : Module.End k U ⊗[k] B) : beforeMap B f Z = Z * f ⊗ₜ[k] 1 := by
    induction Z with
    | zero => simp
    | tmul g b => rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl
    | add x y hx hy => rw [map_add, hx, hy, add_mul]
  exact (h1 X).symm.trans (h.trans (h2 X))

end Matrices

/-- The conjugate of an inverse, in a group. -/
private theorem mul_conj_eq {H : Type*} [Group H] {t a b c r o p : H}
    (hp : p = r⁻¹ * c * r * a) (h : SemiconjBy c (r * b * r⁻¹) (r * b * o)) (ht : Commute t p) :
    t * a⁻¹ * b⁻¹ * a = p⁻¹ * (t * (r⁻¹ * o⁻¹ * b⁻¹)) * p := by
  have ha : a = r⁻¹ * c⁻¹ * r * p := by rw [hp]; group
  have h1 : c * (r * b * r⁻¹)⁻¹ * c⁻¹ = (r * b * o)⁻¹ := by rw [h.inv_right.eq]; group
  calc _ = t * p⁻¹ * r⁻¹ * (c * (r * b * r⁻¹)⁻¹ * c⁻¹) * r * p := by rw [ha]; group
    _ = _ := by rw [h1, ht.inv_right.eq]; group

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  [hq : Fact (G.IsFrobeniusOrder q)]

/-- The double braiding before the evaluation is the inverse square of the twist. -/
theorem contractLeft_comp_twistSqInv (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (V : FreeLusztigRep G ℂ q) :
    contractLeft ℂ V.obj.V ∘ₗ (twistSqInv D V).lTensor (dualObj V).obj.V =
      contractLeft ℂ V.obj.V ∘ₗ (rMatrixOp D (dualObj V) V * rMatrix D (dualObj V) V) := by
  let _ := braided (isRMatrixFamily_rFamily D)
  have h := Pivotal.braiding_comp_braiding_comp_evaluation (isRibbon_braidTwist hD) V
  refine LinearMap.ext fun x => ?_
  rw [twistSqInv_eq]
  refine (congrArg (fun f : (Vᘁ : FreeLusztigRep G ℂ q) ⊗ V ⟶ 𝟙_ _ => f.hom.1 x) h).symm.trans ?_
  refine congrArg (contractLeft ℂ V.obj.V)
    ((braiding_apply (isRMatrixFamily_rFamily D) V (dualObj V) _).trans ?_)
  exact congrArg (fun t => TensorProduct.comm ℂ V.obj.V (dualObj V).obj.V
    (rMatrix D V (dualObj V) t)) (braiding_apply (isRMatrixFamily_rFamily D) (dualObj V) V x)

/-- **The quantum trace of a loop that is conjugated by the other loop of its handle.** -/
theorem entriesOf_conj_quantumTrace (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {μ : Λ →+ ℤ} (hμ : ∀ h : SmallHopf G q,
      HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ h) = K G q μ * h * K G q (-μ))
    (i : Fin g) (V : FreeLusztigRep G ℂ q) :
    entriesOf (twistSqInv D V ⊗ₜ[ℂ] 1 * loopMatrix D g (.aInv i) V * loopMatrix D g (.bInv i) V *
        loopMatrix D g (.a i) V) (quantumTrace μ V) =
      entriesOf (loopMatrix D g (.bInv i) V) (quantumTrace μ V) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let W := dualObj V
  obtain ⟨ω, hω⟩ := exists_coevaluation hμ V
  let w : Module.Dual ℂ V.obj.V ⊗[ℂ] V.obj.V := ω.hom.1 (1 : ℂ)
  let Φ : Module.Dual ℂ (Module.End ℂ (W.obj.V ⊗[ℂ] V.obj.V)) :=
    contractLeft ℂ V.obj.V ∘ₗ LinearMap.applyₗ w
  have hΦ (x : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g) :
      entriesOf x (quantumTrace μ V) = entriesOf (rightFactor W.obj.V x) Φ := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul f u =>
      have h1 : dualTensorHom ℂ V.obj.V V.obj.V (f.lTensor _ w) = f * rep V (K G q (-μ)) := by
        rw [← hω]
        change _ = f * dualTensorHom ℂ V.obj.V V.obj.V w
        induction w with
        | zero => simp
        | add y z hy hz => simp only [map_add, mul_add, hy, hz]
        | tmul φ v => exact LinearMap.ext fun u => (map_smul f (φ u) v).symm
      simp only [rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, entriesOf_tmul]
      refine congrArg (· • u) ?_
      change LinearMap.trace ℂ _ (rep V (K G q (-μ)) * f) = contractLeft ℂ V.obj.V (f.lTensor _ w)
      rw [← LinearMap.trace_eq_contract_apply, h1, LinearMap.trace_mul_comm]
  let a := matrixUnit D (.a i) V
  let b := matrixUnit D (.b i) V
  let t := rightUnit D W V (twistUnit (g := g) D V)
  let p := productUnit D W V (matrixUnit D (.a i) (W ⊗ V))
  let r := rUnit (g := g) D W V
  let o := rOpUnit (g := g) D W V
  have ht : Commute t p := Units.ext <| by
    obtain ⟨f, hf⟩ := exists_endo_twistSqInv D V
    have h := commute_of_endIntertwines (intertwines_loopMatrix (D := D) (g := g) (.a i) (W ◁ f))
    have h1 : t.val = f.hom.1.lTensor W.obj.V ⊗ₜ[ℂ] 1 := by
      rw [hf]
      rfl
    change t.val * p.val = p.val * t.val
    rw [h1]
    exact h.eq
  have key := mul_conj_eq (t := t) (a := rightUnit D W V a) (b := rightUnit D W V b)
    (c := leftUnit D W V (matrixUnit D (.a i) W)) (r := r) (o := o) (p := p)
    (productUnit_matrixUnit D W V ⟨i, .inl rfl⟩) (Units.ext (handle_semiconjBy D W V i).2.eq) ht
  have hl (Z : Module.End ℂ (W.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] moduliAlgebra D g) :
      entriesOf (p.val * Z) Φ = entriesOf Z Φ := by
    have h := intertwines_loopMatrix (D := D) (g := g) (.a i) (ε_ V W)
    rw [show loopMatrix D g (.a i) (𝟙_ (FreeLusztigRep G ℂ q)) = 1 from
      loopMatrix_trivialFree _] at h
    refine (entriesOf_mul_eq_of_afterMap (X' := 1) (h.trans ?_) Z w).trans
      (congrArg (entriesOf · Φ) (one_mul Z))
    rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def]
    rfl
  have hr (Z : Module.End ℂ (W.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] moduliAlgebra D g) :
      entriesOf (Z * p.val) Φ = entriesOf Z Φ := by
    have h := intertwines_loopMatrix (D := D) (g := g) (.a i) ω
    rw [show loopMatrix D g (.a i) (𝟙_ (FreeLusztigRep G ℂ q)) = 1 from
      loopMatrix_trivialFree _] at h
    refine (entriesOf_mul_eq_of_beforeMap (X' := 1) (h.symm.trans ?_) Z _).trans
      (congrArg (entriesOf · Φ) (mul_one Z))
    rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def]
    rfl
  have ho (Z : Module.End ℂ (W.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] moduliAlgebra D g) :
      entriesOf (t.val * Z) Φ = entriesOf (o.val * r.val * Z) Φ := by
    refine entriesOf_mul_eq_of_afterMap ?_ Z w
    have h1 : o.val * r.val = (rMatrixOp D W V * rMatrix D W V) ⊗ₜ[ℂ] 1 :=
      (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one])
    rw [h1]
    exact congrArg (· ⊗ₜ[ℂ] _) (contractLeft_comp_twistSqInv hD V)
  have h1 : t * (rightUnit D W V a)⁻¹ * (rightUnit D W V b)⁻¹ * rightUnit D W V a =
      rightUnit D W V (twistUnit D V * a⁻¹ * b⁻¹ * a) := by
    simp only [t, map_mul, map_inv]
  let y := r⁻¹ * o⁻¹ * (rightUnit D W V b)⁻¹
  have h2 : o * r * y = rightUnit D W V b⁻¹ := by
    rw [map_inv]
    simp only [y]
    group
  have h3 : b⁻¹.val = loopMatrix D g (.bInv i) V := rfl
  rw [hΦ, hΦ, ← h3]
  calc _ = entriesOf (t * (rightUnit D W V a)⁻¹ * (rightUnit D W V b)⁻¹ *
        rightUnit D W V a).val Φ := by
        rw [h1]
        rfl
    _ = entriesOf (p⁻¹ * (t * y) * p).val Φ := by rw [key]
    _ = entriesOf (p⁻¹ * (t * y)).val Φ := hr _
    _ = entriesOf (p * (p⁻¹ * (t * y))).val Φ := (hl _).symm
    _ = entriesOf (t * y).val Φ := by rw [mul_inv_cancel_left]
    _ = entriesOf (o * r * y).val Φ := ho _
    _ = entriesOf (rightUnit D W V b⁻¹).val Φ := by rw [h2]

end StatementNotions.SmallHopf

end
