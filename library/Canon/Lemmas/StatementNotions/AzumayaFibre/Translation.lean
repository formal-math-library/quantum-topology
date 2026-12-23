/-
Right translations of a loop over a point of the character variety.
-/
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.StatementNotions.AzumayaFibre.FibreRep
import Canon.Lemmas.StatementNotions.SmallHopf.LoopFunctionals
import Canon.Lemmas.StatementNotions.TwistedTrace.LoopReflection

/-!
# Right translations of a loop

In the order `b 0, a 0, b 1, a 1, …` of the loops every loop has a crossing: a matrix that moves
its matrices `R X R⁻¹` to `R X R₂₁` and those of the earlier loops to themselves.  Where the small
quantum group acts by a moment map, the matrices `R X R⁻¹` are those of the loop up to conjugation.
So, when the R-matrix is factorisable, the multiplication of the matrices of a loop on the right by
an element of the small quantum group extends to a linear map that keeps the earlier loops.

## Main results

* `StatementNotions.AzumayaFibre.exists_crossing`: the crossing.
* `StatementNotions.AzumayaFibre.IsMomentMap.exists_translation`: the linear map.
-/

open TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ModuliGenerators (positiveLoops)
open ShortProofs.CharacterVariety.Model ShortProofs.CharacterVariety.Vacuum
open StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.AzumayaFibre

section Hopf

variable {k H V W C : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [Ring C] [Algebra k C]

/-- A constant matrix of the first factor commutes with the matrices of the second one. -/
theorem commute_leftFactor_const (e : Module.End k V) (m : Module.End k W ⊗[k] C) :
    Commute (leftFactor W (e ⊗ₜ[k] (1 : C))) (rightFactor V m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul f b =>
    change leftFactor W (e ⊗ₜ[k] (1 : C)) * rightFactor V (f ⊗ₜ[k] b) =
      rightFactor V (f ⊗ₜ[k] b) * leftFactor W (e ⊗ₜ[k] (1 : C))
    simp only [leftFactor, rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    exact congrArg (· ⊗ₜ[k] b) ((LinearMap.rTensor_comp_lTensor V e f).trans
      (LinearMap.lTensor_comp_rTensor V e f).symm)
  | add x y hx hy => rw [map_add]; exact hx.add_right hy

/-- A constant matrix of a pair. -/
theorem pairRep_tmul (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) (a b : H) :
    pairRep ρ σ (a ⊗ₜ[k] b) ⊗ₜ[k] (1 : C) =
      rightFactor V (σ b ⊗ₜ[k] 1) * leftFactor W (ρ a ⊗ₜ[k] 1) := by
  change _ = _ ⊗ₜ[k] 1 * _ ⊗ₜ[k] 1
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  exact congrArg (· ⊗ₜ[k] (1 : C)) (TensorProduct.ext' fun v w => rfl)

/-- An invariant matrix commutes with the R-matrix that has its second leg on `W` and in `C`. -/
theorem commute_mul_rightFactor (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (φ : H →ₐ[k] C) {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) {X : Module.End k W ⊗[k] C}
    (hX : ∀ h : H, Commute X (Algebra.TensorProduct.map σ φ (Coalgebra.comul h))) :
    Commute (leftFactor W (Algebra.TensorProduct.map ρ φ R) * pairRep ρ σ R ⊗ₜ[k] (1 : C))
      (rightFactor V X) := by
  let Ξ : (H ⊗[k] H) ⊗[k] H →ₐ[k] Module.End k (V ⊗[k] W) ⊗[k] C :=
    Algebra.TensorProduct.map (pairRep ρ σ) φ
  have h12 : Ξ (Hopf.leg12 k R) = pairRep ρ σ R ⊗ₜ[k] 1 :=
    congrArg (pairRep ρ σ R ⊗ₜ[k] ·) (map_one φ)
  have h13 : ∀ x : H ⊗[k] H,
      Ξ (Hopf.leg13 k x) = leftFactor W (Algebra.TensorProduct.map ρ φ x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      refine congrArg (· ⊗ₜ[k] φ b) (TensorProduct.ext' fun v w => ?_)
      exact congrArg (ρ a v ⊗ₜ[k] ·) (LinearMap.congr_fun (map_one σ) w)
  rw [← h12, ← h13, ← map_mul, ← hR.comul_snd]
  clear h12 h13 hR
  induction R using TensorProduct.induction_on with
  | zero => simp only [map_zero, Commute.zero_left]
  | add x y hx hy => simp only [map_add]; exact hx.add_left hy
  | tmul a b =>
    have h : ∀ y : H ⊗[k] H, Ξ ((TensorProduct.assoc k _ _ _).symm (a ⊗ₜ[k] y)) =
        leftFactor W (ρ a ⊗ₜ[k] 1) * rightFactor V (Algebra.TensorProduct.map σ φ y) := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy, mul_add]
      | tmul b c =>
        change _ = (_ ⊗ₜ[k] 1) * (_ ⊗ₜ[k] φ c)
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        exact congrArg (· ⊗ₜ[k] φ c) (TensorProduct.ext' fun v w => rfl)
    rw [LinearMap.lTensor_tmul, h]
    exact (commute_leftFactor_const _ _).mul_left ((hX b).symm.map (rightFactor V))

/-- The entry of a matrix on `V ⊗ W` at a functional on the second factor. -/
theorem exists_partialEntry [Module.Finite k V] [Module.Finite k W]
    (ξ : Module.Dual k (Module.End k W)) :
    ∃ s : Module.End k (V ⊗[k] W) ⊗[k] C →ₗ[k] Module.End k V ⊗[k] C,
      (∀ z y, s (leftFactor W z * y) = z * s y) ∧ (∀ z y, s (y * leftFactor W z) = s y * z) ∧
        ∀ X, s (rightFactor V X) = 1 ⊗ₜ[k] entriesOf X ξ := by
  let r : Module.End k (V ⊗[k] W) →ₗ[k] Module.End k V :=
    (TensorProduct.rid k _).toLinearMap ∘ₗ ξ.lTensor _ ∘ₗ (endTensor k V W).symm.toLinearMap
  have hr : ∀ e f, r (TensorProduct.map e f) = ξ f • e := fun e f => by
    have h : (endTensor k V W).symm (TensorProduct.map e f) = e ⊗ₜ[k] f :=
      (LinearEquiv.symm_apply_eq _).2 (by simp)
    simp [r, h]
  have hl : ∀ (e : Module.End k V) (f : Module.End k (V ⊗[k] W)), r (e.rTensor W * f) = e * r f ∧
      r (f * e.rTensor W) = r f * e := fun e f => by
    obtain ⟨t, rfl⟩ := (endTensor k V W).surjective f
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx.1, hx.2, hy.1, hy.2, and_self]
    | tmul a b =>
      have h1 : endTensor k V W (a ⊗ₜ[k] b) = TensorProduct.map a b := by simp
      have h2 : e.rTensor W * TensorProduct.map a b = TensorProduct.map (e * a) b :=
        TensorProduct.ext' fun v w => rfl
      have h3 : TensorProduct.map a b * e.rTensor W = TensorProduct.map (a * e) b :=
        TensorProduct.ext' fun v w => rfl
      rw [h1, h2, h3, hr, hr, hr, mul_smul_comm, smul_mul_assoc]
      exact ⟨rfl, rfl⟩
  refine ⟨r.rTensor C, fun z y => ?_, fun z y => ?_, fun X => ?_⟩
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | tmul e c =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | tmul f d =>
        change r.rTensor C (e.rTensor W ⊗ₜ[k] c * f ⊗ₜ[k] d) = _
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, (hl e f).1]
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul e c =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_mul, hx, hy]
      | tmul f d =>
        change r.rTensor C (f ⊗ₜ[k] d * e.rTensor W ⊗ₜ[k] c) = _
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, (hl e f).2]
  · induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, hx, hy]
    | tmul f c =>
      refine (congrArg (· ⊗ₜ[k] c) (hr 1 f)).trans ?_
      rw [entriesOf_tmul, TensorProduct.smul_tmul]

/-- **The matrix of an R-matrix can be undone** between constants of its two legs. -/
theorem exists_undo (ρ : H →ₐ[k] Module.End k V) (φ : H →ₐ[k] C) {R : H ⊗[k] H}
    (hR : Hopf.IsUniversalRMatrix k R) :
    ∃ S : Module.End k V ⊗[k] C →ₗ[k] Module.End k V ⊗[k] C, ∀ e c,
      S (1 ⊗ₜ[k] c * Algebra.TensorProduct.map ρ φ R * e ⊗ₜ[k] 1) = e ⊗ₜ[k] c := by
  -- `x ⊗ y` goes to `z ↦ (x ⊗ 1) z (1 ⊗ S y)`
  let L : H ⊗[k] H →ₗ[k] Module.End k (Module.End k V ⊗[k] C) :=
    TensorProduct.lift ((LinearMap.mul k (Module.End k (Module.End k V ⊗[k] C))).compl₁₂
      ((Algebra.lmul k _).toLinearMap ∘ₗ Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ
        ρ.toLinearMap)
      ((LinearMap.mul k (Module.End k V ⊗[k] C)).flip ∘ₗ
        Algebra.TensorProduct.includeRight.toLinearMap ∘ₗ φ.toLinearMap ∘ₗ
          HopfAlgebra.antipode k))
  have hL : ∀ a b z, L (a ⊗ₜ[k] b) z =
      ρ a ⊗ₜ[k] 1 * (z * 1 ⊗ₜ[k] φ (HopfAlgebra.antipode k b)) := fun a b z => rfl
  refine ⟨L R, fun e c => ?_⟩
  have h1 : L R (Algebra.TensorProduct.map ρ φ R) = 1 := by
    have h := congrArg (fun x => Algebra.TensorProduct.map ρ φ (Hopf.mulAntipodeSnd k H x))
      hR.comul_snd
    simp only [Hopf.mulAntipodeSnd_assoc_symm_lTensor_comul, hR.counitRight_eq_one,
      ← Algebra.TensorProduct.one_def, map_one] at h
    rw [h]
    suffices h2 : ∀ x y : H ⊗[k] H, L x (Algebra.TensorProduct.map ρ φ y) =
      Algebra.TensorProduct.map ρ φ (Hopf.mulAntipodeSnd k H (Hopf.leg13 k x * Hopf.leg12 k y)) from
      h2 R R
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_mul, hx, hx']
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
      | tmul c d =>
        rw [hL]
        simp [Hopf.leg12_apply]
  have h2 : ∀ x : H ⊗[k] H, ∀ z, L x (1 ⊗ₜ[k] c * z * e ⊗ₜ[k] 1) =
      1 ⊗ₜ[k] c * L x z * e ⊗ₜ[k] 1 := fun x z => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_mul, mul_add, hx, hx']
    | tmul a b =>
      rw [hL, hL]
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [add_mul, mul_add, hz, hz']
      | tmul f d => simp [mul_assoc]
  rw [h2, h1]
  simp

/-- The elements of a factorisable Hopf algebra are the values of `R R₂₁` at the functionals on a
faithful representation. -/
theorem exists_functional_eq {ρ : H →ₐ[k] Module.End k V} (hρ : Function.Injective ρ)
    {R : H ⊗[k] H} (hR : Hopf.IsFactorizable k R) (h : H) : ∃ α : Module.Dual k (Module.End k V),
      TensorProduct.lid k H ((α ∘ₗ ρ.toLinearMap).rTensor H (R * TensorProduct.comm k H H R)) =
        h := by
  obtain ⟨f, hf⟩ := hR.bijective.2 h
  obtain ⟨r, hr⟩ := ρ.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hρ)
  refine ⟨f ∘ₗ r, ?_⟩
  have h1 : ∀ z : H ⊗[k] H, TensorProduct.lid k H (f.rTensor H z) =
      TensorProduct.rid k H (f.lTensor H (TensorProduct.comm k H H z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  have h2 : TensorProduct.comm k H H (R * TensorProduct.comm k H H R) =
      TensorProduct.comm k H H R * R :=
    (map_mul (Algebra.TensorProduct.comm k H H) R _).trans
      (congrArg (TensorProduct.comm k H H R * ·) (TensorProduct.comm_comm ..))
  rw [LinearMap.comp_assoc, hr, LinearMap.comp_id, h1, h2]
  exact hf

/-- **Right translations**: let `M` be the matrix of the R-matrix and `Γ` one that moves
`P = M⁻¹ X M` to `P R R₂₁`.  They give a linear map that multiplies the entries of `X` by `h` on the
right and keeps the factors that commute with `Γ` after the conjugation by `M`. -/
theorem exists_translation [Module.Finite k V] {ρ : H →ₐ[k] Module.End k V} {φ : H →ₐ[k] C}
    {R : H ⊗[k] H} {α : Module.Dual k (Module.End k V)} {h : H} (hR : Hopf.IsUniversalRMatrix k R)
    (hα : TensorProduct.lid k H ((α ∘ₗ ρ.toLinearMap).rTensor H (R * TensorProduct.comm k H H R)) =
      h) (M Γ : (Module.End k V ⊗[k] C)ˣ) (hM : M.val = Algebra.TensorProduct.map ρ φ R) :
    ∃ T : C →ₗ[k] C, ∀ c : C, Commute Γ.val (M⁻¹.val * 1 ⊗ₜ[k] c * M.val) →
      ∀ {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W] (σ : H →ₐ[k] Module.End k W)
        {X : Module.End k W ⊗[k] C} {P : Module.End k (V ⊗[k] W) ⊗[k] C},
        SemiconjBy (leftFactor W M.val) P (rightFactor V X) →
        SemiconjBy (leftFactor W Γ.val) P
          (P * pairRep ρ σ (R * TensorProduct.comm k H H R) ⊗ₜ[k] 1) →
        ∀ ξ : Module.Dual k (Module.End k W),
          T (c * entriesOf X ξ) = c * entriesOf (X * σ h ⊗ₜ[k] 1) ξ := by
  obtain ⟨S, hS⟩ := exists_undo ρ φ hR
  rw [← hM] at hS
  let T : C →ₗ[k] C := entriesOf.flip α ∘ₗ S ∘ₗ LinearMap.mulRight k (M.val * Γ⁻¹.val) ∘ₗ
    LinearMap.mulLeft k (M.val * Γ.val * M⁻¹.val) ∘ₗ
      (Algebra.TensorProduct.includeRight : C →ₐ[k] Module.End k V ⊗[k] C).toLinearMap
  have hT : ∀ y, T y = entriesOf (S (M.val * Γ.val * M⁻¹.val * 1 ⊗ₜ[k] y * (M.val * Γ⁻¹.val))) α :=
    fun y => rfl
  refine ⟨T, fun c hc W _ _ _ σ X P hP hΓ ξ => ?_⟩
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_partialEntry (k := k) (V := V) (C := C) ξ
  set t := pairRep ρ σ (R * TensorProduct.comm k H H R) ⊗ₜ[k] (1 : C)
  have h1 : M.val * s P = 1 ⊗ₜ[k] entriesOf X ξ * M.val := by
    rw [← hs1, hP.eq, hs2, hs3]
  have h2 : M.val * Γ.val * M⁻¹.val * 1 ⊗ₜ[k] (c * entriesOf X ξ) * (M.val * Γ⁻¹.val) =
      1 ⊗ₜ[k] c * s (rightFactor V X * leftFactor W M.val * t) := by
    calc M.val * Γ.val * M⁻¹.val * 1 ⊗ₜ[k] (c * entriesOf X ξ) * (M.val * Γ⁻¹.val)
        = M.val * (Γ.val * (M⁻¹.val * 1 ⊗ₜ[k] c * M.val)) * s P * Γ⁻¹.val := by
          have h3 : (1 : Module.End k V) ⊗ₜ[k] (c * entriesOf X ξ) =
              1 ⊗ₜ[k] c * 1 ⊗ₜ[k] entriesOf X ξ := by simp
          rw [h3]
          simp only [mul_assoc]
          rw [← mul_assoc M.val (s P), h1, mul_assoc]
      _ = 1 ⊗ₜ[k] c * (M.val * s (P * t)) := by
          have h3 : Γ.val * s P = s (P * t) * Γ.val := by rw [← hs1, hΓ.eq, hs2]
          rw [hc.eq]
          simp only [mul_assoc]
          rw [← mul_assoc Γ.val (s P), h3, Units.mul_inv_cancel_right, Units.mul_inv_cancel_left]
      _ = _ := by rw [← hs1, ← mul_assoc, hP.eq]
  suffices h3 : ∀ z : H ⊗[k] H, entriesOf (S (1 ⊗ₜ[k] c * s (rightFactor V X * leftFactor W M.val *
      pairRep ρ σ z ⊗ₜ[k] (1 : C)))) α = c * entriesOf (X * σ (TensorProduct.lid k H
        ((α ∘ₗ ρ.toLinearMap).rTensor H z)) ⊗ₜ[k] 1) ξ by
    rw [hT, h2, h3, hα]
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, mul_add, hx, hy]
  | tmul a b =>
    have h4 : rightFactor V X * leftFactor W M.val *
        (rightFactor V (σ b ⊗ₜ[k] 1) * leftFactor W (ρ a ⊗ₜ[k] 1)) =
          rightFactor V (X * σ b ⊗ₜ[k] 1) * leftFactor W (M.val * ρ a ⊗ₜ[k] 1) := by
      rw [map_mul, map_mul, mul_assoc, ← mul_assoc (leftFactor W M.val),
        ← (commute_const_leftFactor (σ b) M.val).eq]
      simp only [mul_assoc]
    rw [pairRep_tmul, h4, hs2, hs3, ← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, hS, entriesOf_tmul]
    simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, TensorProduct.lid_tmul, map_smul,
      AlgHom.toLinearMap_apply, ← TensorProduct.smul_tmul', mul_smul_comm, LinearMap.smul_apply]

/-- The entries of a matrix that `M` moves commute with `Γ`, after the conjugation by `M`, when the
moved matrix does. -/
theorem commute_conj_entriesOf [Module.Finite k V] [Module.Finite k W]
    {M Γ : (Module.End k V ⊗[k] C)ˣ} {X : Module.End k W ⊗[k] C}
    {P : Module.End k (V ⊗[k] W) ⊗[k] C} (hP : SemiconjBy (leftFactor W M.val) P (rightFactor V X))
    (hΓ : Commute (leftFactor W Γ.val) P) (ξ : Module.Dual k (Module.End k W)) :
    Commute Γ.val (M⁻¹.val * 1 ⊗ₜ[k] entriesOf X ξ * M.val) := by
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_partialEntry (k := k) (V := V) (C := C) ξ
  have h1 : M⁻¹.val * 1 ⊗ₜ[k] entriesOf X ξ * M.val = s P := by
    rw [mul_assoc, ← hs3, ← hs2, ← hP.eq, hs1, Units.inv_mul_cancel_left]
  rw [h1, Commute, SemiconjBy, ← hs1, hΓ.eq, hs2]

/-- The elements that commute with `Γ` after the conjugation by `M` are a subalgebra. -/
theorem exists_subalgebra (M Γ : (Module.End k V ⊗[k] C)ˣ) : ∃ S : Subalgebra k C, ∀ c,
    c ∈ S ↔ Commute Γ.val (M⁻¹.val * 1 ⊗ₜ[k] c * M.val) := by
  have hadd : ∀ a b : C, M⁻¹.val * 1 ⊗ₜ[k] (a + b) * M.val =
      M⁻¹.val * 1 ⊗ₜ[k] a * M.val + M⁻¹.val * 1 ⊗ₜ[k] b * M.val := fun a b => by
    rw [TensorProduct.tmul_add, mul_add, add_mul]
  have hmul : ∀ a b : C, M⁻¹.val * 1 ⊗ₜ[k] (a * b) * M.val =
      M⁻¹.val * 1 ⊗ₜ[k] a * M.val * (M⁻¹.val * 1 ⊗ₜ[k] b * M.val) := fun a b => by
    have h : (1 : Module.End k V) ⊗ₜ[k] (a * b) = 1 ⊗ₜ[k] a * 1 ⊗ₜ[k] b := by simp
    rw [h]
    simp only [mul_assoc, Units.mul_inv_cancel_left]
  have hsmul : ∀ c : k, M⁻¹.val * 1 ⊗ₜ[k] algebraMap k C c * M.val = c • 1 := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def,
      mul_smul_comm, mul_one, smul_mul_assoc, Units.inv_mul]
  exact ⟨{
    carrier := {c | Commute Γ.val (M⁻¹.val * 1 ⊗ₜ[k] c * M.val)}
    mul_mem' := fun {a b} ha hb => by
      rw [Set.mem_ofPred_eq, hmul]
      exact Commute.mul_right ha hb
    add_mem' := fun {a b} ha hb => by
      rw [Set.mem_ofPred_eq, hadd]
      exact Commute.add_right ha hb
    algebraMap_mem' := fun c => by
      rw [Set.mem_ofPred_eq, hsmul]
      exact (Commute.one_right _).smul_right c }, fun c => Iff.rfl⟩

end Hopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

section Loops

variable (D : RibbonDatum G ℂ q) {g : ℕ}

/-- **The crossing of a loop**: a matrix that moves `R X R⁻¹` of the `p`-th loop to `R X R₂₁` and
commutes with that of the earlier loops. -/
theorem exists_crossing (p : Fin (2 * g)) (V : FreeLusztigRep G ℂ q) :
    ∃ Γ : (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g)ˣ, ∀ W : FreeLusztigRep G ℂ q,
      (∀ p' < p, Commute (leftFactor W.obj.V Γ.val) (pushed D V W (orderedLoop p'))) ∧
        SemiconjBy (leftFactor W.obj.V Γ.val) (pushed D V W (orderedLoop p))
          (crossed D V W (orderedLoop p)) := by
  let X (l : SurfaceLoop g) : (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g)ˣ :=
    ⟨loopMatrix D g l V, loopMatrix D g l.inv V, loopMatrix_mul_loopMatrix_inv l V,
      loopMatrix_inv_mul_loopMatrix l V⟩
  have hcomm : ∀ (i : Fin g) (m : SurfaceLoop g), m ∈ positiveLoops g → m.handle = i →
      ∀ p' : Fin (2 * g), p'.val / 2 < i.val → ∀ W : FreeLusztigRep G ℂ q,
        Commute (loopUnit D V W m).val (pushed D V W (orderedLoop p')) := by
    intro i m hm hi p' hp' W
    refine (handles_commute D V W (orderedLoop_mem_positiveLoops p') hm (Fin.lt_def.2 ?_)).1
    rw [hi, ← loopPosition_div_two, loopPosition_orderedLoop]
    exact hp'
  obtain ⟨i, hi⟩ : ∃ i : Fin g, i.val = p.val / 2 := ⟨⟨p.val / 2, by omega⟩, rfl⟩
  have ha := hcomm i (.a i) ⟨i, Or.inl rfl⟩ rfl
  have hb := hcomm i (.b i) ⟨i, Or.inr rfl⟩ rfl
  by_cases h : p.val % 2 = 0
  · have hp : orderedLoop p = .b i := (if_pos h).trans (congrArg _ (Fin.ext hi.symm))
    refine ⟨X (.a i), fun W => ⟨fun p' hp' => ha p' (by omega) W, ?_⟩⟩
    rw [hp]
    exact (handle_semiconjBy D V W i).2
  · have hp : orderedLoop p = .a i := (if_neg h).trans (congrArg _ (Fin.ext hi.symm))
    refine ⟨(X (.a i))⁻¹ * ((X (.b i))⁻¹ * X (.a i)), fun W => ?_⟩
    have hΓ : leftFactor W.obj.V ((X (.a i))⁻¹ * ((X (.b i))⁻¹ * X (.a i))).val =
        (loopUnit D V W (.a i))⁻¹.val * ((loopUnit D V W (.b i))⁻¹.val *
          (loopUnit D V W (.a i)).val) := by
      rw [Units.val_mul, Units.val_mul, map_mul, map_mul]
      rfl
    rw [hΓ, hp]
    refine ⟨fun p' hp' => ?_, ?_⟩
    · rcases lt_or_ge (p'.val / 2) i.val with h' | h'
      · exact (ha p' h' W).units_inv_left.mul_left
          ((hb p' h' W).units_inv_left.mul_left (ha p' h' W))
      · have hp'' : orderedLoop p' = .b i :=
          (if_pos (by omega)).trans (congrArg _ (Fin.ext (show p'.val / 2 = i.val by omega)))
        rw [hp'']
        have h1 := (handle_semiconjBy D V W i).2
        have h2 := commute_loopMatrix_left D V W (.b i) ⟨i, Or.inr rfl⟩
        exact SemiconjBy.mul_left
          (SemiconjBy.units_inv_symm_left (a := loopUnit D V W (.a i)) h1)
          (SemiconjBy.mul_left (Commute.units_inv_left (u := loopUnit D V W (.b i)) h2) h1)
    · have h1 := loopMatrix_reflection_left D V W (.a i) ⟨i, Or.inl rfl⟩
      have h2 := (handle_semiconjBy D V W i).1
      have h3 := commute_loopMatrix_left D V W (.a i) ⟨i, Or.inl rfl⟩
      exact SemiconjBy.mul_left (Commute.units_inv_left (u := loopUnit D V W (.a i)) h3)
        (SemiconjBy.mul_left (SemiconjBy.units_inv_symm_left (a := loopUnit D V W (.b i)) h2) h1)

variable (g) in
/-- The ordered products of entries of the first `n` loops. -/
def firstLoops (n : ℕ) : Submodule ℂ (moduliAlgebra D g) :=
  ((List.ofFn fun p => loopEntries D g (orderedLoop p)).take n).prod

variable {D}

theorem firstLoops_succ (p : Fin (2 * g)) :
    firstLoops D g (p + 1) = firstLoops D g p * loopEntries D g (orderedLoop p) := by
  rw [firstLoops, List.prod_take_succ _ _ (by simp), List.getElem_ofFn]
  rfl

theorem firstLoops_eq_top : firstLoops D g (2 * g) = ⊤ := by
  rw [firstLoops, List.take_of_length_le (by simp), prod_loopEntries_eq_top]

theorem firstLoops_le {S : Subalgebra ℂ (moduliAlgebra D g)} {n : ℕ}
    (h : ∀ p : Fin (2 * g), p < n → ∀ V ξ, entriesOf (loopMatrix D g (orderedLoop p) V) ξ ∈ S) :
    firstLoops D g n ≤ Subalgebra.toSubmodule S := by
  have key : ∀ L : List (Submodule ℂ (moduliAlgebra D g)),
      (∀ N ∈ L, N ≤ Subalgebra.toSubmodule S) → L.prod ≤ Subalgebra.toSubmodule S := by
    intro L hL
    induction L with
    | nil => exact Submodule.one_le.2 S.one_mem
    | cons N L ih =>
      exact Submodule.mul_le.2 fun a ha b hb => S.mul_mem (hL N List.mem_cons_self ha)
        (ih (fun N' hN' => hL N' (List.mem_cons_of_mem _ hN')) hb)
  refine key _ fun N hN => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hN
  rw [List.getElem_ofFn]
  refine iSup_le fun V => ?_
  rintro _ ⟨ξ, rfl⟩
  exact h _ (lt_of_lt_of_le hi (min_le_left _ _)) V ξ

end Loops

variable {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)] {g : ℕ} {C : Type*} [Ring C]
  [Algebra ℂ C] {π : moduliAlgebra D g →ₐ[ℂ] C} {φ : SmallHopf G q →ₐ[ℂ] C}
  {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}

/-- The matrix of the R-matrix with its second leg in `C` moves `R X R⁻¹` to `X`. -/
theorem IsMomentMap.semiconjBy (hφ : IsMomentMap π φ)
    (hR : ∀ V W : FreeLusztigRep G ℂ q, pairRep (rep V) (rep W) R = rMatrix D V W)
    (l : SurfaceLoop g) (V W : FreeLusztigRep G ℂ q) :
    SemiconjBy (leftFactor W.obj.V (Algebra.TensorProduct.map (rep V) φ R))
      (Algebra.TensorProduct.map (AlgHom.id ℂ _) π (pushed D V W l))
      (rightFactor V.obj.V (Algebra.TensorProduct.map (AlgHom.id ℂ _) π (loopMatrix D g l W))) := by
  have h := commute_mul_rightFactor (rep V) (rep W) φ (isUniversalRMatrix hR) (hφ l W)
  rw [hR] at h
  have e : Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V))) π
      (pushed D V W l) = rMatrix D V W ⊗ₜ[ℂ] 1 * rightFactor V.obj.V
        (Algebra.TensorProduct.map (AlgHom.id ℂ _) π (loopMatrix D g l W)) *
          rMatrixInv D V W ⊗ₜ[ℂ] 1 := by
    rw [pushed, map_mul, map_mul, ChainFactorization.map_rightFactor]
    simp [rUnit]
  rw [e, SemiconjBy, ← mul_assoc, ← mul_assoc, h.eq, mul_assoc, mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, rMatrix_mul_rMatrixInv, one_mul,
    ← Algebra.TensorProduct.one_def, mul_one]

/-- **Right translations of a loop**: a linear map that multiplies the entries of the `p`-th loop by
`h` on the right, also behind the entries of the earlier loops. -/
theorem IsMomentMap.exists_translation (hφ : IsMomentMap π φ)
    (hR : ∀ V W : FreeLusztigRep G ℂ q, pairRep (rep V) (rep W) R = rMatrix D V W)
    (hF : Hopf.IsFactorizable ℂ R) (p : Fin (2 * g)) (h : SmallHopf G q) :
    ∃ T : C →ₗ[ℂ] C, ∀ x ∈ firstLoops D g p, ∀ (W : FreeLusztigRep G ℂ q) ξ,
      T (π x * entriesOf (Algebra.TensorProduct.map (AlgHom.id ℂ _) π
        (loopMatrix D g (orderedLoop p) W)) ξ) = π x * entriesOf (Algebra.TensorProduct.map
          (AlgHom.id ℂ _) π (loopMatrix D g (orderedLoop p) W) * rep W h ⊗ₜ[ℂ] 1) ξ := by
  obtain ⟨V, hV⟩ := exists_injective_rep hq.1
  have : Module.Finite ℂ V.obj.V := V.property.1
  obtain ⟨α, hα⟩ := exists_functional_eq hV hF h
  obtain ⟨M, hM⟩ := hF.isUnit.map (Algebra.TensorProduct.map (rep V) φ)
  obtain ⟨Γ, hΓ⟩ := exists_crossing D p V
  let F (W : Type) [AddCommGroup W] [Module ℂ W] := Algebra.TensorProduct.map
    (AlgHom.id ℂ (Module.End ℂ W)) π
  let Γ' : (Module.End ℂ V.obj.V ⊗[ℂ] C)ˣ := Units.map (F V.obj.V).toMonoidHom Γ
  have hΓ' : ∀ W : FreeLusztigRep G ℂ q,
      leftFactor W.obj.V Γ'.val = F _ (leftFactor W.obj.V Γ.val) := fun W =>
    (ChainFactorization.map_leftFactor π Γ.val).symm
  have hP := fun l W => hφ.semiconjBy hR l V W
  rw [← hM] at hP
  obtain ⟨T, hT⟩ := AzumayaFibre.exists_translation hF.toIsUniversalRMatrix hα M Γ' hM
  obtain ⟨S, hS⟩ := exists_subalgebra M Γ'
  have hcomm : firstLoops D g p ≤ Subalgebra.toSubmodule (S.comap π) :=
    firstLoops_le fun p' hp' W η => by
      have : Module.Finite ℂ W.obj.V := W.property.1
      change π _ ∈ S
      rw [hS, ← entriesOf_map]
      refine commute_conj_entriesOf (hP _ W) ?_ η
      rw [hΓ']
      exact ((hΓ W).1 p' hp').map (F _)
  refine ⟨T, fun x hx W ξ => ?_⟩
  have : Module.Finite ℂ W.obj.V := W.property.1
  refine hT (π x) ((hS _).1 (hcomm hx)) (rep W) (hP _ W) ?_ ξ
  have h1 : crossed D V W (orderedLoop p) = pushed D V W (orderedLoop p) *
      ((rMatrix D V W * rMatrixOp D V W) ⊗ₜ[ℂ] 1) := by
    have h2 : (rMatrix D V W * rMatrixOp D V W) ⊗ₜ[ℂ] (1 : moduliAlgebra D g) =
        (rUnit D V W).val * (rOpUnit D V W).val := by simp [rUnit, rOpUnit]
    rw [h2, crossed, pushed, mul_assoc _ _ (_ * _), Units.inv_mul_cancel_left]
  have h2 := ((hΓ W).2).map (F (V.obj.V ⊗[ℂ] W.obj.V))
  have h3 : F (V.obj.V ⊗[ℂ] W.obj.V) ((rMatrix D V W * rMatrixOp D V W) ⊗ₜ[ℂ] 1) =
      (rMatrix D V W * rMatrixOp D V W) ⊗ₜ[ℂ] 1 := congrArg (_ ⊗ₜ[ℂ] ·) (map_one π)
  rw [h1, map_mul, h3] at h2
  rw [hΓ', map_mul, hR, TwistedTrace.pairRep_comm_eq_rMatrixOp (hR W V)]
  exact h2

end StatementNotions.AzumayaFibre

end
