/-
Lifting a Hopf algebra to a complete discrete valuation ring.
-/
import Canon.Lemmas.StandardForms.FrobeniusSchur.LiftStep
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Lifting Hopf algebras

Let `r : A → H` be a reduction of algebras along a complete `W → k`, with `H` a Hopf algebra that
has a separability element and no third coalgebra cohomology.

* `exists_coproduct_lift`: a coassociative algebra map `A → A ⊗ A` over the coproduct of `H`.
* `exists_counit_lift`: its counit, an algebra map over the counit of `H`.
* `exists_hopfAlgebra_lift`: so `A` is a Hopf algebra and `r` respects the structure maps.
-/

open Coalgebra
open scoped TensorProduct

namespace StandardForms.FrobeniusSchur

section AddSMul

variable {W A B : Type*} [CommRing W] [Ring A] [Algebra W A] [Ring B] [Algebra W B] {t : W}

theorem MulMod.add_smul {f : A →ₗ[W] B} (hf : MulMod t f) (g : A →ₗ[W] B) :
    MulMod t (f + t • g) := by
  intro a b
  obtain ⟨y, hy⟩ := hf a b
  refine ⟨y + g (a * b) - f a * g b - g a * f b - t • (g a * g b), ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, smul_sub, smul_add, ← hy]
  abel

theorem coassocDefect_add_smul {Δ G : A →ₗ[W] A ⊗[W] A} {x : A}
    (h : ∃ y, coassocDefect Δ x = t • y) : ∃ y, coassocDefect (Δ + t • G) x = t • y := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y - coboundaryTwo Δ G x + t • coassocDefect G x, ?_⟩
  rw [smul_add, smul_sub, ← hy]
  simp only [coassocDefect, coboundaryTwo, LinearMap.lTensor_add, LinearMap.rTensor_add,
    LinearMap.lTensor_smul, LinearMap.rTensor_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add, map_smul,
    LinearEquiv.coe_coe, smul_add, smul_sub, smul_smul]
  abel

end AddSMul

variable {W k A H : Type*} [CommRing W] [IsDomain W] [Field k] [Algebra W k] {ϖ : W}
  [IsAdicComplete (Ideal.span {ϖ}) W]
  [Ring A] [Algebra W A] [Ring H] [HopfAlgebra k H] [Algebra W H] [IsScalarTower W k H]
  {ι : Type*} [Finite ι] {r : A →ₐ[W] H}
  (h : IsResidueField ϖ k) (hϖ : ϖ ≠ 0) (b : Module.Basis ι W A) (c : Module.Basis ι k H)
  (hr : ∀ i, r (b i) = c i)

include h b c hr hϖ in
/-- The coproduct of `H` lifts to a coassociative algebra map. -/
theorem exists_coproduct_lift (e : H ⊗[k] H) (he1 : LinearMap.mul' k H e = 1)
    (hea : ∀ a : H, (a ⊗ₜ[k] (1 : H)) * e = e * ((1 : H) ⊗ₜ[k] a))
    (hcob : ∀ D : H →ₗ[k] H ⊗[k] (H ⊗[k] H),
      (∀ x y, D (x * y) = D x * comul.lTensor H (comul y) +
        comul.lTensor H (comul x) * D y) → coboundaryThree comul D = 0 →
      ∃ E : H →ₗ[k] H ⊗[k] H,
        (∀ x y, E (x * y) = E x * comul y + comul x * E y) ∧ D = coboundaryTwo comul E) :
    ∃ Δ : A →ₗ[W] A ⊗[W] A, (∀ x, reduceTwo r (Δ x) = comul (R := k) (r x)) ∧
      (∀ x y, Δ (x * y) = Δ x * Δ y) ∧ Δ 1 = 1 ∧ coassocDefect Δ = 0 := by
  have hb2 : ∀ p, reduceTwo r ((b.tensorProduct b) p) = (c.tensorProduct c) p := fun p => by
    simp [Module.Basis.tensorProduct_apply', hr]
  have hb3 : ∀ p, reduceThree r ((b.tensorProduct (b.tensorProduct b)) p) =
      (c.tensorProduct (c.tensorProduct c)) p := fun p => by
    simp [Module.Basis.tensorProduct_apply', hr]
  have hred2 : IsReduction ϖ (reduceTwo (k := k) r) := isReduction_of_basis h _ _ _ hb2
  have hred3 : IsReduction ϖ (reduceThree (k := k) r) := isReduction_of_basis h _ _ _ hb3
  let P : ℕ → (A →ₗ[W] A ⊗[W] A) → Prop := fun n Δ =>
    (∀ x, reduceTwo r (Δ x) = comul (R := k) (r x)) ∧ MulMod (ϖ ^ (n + 1)) Δ ∧
      ∀ x, ∃ y, coassocDefect Δ x = ϖ ^ (n + 1) • y
  have hzero : ∀ (n : ℕ) (z : A ⊗[W] A), reduceTwo (k := k) r (ϖ ^ (n + 1) • z) = 0 :=
    fun n z => by rw [pow_succ', mul_smul, map_smul, h.smul_eq_zero (M' := H ⊗[k] H)]
  have step : ∀ n Δ, P n Δ → ∃ G, P (n + 1) (Δ + ϖ ^ (n + 1) • G) := by
    rintro n Δ ⟨hΔ, hmul, hco⟩
    have ht0 : ϖ ^ (n + 1) ≠ 0 := pow_ne_zero _ hϖ
    obtain ⟨G, hG⟩ := exists_mul_step h b c hr e he1 hea (pow_succ' ϖ n) ht0 Δ hΔ hmul
    have hΔ' : ∀ x, reduceTwo r ((Δ + ϖ ^ (n + 1) • G) x) = comul (R := k) (r x) := fun x => by
      rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, hzero, add_zero, hΔ]
    obtain ⟨G', hG', hco'⟩ := exists_coassoc_step h b c hr hcob (pow_succ' ϖ n) ht0 _ hΔ' hG
      (fun x => coassocDefect_add_smul (hco x))
    refine ⟨G + G', fun x => ?_, ?_, fun x => ?_⟩
    · rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, hzero, add_zero, hΔ]
    · rw [smul_add, ← add_assoc, pow_succ']
      exact hG'
    · rw [smul_add, ← add_assoc, pow_succ' ϖ (n + 1)]
      exact hco' x
  obtain ⟨Δ₀, hΔ₀⟩ := exists_lift b hred2 (r := r.toLinearMap) (comul (R := k) (A := H))
  have hΔ₀' : ∀ x, reduceTwo r (Δ₀ x) = comul (R := k) (r x) := hΔ₀
  have base : P 0 Δ₀ := by
    refine ⟨hΔ₀', fun a a' => ?_, fun x => ?_⟩
    · simp only [pow_one, zero_add]
      exact hred2.2 _ (by
        rw [map_sub, reduceTwo_mul, hΔ₀', hΔ₀', hΔ₀', map_mul, Bialgebra.comul_mul, sub_self])
    · simp only [pow_one, zero_add]
      refine hred3.2 _ ?_
      rw [coassocDefect, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, reduce_rTensor hΔ₀',
        reduce_lTensor hΔ₀', hΔ₀', coassoc_apply, sub_self]
  choose G hG using step
  let seq : ∀ n, {Δ // P n Δ} := fun n =>
    Nat.rec ⟨Δ₀, base⟩ (fun n p => ⟨_, hG n p.1 p.2⟩) n
  have hseq : ∀ n, (seq (n + 1)).1 = (seq n).1 + ϖ ^ (n + 1) • G n (seq n).1 (seq n).2 :=
    fun n => rfl
  choose L hL using fun i => exists_limit (ϖ := ϖ) (b.tensorProduct b) (fun n => (seq n).1 (b i))
    (fun n => ⟨ϖ • G n (seq n).1 (seq n).2 (b i), by
      simp [hseq, smul_smul, pow_succ]⟩)
  set Δ := b.constr W L
  have hlim : ∀ n, ∃ g, Δ = (seq n).1 + ϖ ^ n • g := by
    intro n
    choose y hy using fun i => hL i n
    refine ⟨b.constr W y, b.ext fun i => ?_⟩
    rw [LinearMap.add_apply, LinearMap.smul_apply, Module.Basis.constr_basis,
      Module.Basis.constr_basis, ← hy]
    abel
  have hmul : ∀ x y, Δ (x * y) = Δ x * Δ y := by
    intro x y
    refine sub_eq_zero.1 (eq_zero_of_forall_dvd (ϖ := ϖ) (b.tensorProduct b) fun n => ?_)
    obtain ⟨g, hg⟩ := hlim n
    obtain ⟨z, hz⟩ := (show MulMod (ϖ ^ n) (seq n).1 from fun a a' => by
      obtain ⟨z, hz⟩ := (seq n).2.2.1 a a'
      exact ⟨ϖ • z, by rw [hz, pow_succ, mul_smul]⟩).add_smul g x y
    exact ⟨z, by rw [← hz, hg]⟩
  have hred : ∀ x, reduceTwo r (Δ x) = comul (R := k) (r x) := by
    intro x
    obtain ⟨g, hg⟩ := hlim 1
    rw [hg, LinearMap.add_apply, LinearMap.smul_apply, map_add, hzero 0, add_zero,
      (seq 1).2.1]
  refine ⟨Δ, hred, hmul, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hred2.2 (1 - Δ 1) (by
      rw [map_sub, hred, show reduceTwo (k := k) r (1 : A ⊗[W] A) = 1 by
          simp [Algebra.TensorProduct.one_def], map_one, Bialgebra.comul_one, sub_self])
    have hi : (1 - Δ 1) * (1 - Δ 1) = 1 - Δ 1 := by
      have h1 := hmul 1 1
      rw [mul_one] at h1
      simp only [sub_mul, mul_sub, one_mul, mul_one, ← h1]
      abel
    refine (sub_eq_zero.1 (eq_zero_of_forall_dvd (ϖ := ϖ) (b.tensorProduct b) fun n => ?_)).symm
    induction n with
    | zero => exact ⟨1 - Δ 1, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨z * y, ?_⟩
      rw [← hi, ← smul_mul_assoc, pow_succ, mul_smul]
      nth_rw 1 [hz]
      rw [hy, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_comm]
  · ext1 x
    refine eq_zero_of_forall_dvd (ϖ := ϖ) (b.tensorProduct (b.tensorProduct b)) fun n => ?_
    obtain ⟨g, hg⟩ := hlim n
    obtain ⟨z, hz⟩ := coassocDefect_add_smul (G := g) (show ∃ y,
      coassocDefect (seq n).1 x = ϖ ^ n • y by
        obtain ⟨z, hz⟩ := (seq n).2.2.2 x
        exact ⟨ϖ • z, by rw [hz, pow_succ, mul_smul]⟩)
    exact ⟨z, by rw [← hz, hg]⟩

omit [IsDomain W] in
include h b c hr in
/-- A coassociative lift of the coproduct has a counit over that of `H`. -/
theorem exists_counit_lift (Δ : A →ₗ[W] A ⊗[W] A)
    (hΔ : ∀ x, reduceTwo r (Δ x) = comul (R := k) (r x)) (hco : coassocDefect Δ = 0) :
    ∃ u : A →ₗ[W] W, (∀ x, algebraMap W k (u x) = counit (R := k) (r x)) ∧
      (∀ x, TensorProduct.lid W A (u.rTensor A (Δ x)) = x) ∧
      (∀ x, TensorProduct.rid W A (u.lTensor A (Δ x)) = x) := by
  have hredA : IsReduction ϖ r.toLinearMap := isReduction_of_basis h b c _ hr
  obtain ⟨e, he⟩ := exists_lift (N' := k) b (s := Algebra.linearMap W k) (r := r.toLinearMap)
    (ϖ := ϖ) ⟨h.1, fun w hw => by simpa [Dvd.dvd] using (h.2 w).1 hw⟩ (counit (R := k) (A := H))
  have he' : ∀ x, algebraMap W k (e x) = counit (R := k) (r x) := he
  have hl : ∀ (z : A ⊗[W] A), r (TensorProduct.lid W A (e.rTensor A z)) =
      TensorProduct.lid k H (counit.rTensor H (reduceTwo r z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul p q => simp [← he']
  have hrt : ∀ (z : A ⊗[W] A), r (TensorProduct.rid W A (e.lTensor A z)) =
      TensorProduct.rid k H (counit.lTensor H (reduceTwo r z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul p q => simp [← he']
  set θ : A →ₗ[W] A := (TensorProduct.lid W A).toLinearMap ∘ₗ e.rTensor A ∘ₗ Δ with hθ
  set η : A →ₗ[W] A := (TensorProduct.rid W A).toLinearMap ∘ₗ e.lTensor A ∘ₗ Δ with hη
  have key : ∀ f : A →ₗ[W] A, (∀ x, r (f x) = r x) → Function.Bijective f := by
    intro f hf
    obtain ⟨v, hv⟩ := exists_eq_smul_linearMap b ϖ (f - LinearMap.id) fun x =>
      hredA.2 _ (by simp [hf])
    exact bijective_of_sub_id_eq_smul h b f v (by rw [← hv]; abel)
  have hθr : ∀ x, r (θ x) = r x := fun x => by
    simp only [hθ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hl, hΔ, rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  have hηr : ∀ x, r (η x) = r x := fun x => by
    simp only [hη, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hrt, hΔ, lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  let θe := LinearEquiv.ofBijective θ (key θ hθr)
  let ηe := LinearEquiv.ofBijective η (key η hηr)
  have hco' : ∀ x, TensorProduct.assoc W A A A (Δ.rTensor A (Δ x)) = Δ.lTensor A (Δ x) :=
    fun x => sub_eq_zero.1 (LinearMap.congr_fun hco x)
  have hθΔ : ∀ x, Δ (θ x) = θ.rTensor A (Δ x) := by
    intro x
    have h1 := congrArg
      ((TensorProduct.lid W (A ⊗[W] A)).toLinearMap ∘ₗ e.rTensor (A ⊗[W] A)) (hco' x)
    calc Δ (θ x) = (TensorProduct.lid W (A ⊗[W] A)).toLinearMap
          (e.rTensor (A ⊗[W] A) (Δ.lTensor A (Δ x))) := by
          simp only [hθ, LinearMap.comp_apply, LinearEquiv.coe_coe]
          generalize Δ x = w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv => simp only [map_add, hu, hv]
          | tmul p q => simp
      _ = θ.rTensor A (Δ x) := by
          rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
          rw [← h1, hθ]
          generalize Δ x = w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv => simp only [map_add, hu, hv]
          | tmul p q =>
            simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
            generalize Δ p = w'
            induction w' using TensorProduct.induction_on with
            | zero => simp
            | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
            | tmul p' q' => simp [TensorProduct.smul_tmul']
  have hηΔ : ∀ x, Δ (η x) = η.lTensor A (Δ x) := by
    intro x
    have h1 := congrArg ((TensorProduct.rid W (A ⊗[W] A)).toLinearMap ∘ₗ
      e.lTensor (A ⊗[W] A) ∘ₗ (TensorProduct.assoc W A A A).symm.toLinearMap) (hco' x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
    calc Δ (η x) = (TensorProduct.rid W (A ⊗[W] A))
          (e.lTensor (A ⊗[W] A) (Δ.rTensor A (Δ x))) := by
          simp only [hη, LinearMap.comp_apply, LinearEquiv.coe_coe]
          generalize Δ x = w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv => simp only [map_add, hu, hv]
          | tmul p q => simp
      _ = η.lTensor A (Δ x) := by
          rw [h1, hη]
          generalize Δ x = w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv => simp only [map_add, hu, hv]
          | tmul p q =>
            simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
            generalize Δ q = w'
            induction w' using TensorProduct.induction_on with
            | zero => simp
            | add u v hu hv => simp only [map_add, TensorProduct.tmul_add, hu, hv]
            | tmul p' q' => simp [TensorProduct.tmul_smul]
  have hΔθ : ∀ x, Δ (θe.symm x) = θe.symm.toLinearMap.rTensor A (Δ x) := fun x => by
    have h2 := hθΔ (θe.symm x)
    rw [show θ (θe.symm x) = x from θe.apply_symm_apply x] at h2
    rw [h2, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      show θe.symm.toLinearMap ∘ₗ θ = LinearMap.id from
        LinearMap.ext fun z => θe.symm_apply_apply z, LinearMap.rTensor_id, LinearMap.id_apply]
  have hΔη : ∀ x, Δ (ηe.symm x) = ηe.symm.toLinearMap.lTensor A (Δ x) := fun x => by
    have h2 := hηΔ (ηe.symm x)
    rw [show η (ηe.symm x) = x from ηe.apply_symm_apply x] at h2
    rw [h2, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      show ηe.symm.toLinearMap ∘ₗ η = LinearMap.id from
        LinearMap.ext fun z => ηe.symm_apply_apply z, LinearMap.lTensor_id, LinearMap.id_apply]
  set u := e ∘ₗ θe.symm.toLinearMap with hu
  set u' := e ∘ₗ ηe.symm.toLinearMap with hu'
  have hlu : ∀ x, TensorProduct.lid W A (u.rTensor A (Δ x)) = x := fun x => by
    rw [hu, LinearMap.rTensor_comp, LinearMap.comp_apply, ← hΔθ]
    exact θe.apply_symm_apply x
  have hru : ∀ x, TensorProduct.rid W A (u'.lTensor A (Δ x)) = x := fun x => by
    rw [hu', LinearMap.lTensor_comp, LinearMap.comp_apply, ← hΔη]
    exact ηe.apply_symm_apply x
  have huu : u = u' := by
    ext x
    have h1 : ∀ z, u (TensorProduct.rid W A (u'.lTensor A z)) =
        u' (TensorProduct.lid W A (u.rTensor A z)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul p q => simp [mul_comm]
    simpa [hru, hlu] using h1 (Δ x)
  refine ⟨u, fun x => ?_, hlu, by rw [huu]; exact hru⟩
  rw [hu, LinearMap.comp_apply, LinearEquiv.coe_coe, he']
  conv_rhs => rw [← θe.apply_symm_apply x]
  rw [show θe (θe.symm x) = θ (θe.symm x) from rfl, hθr]

include h b c hr hϖ in
/-- A Hopf algebra with a separability element and no third coalgebra cohomology lifts to a Hopf
algebra over `W`. -/
theorem exists_hopfAlgebra_lift (e : H ⊗[k] H) (he1 : LinearMap.mul' k H e = 1)
    (hea : ∀ a : H, (a ⊗ₜ[k] (1 : H)) * e = e * ((1 : H) ⊗ₜ[k] a))
    (hcob : ∀ D : H →ₗ[k] H ⊗[k] (H ⊗[k] H),
      (∀ x y, D (x * y) = D x * comul.lTensor H (comul y) +
        comul.lTensor H (comul x) * D y) → coboundaryThree comul D = 0 →
      ∃ E : H →ₗ[k] H ⊗[k] H,
        (∀ x y, E (x * y) = E x * comul y + comul x * E y) ∧ D = coboundaryTwo comul E) :
    ∃ (Δ : A →ₐ[W] A ⊗[W] A) (u : A →ₐ[W] W) (hB₁ : (Algebra.TensorProduct.assoc W W W A A A).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ (.id W A)).comp Δ) =
          (Algebra.TensorProduct.map (.id W A) Δ).comp Δ)
      (hB₂ : (Algebra.TensorProduct.map u (.id W A)).comp Δ =
        (Algebra.TensorProduct.lid W A).symm)
      (hB₃ : (Algebra.TensorProduct.map (.id W A) u).comp Δ =
        (Algebra.TensorProduct.rid W W A).symm),
      (∀ x, reduceTwo r (Δ x) = comul (R := k) (r x)) ∧
      (∀ x, algebraMap W k (u x) = counit (R := k) (r x)) ∧
      letI := Bialgebra.ofAlgHom Δ u hB₁ hB₂ hB₃
      ∃ T : A →ₗ[W] A, (∀ x, r (T x) = HopfAlgebra.antipode k (r x)) ∧
        LinearMap.mul' W A ∘ₗ T.rTensor A ∘ₗ comul =
          Algebra.linearMap W A ∘ₗ counit ∧
        LinearMap.mul' W A ∘ₗ T.lTensor A ∘ₗ comul =
          Algebra.linearMap W A ∘ₗ counit := by
  have hb2 : ∀ p, reduceTwo r ((b.tensorProduct b) p) = (c.tensorProduct c) p := fun p => by
    simp [Module.Basis.tensorProduct_apply', hr]
  have hred2 : IsReduction ϖ (reduceTwo (k := k) r) := isReduction_of_basis h _ _ _ hb2
  have hredA : IsReduction ϖ r.toLinearMap := isReduction_of_basis h b c _ hr
  obtain ⟨Δ, hΔ, hmul, hone, hco⟩ := exists_coproduct_lift h hϖ b c hr e he1 hea hcob
  obtain ⟨u, hu, hlu, hru⟩ := exists_counit_lift h b c hr Δ hΔ hco
  let cA : Coalgebra W A :=
    { comul := Δ
      counit := u
      coassoc := sub_eq_zero.1 hco
      rTensor_counit_comp_comul := LinearMap.ext fun x =>
        (TensorProduct.lid W A).injective (by simp [hlu])
      lTensor_counit_comp_comul := LinearMap.ext fun x =>
        (TensorProduct.rid W A).injective (by simp [hru]) }
  -- the counit is multiplicative: `u ∘ mul` is an idempotent congruent to the unit
  have humul : ∀ x y, u (x * y) = u x * u y := by
    let w : WithConv (A ⊗[W] A →ₗ[W] W) := WithConv.toConv (u ∘ₗ LinearMap.mul' W A)
    have hww : w * w = w := by
      refine WithConv.ext (TensorProduct.ext' fun x y => ?_)
      have h2 : ∀ z : A, TensorProduct.lid W W (TensorProduct.map u u (Δ z)) = u z := by
        intro z
        conv_rhs => rw [← hlu z]
        generalize Δ z = v
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [map_add, hp, hq]
        | tmul p q => simp
      rw [LinearMap.convMul_apply]
      simp only [w, LinearMap.comp_apply, LinearMap.mul'_apply]
      rw [← h2 (x * y), hmul]
      change LinearMap.mul' W W (TensorProduct.map (u ∘ₗ LinearMap.mul' W A)
        (u ∘ₗ LinearMap.mul' W A)
          (TensorProduct.tensorTensorTensorComm W A A A A (Δ x ⊗ₜ Δ y))) = _
      generalize Δ x = p
      generalize Δ y = q
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add p p' hp hp' => simp only [TensorProduct.add_tmul, map_add, add_mul, hp, hp']
      | tmul a a' =>
        induction q using TensorProduct.induction_on with
        | zero => simp
        | add q q' hq hq' => simp only [TensorProduct.tmul_add, map_add, mul_add, hq, hq']
        | tmul a₂ a₂' => simp
    have hw1 : ∀ z, algebraMap W k ((w - 1).ofConv z) = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
      | tmul p q =>
        rw [WithConv.ofConv_sub, LinearMap.sub_apply, LinearMap.convOne_apply, map_sub]
        simp only [w, LinearMap.comp_apply, LinearMap.mul'_apply, hu, map_mul,
          Bialgebra.counit_mul, TensorProduct.counit_tmul, smul_eq_mul, Algebra.algebraMap_self,
          RingHom.id_apply]
        rw [show counit (R := W) q = u q from rfl, show counit (R := W) p = u p from rfl,
          hu, hu, mul_comm, sub_self]
    obtain ⟨g, hg⟩ := exists_eq_smul_linearMap (b.tensorProduct b) ϖ (w - 1).ofConv fun z => by
      obtain ⟨y, hy⟩ := (h.2 _).1 (hw1 z)
      exact ⟨y, hy⟩
    have hg' : w - 1 = ϖ • WithConv.toConv g := WithConv.ext hg
    have hidem : (1 - w) * (1 - w) = 1 - w := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hww]
      abel
    have hdiv : ∀ n : ℕ, ∃ y, 1 - w = ϖ ^ n • y := by
      intro n
      induction n with
      | zero => exact ⟨1 - w, by simp⟩
      | succ n ih =>
        obtain ⟨y, hy⟩ := ih
        refine ⟨y * -WithConv.toConv g, ?_⟩
        rw [← hidem]
        nth_rw 1 [hy]
        rw [← neg_sub w 1, hg', ← smul_neg, mul_smul_comm, smul_mul_assoc, smul_smul, pow_succ']
    intro x y
    have h0 : (1 - w).ofConv (x ⊗ₜ y) = 0 := by
      refine eq_zero_of_forall_dvd (ϖ := ϖ) (Module.Basis.singleton Unit W) fun n => ?_
      obtain ⟨z, hz⟩ := hdiv n
      exact ⟨z.ofConv (x ⊗ₜ y), by rw [hz, WithConv.ofConv_smul, LinearMap.smul_apply]⟩
    rw [WithConv.ofConv_sub, LinearMap.sub_apply, sub_eq_zero, LinearMap.convOne_apply] at h0
    simp only [w, LinearMap.comp_apply, LinearMap.mul'_apply, TensorProduct.counit_tmul,
      smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] at h0
    rw [← h0, mul_comm]
    rfl
  have huone : u 1 = 1 := by
    have h1 : u 1 * (u 1 - 1) = 0 := by rw [mul_sub, ← humul, mul_one, mul_one, sub_self]
    rcases mul_eq_zero.1 h1 with h2 | h2
    · have := hu 1
      rw [h2, map_zero, map_one, Bialgebra.counit_one] at this
      exact absurd this.symm one_ne_zero
    · exact sub_eq_zero.1 h2
  refine ⟨AlgHom.ofLinearMap Δ hone hmul, AlgHom.ofLinearMap u huone humul, ?_, ?_, ?_, hΔ, hu, ?_⟩
  · refine AlgHom.ext fun x => ?_
    exact LinearMap.congr_fun cA.coassoc x
  · refine AlgHom.ext fun x => ?_
    exact LinearMap.congr_fun cA.rTensor_counit_comp_comul x
  · refine AlgHom.ext fun x => ?_
    exact LinearMap.congr_fun cA.lTensor_counit_comp_comul x
  obtain ⟨T₀, hT₀⟩ := exists_lift b hredA (r := r.toLinearMap) (HopfAlgebra.antipode k (A := H))
  have hT₀' : ∀ x, r (T₀ x) = HopfAlgebra.antipode k (r x) := hT₀
  let i : WithConv (A →ₗ[W] A) := WithConv.toConv LinearMap.id
  let t : WithConv (A →ₗ[W] A) := WithConv.toConv T₀
  have hr0 : ∀ f g : A →ₗ[W] A, ∀ (F G : H →ₗ[k] H), (∀ x, r (f x) = F (r x)) →
      (∀ x, r (g x) = G (r x)) → ∀ x, r ((WithConv.toConv f * WithConv.toConv g).ofConv x) =
        (WithConv.toConv F * WithConv.toConv G).ofConv (r x) := by
    intro f g F G hf hg x
    rw [LinearMap.convMul_apply, LinearMap.convMul_apply, show comul (R := W) x = Δ x from rfl,
      ← hΔ]
    generalize Δ x = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p q => simp [hf, hg]
  have hone' : ∀ x, r ((1 : WithConv (A →ₗ[W] A)).ofConv x) =
      (1 : WithConv (H →ₗ[k] H)).ofConv (r x) := by
    intro x
    rw [LinearMap.convOne_apply, LinearMap.convOne_apply, AlgHom.commutes,
      show counit (R := W) x = u x from rfl, ← hu, ← IsScalarTower.algebraMap_apply]
  have hbasis : ∀ f : WithConv (A →ₗ[W] A), (∀ x, r (f.ofConv x) = 0) →
      ∃ g : WithConv (A →ₗ[W] A), f = ϖ • g := by
    intro f hf
    obtain ⟨g, hg⟩ := exists_eq_smul_linearMap b ϖ f.ofConv fun x => hredA.2 _ (hf x)
    exact ⟨WithConv.toConv g, WithConv.ext hg⟩
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  classical
  have := Fintype.ofFinite ι
  let be := (b.linearMap b).map (WithConv.linearEquiv W (A →ₗ[W] A)).symm
  have hunit : ∀ p : WithConv (A →ₗ[W] A),
      (∀ x, r (p.ofConv x) = (1 : WithConv (H →ₗ[k] H)).ofConv (r x)) → IsUnit p := by
    intro p hp
    obtain ⟨g, hg⟩ := hbasis (p - 1) fun x => by
      rw [WithConv.ofConv_sub, LinearMap.sub_apply, map_sub, hp, hone', sub_self]
    have hp' : p = 1 + ϖ • g := by rw [← hg, add_sub_cancel]
    have hR := bijective_of_sub_id_eq_smul (k := k) h be (LinearMap.mulRight W p)
      (LinearMap.mulRight W g) (LinearMap.ext fun q => by simp [hp', mul_add])
    have hL := bijective_of_sub_id_eq_smul (k := k) h be (LinearMap.mulLeft W p)
      (LinearMap.mulLeft W g) (LinearMap.ext fun q => by simp [hp', add_mul])
    obtain ⟨s, hs⟩ := hR.2 1
    obtain ⟨s', hs'⟩ := hL.2 1
    exact isUnit_iff_exists.2 ⟨s, by
      have h3 : s = s' := left_inv_eq_right_inv hs hs'
      rw [h3]; exact hs', hs⟩
  have hti : ∀ x, r ((t * i).ofConv x) = (1 : WithConv (H →ₗ[k] H)).ofConv (r x) := fun x => by
    rw [hr0 T₀ LinearMap.id _ LinearMap.id hT₀' (fun y => rfl)]
    exact LinearMap.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := H)) (r x)
  have hit : ∀ x, r ((i * t).ofConv x) = (1 : WithConv (H →ₗ[k] H)).ofConv (r x) := fun x => by
    rw [hr0 LinearMap.id T₀ LinearMap.id _ (fun y => rfl) hT₀']
    exact LinearMap.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := H)) (r x)
  obtain ⟨s, hs⟩ := hunit _ hti
  obtain ⟨s', hs'⟩ := hunit _ hit
  have hl : ((↑s⁻¹ : WithConv (A →ₗ[W] A)) * t) * i = 1 := by
    rw [mul_assoc, ← hs, Units.inv_mul]
  have hr' : i * (t * (↑s'⁻¹ : WithConv (A →ₗ[W] A))) = 1 := by
    rw [← mul_assoc, ← hs', Units.mul_inv]
  have hTeq : (↑s⁻¹ : WithConv (A →ₗ[W] A)) * t = t * ↑s'⁻¹ := left_inv_eq_right_inv hl hr'
  refine ⟨((↑s⁻¹ : WithConv (A →ₗ[W] A)) * t).ofConv, fun x => ?_, ?_, ?_⟩
  · have hs1 : ∀ y, r ((↑s⁻¹ : WithConv (A →ₗ[W] A)).ofConv y) =
        (1 : WithConv (H →ₗ[k] H)).ofConv (r y) := by
      obtain ⟨g, hg⟩ := hbasis ((s : WithConv (A →ₗ[W] A)) - 1) fun y => by
        rw [WithConv.ofConv_sub, LinearMap.sub_apply, map_sub, hs, hti, hone', sub_self]
      intro y
      have e1 : (↑s⁻¹ : WithConv (A →ₗ[W] A)) = 1 - ϖ • ((↑s⁻¹ : WithConv (A →ₗ[W] A)) * g) := by
        rw [← mul_smul_comm, ← hg, mul_sub, mul_one, Units.inv_mul, sub_sub_cancel]
      rw [e1, WithConv.ofConv_sub, WithConv.ofConv_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, map_sub, map_smul, h.smul_eq_zero, sub_zero, hone']
    rw [← WithConv.toConv_ofConv (↑s⁻¹ : WithConv (A →ₗ[W] A)),
      hr0 _ T₀ _ _ hs1 hT₀', WithConv.toConv_ofConv, one_mul]
  · exact congrArg WithConv.ofConv hl
  · rw [hTeq]
    exact congrArg WithConv.ofConv hr'

end StandardForms.FrobeniusSchur
