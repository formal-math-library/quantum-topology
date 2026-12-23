/-
Twisted cocentres of two algebras with a common bimodule.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Bimodule
import Canon.Lemmas.StatementNotions.GenusOne.Extensions

/-!
# Twisted cocentres of two algebras

Lemmas only: two finite projective algebras `A` and `B` over a regular ring `R`, a bimodule `Y`
without extensions by itself over `B`, whose endomorphisms over `B` are free over `A`, and a flat
base change `R → S` with compatible automorphisms of `S ⊗ A`, `S ⊗ B` and `S ⊗ Y`.

## Main results

* `StatementNotions.GenusOne.exists_retract_twistedCommutators`: **the twisted cocentre of `S ⊗ A` is
  a direct summand of the one of `S ⊗ B`**, up to a factor.
-/

universe u

open CategoryTheory LinearMap MulOpposite Abelian
open scoped TensorProduct

namespace StatementNotions.GenusOne

section Contraction

variable {R S A B P : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring A] [Algebra R A] [Ring B]
  [Algebra R B] [AddCommGroup P] [Module R P] [Module B P] [IsScalarTower R B P] [Module Aᵐᵒᵖ P]
  [IsScalarTower R Aᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ P] [Module.Finite B P] [Module.Projective B P]

/-- The contraction of the endomorphisms of a complex, after a base change. -/
theorem exists_contraction_baseChange (γ d : P →ₗ[B] P)
    (hγ : ∀ (a : A) p, γ (op a • p) = op a • γ p) (hd : ∀ (a : A) p, d (op a • p) = op a • d p)
    {n : ℕ} (u : Fin n → HomLeft A B P P)
    (r : HomLeft A B P P →ₗ[A] Fin n → A) (h : HomLeft A B P P →ₗ[A] HomLeft A B P P)
    (hh : ∀ X, X = ∑ j, r X j • u j + homDifferential γ d hγ hd (h X) +
      h (homDifferential γ d hγ hd X))
    (hrd : ∀ X, r (homDifferential γ d hγ hd X) = 0) (hru : ∀ j, r (u j) = Pi.single j 1) :
    ∃ (r' : HomLeft (S ⊗[R] A) (S ⊗[R] B) (Extend R S P) (Extend R S P) →ₗ[S ⊗[R] A]
        Fin n → S ⊗[R] A)
      (h' : HomLeft (S ⊗[R] A) (S ⊗[R] B) (Extend R S P) (Extend R S P) →ₗ[S ⊗[R] A]
        HomLeft (S ⊗[R] A) (S ⊗[R] B) (Extend R S P) (Extend R S P)),
      (∀ X, X = ∑ j, r' X j • Extend.homMap R S P P A B (Extend.tmul R S 1 (u j)) +
        homDifferential (Extend.map R S γ) (Extend.map R S d) (Extend.map_op_smul γ hγ)
          (Extend.map_op_smul d hd) (h' X) +
        h' (homDifferential (Extend.map R S γ) (Extend.map R S d) (Extend.map_op_smul γ hγ)
          (Extend.map_op_smul d hd) X)) ∧
      (∀ X, r' (homDifferential (Extend.map R S γ) (Extend.map R S d) (Extend.map_op_smul γ hγ)
        (Extend.map_op_smul d hd) X) = 0) ∧
      ∀ j, r' (Extend.homMap R S P P A B (Extend.tmul R S 1 (u j))) = Pi.single j 1 := by
  let D := homDifferential γ d hγ hd
  let D' := homDifferential (Extend.map R S γ) (Extend.map R S d) (Extend.map_op_smul γ hγ)
    (Extend.map_op_smul d hd)
  let κ := LinearEquiv.ofBijective (Extend.homMap R S P P A B) Extend.bijective_homMap
  have hD : ∀ Z, D' (κ Z) = κ (Extend.map R S D Z) := fun Z => by
    induction Z using Extend.induction_on with
    | zero => simp
    | add Z Z' h h' => simp only [map_add, h, h']
    | tmul s X =>
      refine HomLeft.ext fun x => ?_
      induction x using Extend.induction_on with
      | zero => simp
      | add x x' h h' => simp only [map_add, h, h']
      | tmul t p =>
        simp [D, D', κ, homDifferential_apply, Extend.tmul_sub]
  have hZ : ∀ Z, Z = ∑ j, Extend.self R S A (Extend.map R S (LinearMap.proj j ∘ₗ r) Z) •
      Extend.tmul R S 1 (u j) + Extend.map R S D (Extend.map R S h Z) +
        Extend.map R S h (Extend.map R S D Z) := fun Z => by
    induction Z using Extend.induction_on with
    | zero => simp
    | add Z Z' h h' =>
      conv_lhs => rw [h, h']
      simp only [map_add, add_smul, Finset.sum_add_distrib]
      abel
    | tmul s X =>
      conv_lhs => rw [hh X]
      simp [Extend.tmul_smul_tmul, Extend.tmul_add, Extend.tmul_sum, D]
  refine ⟨LinearMap.pi fun j => (Extend.self R S A).toLinearMap ∘ₗ
    Extend.map R S (LinearMap.proj j ∘ₗ r) ∘ₗ κ.symm.toLinearMap,
    κ.toLinearMap ∘ₗ Extend.map R S h ∘ₗ κ.symm.toLinearMap, fun X => ?_, fun X => ?_, fun j => ?_⟩
  · obtain ⟨Z, rfl⟩ := κ.surjective X
    have h₁ := congrArg κ (hZ Z)
    simp only [map_add, map_sum, map_smul, ← hD] at h₁
    change _ = _ + D' _ + κ (Extend.map R S h (κ.symm (D' (κ Z))))
    rw [hD, κ.symm_apply_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, κ.symm_apply_apply, LinearMap.pi_apply]
    exact h₁
  · obtain ⟨Z, rfl⟩ := κ.surjective X
    refine funext fun j => ?_
    change Extend.self R S A (Extend.map R S (LinearMap.proj j ∘ₗ r) (κ.symm (D' (κ Z)))) = 0
    have h₁ : (LinearMap.proj j ∘ₗ r) ∘ₗ D = 0 := LinearMap.ext fun X => congrFun (hrd X) j
    rw [hD, κ.symm_apply_apply, Extend.map_map, h₁, Extend.map_zero_left, map_zero]
  · refine funext fun k => ?_
    change Extend.self R S A (Extend.map R S (LinearMap.proj k ∘ₗ r) (κ.symm (κ _))) = _
    obtain rfl | hjk := eq_or_ne k j
    · simp [κ.symm_apply_apply, hru, Algebra.TensorProduct.one_def]
    · simp [κ.symm_apply_apply, hru, hjk]

omit [Ring A] [Algebra R A] [Module R P] [IsScalarTower R B P] [Module Aᵐᵒᵖ P]
  [IsScalarTower R Aᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ P] in
/-- The linear maps between finite projective modules are a finite projective module over the
base. -/
theorem finite_projective_homLeft (N : Type*) [AddCommGroup N] [Module R N] [Module B N]
    [IsScalarTower R B N] [Module.Finite R N] [Module.Projective R N] :
    Module.Finite R (HomLeft A B P N) ∧ Module.Projective R (HomLeft A B P N) := by
  obtain ⟨n, x, f, hx⟩ : ∃ (n : ℕ) (x : Fin n → P) (f : Fin n → HomLeft A B P B),
    ∀ p, ∑ j, f j p • x j = p := exists_dualBasis B P
  let i : HomLeft A B P N →ₗ[R] Fin n → N :=
    { toFun := fun X j => X (x j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let s : (Fin n → N) →ₗ[R] HomLeft A B P N :=
    { toFun := fun q => ∑ j, HomLeft.smulRight (f j) (q j)
      map_add' := fun q q' => HomLeft.ext fun p => by simp [Finset.sum_add_distrib]
      map_smul' := fun r q => HomLeft.ext fun p => by simp [Finset.smul_sum, smul_comm _ r] }
  have hi : ∀ X j, i X j = X (x j) := fun _ _ => rfl
  have h : s ∘ₗ i = .id := LinearMap.ext fun X => HomLeft.ext fun p => by
    simp [s, hi, ← map_smul, ← map_sum, hx]
  have : Module.Projective R (Fin n → N) :=
    .of_equiv (DFinsupp.linearEquivFunOnFintype (R := R) (M := fun _ : Fin n => N))
  exact ⟨.of_surjective s (LinearMap.surjective_of_comp_eq_id _ _ h), .of_split _ _ h⟩

/-- The dual of the extension of a module is finite and projective, if the dual of the module is. -/
theorem finite_projective_dual_baseChange [Module.Finite A (HomLeft A B P B)]
    [Module.Projective A (HomLeft A B P B)] :
    Module.Finite (S ⊗[R] A) (HomLeft (S ⊗[R] A) (S ⊗[R] B) (Extend R S P) (S ⊗[R] B)) ∧
      Module.Projective (S ⊗[R] A)
        (HomLeft (S ⊗[R] A) (S ⊗[R] B) (Extend R S P) (S ⊗[R] B)) := by
  let e := Extend.self R S B
  let κ := LinearEquiv.ofBijective (Extend.homMap R S P B A B) Extend.bijective_homMap
  let i : HomLeft (S ⊗[R] A) (S ⊗[R] B) (Extend R S P) (S ⊗[R] B) →ₗ[S ⊗[R] A]
    Extend R S (HomLeft A B P B) := κ.symm.toLinearMap ∘ₗ HomLeft.compLeft e.symm.toLinearMap
  let s := HomLeft.compLeft (A := S ⊗[R] A) (P := Extend R S P) e.toLinearMap ∘ₗ κ.toLinearMap
  have h : s ∘ₗ i = .id := LinearMap.ext fun X => HomLeft.ext fun p => by
    simp [s, i, κ.apply_symm_apply]
  exact ⟨.of_surjective s (LinearMap.surjective_of_comp_eq_id _ _ h), .of_split _ _ h⟩

end Contraction

/-- **The twisted cocentre of `S ⊗ A` is a direct summand of the one of `S ⊗ B`**, up to the trace
of the matrix `W`. -/
theorem exists_retract_twistedCommutators {R A B : Type u} [CommRing R] [IsNoetherianRing R]
    [Ring A] [Algebra R A] [Module.Finite R A] [Module.Projective R A] [Ring B] [Algebra R B]
    [Module.Finite R B] [Module.Projective R B]
    (hR : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      ∃ m, HasProjectiveDimensionLT (ModuleCat.of R M) (m + 1))
    (hA : ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
      [Module.Finite R M] [Module.Projective R M], Module.Projective A M)
    (hB : ∀ (M : Type u) [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M]
      [Module.Finite R M] [Module.Projective R M], Module.Projective B M)
    {Y : Type u} [AddCommGroup Y] [Module R Y] [Module.Finite R Y] [Module B Y]
    [IsScalarTower R B Y] [Module Aᵐᵒᵖ Y] [IsScalarTower R Aᵐᵒᵖ Y] [SMulCommClass B Aᵐᵒᵖ Y]
    (hY : ∀ i, 0 < i → Subsingleton (Ext (ModuleCat.of B Y) (ModuleCat.of B Y) i))
    {n : ℕ} (w : Fin n → Y →ₗ[B] Y) (hw : ∀ j (a : A) y, w j (op a • y) = op a • w j y)
    (hwY : ∀ v : Y →ₗ[B] Y, ∃! a : Fin n → A, ∀ y, v y = ∑ j, op (a j) • w j y)
    {S : Type*} [CommRing S] [Algebra R S] [Module.Flat R S] (ψ : S ≃+* S)
    (θ : S ⊗[R] A ≃+* S ⊗[R] A) (hθ : ∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (η : S ⊗[R] B ≃+* S ⊗[R] B) (hη : ∀ s, η (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (φ : Extend R S Y ≃+ Extend R S Y) (hφB : ∀ (b : S ⊗[R] B) y, φ (b • y) = η b • φ y)
    (hφA : ∀ (a : S ⊗[R] A) y, φ (op a • y) = op (θ a) • φ y) (W : Fin n → Fin n → S)
    (hW : ∀ j y, φ (Extend.map R S (w j) y) = ∑ k, W j k • Extend.map R S (w k) (φ y)) :
    ∃ (i : (S ⊗[R] A) ⧸ twistedCommutators S (θ : S ⊗[R] A →+* S ⊗[R] A) →ₗ[S]
        (S ⊗[R] B) ⧸ twistedCommutators S (η : S ⊗[R] B →+* S ⊗[R] B))
      (t : (S ⊗[R] B) ⧸ twistedCommutators S (η : S ⊗[R] B →+* S ⊗[R] B) →ₗ[S]
        (S ⊗[R] A) ⧸ twistedCommutators S (θ : S ⊗[R] A →+* S ⊗[R] A)),
      ∀ m, t (i m) = (∑ j, W j j) • m := by
  obtain ⟨m, hm⟩ := hR Y
  obtain ⟨P, _, _, _, _, _, _, _, γ, d, ε, π, N, _, _, H, hγ, hd, hε, hl, hl'⟩ :=
    exists_bimodule_resolution (A := A) (B := B) S m Y hm
  have : Module.Finite B P := .of_restrictScalars_finite R B P
  have : Module.Projective B P := hB P
  obtain ⟨_, _⟩ := finite_projective_homLeft (R := R) (A := A) (B := B) (P := P) B
  obtain ⟨_, _⟩ := finite_projective_homLeft (R := R) (A := A) (B := B) (P := P) P
  have : Module.Finite A (HomLeft A B P B) := .of_restrictScalars_finite R A _
  have : Module.Projective A (HomLeft A B P B) := hA _
  have : Module.Projective A (HomLeft A B P P) := hA _
  choose u huA huε huγ hud using fun j => hl (w j) (hw j)
  have hu : ∀ j p, d (u j p) = γ (u j (γ (d p))) := fun j p => by
    rw [huγ, H.grading_grading, hud]
  have hYP := H.exists_eq_comp_add_comp hY fun M => by
    have : Module.Finite R M := inferInstanceAs (Module.Finite R (M.restrictScalars R))
    obtain ⟨k, hk⟩ := hR M
    exact ⟨k + 1, hasProjectiveDimensionLT_of_restrictScalars hB k M hk⟩
  let D := range (homDifferential γ d hγ hd)
  have : Module.Finite R D := inferInstanceAs (Module.Finite R (D.restrictScalars R))
  obtain ⟨k, hk⟩ := hR D
  obtain ⟨w', hw'⟩ : ∃ w' : Fin n → HomLeft A B Y Y, ∀ j y, w' j y = w j y := ⟨w, fun _ _ => rfl⟩
  have hsum : ∀ (a : Fin n → A) y, (∑ j, a j • w' j) y = ∑ j, op (a j) • w j y := fun a y => by
    simp [hw', hw]
  obtain ⟨r, h, hh, hrd, hru⟩ := H.exists_contraction hγ hd hε hYP w'
    (fun v => (hwY v).exists.imp fun a ha => HomLeft.ext fun y => (ha y).trans (hsum a y).symm)
    (fun a ha => (hwY 0).unique (fun y => by rw [← hsum, ha]; rfl) (by simp))
    u hu (fun j p => (huε j p).trans (hw' j _).symm)
    (hasProjectiveDimensionLT_of_restrictScalars hA k D hk)
  obtain ⟨r', h', hh', hrd', hru'⟩ :=
    exists_contraction_baseChange (R := R) (S := S) γ d hγ hd u r h hh hrd hru
  obtain ⟨σ, hσA, hσε, hσγ, hσd⟩ := hl' ψ θ η hθ hη
    { toFun := φ, map_add' := map_add φ, map_smul' := hφB } hφA
  obtain ⟨τ, hτA, hτε, hτγ, hτd⟩ := hl' ψ.symm θ.symm η.symm
    (fun s => θ.symm_apply_eq.mpr (by simp [hθ])) (fun s => η.symm_apply_eq.mpr (by simp [hη]))
    { toFun := φ.symm
      map_add' := map_add φ.symm
      map_smul' := fun b y => φ.symm_apply_eq.mpr (by simp [hφB]) }
    fun a y => φ.symm_apply_eq.mpr (by simp [hφA])
  obtain ⟨_, _⟩ := finite_projective_dual_baseChange (R := R) (S := S) (A := A) (B := B) (P := P)
  have H' := H.baseChange (R := R) (S := S)
  have hu₁ : ∀ j p, Extend.homMap R S P P A B (Extend.tmul R S 1 (u j)) p =
      Extend.map R S (u j) p := fun j p => by
    induction p using Extend.induction_on with
    | zero => simp
    | add p p' h h' => simp only [map_add, h, h']
    | tmul s p => exact congrArg (Extend.tmul R S · _) (one_mul s)
  have hu₂ : ∀ j p, Extend.map R S (u j) (Extend.map R S γ p) =
      Extend.map R S γ (Extend.map R S (u j) p) := fun j => Extend.map_map_congr (huγ j)
  have hu₃ : ∀ j p, Extend.map R S (u j) (Extend.map R S d p) =
      Extend.map R S d (Extend.map R S (u j) p) := fun j => Extend.map_map_congr (hud j)
  have hu₄ : ∀ j p, Extend.map R S ε (Extend.map R S (u j) p) =
      Extend.map R S (w j) (Extend.map R S ε p) := fun j => Extend.map_map_congr (huε j)
  refine exists_transfer_retract S (θ : S ⊗[R] A →+* S ⊗[R] A) η.surjective (Extend.map R S γ)
    (Extend.map R S d) (Extend.map_op_smul γ hγ) (Extend.map_op_smul d hd) H'.grading_grading
    H'.grading_differential σ hσA hσγ hσd (τ : _ →+ _) (fun b p => ?_) (fun a p => ?_) hτγ hτd
    (fun j => Extend.homMap R S P P A B (Extend.tmul R S 1 (u j))) r' h' hh' hrd' hru'
    (fun j a p => ?_) W fun j => ?_
  · simp
  · simpa using hτA (θ a) p
  · rw [hu₁, hu₁, Extend.map_op_smul (u j) (huA j)]
  · let X : Extend R S P →ₗ[S ⊗[R] B] Extend R S P :=
      { toFun := fun p => σ (Extend.map R S (u j) (τ p))
        map_add' := fun p p' => by simp
        map_smul' := fun b p => by simp }
    have hX : ∀ p, X p = σ (Extend.map R S (u j) (τ p)) := fun _ => rfl
    replace hσε : ∀ p, Extend.map R S ε (σ p) = φ (Extend.map R S ε p) := hσε
    replace hτε : ∀ p, Extend.map R S ε (τ p) = φ.symm (Extend.map R S ε p) := hτε
    obtain ⟨h, hh⟩ := H'.exists_homotopy (X - ∑ k, W j k • Extend.map R S (u k))
      (fun p => by
        simp [hX, hτγ, hτd, hu₂, hu₃, hσγ, hσd, H'.grading_grading, LinearMap.map_smul_of_tower])
      (fun p => by
        simp [hX, hσε, hτε, hu₄, hW, LinearMap.map_smul_of_tower])
    refine ⟨h, fun p => ?_⟩
    have h₁ := hh p
    rw [LinearMap.sub_apply, sub_eq_iff_eq_add', LinearMap.sum_apply, hX] at h₁
    rw [AddMonoidHom.coe_coe, hτγ, hu₁, hu₂, hσγ, H'.grading_grading]
    simp only [hu₁]
    exact h₁

end StatementNotions.GenusOne
