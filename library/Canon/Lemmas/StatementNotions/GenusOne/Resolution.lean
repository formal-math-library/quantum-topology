/-
Existence of finite resolutions to which semilinear maps lift.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BaseChange
import Canon.Lemmas.StatementNotions.GenusOne.HomComplex
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finite resolutions

Lemmas only: over a ring `Λ` that is finite and projective over a commutative Noetherian ring `R`, a
finite module of finite projective dimension over `R` has a finite resolution by modules that are
projective over `R`, and all semilinear endomorphisms lift to it, also after a flat base change.

## Main results

* `StatementNotions.GenusOne.exists_isTotalResolution`: **the resolution.**
-/

universe u

open CategoryTheory LinearMap
open scoped TensorProduct

namespace StatementNotions.GenusOne

section Lifts

variable {Λ K L P Q Y : Type*} [Ring Λ] [AddCommGroup K] [Module Λ K] [AddCommGroup L] [Module Λ L]
  [AddCommGroup P] [Module Λ P] [AddCommGroup Q] [Module Λ Q] [AddCommGroup Y] [Module Λ Y]

/-- Every semilinear endomorphism of `Y` lifts to the resolution `P`. -/
def HasLifts (γ d : P →ₗ[Λ] P) (ε : P →ₗ[Λ] Y) : Prop :=
  ∀ (Θ : Λ →+* Λ) (φ : Y →ₛₗ[Θ] Y), ∃ ψ : P →ₛₗ[Θ] P,
    (∀ p, ε (ψ p) = φ (ε p)) ∧ (∀ p, ψ (γ p) = γ (ψ p)) ∧ ∀ p, ψ (d p) = d (ψ p)

/-- A semilinear map lifts to finite projective covers. -/
theorem exists_lift_semilinear [Module.Finite Λ L] [Module.Projective Λ L] {f : L →ₗ[Λ] Y}
    (hf : Function.Surjective f) (Θ : Λ →+* Λ) (φ : Y →ₛₗ[Θ] Y) :
    ∃ ψ : L →ₛₗ[Θ] L, ∀ p, f (ψ p) = φ (f p) := by
  obtain ⟨n, x, g, hx⟩ := exists_dualBasis Λ L
  choose q hq using fun j => hf (φ (f (x j)))
  refine ⟨⟨⟨fun p => ∑ j, Θ (g j p) • q j, fun p p' => ?_⟩, fun c p => ?_⟩, fun p => ?_⟩
  · simp [add_smul, Finset.sum_add_distrib]
  · simp [mul_smul, Finset.smul_sum]
  · conv_rhs => rw [← hx p]
    simp [hq]

/-- The lifting property of a resolution of the kernel of a projective cover extends. -/
theorem HasLifts.cons [Module.Finite Λ L] [Module.Projective Λ L] {f : L →ₗ[Λ] Y}
    (hf : Function.Surjective f) {k : K →ₗ[Λ] L} (hk : Function.Injective k)
    (hkf : Function.Exact k f) {γ d : P →ₗ[Λ] P} {ε : P →ₗ[Λ] K} (H : HasLifts γ d ε)
    {i₁ : L →ₗ[Λ] Q} {i₂ : P →ₗ[Λ] Q} {p₁ : Q →ₗ[Λ] L} {p₂ : Q →ₗ[Λ] P}
    (h₁₁ : ∀ x, p₁ (i₁ x) = x) (h₁₂ : ∀ x, p₁ (i₂ x) = 0) (h₂₁ : ∀ x, p₂ (i₁ x) = 0)
    (h₂₂ : ∀ x, p₂ (i₂ x) = x) {γ' d' : Q →ₗ[Λ] Q} {ε' : Q →ₗ[Λ] Y}
    (hγ : ∀ q, γ' q = i₁ (p₁ q) - i₂ (γ (p₂ q)))
    (hd : ∀ q, d' q = i₁ (k (ε (p₂ q))) + i₂ (d (p₂ q))) (hε : ∀ q, ε' q = f (p₁ q)) :
    HasLifts γ' d' ε' := fun Θ φ => by
  obtain ⟨ψ₀, h₀⟩ := exists_lift_semilinear hf Θ φ
  choose g hg using fun x => (hkf (ψ₀ (k x))).mp (by rw [h₀, hkf.apply_apply_eq_zero, map_zero])
  obtain ⟨ψ, h₁, h₂, h₃⟩ := H Θ
    { toFun := g
      map_add' := fun x y => hk (by simp [hg])
      map_smul' := fun c x => hk (by simp [hg]) }
  refine ⟨i₁.comp (ψ₀.comp p₁) + i₂.comp (ψ.comp p₂), fun p => ?_, fun p => ?_, fun p => ?_⟩
  · simp [hε, h₁₁, h₁₂, h₀]
  · simp [hγ, h₁₁, h₁₂, h₂₁, h₂₂, h₂, sub_eq_add_neg]
  · have := hg (ε (p₂ p))
    simp [hd, h₁₁, h₁₂, h₂₁, h₂₂, h₃, h₁, ← this]

end Lifts

/-- A resolution of the kernel of a cover extends to a resolution. -/
theorem IsTotalResolution.cons {Λ L P Y : Type*} [Ring Λ] [AddCommGroup L] [Module Λ L]
    [AddCommGroup P] [Module Λ P] [AddCommGroup Y] [Module Λ Y] {f : L →ₗ[Λ] Y}
    {γ d : P →ₗ[Λ] P} {ε : P →ₗ[Λ] ker f} {π : ℕ → P →ₗ[Λ] P} {n : ℕ}
    (hf : Function.Surjective f) (H : IsTotalResolution γ d ε π n) :
    IsTotalResolution (LinearMap.id.prodMap (-γ)) (((ker f).subtype ∘ₗ ε ∘ₗ snd Λ L P).prod
      (d ∘ₗ snd Λ L P)) (f ∘ₗ fst Λ L P)
      (fun k => k.casesOn (LinearMap.id.prodMap 0) fun k => (0 : L →ₗ[Λ] L).prodMap (π k))
      (n + 1) where
  grading_grading p := by simp [H.grading_grading]
  grading_differential p := by simp [H.grading_differential, H.augmentation_grading]
  grading_proj k p := by cases k <;> simp [H.grading_proj]
  differential_differential p := by
    simp [H.differential_differential, H.augmentation_differential]
  augmentation_grading p := by simp
  augmentation_differential p := by simp
  exact p hp hp' := by
    have h₁ : ε p.2 = 0 := Subtype.ext (congrArg Prod.fst hp)
    have h₂ : d p.2 = 0 := congrArg Prod.snd hp
    obtain ⟨q, hq, hqp⟩ := H.exact _ h₂ h₁
    obtain ⟨q', hq', hqp'⟩ := H.surjective ⟨p.1, hp'⟩
    exact ⟨(0, q + q'), by simp, by simp [hq, hqp, hq', hqp']⟩
  surjective y := by
    obtain ⟨l, rfl⟩ := hf y
    exact ⟨(l, 0), by simp⟩
  sum_proj p := by
    rw [Finset.sum_range_succ']
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum, H.sum_proj]
  proj_proj k p := by cases k <;> simp [H.proj_proj]
  proj_proj_of_ne j k p h := by
    cases j <;> cases k <;> simp_all [H.proj_proj_of_ne]
  proj_differential_proj j k p h := by
    cases j <;> cases k <;> simp_all [H.proj_differential_proj]

/-- A flat base change of a resolution is a resolution. -/
theorem IsTotalResolution.baseChange {R S B P Y : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [Ring B] [Algebra R B] [AddCommGroup P] [Module R P] [Module B P]
    [IsScalarTower R B P] [AddCommGroup Y] [Module R Y] [Module B Y] [IsScalarTower R B Y]
    {γ d : P →ₗ[B] P} {ε : P →ₗ[B] Y} {π : ℕ → P →ₗ[B] P} {m : ℕ}
    (H : IsTotalResolution γ d ε π m) :
    IsTotalResolution (Extend.map R S γ) (Extend.map R S d) (Extend.map R S ε)
      (fun k => Extend.map R S (π k)) m where
  grading_grading x := by
    induction x using Extend.induction_on with
    | zero => simp
    | tmul s p => simp [H.grading_grading]
    | add x y h h' => simp only [map_add, h, h']
  grading_differential x := by
    induction x using Extend.induction_on with
    | zero => simp
    | tmul s p => simp [H.grading_differential, Extend.tmul_neg]
    | add x y h h' => simp only [map_add, h, h', neg_add]
  grading_proj k x := by
    induction x using Extend.induction_on with
    | zero => simp
    | tmul s p => simp [H.grading_proj]
    | add x y h h' => simp only [map_add, h, h']
  differential_differential x := by
    induction x using Extend.induction_on with
    | zero => simp
    | tmul s p => simp [H.differential_differential, Extend.tmul_zero]
    | add x y h h' => simp only [map_add, h, h', add_zero]
  augmentation_grading x := by
    induction x using Extend.induction_on with
    | zero => simp
    | tmul s p => simp [H.augmentation_grading]
    | add x y h h' => simp only [map_add, h, h']
  augmentation_differential x := by
    induction x using Extend.induction_on with
    | zero => simp
    | tmul s p => simp [H.augmentation_differential, Extend.tmul_zero]
    | add x y h h' => simp only [map_add, h, h', add_zero]
  exact x hx hx' := by
    have h₁ : Function.Exact (d ∘ₗ (ker ε).subtype) (d.prod ε) := fun p =>
      ⟨fun hp => by
        obtain ⟨q, hq, rfl⟩ := H.exact p (congrArg Prod.fst hp) (congrArg Prod.snd hp)
        exact ⟨⟨q, hq⟩, rfl⟩, fun ⟨q, hq⟩ => by
        simp [← hq, H.differential_differential, H.augmentation_differential]⟩
    have h₂ : Extend.map R S (d.prod ε) x = Extend.map R S (inl B P Y) (Extend.map R S d x) +
        Extend.map R S (inr B P Y) (Extend.map R S ε x) := by
      clear hx hx'
      induction x using Extend.induction_on with
      | zero => simp
      | add x y h h' => simp only [map_add, h, h', add_add_add_comm]
      | tmul s p => simp [← Extend.tmul_add]
    rw [hx, hx', map_zero, map_zero, add_zero] at h₂
    obtain ⟨q, rfl⟩ := (Extend.map_exact h₁ x).mp h₂
    refine ⟨Extend.map R S (ker ε).subtype q, ?_, Extend.map_map S _ _ q⟩
    exact (Extend.map_exact ε.exact_subtype_ker_map).apply_apply_eq_zero q
  surjective y := by
    have h₁ : Function.Surjective (ε ∘ₗ (ker d).subtype) := fun y =>
      (H.surjective y).elim fun p hp => ⟨⟨p, hp.1⟩, hp.2⟩
    obtain ⟨q, rfl⟩ := Extend.map_surjective (R := R) (S := S) h₁ y
    refine ⟨Extend.map R S (ker d).subtype q, ?_, Extend.map_map S _ _ q⟩
    exact (Extend.map_exact d.exact_subtype_ker_map).apply_apply_eq_zero q
  sum_proj x := by
    induction x using Extend.induction_on with
    | zero => simp
    | tmul s p => simp [← Extend.tmul_sum, H.sum_proj]
    | add x y h h' => simp only [map_add, Finset.sum_add_distrib, h, h']
  proj_proj k x := by
    induction x using Extend.induction_on with
    | zero => simp
    | tmul s p => simp [H.proj_proj]
    | add x y h h' => simp only [map_add, h, h']
  proj_proj_of_ne j k x hjk := by
    induction x using Extend.induction_on with
    | zero => simp
    | tmul s p => simp [H.proj_proj_of_ne j k p hjk, Extend.tmul_zero]
    | add x y h h' => simp only [map_add, h, h', add_zero]
  proj_differential_proj j k x hjk := by
    induction x using Extend.induction_on with
    | zero => simp
    | tmul s p => simp [H.proj_differential_proj j k p hjk, Extend.tmul_zero]
    | add x y h h' => simp only [map_add, h, h', add_zero]

variable {R Λ : Type u} [CommRing R] [Ring Λ] [Algebra R Λ]

variable (R) in
/-- **Existence of the resolution.** -/
theorem exists_isTotalResolution (S : Type*) [CommRing S] [Algebra R S] [Module.Flat R S]
    [IsNoetherianRing R] [Module.Finite R Λ] [Module.Projective R Λ]
    (m : ℕ) (Y : Type u) [AddCommGroup Y] [Module Λ Y] [Module R Y] [IsScalarTower R Λ Y]
    [Module.Finite R Y] (hY : HasProjectiveDimensionLT (ModuleCat.of R Y) (m + 1)) :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module Λ P) (_ : Module R P) (_ : IsScalarTower R Λ P)
      (γ d : P →ₗ[Λ] P) (ε : P →ₗ[Λ] Y) (π : ℕ → P →ₗ[Λ] P) (n : ℕ), Module.Finite R P ∧
      Module.Projective R P ∧ IsTotalResolution γ d ε π n ∧ HasLifts γ d ε ∧
      HasLifts (Extend.map R S γ) (Extend.map R S d) (Extend.map R S ε) := by
  induction m generalizing Y with
  | zero =>
    have h₁ : ∀ x, Extend.map R S (.id : Y →ₗ[Λ] Y) x = x := fun x => by
      induction x using Extend.induction_on with
      | zero => simp
      | add x y h h' => rw [map_add, h, h']
      | tmul s p => rfl
    refine ⟨Y, _, _, _, ‹_›, .id, 0, .id, fun k => if k = 0 then .id else 0, 1, ‹_›,
      (IsProjective.iff_projective Y).mpr inferInstance, ?_, fun Θ φ => ⟨φ, by simp⟩,
      fun Θ φ => ⟨φ, by simp [h₁, Extend.map_zero_left]⟩⟩
    exact
      { grading_grading := by simp
        grading_differential := by simp
        grading_proj := by simp
        differential_differential := by simp
        augmentation_grading := by simp
        augmentation_differential := by simp
        exact := fun p _ hp => ⟨0, by simpa using hp.symm⟩
        surjective := by simp
        sum_proj := by simp
        proj_proj := fun k p => by split_ifs <;> simp
        proj_proj_of_ne := fun j k p h => by
          obtain rfl | hj := eq_or_ne j 0
          · simp [h.symm]
          · simp [hj]
        proj_differential_proj := by simp }
  | succ m ih =>
    have : Module.Finite Λ Y := .of_restrictScalars_finite R Λ Y
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' Λ Y
    have : Module.Projective R (Fin r → Λ) :=
      .of_equiv (DFinsupp.linearEquivFunOnFintype (R := R) (M := fun _ : Fin r => Λ))
    have hS : HasProjectiveDimensionLT (ModuleCat.of R (ker f)) (m + 1) :=
      ((shortExact_shortComplexKer (f := f.restrictScalars R) hf).hasProjectiveDimensionLT_X₃_iff
        m ((IsProjective.iff_projective (Fin r → Λ)).mp inferInstance)).mp hY
    have : Module.Finite R (ker f) := inferInstanceAs (Module.Finite R (ker (f.restrictScalars R)))
    obtain ⟨P, _, _, _, _, γ, d, ε, π, n, _, _, H, hl, hl'⟩ := ih (ker f) hS
    have hk : Function.Injective (ker f).subtype := (ker f).subtype_injective
    have hkf : Function.Exact (ker f).subtype f := f.exact_subtype_ker_map
    refine ⟨(Fin r → Λ) × P, _, _, _, inferInstance, _, _, _, _, _, inferInstance, inferInstance,
      H.cons hf, hl.cons hf hk hkf (i₁ := .inl _ _ _) (i₂ := .inr _ _ _)
        (p₁ := .fst _ _ _) (p₂ := .snd _ _ _) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp), hl'.cons (Extend.map_surjective hf) (Extend.map_injective hk)
          (Extend.map_exact hkf) (i₁ := Extend.map R S (.inl _ _ _))
          (i₂ := Extend.map R S (.inr _ _ _)) (p₁ := Extend.map R S (.fst _ _ _))
          (p₂ := Extend.map R S (.snd _ _ _)) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    all_goals
      intro x
      induction x using Extend.induction_on with
      | zero => simp
      | add x y h h' =>
        simp only [map_add, h, h']
        try abel
      | tmul s p => simp [← Extend.tmul_add, ← Extend.tmul_sub, Extend.tmul_zero]

end StatementNotions.GenusOne
