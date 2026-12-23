import Canon.Lemmas.QuantumAffine.CategoryO.BorelModes
import Canon.Lemmas.QuantumAffine.CategoryO.Simple
import Canon.Lemmas.QuantumAffine.Borel.TensorSeparation
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelModules
import Canon.QuantumGroup.QuantumAffineBorelClasses

/-!
# The grading twist of the prefundamental modules

The twist by a spectral parameter `a` of the simple module of an ℓ-weight is the simple module of
the ℓ-weight with `z` replaced by `a z`, so `L^+_{i,a}` is the twist of `L^+_{i,1}`.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.isGradingTwist_prefundamental`.
* `QuantumGroup.QuantumAffine.CategoryO.finrank_weightSpace_prefundamental_eq`.
-/

open Module
open scoped ModuleCat

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The twist by a spectral parameter keeps the Borel algebra. -/
theorem scale_mem_borel (a : ℂˣ) {u : QuantumLoop C q} (hu : u ∈ borel C q) :
    Loop.scale C q a u ∈ borel C q := by
  suffices h : borel C q ≤ (borel C q).comap (Loop.scale C q a) from h hu
  refine Algebra.adjoin_le ?_
  rintro _ (⟨s, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, j, hlj, rfl⟩)
  · show Loop.scale C q a (toLoop C q (k C q s i)) ∈ borel C q
    have h : Loop.scale C q a (toLoop C q (k C q s i)) = toLoop C q (k C q s i) := by
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact Loop.scale_kgen a i
      · exact congrArg Units.val (congrArg (·⁻¹) (Units.ext (Loop.scale_kgen a i) :
          Units.map (Loop.scale C q a : QuantumLoop C q →* QuantumLoop C q) (Loop.kgen C q i) =
            Loop.kgen C q i))
    exact h.symm ▸ (Borel.k C q s i).2
  · show Loop.scale C q a (toLoop C q (x C q 1 i 0)) ∈ borel C q
    rw [show toLoop C q (x C q 1 i 0) = Loop.xgen C q 1 i 0 from rfl, Loop.scale_xgen]
    exact Subalgebra.smul_mem _ (Borel.e C q i).2 _
  · show Loop.scale C q a (toLoop C q (eZero C q l j)) ∈ borel C q
    rw [scale_toLoop_eZero]
    refine Subalgebra.smul_mem (borel C q) ?_ _
    exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, hlj, rfl⟩))

variable (C q) in
/-- The twist of the Borel algebra by a spectral parameter. -/
noncomputable def gradingTwist (a : ℂˣ) : borel C q →ₐ[ℂ] borel C q :=
  ((Loop.scale C q a).comp (borel C q).val).codRestrict (borel C q) fun b => scale_mem_borel a b.2

/-- The value of the twist. -/
theorem coe_gradingTwist (a : ℂˣ) (b : borel C q) :
    (gradingTwist C q a b : QuantumLoop C q) = Loop.scale C q a (b : QuantumLoop C q) :=
  rfl

/-- The twist fixes the `e_i`. -/
theorem gradingTwist_e (a : ℂˣ) (i : I) : gradingTwist C q a (Borel.e C q i) = Borel.e C q i :=
  Subtype.ext <| by
    rw [coe_gradingTwist]
    refine (Loop.scale_xgen a 1 i 0).trans ?_
    rw [zpow_zero, Units.val_one, one_smul]
    rfl

/-- The twist fixes the `k_i^{±1}`. -/
theorem gradingTwist_k (a : ℂˣ) (s : ℤˣ) (i : I) :
    gradingTwist C q a (Borel.k C q s i) = Borel.k C q s i :=
  Subtype.ext <| by
    rw [coe_gradingTwist]
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact Loop.scale_kgen a i
    · exact congrArg Units.val (congrArg (·⁻¹) (Units.ext (Loop.scale_kgen a i) :
        Units.map (Loop.scale C q a : QuantumLoop C q →* QuantumLoop C q) (Loop.kgen C q i) =
          Loop.kgen C q i))

/-- The twist is onto. -/
theorem gradingTwist_surjective (a : ℂˣ) : Function.Surjective (gradingTwist C q a) := by
  have h : (Loop.scale C q a).comp (Loop.scale C q a⁻¹) = AlgHom.id ℂ _ := by
    refine Loop.algHom_ext (fun s i r => ?_) (fun i r => ?_) fun i => ?_
    · simp [smul_smul, inv_mul_cancel₀ (zpow_ne_zero r a.ne_zero)]
    · simp [smul_smul, inv_mul_cancel₀ (zpow_ne_zero r a.ne_zero)]
    · simp
  exact fun b => ⟨gradingTwist C q a⁻¹ b, Subtype.ext (AlgHom.congr_fun h (b : QuantumLoop C q))⟩

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

omit hC hind in
/-- The twist multiplies `φ⁺_{i,m}` by `a^m`. -/
theorem gradingTwist_phi (a : ℂˣ) (i : I) (m : ℕ)
    (h : toLoop C q (phi C q 1 i (m : ℤ)) ∈ borel C q) :
    gradingTwist C q a ⟨_, h⟩ = ((a : ℂ) ^ m) • (⟨_, h⟩ : borel C q) := by
  refine Subtype.ext ?_
  rw [coe_gradingTwist, SetLike.val_smul]
  rcases m with - | m
  · simp only [Nat.cast_zero, phi_zero, pow_zero, one_smul]
    exact Loop.scale_kgen a i
  have hqi : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h => hq (h.of_pow (C.d_pos i).ne')
  set δ : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
  have hδ : δ ≠ 0 := by
    show (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0
    rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hqi i)
  have e := map_x_commutator (toLoop_cHalf_one C q) i 0 ((m + 1 : ℕ) : ℤ)
  rw [zero_add, phi_eq_zero i (s := -1) (n := ((m + 1 : ℕ) : ℤ)) (by simp; omega), map_zero,
    sub_zero] at e
  have hx : ∀ s r, Loop.scale C q a (toLoop C q (x C q s i r)) =
      ((a ^ r : ℂˣ) : ℂ) • toLoop C q (x C q s i r) := fun s r => Loop.scale_xgen a s i r
  have e' := congrArg (Loop.scale C q a) e
  simp only [map_sub, map_mul, map_smul, hx, zpow_zero, Units.val_one, one_smul, smul_mul_assoc,
    mul_smul_comm, ← smul_sub] at e'
  rw [e, smul_comm, zpow_natCast, Units.val_pow_eq_pow_val] at e'
  exact (smul_right_injective _ (inv_ne_zero hδ) e').symm

/-- **`L^+_{i,a}` is the twist of `L^+_{i,1}`.** -/
theorem isGradingTwist_prefundamental (i : I) (a b : ℂˣ) {L L' : ModuleCat.{0} (borel C q)}
    (hL : Borel.IsSimpleOfLWeight C q L (Borel.prefundamentalLWeight i b 1))
    (hL' : Borel.IsSimpleOfLWeight C q L' (Borel.prefundamentalLWeight i (a * b) 1)) :
    Borel.IsGradingTwist C q a L L' := by
  classical
  obtain ⟨hs, -, v, hgen, he, hphi⟩ := hL
  obtain ⟨hs', -, v', hgen', he', hphi'⟩ := hL'
  have hne : ∀ {V : ModuleCat.{0} (borel C q)} {v : V}, IsSimpleModule (borel C q) V →
      Submodule.span (borel C q) {v} = ⊤ → v ≠ 0 := by
    rintro V v hs hgen rfl
    have := IsSimpleModule.nontrivial (borel C q) V
    rw [Submodule.span_zero_singleton] at hgen
    exact bot_ne_top hgen
  have hv0 := hne hs hgen
  have hv0' := hne hs' hgen'
  let σ : borel C q →ₐ[ℂ] End ℂ L := (Algebra.lsmul ℂ ℂ L).comp (gradingTwist C q a)
  let W := RepModule.cat σ
  let e : L ≃ₗ[ℂ] W := RepModule.toCat σ
  have hsmul : ∀ (c : borel C q) (x : L), c • e x = e (gradingTwist C q a c • x) := fun _ _ => rfl
  have hW : IsSimpleModule (borel C q) W := by
    obtain ⟨hnt, hsur⟩ := isSimpleModule_iff_toSpanSingleton_surjective.1 hs
    refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨e.symm.toEquiv.nontrivial,
      fun x hx y => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨c, hc⟩ := hsur x (fun h => hx (by rw [h, map_zero])) y
    obtain ⟨c', rfl⟩ := gradingTwist_surjective a c
    exact ⟨c', (hsmul c' x).trans (congrArg e hc)⟩
  have hvW : IsHighestVector C q (Borel.prefundamentalLWeight i (a * b) 1) (e v) := by
    refine ⟨fun p => by rw [hsmul, gradingTwist_e, he, map_zero], fun p m h => ?_⟩
    rw [hsmul, gradingTwist_phi hq, smul_assoc, (hphi p m).2, smul_smul, map_smul]
    congr 1
    rcases eq_or_ne p i with rfl | hp
    · simp only [Borel.prefundamentalLWeight, Function.update_self, if_true]
      rcases m with - | - | m
      · simp
      · simp [PowerSeries.coeff_one]
      · simp [PowerSeries.coeff_one]
    · simp only [Borel.prefundamentalLWeight, Function.update_of_ne hp, Pi.one_apply,
        PowerSeries.coeff_one]
      split_ifs with hm <;> simp [hm]
  obtain ⟨f⟩ := nonempty_linearEquiv_of_simple (borelModes (fun i h => hq
    (h.of_pow (C.d_pos i).ne')) hC hind) hC (fun i h => hq (h.of_pow (C.d_pos i).ne')) hvW
    ⟨he', fun p m h => (hphi' p m).2⟩ (e.map_eq_zero_iff.not.2 hv0) hv0'
  have key : ∀ (c : borel C q) (x : L), c • f (e x) = f (e (gradingTwist C q a c • x)) :=
    fun c x => by rw [← map_smul, hsmul]
  refine ⟨e.trans (f.restrictScalars ℂ), fun x => ⟨fun s p => ?_, fun p => ?_, fun l j h => ?_⟩⟩
  · simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, key, gradingTwist_k]
  · simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, key, gradingTwist_e]
  · rw [← map_smul]
    simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, key]
    rw [← smul_assoc]
    refine congrArg (fun c : borel C q => f (e (c • x))) (Subtype.ext ?_)
    rw [SetLike.val_smul, coe_gradingTwist, scale_toLoop_eZero]

omit hC hind hq in
/-- A twist has the weight spaces of the module. -/
theorem finrank_weightSpace_of_isGradingTwist {a : ℂˣ} {M N : ModuleCat.{0} (borel C q)}
    (h : Borel.IsGradingTwist C q a M N) (ω : I → ℂˣ) :
    finrank ℂ (Borel.weightSpace C q N ω) = finrank ℂ (Borel.weightSpace C q M ω) := by
  obtain ⟨φ, hφ⟩ := h
  refine (LinearEquiv.finrank_eq (φ.ofSubmodules _ _ ?_)).symm
  ext x
  obtain ⟨y, rfl⟩ := φ.surjective x
  simp only [Submodule.mem_map_equiv, φ.symm_apply_apply, mem_weightSpace, ← (hφ y).1,
    ← map_smul, φ.injective.eq_iff]

/-- The prefundamental modules of one node have the same weight spaces. -/
theorem finrank_weightSpace_prefundamental_eq (i : I) (a b : ℂˣ)
    {L L' : ModuleCat.{0} (borel C q)}
    (hL : Borel.IsSimpleOfLWeight C q L (Borel.prefundamentalLWeight i a 1))
    (hL' : Borel.IsSimpleOfLWeight C q L' (Borel.prefundamentalLWeight i b 1)) (ω : I → ℂˣ) :
    finrank ℂ (Borel.weightSpace C q L ω) = finrank ℂ (Borel.weightSpace C q L' ω) :=
  (finrank_weightSpace_of_isGradingTwist (isGradingTwist_prefundamental hC hind hq i (b * a⁻¹) a
    hL (by rwa [inv_mul_cancel_right])) ω).symm

end QuantumGroup.QuantumAffine.CategoryO
