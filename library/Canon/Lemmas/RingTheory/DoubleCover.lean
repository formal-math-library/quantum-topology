/-
Morphisms that are finite near a point after an étale base change, and double covers.
-/
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.Tactic.LinearCombination

/-!
# Étale local double covers

A morphism of finite type is finite near a point which is isolated in its fibre, after an étale base
change (`Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq`).  Here this is said for points
with values in a field, and two functions that are a basis of the fibre become a basis nearby.  An
algebra with a basis `1`, `w` arises by adjoining a square root.

## Main results

* `RingTheory.exists_etale_finite`: a morphism is finite near a point isolated in its fibre.
* `RingTheory.exists_dvd_algebraMap`: a function without a zero at the single point over a point
  divides a function on the base.
* `RingTheory.exists_mul_eq_add_mul`: generators at a point generate nearby.
* `RingTheory.localization_basis`: a basis after inverting one function.
* `RingTheory.exists_algEquiv_adjoinRoot`: the square root.
-/

open Polynomial TensorProduct

namespace RingTheory

section Etale

attribute [local instance] RingHom.ker_isPrime Algebra.TensorProduct.rightAlgebra

/-- **Near a point that is isolated in its fibre a morphism is finite**, over an étale neighbourhood
of the image and with one point over the image. -/
theorem exists_etale_finite {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    [Algebra.FiniteType B R] {k : Type*} [Field k] (x : R →+* k)
    (hx : Function.Surjective (x.comp (algebraMap B R)))
    [Algebra.QuasiFiniteAt B (RingHom.ker x)] :
    ∃ (T F : Type) (_ : CommRing T) (_ : CommRing F) (_ : Algebra B T) (_ : Algebra R F)
      (_ : Algebra T F) (y : F →+* k), Algebra.Etale B T ∧ Algebra.Etale R F ∧ Module.Finite T F ∧
      (algebraMap T F).comp (algebraMap B T) = (algebraMap R F).comp (algebraMap B R) ∧
      y.comp (algebraMap R F) = x ∧
      (∀ Q : Ideal F, Q.IsPrime → Q.under T = (RingHom.ker y).under T → Q = RingHom.ker y) ∧
      ∀ f : F, ∃ r, f - algebraMap R F r ∈ ((RingHom.ker y).under T).map (algebraMap T F) := by
  let p : Ideal B := (RingHom.ker x).under B
  obtain ⟨T, _, _, _, P, _, _, e, he, P', _, _, hP', heP', hbij, hfin, huniq⟩ :=
    Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq p (RingHom.ker x)
  let κ : p.ResidueField →+* k := Ideal.ResidueField.lift p (x.comp (algebraMap B R))
    (fun a ha => ha) (fun a ha => isUnit_iff_ne_zero.2 ha)
  let τ : T →+* k := κ.comp ((RingEquiv.ofBijective _ hbij).symm.toRingHom.comp
    (algebraMap T P.ResidueField))
  have hτ (b : B) : τ (algebraMap B T b) = x (algebraMap B R b) := by
    have : (RingEquiv.ofBijective _ hbij).symm
        (algebraMap T P.ResidueField (algebraMap B T b)) = algebraMap B p.ResidueField b := by
      rw [RingEquiv.symm_apply_eq, ← IsScalarTower.algebraMap_apply]
      exact ((Ideal.ResidueField.mapₐ p P (Algebra.ofId _ _) (P.over_def p)).commutes b).symm
    exact (congrArg κ this).trans (Ideal.ResidueField.lift_algebraMap _ _ _ _ b)
  have hker : RingHom.ker τ = P := by
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot κ).1 κ.injective,
      ← RingHom.ker_eq_comap_bot, ← RingHom.comap_ker]
    erw [(RingHom.injective_iff_ker_eq_bot _).1 (RingEquiv.ofBijective _ hbij).symm.injective]
    rw [← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]
  let : Algebra B k := (x.comp (algebraMap B R)).toAlgebra
  let y₀ : T ⊗[B] R →ₐ[B] k := Algebra.TensorProduct.productMap ⟨τ, hτ⟩ ⟨x, fun _ => rfl⟩
  have hy₀ (t : T) (r : R) : y₀ (t ⊗ₜ r) = τ t * x r := rfl
  have hy : P' = RingHom.ker y₀ := by
    have : (RingHom.ker y₀).LiesOver P := by
      refine ⟨?_⟩
      rw [← hker]
      ext t
      simp [Ideal.mem_comap, hy₀, Algebra.TensorProduct.algebraMap_apply]
    refine Ideal.eq_of_comap_eq_comap_of_bijective_residueFieldMap hbij _ _ (hP'.trans ?_)
    ext r
    simp [hy₀]
  have hu : IsUnit (y₀ e) := isUnit_iff_ne_zero.2 fun h => heP' (hy ▸ h)
  let y : Localization.Away e →+* k := IsLocalization.Away.lift e (g := y₀.toRingHom) hu
  have hy' (z : T ⊗[B] R) : y (algebraMap _ _ z) = y₀ z := IsLocalization.Away.lift_eq e hu z
  have hsurj := IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem
    (S := Localization.Away e) e he
  have hyP : (RingHom.ker y).under T = P := by
    rw [← hker]
    ext t
    have := hy' (t ⊗ₜ 1)
    rw [hy₀, map_one, mul_one] at this
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, ← this]
    rfl
  have : Algebra.Etale R (T ⊗[B] R) := .of_equiv (Algebra.TensorProduct.commRight B R T)
  have : Algebra.Etale (T ⊗[B] R) (Localization.Away e) := .of_isLocalizationAway e
  refine ⟨T, Localization.Away e, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, y, inferInstance, .comp R (T ⊗[B] R) _, hfin, ?_, ?_, ?_, ?_⟩
  · ext b
    exact congrArg (algebraMap (T ⊗[B] R) (Localization.Away e))
      (Algebra.TensorProduct.tmul_one_eq_one_tmul b)
  · ext r
    refine (hy' (1 ⊗ₜ r)).trans ?_
    rw [hy₀, map_one, one_mul]
  · intro Q hQ h
    have := huniq (Q.under (T ⊗[B] R)) inferInstance ⟨by
      rw [← hyP, ← h]
      rfl⟩ fun h => hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h
        (IsLocalization.Away.algebraMap_isUnit e))
    refine Ideal.comap_injective_of_surjective _ hsurj ?_
    refine this.trans (hy.trans ?_)
    ext z
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, hy']
  · intro f
    obtain ⟨z, rfl⟩ := hsurj f
    rw [hyP]
    induction z with
    | zero => exact ⟨0, by simp⟩
    | add z z' h h' =>
      obtain ⟨r, hr⟩ := h
      obtain ⟨r', hr'⟩ := h'
      refine ⟨r + r', ?_⟩
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hr hr'
    | tmul t r =>
      obtain ⟨b, hb⟩ := hx (τ t)
      refine ⟨b • r, ?_⟩
      have ht : t - algebraMap B T b ∈ P := by
        rw [← hker, RingHom.mem_ker, map_sub, hτ, ← hb]
        exact sub_self _
      have e' : t ⊗ₜ r - (1 : T) ⊗ₜ[B] (b • r) = (t - algebraMap B T b) ⊗ₜ 1 * 1 ⊗ₜ r := by
        rw [← TensorProduct.smul_tmul, ← TensorProduct.sub_tmul, ← Algebra.algebraMap_eq_smul_one,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have := Ideal.mul_mem_right (algebraMap (T ⊗[B] R) (Localization.Away e) (1 ⊗ₜ r)) _
        (Ideal.mem_map_of_mem (algebraMap T (Localization.Away e)) ht)
      have h : algebraMap (T ⊗[B] R) (Localization.Away e) (t ⊗ₜ r) -
          algebraMap (T ⊗[B] R) (Localization.Away e) (1 ⊗ₜ (b • r)) =
          algebraMap (T ⊗[B] R) (Localization.Away e) ((t - algebraMap B T b) ⊗ₜ 1) *
            algebraMap (T ⊗[B] R) (Localization.Away e) (1 ⊗ₜ r) := by
        rw [← map_sub, e', map_mul]
      exact h ▸ this

end Etale

variable {T F k : Type*} [CommRing T] [CommRing F] [Field k] [Algebra T F]

/-- Over a point with a single preimage a function that does not vanish at the preimage divides a
function on the base that does not vanish. -/
theorem exists_dvd_algebraMap [Module.Finite T F] {y : F →+* k}
    (hy : Function.Surjective (y.comp (algebraMap T F)))
    (huniq : ∀ Q : Ideal F, Q.IsPrime → Q.under T = (RingHom.ker y).under T → Q = RingHom.ker y)
    {f : F} (hf : y f ≠ 0) : ∃ h : T, y (algebraMap T F h) = 1 ∧ f ∣ algebraMap T F h := by
  have htop : Ideal.span {f} ⊔ ((RingHom.ker y).under T).map (algebraMap T F) = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    have hker : (RingHom.ker y).under T = RingHom.ker (y.comp (algebraMap T F)) :=
      RingHom.comap_ker _ _
    have hmax : ((RingHom.ker y).under T).IsMaximal :=
      hker ▸ RingHom.ker_isMaximal_of_surjective _ hy
    have := huniq M hM.isPrime (hmax.eq_of_le (hM.isPrime.under T).ne_top
      (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans hle))).symm
    exact hf (this.le (hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self f))))
  obtain ⟨h, hh, hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := (RingHom.ker y).under T) (N := (Ideal.span {f}).restrictScalars T) Module.Finite.fg_top
    le_rfl (by rw [Ideal.smul_top_eq_map, ← Submodule.restrictScalars_sup, htop]; rfl)
  refine ⟨h, ?_, ?_⟩
  · have : y (algebraMap T F (h - 1)) = 0 := hh
    rwa [map_sub, map_sub, map_one, map_one, sub_eq_zero] at this
  · have := hle (Submodule.smul_mem_pointwise_smul 1 _ _ trivial)
    rw [← Algebra.algebraMap_eq_smul_one] at this
    exact Ideal.mem_span_singleton.1 this

/-- **Generators at a point generate nearby.** -/
theorem exists_mul_eq_add_mul [Module.Finite T F] {y : F →+* k}
    (hdvd : ∀ f : F, y f ≠ 0 → ∃ h : T, y (algebraMap T F h) = 1 ∧ f ∣ algebraMap T F h) {w : F}
    (hw : ∀ f : F, ∃ u : F, y u ≠ 0 ∧ ∃ a b : T,
      u * (f - (algebraMap T F a + algebraMap T F b * w)) ∈
        ((RingHom.ker y).under T).map (algebraMap T F)) :
    ∃ g : T, y (algebraMap T F g) = 1 ∧ ∀ f : F, ∃ a b : T,
      algebraMap T F g * f = algebraMap T F a + algebraMap T F b * w := by
  let π : T × T →ₗ[T] F :=
    (Algebra.linearMap T F).coprod ((LinearMap.mulRight T w).comp (Algebra.linearMap T F))
  obtain ⟨g, hg, hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := (RingHom.ker y).under T) (N := LinearMap.range π) (N' := (⊤ : Submodule T F))
    Module.Finite.fg_top le_rfl (by
      intro f _
      obtain ⟨u, hu, a, b, h⟩ := hw f
      obtain ⟨t, ht, c, hc⟩ := hdvd u hu
      rw [Ideal.smul_top_eq_map]
      have e : f = π (a, b) + (algebraMap T F t * (f - π (a, b)) -
          algebraMap T F (t - 1) * (f - π (a, b))) := by
        rw [map_sub, map_one]
        ring
      rw [e]
      refine add_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right (sub_mem ?_ ?_))
      · rw [hc, mul_right_comm]
        exact Ideal.mul_mem_right _ _ h
      · refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
        change y (algebraMap T F (t - 1)) = 0
        rw [map_sub, map_sub, ht, map_one, map_one, sub_self])
  refine ⟨g, ?_, fun f => ?_⟩
  · have : y (algebraMap T F (g - 1)) = 0 := hg
    rwa [map_sub, map_sub, map_one, map_one, sub_eq_zero] at this
  · obtain ⟨⟨a, b⟩, h⟩ := hle (Submodule.smul_mem_pointwise_smul f g ⊤ trivial)
    exact ⟨a, b, ((Algebra.smul_def g f).symm.trans h.symm)⟩

/-- Generators and independence up to multiples of `g` become a basis where `g` is invertible. -/
theorem localization_basis {g : T} {w : F}
    (hgen : ∀ f : F, ∃ a b : T, algebraMap T F g * f = algebraMap T F a + algebraMap T F b * w)
    (hind : ∀ a b : T, algebraMap T F a + algebraMap T F b * w = 0 → g * a = 0 ∧ g * b = 0)
    {T' F' : Type*} [CommRing T'] [CommRing F'] [Algebra T T'] [Algebra F F'] [Algebra T' F']
    [Algebra T F'] [IsScalarTower T T' F'] [IsScalarTower T F F'] [IsLocalization.Away g T']
    [IsLocalization.Away (algebraMap T F g) F'] :
    (∀ f : F', ∃ a b : T', algebraMap T' F' a + algebraMap T' F' b * algebraMap F F' w = f) ∧
      ∀ a b : T', algebraMap T' F' a + algebraMap T' F' b * algebraMap F F' w = 0 →
        a = 0 ∧ b = 0 := by
  have hT (t : T) : algebraMap T' F' (algebraMap T T' t) = algebraMap F F' (algebraMap T F t) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hg : IsUnit (algebraMap T T' g) := IsLocalization.Away.algebraMap_isUnit g
  refine ⟨fun f => ?_, fun a b h => ?_⟩
  · obtain ⟨n, f₀, hf⟩ := IsLocalization.Away.surj (algebraMap T F g) f
    obtain ⟨a, b, e⟩ := hgen f₀
    obtain ⟨u, hu⟩ := (hg.pow (n + 1))
    refine ⟨↑u⁻¹ * algebraMap T T' a, ↑u⁻¹ * algebraMap T T' b,
      (u.isUnit.map (algebraMap T' F')).mul_left_cancel ?_⟩
    rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, u.mul_inv_cancel_left, u.mul_inv_cancel_left,
      hT, hT, ← map_mul, ← map_add, ← e, hu, map_pow, hT, map_mul, ← hf]
    ring
  · obtain ⟨n, a₀, ha⟩ := IsLocalization.Away.surj g a
    obtain ⟨m, b₀, hb⟩ := IsLocalization.Away.surj g b
    have h' : algebraMap F F' (algebraMap T F (g ^ m * a₀) + algebraMap T F (g ^ n * b₀) * w) =
        algebraMap F F' 0 := by
      rw [map_add, map_mul (algebraMap F F'), ← hT, ← hT, map_mul (algebraMap T T'),
        map_mul (algebraMap T T'), ← ha, ← hb, map_zero]
      simp only [map_mul, map_pow]
      linear_combination algebraMap T' F' (algebraMap T T' g) ^ (n + m) * h
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (algebraMap T F g) h'
    obtain ⟨h1, h2⟩ := hind (g ^ k * (g ^ m * a₀)) (g ^ k * (g ^ n * b₀)) (by
      rw [mul_zero, ← map_pow, mul_add, ← mul_assoc, ← map_mul, ← map_mul] at hk
      exact hk)
    have h0 (c : T') (c₀ : T) (n m : ℕ) (hc : c * algebraMap T T' g ^ n = algebraMap T T' c₀)
        (h : g * (g ^ k * (g ^ m * c₀)) = 0) : c = 0 := by
      have := congrArg (algebraMap T T') h
      rwa [map_mul, map_mul, map_mul, map_zero, map_pow, map_pow, ← hc, hg.mul_right_eq_zero,
        (hg.pow _).mul_right_eq_zero, (hg.pow _).mul_right_eq_zero,
        (hg.pow _).mul_left_eq_zero] at this
    exact ⟨h0 a a₀ n m ha h1, h0 b b₀ m n hb h2⟩

/-- The coefficients of the elements of an extended ideal, for a basis `1`, `w`. -/
theorem mem_of_add_mul_mem_map {w : F}
    (hgen : ∀ f : F, ∃ a b : T, algebraMap T F a + algebraMap T F b * w = f)
    (hind : ∀ a b : T, algebraMap T F a + algebraMap T F b * w = 0 → a = 0 ∧ b = 0) {I : Ideal T}
    {a b : T} (h : algebraMap T F a + algebraMap T F b * w ∈ I.map (algebraMap T F)) :
    a ∈ I ∧ b ∈ I := by
  have key (z : F) (hz : z ∈ I.map (algebraMap T F)) :
      ∃ a ∈ I, ∃ b ∈ I, algebraMap T F a + algebraMap T F b * w = z := by
    induction hz using Submodule.span_induction with
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    | mem z hz =>
      obtain ⟨c, hc, rfl⟩ := hz
      exact ⟨c, hc, 0, zero_mem _, by simp⟩
    | add z z' _ _ hz hz' =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      obtain ⟨a', ha', b', hb', rfl⟩ := hz'
      refine ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', ?_⟩
      rw [map_add, map_add]
      ring
    | smul f z _ hz =>
      obtain ⟨c, hc, d, hd, rfl⟩ := hz
      obtain ⟨a, b, rfl⟩ := hgen f
      obtain ⟨p, q, hpq⟩ := hgen (w ^ 2)
      refine ⟨a * c + p * (b * d), add_mem (I.mul_mem_left _ hc) (I.mul_mem_left _
        (I.mul_mem_left _ hd)), a * d + b * c + q * (b * d), add_mem (add_mem (I.mul_mem_left _ hd)
        (I.mul_mem_left _ hc)) (I.mul_mem_left _ (I.mul_mem_left _ hd)), ?_⟩
      simp only [map_add, map_mul, smul_eq_mul]
      linear_combination algebraMap T F b * algebraMap T F d * hpq
  obtain ⟨a', ha, b', hb, h⟩ := key _ h
  obtain ⟨h1, h2⟩ := hind (a - a') (b - b') (by
    rw [map_sub, map_sub]
    linear_combination -h)
  rw [sub_eq_zero.1 h1, sub_eq_zero.1 h2]
  exact ⟨ha, hb⟩

/-- **An algebra with a basis `1`, `w` is a double cover**: it arises by adjoining a square root. -/
theorem exists_algEquiv_adjoinRoot {w : F}
    (hgen : ∀ f : F, ∃ a b : T, algebraMap T F a + algebraMap T F b * w = f)
    (hind : ∀ a b : T, algebraMap T F a + algebraMap T F b * w = 0 → a = 0 ∧ b = 0) {a m : T}
    (hw : algebraMap T F a + algebraMap T F (2 * m) * w = w ^ 2) :
    ∃ e : F ≃ₐ[T] AdjoinRoot (X ^ 2 - C (a + m ^ 2)),
      e w = AdjoinRoot.root (X ^ 2 - C (a + m ^ 2)) + algebraMap T _ m := by
  let f : T[X] := X ^ 2 - C (a + m ^ 2)
  let e : AdjoinRoot f →ₐ[T] F := AdjoinRoot.liftAlgHom f (Algebra.ofId T F)
    (w - algebraMap T F m) (by
      simp only [f, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      change (w - algebraMap T F m) ^ 2 - algebraMap T F (a + m ^ 2) = 0
      rw [sub_sq, ← hw, map_add, map_mul, map_pow, map_ofNat]
      ring)
  have hf : f.Monic := monic_X_pow_sub_C _ two_ne_zero
  have he (a b : T) : e (algebraMap T _ a + algebraMap T _ b * AdjoinRoot.root f) =
      algebraMap T F (a - b * m) + algebraMap T F b * w := by
    rw [map_add, map_mul, e.commutes, e.commutes, AdjoinRoot.liftAlgHom_root, map_sub, map_mul]
    ring
  have hbij : Function.Bijective e := by
    refine ⟨(injective_iff_map_eq_zero e).2 fun z hz => ?_, fun z => ?_⟩
    · have hdeg : (AdjoinRoot.modByMonicHom hf z).natDegree ≤ 1 := by
        nontriviality T
        obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
        rw [AdjoinRoot.modByMonicHom_mk, ← Nat.lt_succ_iff]
        refine (natDegree_modByMonic_lt p hf fun h => ?_).trans_eq natDegree_X_pow_sub_C
        have := congrArg natDegree h
        rw [natDegree_X_pow_sub_C, natDegree_one] at this
        exact two_ne_zero this
      obtain ⟨b, a, h⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
      have hz' : z = algebraMap T _ a + algebraMap T _ b * AdjoinRoot.root f := by
        rw [← AdjoinRoot.mk_leftInverse hf z, h, map_add, map_mul, AdjoinRoot.mk_X, add_comm]
        rfl
      rw [hz', he] at hz
      obtain ⟨h1, rfl⟩ := hind _ _ hz
      rw [zero_mul, sub_zero] at h1
      rw [hz', h1, map_zero, zero_mul, zero_add]
    · obtain ⟨a, b, rfl⟩ := hgen z
      exact ⟨algebraMap T _ (a + b * m) + algebraMap T _ b * AdjoinRoot.root f, by
        rw [he, add_sub_cancel_right]⟩
  refine ⟨(AlgEquiv.ofBijective e hbij).symm, ?_⟩
  rw [AlgEquiv.symm_apply_eq, AlgEquiv.ofBijective_apply, map_add, e.commutes,
    AdjoinRoot.liftAlgHom_root, sub_add_cancel]

end RingTheory
