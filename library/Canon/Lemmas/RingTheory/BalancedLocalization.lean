import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Module.LocalizedModule.Away

/-!
# Balanced pairings and localization

A pairing on a bimodule and a module, linear on the left and balanced in the middle, extends to
the localizations at powers of an element `f`, provided that `f` acts invertibly on the values and
from the right on the localized bimodule. So a tensor product over the middle ring localizes from
the left.

## Main results

* `IsLocalizedModule.Away.exists_balanced_lift`: the extended pairing.
-/

variable {R : Type*} [CommRing R] {T T' M M' G : Type*} [AddCommGroup T] [Module R T]
  [AddCommGroup T'] [Module R T'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup G] [Module R G] {f : R}

omit [Module R M] in
/-- If `f` is invertible on `G`, it is invertible on additive maps into `G`. -/
theorem isUnit_algebraMap_end_addMonoidHom (hG : IsUnit (algebraMap R (Module.End R G) f))
    (x : Submonoid.powers f) :
    IsUnit (algebraMap R (Module.End R (M →+ G)) (x : R)) := by
  obtain ⟨_, n, rfl⟩ := x
  rw [map_pow]
  refine IsUnit.pow n ((Module.End.isUnit_iff _).2 ?_)
  have h := (Module.End.isUnit_iff _).1 hG
  refine ⟨fun φ ψ e => AddMonoidHom.ext fun m => h.1 (DFunLike.congr_fun e m), fun φ => ?_⟩
  let e := LinearEquiv.ofBijective (algebraMap R (Module.End R G) f) h
  exact ⟨e.symm.toLinearMap.toAddMonoidHom.comp φ,
    AddMonoidHom.ext fun m => e.apply_symm_apply (φ m)⟩

/-- A pairing which is linear on the left and balanced extends to the localizations of both
sides, and stays balanced. -/
theorem IsLocalizedModule.Away.exists_balanced_lift (hG : IsUnit (algebraMap R (Module.End R G) f))
    (ρT : T →ₗ[R] T') [IsLocalizedModule (Submonoid.powers f) ρT]
    (ρM : M →ₗ[R] M') [IsLocalizedModule (Submonoid.powers f) ρM]
    (right : R → Module.End R T) (right' : R →+* Module.End R T')
    (hright : ∀ r t, ρT (right r t) = right' r (ρT t)) (hf : IsUnit (right' f))
    (b : T →ₗ[R] M →+ G) (hb : ∀ r t m, b (right r t) m = b t (r • m)) :
    ∃ b' : T' →+ M' →+ G, (∀ t m, b' (ρT t) (ρM m) = b t m) ∧
      (∀ (r : R) (q : T') y, b' (r • q) y = r • b' q y) ∧
      ∀ r q y, b' (right' r q) y = b' q (r • y) := by
  have hu := isUnit_algebraMap_end_addMonoidHom (M := M) hG
  let Φ := IsLocalizedModule.lift (Submonoid.powers f) ρT b hu
  have hΦ : ∀ t, Φ (ρT t) = b t := fun t =>
    LinearMap.congr_fun (IsLocalizedModule.lift_comp (Submonoid.powers f) ρT b hu) t
  have hbal : ∀ r q m, Φ (right' r q) m = Φ q (r • m) := by
    intro r
    let S : Module.End R (M →+ G) :=
      { toFun := fun φ => φ.comp (DistribSMul.toAddMonoidHom M r)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have e : Φ ∘ₗ right' r = S ∘ₗ Φ := IsLocalizedModule.ext (Submonoid.powers f) ρT hu
      (LinearMap.ext fun t => AddMonoidHom.ext fun m => by
        change Φ (right' r (ρT t)) m = Φ (ρT t) (r • m)
        rw [← hright, hΦ, hΦ, hb])
    exact fun q m => DFunLike.congr_fun (LinearMap.congr_fun e q) m
  let u : Module.End R T' := ↑hf.unit⁻¹
  have hu₁ : ∀ n q, right' (f ^ n) ((u ^ n) q) = q := fun n q => by
    have h : Commute (right' f) u := hf.mul_val_inv.trans hf.val_inv_mul.symm
    rw [← Module.End.mul_apply, map_pow, ← h.mul_pow, hf.mul_val_inv, one_pow,
      Module.End.one_apply]
  have hu₂ : ∀ n r q, right' r ((u ^ n) q) = (u ^ n) (right' r q) := fun n r q => by
    have h : Commute (right' r) (hf.unit : Module.End R T') :=
      (Commute.all r f).map right'
    rw [← Module.End.mul_apply, (h.units_inv_right.pow_right n).eq, Module.End.mul_apply]
  have hwd : ∀ (y : M') n m n' m', f ^ n • y = ρM m → f ^ n' • y = ρM m' → ∀ q : T',
      Φ ((u ^ n) q) m = Φ ((u ^ n') q) m' := by
    intro y n m n' m' h h' q
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers f) ρM).1
      (show ρM (f ^ n' • m) = ρM (f ^ n • m') by
        rw [map_smul, map_smul, ← h, ← h', smul_comm])
    change f ^ k • f ^ n' • m = f ^ k • f ^ n • m' at hk
    let q₀ := (u ^ (k + n' + n)) q
    have h₁ : (u ^ n) q = right' (f ^ (k + n')) q₀ := by
      rw [show q₀ = (u ^ (k + n')) ((u ^ n) q) by
        rw [← Module.End.mul_apply, ← pow_add], hu₁]
    have h₂ : (u ^ n') q = right' (f ^ (k + n)) q₀ := by
      rw [show q₀ = (u ^ (k + n)) ((u ^ n') q) by
        rw [← Module.End.mul_apply, ← pow_add, add_right_comm], hu₁]
    rw [h₁, h₂, hbal, hbal, pow_add, pow_add, mul_smul, mul_smul, hk]
  have hex : ∀ y : M', ∃ (n : ℕ) (m : M), f ^ n • y = ρM m := fun y => by
    obtain ⟨⟨m, _, n, rfl⟩, h⟩ := IsLocalizedModule.surj (Submonoid.powers f) ρM y
    exact ⟨n, m, h⟩
  choose N D hD using hex
  let e : T' → M' → G := fun q y => Φ ((u ^ N y) q) (D y)
  have he : ∀ q y n m, f ^ n • y = ρM m → e q y = Φ ((u ^ n) q) m := fun q y n m h =>
    hwd y _ _ n m (hD y) h q
  let b' : T' →+ M' →+ G := AddMonoidHom.mk'
    (fun q => AddMonoidHom.mk' (e q) fun y z => by
      rw [he q (y + z) (N y + N z) (f ^ N z • D y + f ^ N y • D z) (by
          rw [map_add, map_smul, map_smul, ← hD, ← hD, smul_add, smul_smul, smul_smul,
            ← pow_add, ← pow_add, add_comm (N z) (N y)]),
        he q y (N y + N z) (f ^ N z • D y) (by
          rw [map_smul, ← hD, smul_smul, ← pow_add, add_comm]),
        he q z (N y + N z) (f ^ N y • D z) (by rw [map_smul, ← hD, smul_smul, ← pow_add]),
        map_add])
    fun q q' => AddMonoidHom.ext fun y => by
      change e (q + q') y = e q y + e q' y
      simp only [e, map_add, AddMonoidHom.add_apply]
  refine ⟨b', fun t m => ?_, fun r q y => ?_, fun r q y => ?_⟩
  · change e (ρT t) (ρM m) = b t m
    rw [he _ _ 0 m (by rw [pow_zero, one_smul]), pow_zero, Module.End.one_apply, hΦ]
  · change Φ ((u ^ N y) (r • q)) (D y) = r • Φ ((u ^ N y) q) (D y)
    rw [map_smul, map_smul]
    rfl
  · change Φ ((u ^ N y) (right' r q)) (D y) = e q (r • y)
    rw [he q (r • y) (N y) (r • D y) (by rw [map_smul, ← hD, smul_comm]), ← hbal, hu₂]
