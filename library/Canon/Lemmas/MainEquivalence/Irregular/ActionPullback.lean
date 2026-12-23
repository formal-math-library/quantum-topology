/-
Inverse images along the action of a group, as modules over functions.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Inverse images along actions

Let the functions on `G × Z` be free over those on `Z` through the action, with the functions on `G`
as coordinates. The inverse image of a module `L` on `Z` is then the tensor product of the functions
on `G` with `L`. So a map that acts on functions by a locally nilpotent map of those on `G`, and on
`L` by an injective map, is injective, also on open sets of `Z`.

## Main results

* `ActionPullback.exists_addEquiv_tensorProduct`: the inverse image.
* `ActionPullback.injective_of_map_tmul_away`: injective maps on open sets.
-/

noncomputable section

open scoped TensorProduct

/-- The sum of a locally nilpotent map and an injective one that commutes with it is injective. -/
theorem AddMonoidHom.injective_add_of_iterate {V : Type*} [AddCommGroup V] {f g : V →+ V}
    (hf : ∀ x, ∃ n, f^[n] x = 0) (hg : Function.Injective g) (hfg : ∀ x, f (g x) = g (f x)) :
    Function.Injective (f + g) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨n, hn⟩ := hf x
  induction n with
  | zero => exact hn
  | succ n ih =>
    refine ih (hg ?_)
    have h1 : f^[n] (g x) = g (f^[n] x) := Function.Commute.iterate_left hfg n x
    have h2 : g x = -f x := eq_neg_of_add_eq_zero_right hx
    rw [map_zero, ← h1, h2, iterate_map_neg, ← Function.iterate_succ_apply, hn, neg_zero]

/-- Locally nilpotent maps of one factor of a tensor product. -/
theorem LinearMap.exists_iterate_rTensor_eq_zero {k H L : Type*} [CommRing k] [AddCommGroup H]
    [Module k H] [AddCommGroup L] [Module k L] {f : H →ₗ[k] H} (hf : ∀ x, ∃ n, f^[n] x = 0)
    (z : H ⊗[k] L) : ∃ n, (f.rTensor L)^[n] z = 0 := by
  have h0 (n : ℕ) : (f.rTensor L)^[n] 0 = 0 := iterate_map_zero _ n
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, rfl⟩
  | tmul x l =>
    obtain ⟨n, hn⟩ := hf x
    refine ⟨n, ?_⟩
    have h1 (n : ℕ) : (f.rTensor L)^[n] (x ⊗ₜ l) = f^[n] x ⊗ₜ l := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
    rw [h1, hn, TensorProduct.zero_tmul]
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    rw [iterate_map_add, Function.iterate_add_apply _ m n y, hn, h0, add_comm m,
      Function.iterate_add_apply, hm, h0, add_zero]

namespace ActionPullback

/-- A map that acts on functions through the group is linear over the functions on the space. -/
theorem map_one_tmul_smul {k H C R L : Type*} [CommRing k] [CommRing H] [Algebra k H] [CommRing C]
    [Algebra k C] [CommRing R] [AddCommGroup L] [Module R L] [Algebra R (H ⊗[k] C)] {N : H →ₗ[k] H}
    {D : L → L} {f : (H ⊗[k] C) ⊗[R] L →+ (H ⊗[k] C) ⊗[R] L}
    (hf : ∀ q l, f (q ⊗ₜ l) = N.rTensor C q ⊗ₜ l + q ⊗ₜ D l) (c : C) (x : (H ⊗[k] C) ⊗[R] L) :
    f ((1 ⊗ₜ[k] c : H ⊗[k] C) • x) = (1 ⊗ₜ[k] c : H ⊗[k] C) • f x := by
  have h1 (q : H ⊗[k] C) : N.rTensor C (1 ⊗ₜ c * q) = 1 ⊗ₜ c * N.rTensor C q := by
    induction q using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | tmul h b => simp
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul q l =>
    rw [TensorProduct.smul_tmul', hf, hf, smul_add, smul_eq_mul, h1]
    rfl

section ActionMap

variable {k H R L : Type*} [Field k] [CommRing H] [Algebra k H] [CommRing R] [Algebra k R]
  [AddCommGroup L] [Module R L] [Module k L] [IsScalarTower k R L] [Algebra R (H ⊗[k] R)]
  {e : H ⊗[k] R ≃ₐ[H] H ⊗[k] R} (he : ∀ r, e (1 ⊗ₜ r) = algebraMap R (H ⊗[k] R) r)

include he

/-- **The inverse image along an action** is a tensor product with the functions on the group. -/
theorem exists_addEquiv_tensorProduct : ∃ J : H ⊗[k] L ≃+ (H ⊗[k] R) ⊗[R] L,
    ∀ h l, J (h ⊗ₜ l) = (h ⊗ₜ 1) ⊗ₜ l := by
  let E : R ⊗[k] H ≃ₗ[R] H ⊗[k] R :=
    { (TensorProduct.comm k R H).toAddEquiv.trans e.toAddEquiv with
      map_smul' := fun r x => by
        change e (TensorProduct.comm k R H (r • x)) = r • e (TensorProduct.comm k R H x)
        rw [Algebra.smul_def r (e _), ← he, ← map_mul]
        congr 1
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
        | tmul a h => simp [TensorProduct.smul_tmul'] }
  refine ⟨(TensorProduct.comm k H L).toAddEquiv.trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange k R R L H).symm.toAddEquiv.trans
      ((TensorProduct.congr (LinearEquiv.refl R L) E).toAddEquiv.trans
        (TensorProduct.comm R L _).toAddEquiv)), fun h l => ?_⟩
  refine congrArg (· ⊗ₜ[R] l) ?_
  exact e.commutes h

variable {N : H →ₗ[k] H} (hN : ∀ h, ∃ n, N^[n] h = 0) {D : L →ₗ[k] L} (hD : Function.Injective D)

include hN hD

/-- A map that acts on functions through the group and on elements of the module is injective. -/
theorem injective_of_map_tmul {f : (H ⊗[k] R) ⊗[R] L →+ (H ⊗[k] R) ⊗[R] L}
    (hf : ∀ q l, f (q ⊗ₜ l) = N.rTensor R q ⊗ₜ l + q ⊗ₜ D l) : Function.Injective f := by
  obtain ⟨J, hJ⟩ := exists_addEquiv_tensorProduct (L := L) he
  let δ : H ⊗[k] L →+ H ⊗[k] L :=
    (N.rTensor L).toAddMonoidHom + (D.lTensor H).toAddMonoidHom
  have hδ : Function.Injective δ := AddMonoidHom.injective_add_of_iterate
    (LinearMap.exists_iterate_rTensor_eq_zero hN)
    (Module.Flat.lTensor_preserves_injective_linearMap D hD) fun x => by
      change N.rTensor L (D.lTensor H x) = D.lTensor H (N.rTensor L x)
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        LinearMap.lTensor_comp_rTensor]
  have h1 (z : H ⊗[k] L) : f (J z) = J (δ z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul h l =>
      change _ = J (N h ⊗ₜ l + h ⊗ₜ D l)
      rw [hJ, hf, map_add, hJ, hJ]
      rfl
  intro x y hxy
  obtain ⟨x, rfl⟩ := J.surjective x
  obtain ⟨y, rfl⟩ := J.surjective y
  rw [h1, h1] at hxy
  exact congrArg J (hδ (J.injective hxy))

/-- A map that acts on functions through the group and on elements of the module is injective on
principal open sets. -/
theorem injective_of_map_tmul_away {f : (H ⊗[k] R) ⊗[R] L →+ (H ⊗[k] R) ⊗[R] L}
    (hf : ∀ q l, f (q ⊗ₜ l) = N.rTensor R q ⊗ₜ l + q ⊗ₜ D l) (g : R) {B : Type*} [CommRing B]
    [Algebra k B] [Algebra R B] [IsScalarTower k R B] [IsLocalization.Away g B]
    [Algebra R (H ⊗[k] B)] (hB : ∀ r, algebraMap R (H ⊗[k] B) r = Algebra.TensorProduct.map
      (AlgHom.id k H) (IsScalarTower.toAlgHom k R B) (algebraMap R (H ⊗[k] R) r))
    {f' : (H ⊗[k] B) ⊗[R] L →+ (H ⊗[k] B) ⊗[R] L}
    (hf' : ∀ q l, f' (q ⊗ₜ l) = N.rTensor B q ⊗ₜ l + q ⊗ₜ D l) : Function.Injective f' := by
  let ι := Algebra.TensorProduct.map (AlgHom.id k H) (IsScalarTower.toAlgHom k R B)
  let _ : Algebra (H ⊗[k] R) (H ⊗[k] B) := ι.toRingHom.toAlgebra
  have : IsScalarTower R (H ⊗[k] R) (H ⊗[k] B) := .of_algebraMap_eq hB
  have : IsScalarTower k (H ⊗[k] R) (H ⊗[k] B) := .of_algebraMap_eq fun x => (ι.commutes x).symm
  have : IsScalarTower H (H ⊗[k] R) (H ⊗[k] B) := .of_algebraMap_eq fun x => by
    change x ⊗ₜ 1 = ι (x ⊗ₜ 1)
    simp [ι]
  let U := (Submonoid.powers g).map (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := R))
  have hU : IsLocalization U (H ⊗[k] B) := IsLocalization.tensorProduct_tensorProduct_right k H
    (Submonoid.powers g) B (by
      ext r
      change ι (1 ⊗ₜ r) = 1 ⊗ₜ algebraMap R B r
      simp [ι])
  let μ := TensorProduct.AlgebraTensorModule.rTensor R L (Algebra.linearMap (H ⊗[k] R) (H ⊗[k] B))
  have h2 (x) : f' (μ x) = μ (f x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul q l =>
      rw [hf, map_add]
      refine (hf' (ι q) l).trans (congrArg (· ⊗ₜ[R] l + ι q ⊗ₜ[R] D l) ?_)
      induction q using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul h r => exact (Algebra.TensorProduct.map_tmul (AlgHom.id k H)
          (IsScalarTower.toAlgHom k R B) (N h) r).symm
  have h3 (c : R) (x : (H ⊗[k] B) ⊗[R] L) :
      ((1 : H) ⊗ₜ[k] c) • x = (1 ⊗ₜ[k] algebraMap R B c : H ⊗[k] B) • x := by
    rw [← algebraMap_smul (H ⊗[k] B) ((1 : H) ⊗ₜ[k] c) x]
    exact congrArg (· • x) (Algebra.TensorProduct.map_tmul (AlgHom.id k H)
      (IsScalarTower.toAlgHom k R B) 1 c)
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨⟨y, s⟩, hy⟩ := IsLocalizedModule.surj U μ x
  obtain ⟨c, -, hc⟩ := s.2
  have h4 : μ (f y) = 0 := by
    rw [← h2, ← hy]
    change f' ((s : H ⊗[k] R) • x) = 0
    rw [← hc]
    refine (congrArg f' (h3 c x)).trans ?_
    rw [map_one_tmul_smul hf', hx, smul_zero]
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff U μ).1 h4
  obtain ⟨c', -, hc'⟩ := t.2
  have h5 : t • y = 0 := by
    refine injective_of_map_tmul he hN hD hf (Eq.trans ?_ (map_zero f).symm)
    refine Eq.trans ?_ ht
    change f ((t : H ⊗[k] R) • y) = (t : H ⊗[k] R) • f y
    rw [← hc']
    exact map_one_tmul_smul hf c' y
  refine IsLocalizedModule.smul_injective μ s (IsLocalizedModule.smul_injective μ t ?_)
  change t • s • x = t • s • 0
  rw [hy, smul_zero, smul_zero]
  exact (μ.map_smul (t : H ⊗[k] R) y).symm.trans ((congrArg μ h5).trans (map_zero μ))

end ActionMap

end ActionPullback
