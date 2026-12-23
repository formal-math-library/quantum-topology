/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.MainEquivalence.InjectiveTorsion.AdaptedBasis
import Mathlib.Algebra.Lie.Prod
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Tactic.NoncommRing

/-!
# Coordinates from the comparison of frames

Let the derivations of an algebra `C` be the extension of scalars of a Lie algebra `E × k ^ r`,
where `E` is an associative algebra that acts from the right on an invertible element `g` of
`C ⊗ E`, and `k ^ r` acts on coordinates. If `E` is the sum of a subalgebra `B` and a nilpotent
ideal `N`, then `B` can act on `g` from the left instead, and `N × k ^ r` has coordinates.

## Main results

* `SatakeTheory.MainEquivalence.exists_frameCoordinates`
-/

open scoped TensorProduct

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SatakeTheory.MainEquivalence

/-- A projection `p` and a unit `g` give a linear equivalence: on the kernel of `p` it is the
identity, and on the image it is minus the conjugation by `g`. -/
private def twist {C R : Type*} [CommRing C] [Ring R] [Algebra C R] (p : R →ₐ[C] R)
    (hp : ∀ a, p (p a) = p a) {g v : R} (hg : g * v = 1) (hv : v * g = 1) : R ≃ₗ[C] R where
  toFun a := a - p a - v * p a * g
  map_add' a b := by
    rw [map_add]
    noncomm_ring
  map_smul' c a := by
    simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub, RingHom.id_apply]
  invFun a := a - p (g * a * v) - v * p (g * a * v) * g
  left_inv a := by
    have h1 : g * (a - p a - v * p a * g) * v = g * a * v - g * p a * v - p a := by
      simp only [mul_sub, sub_mul]
      rw [mul_assoc v, ← mul_assoc g, hg, one_mul, mul_assoc (p a), hg, mul_one]
    have h2 : p (g * (a - p a - v * p a * g) * v) = -p a := by
      rw [h1]
      simp only [map_sub, map_mul, hp]
      abel
    beta_reduce
    rw [h2]
    noncomm_ring
  right_inv a := by
    have h1 : p (v * p (g * a * v) * g) = p a := by
      have h2 := congrArg p hv
      rw [map_mul, map_one] at h2
      simp only [map_mul, hp]
      rw [← mul_assoc, ← mul_assoc, h2, one_mul, mul_assoc, h2, mul_one]
    have h2 : p (a - p (g * a * v) - v * p (g * a * v) * g) = -p (g * a * v) := by
      rw [map_sub, map_sub, h1, hp]
      abel
    beta_reduce
    rw [h2]
    noncomm_ring

/-- The projection to a subalgebra along an ideal. -/
private theorem exists_projection {k E B : Type*} [Field k] [Ring E] [Algebra k E] [Ring B]
    [Algebra k B] {N : Ideal E} [N.IsTwoSided] {s : B →ₐ[k] E} (hs : Function.Injective s)
    (hsN : IsCompl (LinearMap.range s.toLinearMap) (N.restrictScalars k)) :
    ∃ π : E →ₐ[k] B, (∀ x, π (s x) = x) ∧ (∀ x ∈ N, π x = 0) ∧ ∀ x, x - s (π x) ∈ N := by
  let f : B →ₐ[k] E ⧸ N := (Ideal.Quotient.mkₐ k N).comp s
  have h1 : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
    have h2 : s x ∈ N := Ideal.Quotient.eq_zero_iff_mem.1 hx
    exact hs ((Submodule.disjoint_def.1 hsN.disjoint _ ⟨x, rfl⟩ h2).trans (map_zero s).symm)
  have h2 : Function.Surjective f := fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨_, ⟨y, rfl⟩, n, hn, rfl⟩ :=
      Submodule.mem_sup.1 (hsN.sup_eq_top ▸ Submodule.mem_top (x := x))
    exact ⟨y, (Ideal.Quotient.eq.2 (by simpa using hn)).symm⟩
  let e := AlgEquiv.ofBijective f ⟨h1, h2⟩
  refine ⟨(e.symm : E ⧸ N →ₐ[k] B).comp (Ideal.Quotient.mkₐ k N), fun x => e.symm_apply_apply x,
    fun x hx => ?_, fun x => Ideal.Quotient.eq.1 (e.apply_symm_apply (Ideal.Quotient.mk N x)).symm⟩
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]

section Action

variable {k E W C : Type*} [Field k] [Ring E] [Algebra k E] [CommRing W] [Algebra k W] [CommRing C]
  [Algebra k C] [Algebra W C] [IsScalarTower k W C]

variable (k E) in
/-- The action of a derivation on the coefficients. -/
private abbrev act (D : Derivation W C C) : C ⊗[k] E →ₗ[k] C ⊗[k] E :=
  ((D : C →ₗ[W] C).restrictScalars k).rTensor E

private theorem act_tmul (D : Derivation W C C) (c : C) (x : E) :
    act k E D (c ⊗ₜ x) = D c ⊗ₜ x := rfl

private theorem act_mul (D : Derivation W C C) (a b : C ⊗[k] E) :
    act k E D (a * b) = act k E D a * b + a * act k E D b := by
  induction a with
  | zero => simp
  | add a a' h h' =>
    rw [add_mul, map_add, h, h', map_add]
    noncomm_ring
  | tmul c x =>
    induction b with
    | zero => simp
    | add b b' h h' =>
      rw [mul_add, map_add, h, h', map_add]
      noncomm_ring
    | tmul d y => simp [TensorProduct.add_tmul, mul_comm, add_comm]

private theorem act_lie (D D' : Derivation W C C) (a : C ⊗[k] E) :
    act k E ⁅D, D'⁆ a = act k E D (act k E D' a) - act k E D' (act k E D a) := by
  induction a with
  | zero => simp only [map_zero, sub_zero]
  | add a a' h h' =>
    simp only [map_add, h, h']
    abel
  | tmul c x => simp only [act_tmul, Derivation.commutator_apply, TensorProduct.sub_tmul]

/-- The value of a derivation is linear in the derivation. -/
private def value (a : C ⊗[k] E) : Derivation W C C →ₗ[C] C ⊗[k] E where
  toFun D := act k E D a
  map_add' D D' := by
    induction a with
    | zero => simp only [map_zero, add_zero]
    | add a a' h h' =>
      simp only [map_add, h, h']
      abel
    | tmul c x => simp only [act_tmul, Derivation.add_apply, TensorProduct.add_tmul]
  map_smul' c D := by
    induction a with
    | zero => simp only [map_zero, smul_zero]
    | add a a' h h' => simp only [map_add, h, h', smul_add]
    | tmul c x =>
      simp only [act_tmul, Derivation.smul_apply, TensorProduct.smul_tmul', RingHom.id_apply]

variable {r : ℕ} {κ : E × (Fin r → k) →ₗ[k] Derivation W C C} {g : C ⊗[k] E}
  (hκg : ∀ x, act k E (κ x) g = g * (1 ⊗ₜ x.1)) {t : Fin r → C}
  (ht : ∀ x i, κ x (t i) = algebraMap k C (x.2 i))

include hκg ht in
/-- Derivations are determined by their values on the frame and on the coordinates. -/
private theorem exists_values (hκ : IsBaseChange C κ) :
    ∃ Ψ : Derivation W C C ≃ₗ[C] (C ⊗[k] E) × (Fin r → C),
      (∀ D, act k E D g = g * (Ψ D).1 ∧ ∀ i, D (t i) = (Ψ D).2 i) ∧
        ∀ x, Ψ (κ x) = (1 ⊗ₜ x.1, fun i => algebraMap k C (x.2 i)) := by
  let Λ : C ⊗[k] (E × (Fin r → k)) ≃ₗ[C] (C ⊗[k] E) × (Fin r → C) :=
    (TensorProduct.prodRight k C C E (Fin r → k)).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl C _) (TensorProduct.piScalarRight k C C (Fin r)))
  let Ψ := hκ.equiv.symm.trans Λ
  have h1 (x) : Ψ (κ x) = (1 ⊗ₜ x.1, fun i => algebraMap k C (x.2 i)) := by
    rw [LinearEquiv.trans_apply, hκ.equiv_symm_apply]
    simp [Λ, Algebra.algebraMap_eq_smul_one]
  have h2 : value g = (LinearMap.mulLeft C g).comp ((LinearMap.fst C _ _).comp Ψ.toLinearMap) :=
    hκ.algHom_ext _ _ fun x => (hκg x).trans (by simp [h1])
  refine ⟨Ψ, fun D => ⟨congrArg (fun f => f D) h2, fun i => ?_⟩, h1⟩
  induction D using hκ.inductionOn with
  | zero => simp
  | tmul x => rw [ht, h1]
  | smul c D h => rw [Derivation.smul_apply, h, map_smul]; rfl
  | add D D' h h' => rw [Derivation.add_apply, h, h', map_add]; rfl

include hκg ht in
/-- Coordinates along an ideal. -/
private theorem exists_coordinate {N : Ideal E} {q : E →ₐ[k] E} (hqN : ∀ x ∈ N, q x = 0)
    (hq : ∀ x, x - q x ∈ N) (hqq : ∀ x, q (q x) = q x) (hg : IsUnit g)
    (f : E × (Fin r → k) →ₗ[k] k) :
    ∃ F : C, ∀ x, x.1 ∈ N → (∀ n ∈ N, f (n * x.1, 0) = 0) → κ x F = algebraMap k C (f x) := by
  obtain ⟨v, hgv, hvg⟩ := isUnit_iff_exists.1 hg
  let p : C ⊗[k] E →ₐ[C] C ⊗[k] E := Algebra.TensorProduct.map (AlgHom.id C C) q
  have hpt (c : C) (x : E) : p (c ⊗ₜ x) = c ⊗ₜ q x := rfl
  have hpp (a) : p (p a) = p a := by
    induction a with
    | zero => simp only [map_zero]
    | add a a' h h' => simp only [map_add, h, h']
    | tmul c x => rw [hpt, hpt, hqq]
  let φ : C ⊗[k] E →ₗ[k] C :=
    (TensorProduct.rid k C).toLinearMap ∘ₗ (f ∘ₗ LinearMap.inl k E _).lTensor C
  have hφ (c : C) (x : E) : φ (c ⊗ₜ x) = f (x, 0) • c := rfl
  refine ⟨φ (p v * g) + ∑ i, f (0, fun j => if i = j then 1 else 0) • t i, fun x hx hf => ?_⟩
  have h1 (a) : κ x (φ a) = φ (act k E (κ x) a) := by
    induction a with
    | zero => simp only [map_zero]
    | add a a' h h' => simp only [map_add, h, h']
    | tmul c y => rw [hφ, act_tmul, hφ, Derivation.map_smul_of_tower]
  have h2 (a) : act k E (κ x) (p a) = p (act k E (κ x) a) := by
    induction a with
    | zero => simp only [map_zero]
    | add a a' h h' => simp only [map_add, h, h']
    | tmul c y => rfl
  have h3 : p (act k E (κ x) v) = 0 := by
    have h3 : act k E (κ x) v * g + v * act k E (κ x) g = 0 := by
      rw [← act_mul, hvg, Algebra.TensorProduct.one_def, act_tmul, Derivation.map_one_eq_zero,
        TensorProduct.zero_tmul]
    rw [hκg, ← mul_assoc, hvg, one_mul] at h3
    have h4 := congrArg (fun a => p (a * v)) (eq_neg_of_add_eq_zero_left h3)
    beta_reduce at h4
    rwa [mul_assoc, hgv, mul_one, map_mul, map_neg, hpt, hqN _ hx, TensorProduct.tmul_zero,
      neg_zero, zero_mul] at h4
  have h4 (a) : φ (a * 1 ⊗ₜ x.1) = φ (p a * 1 ⊗ₜ x.1) := by
    induction a with
    | zero => simp only [map_zero]
    | add a a' h h' => simp only [map_add, add_mul, h, h']
    | tmul c y =>
      have h5 : f (y * x.1, 0) - f (q y * x.1, 0) = 0 := by
        rw [← map_sub, Prod.mk_sub_mk, ← sub_mul, sub_zero, hf _ (hq y)]
      rw [hpt, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hφ, hφ,
        sub_eq_zero.1 h5]
  have h5 : p (p v * g) = 1 := by rw [map_mul, hpp, ← map_mul, hvg, map_one]
  have h6 : f x = f (x.1, 0) + (f ∘ₗ LinearMap.inr k E _) x.2 := by
    rw [LinearMap.comp_apply, ← map_add, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  rw [map_add, h1, act_mul, h2, h3, zero_mul, zero_add, hκg, ← mul_assoc, h4, h5, one_mul, hφ]
  simp only [map_sum, Derivation.map_smul_of_tower, ht]
  rw [h6, LinearMap.pi_apply_eq_sum_univ, map_add, map_sum, Algebra.algebraMap_eq_smul_one]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [smul_eq_mul, mul_comm, map_mul, Algebra.smul_def]
  rfl

end Action

variable {k E B W C : Type u} [Field k] [Ring E] [Algebra k E] [Module.Finite k E] [Ring B]
  [Algebra k B] [CommRing W] [Algebra k W] [CommRing C] [Algebra k C] [Algebra W C]
  [IsScalarTower k W C] {N : Ideal E} [N.IsTwoSided] (hN : IsNilpotent N) {s : B →ₐ[k] E}
  (hs : Function.Injective s) (hsN : IsCompl (LinearMap.range s.toLinearMap) (N.restrictScalars k))
  {r : ℕ} {κ : E × (Fin r → k) →ₗ[k] Derivation W C C} (hκ : IsBaseChange C κ) {g : C ⊗[k] E}
  (hg : IsUnit g) (hκg : ∀ x, ((κ x : C →ₗ[W] C).restrictScalars k).rTensor E g = g * (1 ⊗ₜ x.1))
  {t : Fin r → C} (ht : ∀ x i, κ x (t i) = algebraMap k C (x.2 i))

include hN hs hsN hκ hg hκg ht in
/-- **Coordinates from the comparison of frames.**  Let the derivations of `C` over `W` be the
extension of scalars of a Lie algebra `E × k ^ r`, where `E` is an associative algebra that acts on
an invertible element of `C ⊗ E` from the right, and `k ^ r` on coordinates.  Let `N` be a nilpotent
ideal of `E` with a complementary subalgebra `B`.  Then `B`, acting from the left, and `N × k ^ r`
are a basis, too, and commute, and `N × k ^ r` has coordinates. -/
theorem exists_frameCoordinates :
    ∃ (𝔥 : LieSubalgebra k (E × (Fin r → k))) (d : ℕ) (b : Module.Basis (Fin d) k 𝔥) (F : Fin d → C)
      (κ' : B × 𝔥 →ₗ[k] Derivation W C C),
      IsBaseChange C κ' ∧ (∀ x y, κ' ⁅x, y⁆ = ⁅κ' x, κ' y⁆) ∧ (∀ y : 𝔥, κ' (0, y) = κ y) ∧
      (∀ i j, ⁅b i, b j⁆ ∈ Submodule.span k (b '' {l | l < i ∧ l < j})) ∧
      (∀ j, κ (b j) (F j) = 1) ∧ ∀ i j, i < j → κ (b i) (F j) = 0 := by
  obtain ⟨π, hπs, hπN, hπ⟩ := exists_projection hs hsN
  obtain ⟨v, hgv, hvg⟩ := isUnit_iff_exists.1 hg
  obtain ⟨Ψ, hΨ, hΨκ⟩ := exists_values hκg ht hκ
  have hext {D D' : Derivation W C C} (h1 : act k E D g = act k E D' g)
      (h2 : ∀ i, D (t i) = D' (t i)) : D = D' :=
    Ψ.injective (Prod.ext (hg.mul_right_inj.1 ((hΨ D).1.symm.trans (h1.trans (hΨ D').1)))
      (funext fun i => ((hΨ D).2 i).symm.trans ((h2 i).trans ((hΨ D').2 i))))
  let 𝔥 : LieSubalgebra k (E × (Fin r → k)) :=
    { idealPower k (Fin r → k) N 0 with
      lie_mem' := fun {x y} hx hy =>
        ⟨N.sub_mem (N.mul_mem_left _ hy.1) (N.mul_mem_left _ hx.1), trivial⟩ }
  have hπ𝔥 (x : B × 𝔥) : π (s x.1 + x.2.1.1) = x.1 := by
    rw [map_add, hπs, hπN _ x.2.2.1, add_zero]
  -- the new frame
  let θ : (B × 𝔥) ≃ₗ[k] E × (Fin r → k) :=
    { toFun := fun x => (s x.1 + x.2.1.1, x.2.1.2)
      map_add' := fun x y => by
        refine Prod.ext ?_ rfl
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        exact add_add_add_comm _ _ _ _
      map_smul' := fun c x => by
        refine Prod.ext ?_ rfl
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]
        rfl
      invFun := fun y => (π y.1, ⟨(y.1 - s (π y.1), y.2), hπ y.1, trivial⟩)
      left_inv := fun x => by
        refine Prod.ext (hπ𝔥 x) (Subtype.ext (Prod.ext ?_ rfl))
        change s x.1 + x.2.1.1 - s (π (s x.1 + x.2.1.1)) = _
        rw [hπ𝔥, add_sub_cancel_left]
      right_inv := fun y => Prod.ext (add_sub_cancel _ _) rfl }
  let p : C ⊗[k] E →ₐ[C] C ⊗[k] E := Algebra.TensorProduct.map (AlgHom.id C C) (s.comp π)
  have hp (a) : p (p a) = p a := by
    induction a with
    | zero => simp only [map_zero]
    | add a a' h h' => simp only [map_add, h, h']
    | tmul c x => exact congrArg (fun y => c ⊗ₜ[k] s y) (hπs (π x))
  let e : Derivation W C C ≃ₗ[C] Derivation W C C :=
    Ψ.trans (((twist p hp hgv hvg).prodCongr (.refl C _)).trans Ψ.symm)
  let κ' : B × 𝔥 →ₗ[k] Derivation W C C :=
    (e.restrictScalars k).toLinearMap ∘ₗ κ ∘ₗ θ.toLinearMap
  have hκ' (x) : Ψ (κ' x) = (1 ⊗ₜ x.2.1.1 - v * (1 ⊗ₜ s x.1) * g,
      fun i => algebraMap k C (x.2.1.2 i)) := by
    refine (Ψ.apply_symm_apply _).trans ?_
    change (twist p hp hgv hvg (Ψ (κ (θ x))).1, (Ψ (κ (θ x))).2) = _
    rw [hΨκ]
    refine Prod.ext ?_ rfl
    change (1 : C) ⊗ₜ[k] (s x.1 + x.2.1.1) - 1 ⊗ₜ[k] s (π (s x.1 + x.2.1.1)) -
      v * (1 ⊗ₜ[k] s (π (s x.1 + x.2.1.1))) * g = _
    rw [hπ𝔥, TensorProduct.tmul_add, add_sub_cancel_left]
  have hκ'g (x) : act k E (κ' x) g = g * (1 ⊗ₜ x.2.1.1) - 1 ⊗ₜ s x.1 * g := by
    rw [(hΨ _).1, hκ', mul_sub, ← mul_assoc, ← mul_assoc, hgv, one_mul]
  have hκ't (x i) : κ' x (t i) = algebraMap k C (x.2.1.2 i) := by rw [(hΨ _).2, hκ']
  obtain ⟨d, b, hb⟩ : ∃ (d : ℕ) (b : Module.Basis (Fin d) k 𝔥), ∀ i, ∀ x ∈ N,
      (x * (b i).1.1, 0) ∈ Submodule.span k ((fun l => (b l : E × (Fin r → k))) '' {l | l < i}) ∧
        ((b i).1.1 * x, 0) ∈
          Submodule.span k ((fun l => (b l : E × (Fin r → k))) '' {l | l < i}) :=
    exists_basis_idealPower (k := k) (V := Fin r → k) hN
  have hF (j) : ∃ F : C, ∀ i ≤ j, κ (b i) F = if i = j then 1 else 0 := by
    obtain ⟨f, hf⟩ := LinearMap.exists_extend (b.coord j)
    have hfb (i) : f (b i) = if i = j then 1 else 0 := by
      refine (congrArg (fun f => f (b i)) hf).trans ?_
      rw [b.coord_apply, b.repr_self, Finsupp.single_apply]
    obtain ⟨F, hF⟩ := exists_coordinate hκg ht (N := N) (q := s.comp π)
      (fun x hx => (congrArg s (hπN x hx)).trans (map_zero s)) hπ
      (fun x => congrArg s (hπs (π x))) hg f
    refine ⟨F, fun i hi => ?_⟩
    rw [hF _ (b i).2.1 fun n hn => ?_, hfb]
    · split_ifs
      exacts [map_one _, map_zero _]
    · refine (Submodule.span_le.2 ?_ : _ ≤ f.ker) (hb i n hn).1
      rintro _ ⟨l, hl, rfl⟩
      exact (hfb l).trans (if_neg (hl.trans_le hi).ne)
  choose F hF using hF
  refine ⟨𝔥, d, b, F, κ', ?_, fun x y => hext ?_ fun i => ?_, fun y => hext ?_ fun i => ?_,
    fun i j => ?_, fun j => (hF j j le_rfl).trans (if_pos rfl),
    fun i j hij => (hF j i hij.le).trans (if_neg hij.ne)⟩
  · refine (IsBaseChange.iff_of_equiv_comm θ.symm e (LinearMap.ext fun x => ?_)).1 hκ
    simp [κ']
  · rw [act_lie, hκ'g, hκ'g, hκ'g, map_sub, map_sub, act_mul, act_mul, act_mul, act_mul, hκ'g,
      hκ'g]
    simp only [act_tmul, Derivation.map_one_eq_zero, TensorProduct.zero_tmul, zero_mul, mul_zero,
      add_zero, zero_add]
    have h1 : (1 : C) ⊗ₜ[k] ⁅x, y⁆.2.1.1 =
        1 ⊗ₜ x.2.1.1 * 1 ⊗ₜ y.2.1.1 - 1 ⊗ₜ y.2.1.1 * 1 ⊗ₜ x.2.1.1 := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      exact TensorProduct.tmul_sub _ _ _
    have h2 : (1 : C) ⊗ₜ[k] s ⁅x, y⁆.1 = 1 ⊗ₜ s x.1 * 1 ⊗ₜ s y.1 - 1 ⊗ₜ s y.1 * 1 ⊗ₜ s x.1 := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul]
      exact (congrArg _ (map_sub s _ _)).trans (TensorProduct.tmul_sub _ _ _)
    rw [h1, h2]
    noncomm_ring
  · have h1 : ⁅x, y⁆.2.1.2 i = 0 := sub_eq_zero.2 (mul_comm _ _)
    rw [Derivation.commutator_apply, hκ't, hκ't, hκ't, IsScalarTower.algebraMap_apply k W C,
      IsScalarTower.algebraMap_apply k W C, IsScalarTower.algebraMap_apply k W C,
      Derivation.map_algebraMap, Derivation.map_algebraMap, sub_self, h1, map_zero, map_zero]
  · rw [hκ'g, map_zero, TensorProduct.tmul_zero, zero_mul, sub_zero]
    exact (hκg y).symm
  · rw [hκ't, ht]
  · have h1 : ((⁅b i, b j⁆ : 𝔥) : E × (Fin r → k)) =
        ((b i).1.1 * (b j).1.1, 0) - ((b j).1.1 * (b i).1.1, 0) :=
      Prod.ext rfl (funext fun _ => (sub_eq_zero.2 (mul_comm _ _)).trans (sub_zero 0).symm)
    have h2 : ((⁅b i, b j⁆ : 𝔥) : E × (Fin r → k)) ∈ Submodule.span k
        ((fun l => (b l : E × (Fin r → k))) '' {l | l < i ∧ l < j}) := by
      rw [h1]
      rcases le_total i j with h | h
      · have h2 : {l | l < i} ⊆ {l | l < i ∧ l < j} := fun l hl => ⟨hl, hl.trans_le h⟩
        exact Submodule.span_mono (Set.image_mono h2)
          (Submodule.sub_mem _ (hb i _ (b j).2.1).2 (hb i _ (b j).2.1).1)
      · have h2 : {l | l < j} ⊆ {l | l < i ∧ l < j} := fun l hl => ⟨hl.trans_le h, hl⟩
        exact Submodule.span_mono (Set.image_mono h2)
          (Submodule.sub_mem _ (hb j _ (b i).2.1).1 (hb j _ (b i).2.1).2)
    have h3 (S : Set (Fin d)) : (fun l => (b l : E × (Fin r → k))) '' S =
        𝔥.toSubmodule.subtype '' (b '' S) := (Set.image_image _ _ _).symm
    rw [h3, Submodule.span_image] at h2
    obtain ⟨y, hy, h4⟩ := h2
    rwa [← Subtype.ext h4]

end SatakeTheory.MainEquivalence
