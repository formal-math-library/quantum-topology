/-
Derivations along a homomorphism to a group of shifts, and the first cohomology of a kernel.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Module.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic

/-!
# Derivations along shifts

Let `φ` map a group to `A`.  A derivation along `φ` gives each element a function on `A`, read on a
product from the right and shifted by what has been read.  It is the same as a cochain on the cover
of `φ`, and on the kernel each of its values is a homomorphism.

For `A = ℤ` and a group with generators that `φ` sends into `[-M, M]` and relators of length `ℓ`,
a homomorphism of the kernel that vanishes on the lifts of the generators at the levels in
`[-ℓ M, ℓ M]` splits into a part above and a part below.  When the homomorphisms of the kernel to
`ℚ` form a finite-dimensional space both parts vanish, so its dimension is at most
`2 ℓ M + 1` times the number of generators.

## Main results

* `LowDimensionalTopology.Tower.exists_shiftDerivation`: derivations from values on generators.
* `LowDimensionalTopology.Tower.finrank_kerHom_le`: the bound.
-/

open Multiplicative

noncomputable section

namespace LowDimensionalTopology.Tower

variable {A G κ : Type*} [AddCommGroup A] [Group G]

/-- A derivation along `φ`: the value of a product is read from the right. -/
def IsShiftDerivation (φ : G →* Multiplicative A) (D : G → A → ℚ) : Prop :=
  ∀ x y i, D (x * y) i = D y i + D x (i + (φ y).toAdd)

namespace IsShiftDerivation

variable {φ : G →* Multiplicative A} {D D' : G → A → ℚ}

/-- A derivation vanishes at one. -/
theorem map_one (h : IsShiftDerivation φ D) (i : A) : D 1 i = 0 := by
  have := h 1 1 i
  rw [one_mul, _root_.map_one, toAdd_one, add_zero] at this
  linarith

/-- The value at an inverse. -/
theorem map_inv (h : IsShiftDerivation φ D) (x : G) (i : A) :
    D x⁻¹ i = -D x (i - (φ x).toAdd) := by
  have := h x x⁻¹ i
  rw [mul_inv_cancel, h.map_one, _root_.map_inv, toAdd_inv, ← sub_eq_add_neg] at this
  linarith

/-- Conjugation shifts the values on the kernel. -/
theorem map_conj (h : IsShiftDerivation φ D) {x : G} (hx : φ x = 1) (g : G) (i : A) :
    D (g * x * g⁻¹) i = D x (i - (φ g).toAdd) := by
  rw [h, h g x, h.map_inv, hx, toAdd_one, add_zero, _root_.map_inv, toAdd_inv, ← sub_eq_add_neg]
  ring

/-- The values of a derivation on the kernel are additive. -/
theorem map_mul_of_mem_ker (h : IsShiftDerivation φ D) (x : G) {y : G} (hy : φ y = 1) (i : A) :
    D (x * y) i = D y i + D x i := by
  rw [h, hy, toAdd_one, add_zero]

/-- Derivations form a space. -/
theorem add_smul (h : IsShiftDerivation φ D) (h' : IsShiftDerivation φ D') (a : ℚ) :
    IsShiftDerivation φ (a • D + D') := fun x y i => by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h x y i, h' x y i]
  ring

/-- A derivation read through a homomorphism. -/
theorem comp {H : Type*} [Group H] (h : IsShiftDerivation φ D) (π : H →* G) :
    IsShiftDerivation (φ.comp π) fun w => D (π w) := fun x y i => by
  simp only [_root_.map_mul, MonoidHom.comp_apply, h (π x) (π y) i]

/-- A derivation of a group with given generators is determined by them. -/
theorem eq_of_forall (h : IsShiftDerivation φ D) (h' : IsShiftDerivation φ D')
    {π : FreeGroup κ →* G} (hπ : Function.Surjective π)
    (heq : ∀ s i, D (π (FreeGroup.of s)) i = D' (π (FreeGroup.of s)) i) : D = D' := by
  funext x
  obtain ⟨w, rfl⟩ := hπ x
  induction w using FreeGroup.induction_on with
  | C1 => funext i; rw [_root_.map_one, h.map_one, h'.map_one]
  | of s => exact funext (heq s)
  | inv_of s _ => funext i; rw [_root_.map_inv, h.map_inv, h'.map_inv]; exact congrArg _ (heq s _)
  | mul x y hx hy => funext i; rw [_root_.map_mul, h, h', congrFun hx, congrFun hy]

end IsShiftDerivation

/-- The shift of the pairs of a place and a value by `a`, adding `f` at the place that is left. -/
def shiftAdd (a : A) (f : A → ℚ) : Equiv.Perm (A × ℚ) where
  toFun p := (p.1 + a, p.2 + f p.1)
  invFun p := (p.1 - a, p.2 - f (p.1 - a))
  left_inv p := by simp
  right_inv p := by simp

/-- **Free derivations.**  Any values on the free generators extend. -/
theorem exists_freeDerivation (σ : FreeGroup κ →* Multiplicative A) (f : κ → A → ℚ) :
    ∃ D, IsShiftDerivation σ D ∧ ∀ s, D (FreeGroup.of s) = f s := by
  set T : FreeGroup κ →* Equiv.Perm (A × ℚ) :=
    FreeGroup.lift fun s => shiftAdd (σ (FreeGroup.of s)).toAdd (f s)
  have hT : ∀ w i q, T w (i, q) = (i + (σ w).toAdd, q + (T w (i, 0)).2) := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of s => simp [T, shiftAdd]
    | inv_of s _ => simp [T, shiftAdd, Equiv.Perm.inv_def, sub_eq_add_neg]
    | mul x y hx hy =>
      intro i q
      have h0 := hy i 0
      rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hy i q, hx, h0, hx (i + _) (0 + _),
        map_mul, toAdd_mul]
      simp only [Prod.mk.injEq]
      exact ⟨by abel, by ring⟩
  refine ⟨fun w i => (T w (i, 0)).2, fun x y i => ?_, fun s => ?_⟩
  · simp only [map_mul, Equiv.Perm.mul_apply]
    rw [hT y i 0, hT x _ (0 + _), zero_add]
  · funext i
    simp [T, shiftAdd]

/-- **Derivations of a presented group.**  Values on the generators whose free derivation vanishes
on the relators give a derivation. -/
theorem exists_shiftDerivation {φ : G →* Multiplicative A} {π : FreeGroup κ →* G}
    (hπ : Function.Surjective π) {R : Set (FreeGroup κ)} (hker : π.ker ≤ Subgroup.normalClosure R)
    (hone : ∀ w ∈ R, π w = 1) {F : FreeGroup κ → A → ℚ}
    (hF : IsShiftDerivation (φ.comp π) F) (hR : ∀ w ∈ R, ∀ i, F w i = 0) :
    ∃ D, IsShiftDerivation φ D ∧ ∀ w, D (π w) = F w := by
  let H : Subgroup (FreeGroup κ) :=
    { carrier := {w | φ (π w) = 1 ∧ ∀ i, F w i = 0}
      mul_mem' := fun {x y} hx hy => ⟨by rw [map_mul, map_mul, hx.1, hy.1, mul_one], fun i => by
        rw [hF.map_mul_of_mem_ker x hy.1, hx.2, hy.2, add_zero]⟩
      one_mem' := ⟨by simp, hF.map_one⟩
      inv_mem' := fun {x} hx => ⟨by rw [map_inv, map_inv, hx.1, inv_one], fun i => by
        rw [hF.map_inv, hx.2, neg_zero]⟩ }
  have : H.Normal := ⟨fun x hx g => ⟨by simp [hx.1], fun i => by
    rw [hF.map_conj (φ := φ.comp π) hx.1 g, hx.2]⟩⟩
  have hkH : ∀ u, π u = 1 → ∀ i, F u i = 0 := fun u hu =>
    (Subgroup.normalClosure_le_normal (N := H)
      (fun w hw => ⟨by rw [hone w hw, map_one], hR w hw⟩) (hker hu)).2
  choose sec hsec using hπ
  have heq : ∀ w, F (sec (π w)) = F w := fun w => funext fun i => by
    have hu : π (sec (π w) * w⁻¹) = 1 := by rw [map_mul, map_inv, hsec, mul_inv_cancel]
    conv_lhs => rw [← inv_mul_cancel_right (sec (π w)) w, hF, hkH _ hu, add_zero]
  refine ⟨fun x => F (sec x), fun x y i => ?_, heq⟩
  have h := hF (sec x) (sec y) i
  rw [← congrFun (heq (sec x * sec y)) i, map_mul, hsec, hsec] at h
  simpa [hsec] using h

/-- The values of a derivation on a word read the generators near the starting level only. -/
theorem freeDerivation_congr {σ : FreeGroup κ →* Multiplicative ℤ} {F F' : FreeGroup κ → ℤ → ℚ}
    (hF : IsShiftDerivation σ F) (hF' : IsShiftDerivation σ F') {M : ℕ}
    (hM : ∀ s, (σ (FreeGroup.of s)).toAdd.natAbs ≤ M) :
    ∀ (L : List (κ × Bool)) (i : ℤ), (∀ s j, (j - i).natAbs ≤ L.length * M →
      F (FreeGroup.of s) j = F' (FreeGroup.of s) j) →
      F (FreeGroup.mk L) i = F' (FreeGroup.mk L) i ∧
        (σ (FreeGroup.mk L)).toAdd.natAbs ≤ L.length * M := by
  intro L
  induction L with
  | nil =>
    intro i _
    rw [← FreeGroup.one_eq_mk, hF.map_one, hF'.map_one]
    simp
  | cons p L ih =>
    intro i h
    obtain ⟨s, e⟩ := p
    obtain ⟨h1, h2⟩ := ih i fun s j hj => h s j (hj.trans
      (Nat.mul_le_mul_right M (Nat.le_succ _)))
    have hcons : FreeGroup.mk ((s, e) :: L) = FreeGroup.mk [(s, e)] * FreeGroup.mk L := by
      rw [FreeGroup.mul_mk]; rfl
    have hlen : ((s, e) :: L).length * M = L.length * M + M := Nat.succ_mul _ _
    have hs := hM s
    rw [hcons, hF, hF', h1, map_mul, toAdd_mul, hlen]
    rw [hlen] at h
    cases e with
    | false =>
      have he : FreeGroup.mk [(s, false)] = (FreeGroup.of s)⁻¹ := by
        simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      rw [he, hF.map_inv, hF'.map_inv, h s _ (by omega), map_inv, toAdd_inv]
      exact ⟨rfl, by omega⟩
    | true =>
      rw [show FreeGroup.mk [(s, true)] = FreeGroup.of s from rfl, h s _ (by omega)]
      exact ⟨rfl, by omega⟩

/-- Homomorphisms of the kernel to the rationals. -/
abbrev KerHom (φ : G →* Multiplicative A) : Type _ := Additive φ.ker →+ ℚ

/-- A finitely generated kernel has a finite-dimensional space of homomorphisms. -/
theorem finiteDimensional_kerHom {φ : G →* Multiplicative A} [Group.FG φ.ker] :
    FiniteDimensional ℚ (KerHom φ) := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 (inferInstance : Group.FG φ.ker)
  have : Finite S := hfin
  let f : KerHom φ →ₗ[ℚ] (S → ℚ) :=
    { toFun := fun ψ s => ψ (Additive.ofMul (s : φ.ker))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective f fun ψ ψ' h => AddMonoidHom.ext fun x => ?_
  have heq : MonoidHom.eqLocus (AddMonoidHom.toMultiplicativeRight ψ)
      (AddMonoidHom.toMultiplicativeRight ψ') = ⊤ := by
    rw [eq_top_iff, ← hS, Subgroup.closure_le]
    exact fun y hy => congrArg Multiplicative.ofAdd (congrFun h ⟨y, hy⟩)
  exact congrArg Multiplicative.toAdd (heq.ge (Subgroup.mem_top x.toMul))

/-- The kernel of a map that does not kill a central element is finitely generated. -/
theorem fg_ker_of_central [Group.FG G] {φ : G →* Multiplicative ℤ} {h : G}
    (hh : ∀ x, Commute h x) (hd : φ h ≠ 1) : Group.FG φ.ker := by
  set d := (φ h).toAdd
  have hd0 : d ≠ 0 := fun e => hd (toAdd.injective (e.trans toAdd_one.symm))
  have : NeZero d.natAbs := ⟨Int.natAbs_ne_zero.2 hd0⟩
  set H := ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod d.natAbs))).comp φ).ker
  have hdiv : ∀ x : H, d ∣ (φ x).toAdd := fun x => Int.natAbs_dvd.1
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 x.2)
  set u : H → ℤ := fun x => (φ x).toAdd / d
  have hu : ∀ x : H, (φ x).toAdd = u x * d := fun x => (Int.ediv_mul_cancel (hdiv x)).symm
  let f : H →* φ.ker :=
    MonoidHom.mk' (fun x => ⟨(x : G) * h ^ (-u x), toAdd.injective (by
      rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hu, toAdd_one, smul_eq_mul]
      ring)⟩) fun x y => by
      have hxy : u (x * y) = u x + u y := by
        simp only [u, Subgroup.coe_mul, map_mul, toAdd_mul, Int.add_ediv_of_dvd_left (hdiv x)]
      refine Subtype.ext ?_
      simp only [Subgroup.coe_mul, hxy, neg_add, zpow_add]
      rw [((hh y).zpow_left (-u x)).symm.mul_mul_mul_comm]
  refine Group.fg_of_surjective (f := f) fun x => ⟨⟨x.1, by simp [H, MonoidHom.mem_ker.1 x.2]⟩,
    Subtype.ext ?_⟩
  simp [f, u, MonoidHom.mem_ker.1 x.2]

section Bound

variable [Fintype κ] {φ : G →* Multiplicative ℤ} {π : FreeGroup κ →* G}
  (hπ : Function.Surjective π) {t : G} (ht : φ t = ofAdd 1)

include hπ ht

/-- A derivation that vanishes on the generators below the level `0` vanishes on the kernel. -/
theorem eq_zero_of_supported [Group.FG φ.ker] {D : G → ℤ → ℚ}
    (hD : IsShiftDerivation φ D) (hsupp : ∀ s, ∀ j < 0, D (π (FreeGroup.of s)) j = 0) {x : G}
    (hx : φ x = 1) (i : ℤ) : D x i = 0 := by
  classical
  have := finiteDimensional_kerHom (φ := φ)
  let V : ℤ → Submodule ℚ (KerHom φ) := fun n =>
    { carrier := {ψ | ∃ D, IsShiftDerivation φ D ∧ (∀ s, ∀ j < n, D (π (FreeGroup.of s)) j = 0) ∧
        ∀ y : φ.ker, ψ (Additive.ofMul y) = D y 0}
      add_mem' := by
        rintro ψ ψ' ⟨D, h1, h2, h3⟩ ⟨D', h1', h2', h3'⟩
        exact ⟨(1 : ℚ) • D + D', h1.add_smul h1' 1, fun s j hj => by simp [h2 s j hj, h2' s j hj],
          fun y => by simp [h3 y, h3' y]⟩
      zero_mem' := ⟨0, fun x y i => by simp, fun s j _ => rfl, fun y => rfl⟩
      smul_mem' := by
        rintro a ψ ⟨D, h1, h2, h3⟩
        exact ⟨a • D + 0, h1.add_smul (fun x y i => by simp) a,
          fun s j hj => by simp [h2 s j hj], fun y => by simp [h3 y]⟩ }
  -- conjugation by `t` carries each of the spaces onto the next
  let c : φ.ker ≃* φ.ker := MulAut.conjNormal t
  let S : KerHom φ →ₗ[ℚ] KerHom φ :=
    { toFun := fun ψ => ψ.comp (MonoidHom.toAdditive c.toMonoidHom)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hSinj : Function.Injective S := fun ψ ψ' h => AddMonoidHom.ext fun y => by
    simpa [S] using DFunLike.congr_fun h (Additive.ofMul (c.symm y.toMul))
  have hsucc : ∀ n, V (n + 1) ≤ (V n).map S := by
    rintro n ψ ⟨D, h1, h2, h3⟩
    let ψ₀ : KerHom φ := AddMonoidHom.mk' (fun y => D (y.toMul : G) 1) fun y z => by
      show D ((y.toMul : G) * z.toMul) 1 = _
      rw [h1.map_mul_of_mem_ker _ z.toMul.2, add_comm]
    refine ⟨ψ₀, ⟨fun g j => D g (j + 1), fun a b j => ?_, fun s j hj => h2 s _ (by omega),
      fun y => by simp [ψ₀]⟩, AddMonoidHom.ext fun y => ?_⟩
    · show D (a * b) (j + 1) = _
      rw [h1, add_right_comm]
    · show D ((c y.toMul : φ.ker) : G) 1 = ψ y
      rw [MulAut.conjNormal_apply, h1.map_conj y.toMul.2, ht, toAdd_ofAdd, sub_self]
      exact (h3 _).symm
  have hle : ∀ n, V (n + 1) ≤ V n := fun n ψ ⟨D, h1, h2, h3⟩ =>
    ⟨D, h1, fun s j hj => h2 s j (by omega), h3⟩
  have hback : ∀ n, (V n).map S ≤ V (n + 1) := by
    rintro n _ ⟨ψ, ⟨D, h1, h2, h3⟩, rfl⟩
    refine ⟨fun g j => D g (j - 1), fun a b j => ?_, fun s j hj => h2 s _ (by omega), fun y => ?_⟩
    · show D (a * b) (j - 1) = _
      rw [h1, sub_add_eq_add_sub]
    · show ψ (Additive.ofMul (c y)) = D y (0 - 1)
      rw [h3, MulAut.conjNormal_apply, h1.map_conj y.2, ht, toAdd_ofAdd]
  have heq : ∀ n, V (n + 1) = V n := fun n =>
    Submodule.eq_of_le_of_finrank_eq (hle n) <| by
      rw [le_antisymm (hsucc n) (hback n)]
      exact ((V n).equivMapOfInjective S hSinj).finrank_eq.symm
  have hall : ∀ n : ℕ, V n = V 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.cast_succ, heq, ih]
  -- so the class of the derivation lives above every level
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, m = i := ⟨i, rfl⟩
  set y : G := t ^ (-m) * x * (t ^ (-m))⁻¹
  have hy : φ y = 1 := by simp [y, hx]
  have hyx : D y 0 = D x m := by
    rw [hD.map_conj hx, map_zpow, ht, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one, zero_sub,
      neg_neg]
  let ψ : KerHom φ := AddMonoidHom.mk' (fun z => D (z.toMul : G) 0) fun z w => by
    show D ((z.toMul : G) * w.toMul) 0 = _
    rw [hD.map_mul_of_mem_ker _ w.toMul.2, add_comm]
  obtain ⟨w, hw⟩ := hπ y
  set M := Finset.univ.sup fun s => (φ (π (FreeGroup.of s))).toAdd.natAbs
  obtain ⟨L, rfl⟩ : ∃ L, FreeGroup.mk L = w := Quot.exists_rep w
  have hmem : ψ ∈ V ((L.length * M + 1 : ℕ) : ℤ) := by
    rw [hall]
    exact ⟨D, hD, hsupp, fun z => rfl⟩
  obtain ⟨D', h1, h2, h3⟩ := hmem
  have h4 := (freeDerivation_congr (h1.comp π) (F' := fun _ _ => 0) (fun a b j => by simp)
    (M := M) (fun s => Finset.le_sup (f := fun s => (φ (π (FreeGroup.of s))).toAdd.natAbs)
      (Finset.mem_univ s)) L 0 fun s j hj => h2 s j (by omega)).1
  simp only [hw] at h4
  have h5 := h3 ⟨y, hy⟩
  rw [← hyx]
  exact h5.trans h4

/-- **The bound on the homomorphisms of the kernel.** -/
theorem finrank_kerHom_le [Group.FG φ.ker] {R : Set (FreeGroup κ)}
    (hker : π.ker ≤ Subgroup.normalClosure R) {M ℓ : ℕ}
    (hM : ∀ s, (φ (π (FreeGroup.of s))).toAdd.natAbs ≤ M)
    (hR : ∀ w ∈ R, π w = 1 ∧ ∃ L, FreeGroup.mk L = w ∧ L.length ≤ ℓ) :
    Module.finrank ℚ (KerHom φ) ≤ Fintype.card κ * (2 * (ℓ * M) + 1) := by
  classical
  have := finiteDimensional_kerHom (φ := φ)
  -- the lift of an element that starts at a level
  have hk : ∀ (g : G) (i : ℤ), t ^ (-(i + (φ g).toAdd)) * g * t ^ i ∈ φ.ker := fun g i => by
    refine toAdd.injective ?_
    simp only [map_mul, map_zpow, ht, toAdd_mul, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one,
      toAdd_one]
    ring
  let lift : G → ℤ → φ.ker := fun g i => ⟨_, hk g i⟩
  have hlift : ∀ a b i, lift (a * b) i = lift a (i + (φ b).toAdd) * lift b i := fun a b i => by
    refine Subtype.ext ?_
    simp only [lift, Subgroup.coe_mul, map_mul, toAdd_mul]
    group
  let E : KerHom φ → G → ℤ → ℚ := fun ψ g i => ψ (Additive.ofMul (lift g i))
  have hE : ∀ ψ, IsShiftDerivation φ (E ψ) := fun ψ a b i => by
    simp only [E, hlift, ofMul_mul, map_add]
    ring
  set J := Finset.Icc (-((ℓ * M : ℕ) : ℤ)) (ℓ * M : ℕ)
  let Φ : KerHom φ →ₗ[ℚ] (κ × J → ℚ) :=
    { toFun := fun ψ p => E ψ (π (FreeGroup.of p.1)) p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine le_of_le_of_eq (LinearMap.finrank_le_finrank_of_injective (f := Φ)
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun ψ hψ => ?_))) ?_
  swap
  · simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, J,
      Int.card_Icc]
    congr 1
    omega
  have hband : ∀ s, ∀ j ∈ J, E ψ (π (FreeGroup.of s)) j = 0 := fun s j hj =>
    congrFun hψ (s, ⟨j, hj⟩)
  -- the part above and the part below
  let f : Bool → κ → ℤ → ℚ := fun e s j =>
    if (0 ≤ j ↔ e) then E ψ (π (FreeGroup.of s)) j else 0
  have hex : ∀ e, ∃ D, IsShiftDerivation φ D ∧ ∀ s, D (π (FreeGroup.of s)) = f e s := by
    intro e
    obtain ⟨F, hF, hFf⟩ := exists_freeDerivation (φ.comp π) (f e)
    suffices hrel : ∀ w ∈ R, ∀ i, F w i = 0 by
      obtain ⟨D, hD, hDF⟩ := exists_shiftDerivation hπ hker (fun w hw => (hR w hw).1) hF hrel
      exact ⟨D, hD, fun s => (hDF _).trans (hFf s)⟩
    intro w hw i
    obtain ⟨hw1, L, rfl, hL⟩ := hR w hw
    have hLM : L.length * M ≤ ℓ * M := Nat.mul_le_mul_right M hL
    by_cases he : (0 ≤ i ↔ e)
    · refine ((freeDerivation_congr hF ((hE ψ).comp π) hM L i fun s j hj => ?_).1).trans ?_
      · rw [hFf]
        by_cases hj' : (0 ≤ j ↔ e)
        · simp [f, hj']
        · simp only [f, if_neg hj']
          refine (hband s j (Finset.mem_Icc.2 ?_)).symm
          cases e <;> simp at he hj' <;> omega
      · show E ψ (π (FreeGroup.mk L)) i = 0
        rw [hw1, (hE ψ).map_one]
    · refine (freeDerivation_congr hF (F' := fun _ _ => 0) (fun a b j => by simp) hM L i
        fun s j hj => ?_).1
      rw [hFf]
      simp only [f]
      split_ifs with hj'
      · refine hband s j (Finset.mem_Icc.2 ?_)
        cases e <;> simp at he hj' <;> omega
      · rfl
  obtain ⟨D, hD, hDf⟩ := hex true
  obtain ⟨D', hD', hDf'⟩ := hex false
  have hsum : E ψ = (1 : ℚ) • D + D' :=
    (hE ψ).eq_of_forall (hD.add_smul hD' 1) hπ fun s j => by
      simp only [one_smul, Pi.add_apply, hDf, hDf', f]
      by_cases hj : 0 ≤ j <;> simp [hj]
  refine AddMonoidHom.ext fun y => ?_
  have hy : φ (y.toMul : G) = 1 := y.toMul.2
  have hy0 : ψ y = E ψ (y.toMul : G) 0 := congrArg ψ (congrArg Additive.ofMul (Subtype.ext (by
    simp [lift, hy]) : y.toMul = lift _ 0))
  rw [hy0, hsum, AddMonoidHom.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.add_apply,
    Pi.smul_apply, eq_zero_of_supported hπ ht hD (fun s j hj => by
      simp [hDf, f, not_le.2 hj]) hy 0, smul_zero, zero_add]
  -- the part below is above for the reversed levels
  have : Group.FG φ⁻¹.ker := by
    rw [show φ⁻¹.ker = φ.ker from Subgroup.ext fun g => by simp]
    infer_instance
  have h' := eq_zero_of_supported (φ := φ⁻¹) hπ (t := t⁻¹) (by simp [ht])
    (D := fun g j => D' g (-j - 1)) (fun a b j => ?_) (fun s j hj => ?_)
    (show φ⁻¹ (y.toMul : G) = 1 by simp [hy]) (-1)
  · simpa using h'
  · show D' (a * b) (-j - 1) = _
    rw [hD', MonoidHom.inv_apply, toAdd_inv]
    congr 2
    ring
  · show D' _ (-j - 1) = 0
    simp only [hDf', f]
    exact if_neg (by simp; omega)

end Bound

end LowDimensionalTopology.Tower
