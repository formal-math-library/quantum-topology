/-
The isomorphisms of horizontal groups that keep the ends.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Model
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Shape

/-!
# Isomorphisms of horizontal groups

An isomorphism of horizontal groups that keeps the parity carries the dihedral group to itself,
so it gives an isomorphism of the bases that keeps the character.  When it carries the ends to
ends, the bases agree, the circles go by a bijection, and with one direction `D` and one exchange
`P` the matrix at a circle with character `u` is `diag(D u, P u)`.  All these data occur.

## Main results

* `LowDimensionalTopology.Fibred.exists_horizontalData`: the data of an isomorphism.
* `LowDimensionalTopology.Fibred.exists_horizontalEquiv`: every datum has an isomorphism.

This file contains lemmas and auxiliary definitions only.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.Fibred

variable {ε ε' : Bool} {g g' n n' : ℕ}

/-- The character is trivial over an orientable base. -/
theorem baseChar_eq_one (hε : ε = true) (f : HorizontalBase ε g n) : baseChar f = 1 := by
  subst hε
  refine DFunLike.congr_fun (PresentedGroup.ext (φ := (baseChar : HorizontalBase true g n →* ℤˣ))
    (ψ := 1) fun a => ?_) f
  rw [baseChar, NormalSurfaces.SeifertClass.orbifoldSign, PresentedGroup.toGroup.of]
  rcases a with i | p <;> rfl

/-- A conjugate of an element of the dihedral group. -/
theorem conj_inl (x : HorizontalGroup ε g n) (z : DihedralGroup 0) :
    x * SemidirectProduct.inl z * x⁻¹ =
      SemidirectProduct.inl (x.left * pairMap (baseChar x.right) z * x.left⁻¹) := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x]
  rw [← baseAction_apply, map_mul, map_mul, map_inv, SemidirectProduct.inl_aut, map_inv]
  group

/-- An inner automorphism does not change an exchange. -/
theorem pairMap_unique {p q : ℤˣ} {a b : DihedralGroup 0}
    (h : ∀ y, a * pairMap p y * a⁻¹ = b * pairMap q y * b⁻¹) : p = q := by
  refine (annulusMap_unique (s := 1) (s' := 1) (x := (1, b⁻¹ * a)) fun y => ?_).2
  simp only [annulusMap_apply, Units.val_one, zpow_one]
  refine Prod.ext (by simp) ?_
  calc b⁻¹ * a * pairMap p y.2 * (b⁻¹ * a)⁻¹ = b⁻¹ * (a * pairMap p y.2 * a⁻¹) * b := by group
    _ = b⁻¹ * (b * pairMap q y.2 * b⁻¹) * b := by rw [h]
    _ = pairMap q y.2 := by group

/-- An exchanged reflection of a mirror is the reflection of a mirror, up to conjugacy. -/
theorem isConj_exchange (hε : ε = false → 0 < g) {k : ℕ} (hk : k < numMirrors ε) (P : ℤˣ) :
    IsConj (SemidirectProduct.inl (pairMap P (sr (k : ZMod 0))) : HorizontalGroup ε g n)
      (horizontalMirror (bif decide (P = 1) then k else numMirrors ε - 1 - k)) := by
  cases ε
  · obtain rfl : k = 0 := by simpa using hk
    rcases Int.units_eq_one_or P with h | h <;> rw [h]
    · simp [pairMap, horizontalMirror]
      exact ⟨1, by simp⟩
    · refine (?_ : IsConj _ _).trans (isConj_horizontalMirror (hε rfl) 1 one_lt_two).symm
      simp [pairMap, horizontalMirror]
      exact ⟨1, by simp⟩
  · replace hk : k < 2 := hk
    rcases Int.units_eq_one_or P with h | h <;> rw [h] <;>
      obtain rfl | rfl : k = 0 ∨ k = 1 := (by omega) <;>
      simp [pairMap, horizontalMirror] <;> exact ⟨1, by simp⟩

/-- A homomorphism carries the dihedral group over the neutral element of the base. -/
theorem right_map_inl (hn' : 0 < n') (Φ : HorizontalGroup ε g n →* HorizontalGroup ε' g' n')
    (y : DihedralGroup 0) : (Φ (SemidirectProduct.inl y)).right = 1 := by
  have key : ∀ i : ZMod 0, (Φ (SemidirectProduct.inl (sr i))).right = 1 := fun i =>
    right_eq_one_of_sq hn' (by rw [← map_mul, ← map_mul, sr_mul_self, map_one, map_one])
  rcases y with i | i
  · rw [show (r i : DihedralGroup 0) = sr 0 * sr i by simp, map_mul, map_mul,
      SemidirectProduct.mul_right, key, key, mul_one]
  · exact key i

/-- The map of the bases. -/
def baseMap (Φ : HorizontalGroup ε g n →* HorizontalGroup ε' g' n') :
    HorizontalBase ε g n →* HorizontalBase ε' g' n' :=
  SemidirectProduct.rightHom.comp (Φ.comp SemidirectProduct.inr)

/-- The base coordinate of an image. -/
theorem right_map (hn' : 0 < n') (Φ : HorizontalGroup ε g n →* HorizontalGroup ε' g' n')
    (x : HorizontalGroup ε g n) : (Φ x).right = baseMap Φ x.right := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x]
  rw [map_mul, SemidirectProduct.mul_right, right_map_inl hn', one_mul]
  rfl

/-- The isomorphism of the bases. -/
def baseEquiv (hn : 0 < n) (hn' : 0 < n')
    (Φ : HorizontalGroup ε g n ≃* HorizontalGroup ε' g' n') :
    HorizontalBase ε g n ≃* HorizontalBase ε' g' n' :=
  (baseMap Φ.toMonoidHom).toMulEquiv (baseMap Φ.symm.toMonoidHom)
    (MonoidHom.ext fun f => by
      have h := right_map hn Φ.symm.toMonoidHom (Φ (SemidirectProduct.inr f))
      rw [MulEquiv.coe_toMonoidHom, Φ.symm_apply_apply, SemidirectProduct.right_inr] at h
      exact h.symm)
    (MonoidHom.ext fun f => by
      have h := right_map hn' Φ.toMonoidHom (Φ.symm (SemidirectProduct.inr f))
      rw [MulEquiv.coe_toMonoidHom, Φ.apply_symm_apply, SemidirectProduct.right_inr] at h
      exact h.symm)

/-- **The isomorphism of the bases keeps the character.** -/
theorem baseChar_baseEquiv (hn : 0 < n) (hn' : 0 < n')
    (Φ : HorizontalGroup ε g n ≃* HorizontalGroup ε' g' n')
    (hp : ∀ x, horizontalParity (Φ x) = horizontalParity x) (f : HorizontalBase ε g n) :
    baseChar (baseEquiv hn hn' Φ f) = baseChar f := by
  have hrot : ∀ x : HorizontalGroup ε g n, horizontalParity x = 1 →
      ∃ i, (Φ x).left = r i := fun x hx => by
    rw [← hp, horizontalParity_apply] at hx
    rcases hl : (Φ x).left with i | i
    · exact ⟨i, rfl⟩
    · rw [hl] at hx
      exact absurd hx (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide)
  obtain ⟨i, hi⟩ := hrot (SemidirectProduct.inl (r 1)) (by rw [horizontalParity_apply]; rfl)
  obtain ⟨l, hl⟩ := hrot (SemidirectProduct.inr f) (by
    rw [horizontalParity_apply, SemidirectProduct.left_inr, map_one])
  have hfib : Φ (SemidirectProduct.inl (r 1)) = SemidirectProduct.inl (r i) :=
    SemidirectProduct.ext (hi.trans (SemidirectProduct.left_inl _).symm)
      ((right_map_inl hn' Φ.toMonoidHom _).trans (SemidirectProduct.right_inl _).symm)
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [r_zero, map_one, map_eq_one_iff Φ Φ.injective, ← map_one (SemidirectProduct.inl
      (φ := baseAction ε g n)), SemidirectProduct.inl_inj, one_def, DihedralGroup.r.injEq] at hfib
    exact one_ne_zero hfib
  have h1 : Φ (SemidirectProduct.inr f * SemidirectProduct.inl (r 1) *
      (SemidirectProduct.inr f)⁻¹) = SemidirectProduct.inl
        (r (if baseChar f = 1 then i else -i)) := by
    rw [conj_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul, inv_one,
      mul_one]
    rcases Int.units_eq_one_or (baseChar f) with h | h <;> rw [h]
    · simpa [pairMap] using hfib
    · have := congrArg (·⁻¹) hfib
      simp only [← map_inv, inv_r] at this
      simpa [pairMap] using this
  rw [map_mul, map_mul, map_inv, hfib, conj_inl, hl, SemidirectProduct.inl_inj] at h1
  change baseChar (Φ (SemidirectProduct.inr f)).right = _
  rcases Int.units_eq_one_or (baseChar (Φ (SemidirectProduct.inr f)).right) with h | h <;>
    rcases Int.units_eq_one_or (baseChar f) with h' | h' <;> rw [h, h'] at h1 ⊢ <;>
    simp [pairMap] at h1 <;> simp only [ZMod] at * <;> omega

/-- **The data of an isomorphism of horizontal groups that keeps the ends.** -/
theorem exists_horizontalData (hL : IsLarge ε g n (Fin.elim0 : Fin 0 → ℕ))
    (hL' : IsLarge ε' g' n' (Fin.elim0 : Fin 0 → ℕ))
    (Φ : HorizontalGroup ε g n ≃* HorizontalGroup ε' g' n')
    (hp : ∀ x, horizontalParity (Φ x) = horizontalParity x) (τ : Fin n → Fin n')
    (s d : Fin n → ℤˣ)
    (hact : ∀ j, ∃ X, ∀ v,
      Φ (horizontalEnd j v) = X * horizontalEnd (τ j) (annulusMap (s j) (d j) v) * X⁻¹) :
    ε = ε' ∧ g = g' ∧ Function.Bijective τ ∧ ∃ (D P : ℤˣ) (u : Fin n → ℤˣ),
      (ε = true → ∀ j, u j = 1) ∧ (∀ j, s j = D * u j ∧ d j = P * u j) ∧
      ∀ k < numMirrors ε, IsConj (Φ (horizontalMirror k))
        (horizontalMirror (bif decide (P = 1) then k else numMirrors ε - 1 - k)) := by
  have hn := hL.bordered
  have hn' := hL'.bordered
  choose X hX using hact
  set ψ := baseEquiv hn hn' Φ
  have hψ := baseChar_baseEquiv hn hn' Φ hp
  -- the circles
  have hy : ∀ j, ψ (basePeriph j) =
      (X j).right * basePeriph (τ j) ^ ((s j : ℤˣ) : ℤ) * ((X j).right)⁻¹ := fun j => by
    have h := congrArg SemidirectProduct.right (hX j (Multiplicative.ofAdd 1, 1))
    rw [← MulEquiv.coe_toMonoidHom, right_map hn', horizontalEnd_right, SemidirectProduct.mul_right,
      SemidirectProduct.mul_right, SemidirectProduct.inv_right, horizontalEnd_right,
      annulusMap_apply] at h
    simp [toAdd_zpow] at h
    exact h
  have hinj : Function.Injective τ := fun j k hjk => by
    set w := (X k).right * ((X j).right)⁻¹
    have e : ψ (ψ.symm w * basePeriph j ^ ((s j * s k : ℤˣ) : ℤ) * (ψ.symm w)⁻¹) =
        ψ (basePeriph k) := by
      rw [map_mul, map_mul, map_zpow, map_inv, ψ.apply_symm_apply, hy, hy, hjk, conj_zpow,
        ← zpow_mul, ← Units.val_mul, ← mul_assoc (s j), Int.units_mul_self, one_mul]
      simp only [w]
      group
    refine (eq_and_mem_of_conj_basePeriph hL (p := ((s j * s k : ℤˣ) : ℤ)) (q := 1)
      (Units.ne_zero _) (b := ψ.symm w) ?_).1
    rw [zpow_one]
    exact ψ.injective e
  obtain ⟨F, hF, hFs⟩ := exists_baseLiftHom ψ.toMonoidHom hψ
  have hsurj : Function.Surjective τ := surjective_of_map_periph (fun i => i.elim0) hn F
    ⟨1, by rw [zpow_one]; exact hF⟩ hinj fun j => ⟨baseSection (X j).right, s j, 0, by
      rw [← baseSection_periph, hFs, MulEquiv.coe_toMonoidHom, hy]
      simp [baseSection_periph]⟩
  obtain ⟨rfl, rfl, D, hD⟩ := exists_invariants_baseEquiv hn hL.crosscap hL'.crosscap ψ hψ
    (Equiv.ofBijective τ ⟨hinj, hsurj⟩) s (fun j => (X j).right) hy
  let u : Fin n → ℤˣ := fun j => baseChar (X j).right
  -- the exchange
  have hinl : ∀ j y, Φ (SemidirectProduct.inl y) =
      SemidirectProduct.inl ((X j).left * pairMap (u j * d j) y * ((X j).left)⁻¹) := fun j y => by
    have h := hX j (1, y)
    rw [annulusMap_apply, one_zpow] at h
    rw [← pairMap_pairMap, ← conj_inl]
    convert h using 2 <;>
      exact SemidirectProduct.ext (by simp [horizontalEnd_left]) (by simp [horizontalEnd_right])
  let j₀ : Fin n := ⟨0, hn⟩
  let P := u j₀ * d j₀
  have hP : ∀ j, u j * d j = P := fun j => pairMap_unique fun y =>
    SemidirectProduct.inl_inj.1 ((hinl j y).symm.trans (hinl j₀ y))
  refine ⟨rfl, rfl, ⟨hinj, hsurj⟩, D, P, u, fun he j => baseChar_eq_one he _,
    fun j => ⟨?_, ?_⟩, fun k hk => ?_⟩
  · calc s j = s j * (u j * u j) := by rw [Int.units_mul_self, mul_one]
      _ = _ := by rw [← mul_assoc, show s j * u j = D from hD j]
  · calc d j = u j * u j * d j := by rw [Int.units_mul_self, one_mul]
      _ = _ := by rw [mul_assoc, hP, mul_comm]
  · rw [horizontalMirror, hinl j₀]
    refine IsConj.trans (isConj_iff.2 ⟨SemidirectProduct.inl ((X j₀).left)⁻¹, ?_⟩ :
      IsConj _ (SemidirectProduct.inl (pairMap P (sr (k : ZMod 0))))) ?_
    · rw [← map_inv, ← map_mul, ← map_mul]
      congr 1
      simp only [P]
      group
    exact isConj_exchange hL.crosscap hk P

/-- **Every datum has an isomorphism of horizontal groups.** -/
theorem exists_horizontalEquiv (hn : 0 < n) (hε : ε = false → 0 < g) (σ : Equiv.Perm (Fin n))
    (u : Fin n → ℤˣ) (hu : ε = true → ∀ j, u j = 1) (D P : ℤˣ) :
    ∃ Φ : HorizontalGroup ε g n ≃* HorizontalGroup ε g n,
      (∀ x, horizontalParity (Φ x) = horizontalParity x) ∧
      (∀ j, ∃ X, ∀ v,
        Φ (horizontalEnd j v) = X * horizontalEnd (σ j) (annulusMap (D * u j) (P * u j) v) * X⁻¹) ∧
      ∀ k < numMirrors ε, IsConj (Φ (horizontalMirror k))
        (horizontalMirror (bif decide (P = 1) then k else numMirrors ε - 1 - k)) := by
  obtain ⟨ψ, y, hψ, hy⟩ := exists_baseEquiv hn hε σ u hu D
  let Φ : HorizontalGroup ε g n ≃* HorizontalGroup ε g n :=
    SemidirectProduct.congr (pairAut P) ψ fun f => MulEquiv.ext fun z => by
      simp only [MulEquiv.trans_apply, pairAut_apply, baseAction_apply, hψ, pairMap_pairMap,
        mul_comm]
  refine ⟨Φ, fun x => by
    rw [horizontalParity_apply, horizontalParity_apply]
    exact dihedralParity_pairMap P x.left, fun j => ⟨SemidirectProduct.inr (y j), fun v => ?_⟩,
    fun k hk => ?_⟩
  swap
  · have e : Φ (horizontalMirror k) = SemidirectProduct.inl (pairMap P (sr (k : ZMod 0))) :=
      SemidirectProduct.ext rfl (map_one ψ)
    rw [e]
    exact isConj_exchange hε hk P
  obtain ⟨t, z⟩ := v
  refine SemidirectProduct.ext ?_ ?_
  · change pairMap P (horizontalEnd j (t, z)).left = _
    rw [horizontalEnd_left, SemidirectProduct.mul_left, SemidirectProduct.mul_left,
      SemidirectProduct.inv_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      inv_one, map_one, map_one, one_mul, mul_one, horizontalEnd_left, baseAction_apply, (hy j).1,
      annulusMap_apply, pairMap_pairMap, mul_comm P, ← mul_assoc, Int.units_mul_self, one_mul]
  · change ψ (horizontalEnd j (t, z)).right = _
    rw [horizontalEnd_right, map_zpow, (hy j).2, SemidirectProduct.mul_right,
      SemidirectProduct.mul_right, SemidirectProduct.inv_right, SemidirectProduct.right_inr,
      horizontalEnd_right, annulusMap_apply, conj_zpow, ← zpow_mul, toAdd_zpow, smul_eq_mul]

end LowDimensionalTopology.Fibred
