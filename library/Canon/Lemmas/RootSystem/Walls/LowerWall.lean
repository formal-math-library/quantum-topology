/-
The lower wall of the alcove of a regular dominant weight, with a dominant weight on it.
-/
import Canon.Lemmas.RootSystem.Walls.LinkedAlcove
import Canon.Lemmas.RootSystem.Walls.Origin
import Canon.Lemmas.RootSystem.Walls.Pullback

/-!
# The lower wall

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` a number whose Weyl alcove contains
`0`.  A regular dominant weight `x` outside the Weyl alcove lies strictly above a wall `(β, n)`
with `0 < n` that carries a dominant weight `a` which is on no other wall and which no wall
separates from `x`; the mirror image of `x` in this wall is again dominant
(`QuantumGroup.CartanDatum.IsSimple.exists_isWallAt_of_not_mem_alcove`).  This is the step of
the walk over the alcoves in the proof that the indecomposable tilting modules outside the
alcove are negligible.

A map of the linkage relation sends a weight `z` of the Weyl alcove to `x`.  The walls of the
Weyl alcove, those of the simple roots and the upper wall, carry the weights `-ϖ_j` and a given
weight `y`, each on one wall only; their images are weights on one wall only, not separated
from `x` (`IsFiniteType.exists_isWallAt_of_apply_add`).  If none of the image walls is as
wanted, the origin lies weakly on the side of `x` of each of them, so its preimage is in the
closed Weyl alcove, the map fixes the origin, and `x = z` is in the alcove.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

variable [DecidableEq I]

omit [DecidableEq I] in
/-- The pairing of a strictly dominant weight with the coroot of a positive root is positive. -/
theorem corootPairing_pos_of_mem_positiveRoots {β : I → ℤ} (hβ : β ∈ C.positiveRoots)
    {v : I → ℤ} (hv : ∀ i, 0 < v i) : 0 < C.corootPairing β v := by
  have h1 := C.corootPairing_mul_rootNorm hβ.1 v
  have h2 := C.form_pos hβ.2 (C.ne_zero_of_mem_roots hβ.1) hv
  have h3 := C.rootNorm_pos_of_mem_roots hβ.1
  by_contra hcon
  have h4 : C.corootPairing β v * C.rootNorm β ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) h3.le
  omega

variable {C}

/-- **The image of a wall with a weight on it.**  Let the map `v ↦ w v + toWeight c` of the
linkage relation send `x + ρ` to `z + ρ`, and let `s + ρ` lie on the wall `(γ, μ)` and on no
other wall, with no wall separating it from `z + ρ`.  Then the preimage `a + ρ` of `s + ρ` lies
on a wall `(β, n)` and on no other, no wall separates it from `x + ρ`, and up to the sign `ε`
the side of a point with respect to `(β, n)` is the side of its image with respect to
`(γ, μ)`. -/
theorem IsFiniteType.exists_isWallAt_of_apply_add (hC : C.IsFiniteType) {ℓ : ℕ} {x z : I → ℤ}
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) {c : I → ℤ}
    (hc : ∀ i, (ℓ : ℤ) ∣ c i * (C.d i : ℤ)) (h : z + C.rho = w (x + C.rho) + C.toWeight c)
    {γ : I → ℤ} {μ : ℤ} (hγ : C.IsWallAt ℓ γ μ) {s : I → ℤ}
    (hs : C.corootPairing γ (s + C.rho) = μ)
    (huniq : ∀ β n, C.IsWallAt ℓ β n → C.corootPairing β (s + C.rho) = n → β = γ)
    (hsep : C.NotSeparatedAt ℓ z s) :
    ∃ (β : I → ℤ) (n ε : ℤ) (a : I → ℤ), C.IsWallAt ℓ β n ∧ (ε = 1 ∨ ε = -1) ∧
      (∀ u, C.corootPairing γ (w u + C.toWeight c) - μ = ε * (C.corootPairing β u - n)) ∧
      C.corootPairing β (a + C.rho) = n ∧
      (∀ β' n', C.IsWallAt ℓ β' n' → C.corootPairing β' (a + C.rho) = n' → β' = β) ∧
      C.NotSeparatedAt ℓ a x := by
  obtain ⟨β, n, ε, hβ, hε, hroot, hpull⟩ := hγ.exists_pullback hC hw hc
  obtain ⟨c₁, hc₁, hwc⟩ := C.exists_apply_toWeight_eq_of_dvd (inv_mem hw) hc
  have hneg : ∀ i, (ℓ : ℤ) ∣ (-c₁) i * (C.d i : ℤ) := fun i => by
    rw [Pi.neg_apply, neg_mul]
    exact (dvd_neg).2 (hc₁ i)
  have hww : ∀ v, w (w⁻¹ v) = v := fun v => w.apply_symm_apply v
  have hww' : ∀ v, w⁻¹ (w v) = v := fun v => w.symm_apply_apply v
  -- the inverse map, and the preimage of `s + ρ`
  have hg : (fun v => w⁻¹ v + C.toWeight (-c₁)) ∈ C.linkageMaps ℓ :=
    ⟨w⁻¹, inv_mem hw, -c₁, hneg, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : I → ℤ, a + C.rho = w⁻¹ (s + C.rho) + C.toWeight (-c₁) :=
    ⟨w⁻¹ (s + C.rho) + C.toWeight (-c₁) - C.rho, sub_add_cancel _ _⟩
  have hwa : w (a + C.rho) + C.toWeight c = s + C.rho := by
    rw [ha, map_add, hww, toWeight_neg, map_neg, ← hwc, hww]
    abel
  have hx : x + C.rho = w⁻¹ (z + C.rho) + C.toWeight (-c₁) := by
    rw [h, map_add, hww', hwc, toWeight_neg]
    abel
  refine ⟨β, n, ε, a, hβ, hε, hpull, ?_, ?_, ?_⟩
  · have h1 := hpull (a + C.rho)
    rw [hwa, hs, sub_self] at h1
    rcases hε with rfl | rfl <;> omega
  · intro β' n' hβ' hβ'a
    obtain ⟨γ', μ', ε', hγ', hε', hroot', hpull'⟩ := hβ'.exists_pullback hC (inv_mem hw) hneg
    have h1 := hpull' (s + C.rho)
    rw [← ha, hβ'a, sub_self] at h1
    have h2 : C.corootPairing γ' (s + C.rho) = μ' := by
      rcases hε' with rfl | rfl <;> omega
    obtain rfl := huniq γ' μ' hγ' h2
    -- `toWeight β = (ε * ε') • toWeight β'`
    have h3 : C.toWeight β = C.toWeight ((ε * ε') • β') := by
      have h4 : w (C.toWeight β) = w ((ε * ε') • C.toWeight β') := by
        rw [hroot, map_smul, mul_smul]
        congr 1
        have h5 := congrArg w hroot'
        rw [hww, map_smul] at h5
        exact h5
      rw [toWeight_smul]
      exact w.injective h4
    have h6 : β = (ε * ε') • β' := hC.toWeight_injective h3
    have h7 : ε * ε' = 1 ∨ ε * ε' = -1 := by
      rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
    rcases h7 with h7 | h7
    · rw [h7, one_smul] at h6
      exact h6.symm
    · rw [h7, neg_smul, one_smul] at h6
      exfalso
      refine C.ne_zero_of_mem_roots hβ'.1.1 (le_antisymm ?_ hβ'.1.2)
      have h8 := hβ.1.2
      rw [h6] at h8
      exact neg_nonneg.mp h8
  · have h1 := (hsep.dotAction hC hg).symm
    rwa [show C.dotAction (fun v => w⁻¹ v + C.toWeight (-c₁)) z = x from
        (eq_sub_of_add_eq hx).symm,
      show C.dotAction (fun v => w⁻¹ v + C.toWeight (-c₁)) s = a from
        (eq_sub_of_add_eq ha).symm] at h1

/-- **A wall of positive level under a regular dominant weight.**  Let `a + ρ` lie on a wall
`(β, n)` with `0 < n` and on no other wall, and let no wall separate it from `x + ρ`, for a
regular dominant weight `x`.  Then `a` is dominant, and so is the mirror image of `x` in the
wall. -/
theorem IsFiniteType.isDominant_of_isWallAt (hC : C.IsFiniteType) {ℓ : ℕ} {β : I → ℤ} {n : ℤ}
    (hβ : C.IsWallAt ℓ β n) (hn : 0 < n) {a x : I → ℤ}
    (ha : C.corootPairing β (a + C.rho) = n)
    (huniq : ∀ β' n', C.IsWallAt ℓ β' n' → C.corootPairing β' (a + C.rho) = n' → β' = β)
    (hax : C.NotSeparatedAt ℓ a x) (hx : C.IsDominant x) (hreg : C.IsRegularAt ℓ x) :
    C.IsDominant a ∧ C.IsDominant (C.wallReflection β n (x + C.rho) - C.rho) := by
  have hrho : ∀ (v : I → ℤ) (i : I), C.corootPairing (Pi.single i 1) (v + C.rho) = v i + 1 :=
    fun v i => by
      rw [corootPairing_single_left]
      rfl
  -- `a` is dominant
  have ha1 : ∀ i, 1 ≤ a i + 1 := fun i => by
    have h1 : (0 : ℤ) ≤ C.corootPairing (Pi.single i 1) (a + C.rho) :=
      hax.symm.le_of_lt (C.isWallAt_single_zero ℓ i) (by
        rw [hrho]
        have := hx i
        omega)
    rw [hrho] at h1
    by_contra hcon
    have h2 : C.corootPairing (Pi.single i 1) (a + C.rho) = 0 := by
      rw [hrho]
      omega
    have h3 := huniq _ _ (C.isWallAt_single_zero ℓ i) h2
    rw [← h3, h2] at ha
    omega
  refine ⟨fun i => by have := ha1 i; omega, fun i => ?_⟩
  -- the mirror image of `x` is regular and not separated from `a`
  have hg := wallReflection_mem_linkageMaps (ℓ := ℓ) hβ.1.1 hβ.2
  have hreg' := hreg.dotAction hC hg
  have hax' := hax.dotAction hC hg
  rw [show C.dotAction (C.wallReflection β n) a = a by
    rw [dotAction, wallReflection_of_corootPairing_eq ha, add_sub_cancel_right]] at hax'
  have h1 : (0 : ℤ) ≤
      C.corootPairing (Pi.single i 1) (C.dotAction (C.wallReflection β n) x + C.rho) :=
    hax'.le_of_lt (C.isWallAt_single_zero ℓ i) (by
      rw [hrho]
      have := ha1 i
      omega)
  have h2 := hreg' _ _ (C.isWallAt_single_zero ℓ i)
  rw [hrho] at h1 h2
  have h3 : C.dotAction (C.wallReflection β n) x i =
      (C.wallReflection β n (x + C.rho) - C.rho) i := rfl
  omega

variable (C)

/-- (G4) **Every regular dominant weight outside the Weyl alcove lies above a wall of its
alcove that carries a dominant weight.**  Let `y` be a dominant weight on the upper wall of
the Weyl alcove.  For a regular dominant weight `x` outside the alcove there are a wall
`(β, n)` with `0 < n` and a dominant weight `a` such that `a + ρ` lies on this wall and on no
other, no wall separates `a + ρ` and `x + ρ` strictly, `x + ρ` lies strictly above the wall,
and the dot reflection of `x` in the wall is dominant. -/
theorem IsSimple.exists_isWallAt_of_not_mem_alcove (hC : C.IsSimple) {ℓ : ℕ}
    (h0 : (0 : I → ℤ) ∈ C.alcove ℓ) {y : I → ℤ} (hy : C.IsDominant y)
    (hyw : if C.lacingNumber ∣ ℓ then
        C.corootPairing C.highestRoot (y + C.rho) = (ℓ / C.lacingNumber : ℕ)
      else C.corootPairing C.highestShortRoot (y + C.rho) = ℓ)
    {x : I → ℤ} (hx : C.IsDominant x) (hreg : C.IsRegularAt ℓ x) (hxa : x ∉ C.alcove ℓ) :
    ∃ (β : I → ℤ) (n : ℤ) (a : I → ℤ), C.IsWallAt ℓ β n ∧ 0 < n ∧ C.IsDominant a ∧
      C.corootPairing β (a + C.rho) = n ∧
      (∀ β' n', C.IsWallAt ℓ β' n' → C.corootPairing β' (a + C.rho) = n' → β' = β) ∧
      C.NotSeparatedAt ℓ a x ∧ n < C.corootPairing β (x + C.rho) ∧
      C.IsDominant (C.wallReflection β n (x + C.rho) - C.rho) := by
  have hfin := hC.1
  obtain ⟨z, hz, w, hw, c, hc, hzx⟩ := hC.exists_mem_alcove_isLinkedAt C h0 hreg
  -- the upper wall of the Weyl alcove
  have hτ := hC.isWallAt_alcoveRoot ℓ
  have hτy : C.corootPairing (C.alcoveRoot ℓ) (y + C.rho) = C.alcoveLevel ℓ :=
    (alcoveRoot_alcoveLevel_iff fun β m => C.corootPairing β (y + C.rho) = m).2 hyw
  obtain ⟨-, -, hzdom, hzτ⟩ := alcove_eq_alcoveOf (C := C) ▸ hz
  have hX : ∀ i, 0 < (x + C.rho) i := fun i => add_pos_of_nonneg_of_pos (hx i) one_pos
  have hzero : ∀ β : I → ℤ, C.corootPairing β 0 = 0 := fun β => by
    rw [corootPairing, form_zero_right, mul_zero, Int.zero_ediv]
  -- the walls of the simple roots, with the weights `-ϖ_j`
  have hj := fun j : I => hfin.exists_isWallAt_of_apply_add hw hc hzx
    (C.isWallAt_single_zero ℓ j) (C.corootPairing_single_neg_single_add_rho j)
    (fun β n hβ hβn => (hC.eq_single_of_isWallAt_neg_single h0 j hβ hβn).1)
    (hC.notSeparatedAt_of_mem_alcove hz (neg_single_add_one_nonneg j)
      (hC.corootPairing_neg_single_add_rho_le h0 j))
  choose β n ε a hβ hε hpull ha huniq hsep using hj
  -- the upper wall, with the weight `y`
  obtain ⟨βt, nt, εt, at', hβt, hεt, hpullt, hat, huniqt, hsept⟩ :=
    hfin.exists_isWallAt_of_apply_add hw hc hzx hτ hτy
      (fun β n hβ hβn => (hC.eq_alcoveRoot_of_isWallAt hy hτy hβ hβn).1)
      (hC.notSeparatedAt_of_corootPairing_le hz (fun i => by have := hy i; omega) hτy.le)
  by_cases hcase : (∃ j, 0 < n j ∧ n j < C.corootPairing (β j) (x + C.rho)) ∨
      (0 < nt ∧ nt < C.corootPairing βt (x + C.rho))
  · rcases hcase with ⟨j, hnj, hlt⟩ | ⟨hnt, hlt⟩
    · obtain ⟨h1, h2⟩ := hfin.isDominant_of_isWallAt (hβ j) hnj (ha j) (huniq j) (hsep j)
        hx hreg
      exact ⟨β j, n j, a j, hβ j, hnj, h1, ha j, huniq j, hsep j, hlt, h2⟩
    · obtain ⟨h1, h2⟩ := hfin.isDominant_of_isWallAt hβt hnt hat huniqt hsept hx hreg
      exact ⟨βt, nt, at', hβt, hnt, h1, hat, huniqt, hsept, hlt, h2⟩
  · -- otherwise the map sends the origin into the closed Weyl alcove
    exfalso
    rw [not_or, not_exists] at hcase
    obtain ⟨hcj, hct⟩ := hcase
    refine hxa ?_
    have hq : ∀ i, 0 ≤ C.toWeight c i := fun j => by
      have h1 := hpull j 0
      have h2 := hpull j (x + C.rho)
      rw [map_zero, zero_add, corootPairing_single_left, hzero] at h1
      rw [← hzx, corootPairing_single_left] at h2
      have h3 := C.corootPairing_pos_of_mem_positiveRoots (hβ j).1 hX
      have h4 := hcj j
      have h5 : 0 ≤ z j := hzdom j
      have h6 : (z + C.rho) j = z j + 1 := rfl
      rcases hε j with h7 | h7 <;> rw [h7] at h1 h2 <;> omega
    have hqw : C.corootPairing (C.alcoveRoot ℓ) (C.toWeight c) ≤ C.alcoveLevel ℓ := by
      have h1 := hpullt 0
      have h2 := hpullt (x + C.rho)
      rw [map_zero, zero_add, hzero] at h1
      rw [← hzx] at h2
      have h3 := C.corootPairing_pos_of_mem_positiveRoots hβt.1 hX
      rcases hεt with h6 | h6 <;> rw [h6] at h1 h2 <;> omega
    rw [hC.eq_of_toWeight_mem_closedAlcove C h0 hx hz hw hc hzx hq
      ((alcoveRoot_alcoveLevel_iff fun β m => C.corootPairing β (C.toWeight c) ≤ m).1 hqw)]
    exact hz

end QuantumGroup.CartanDatum
