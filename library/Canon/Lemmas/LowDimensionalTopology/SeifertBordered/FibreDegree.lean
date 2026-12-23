/-
The degree of a class on the fibre of a bordered Seifert group with planar base.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Invariants
import Canon.Lemmas.LowDimensionalTopology.Tower.ShiftDerivation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The degree on the fibre

Let a class of a bordered Seifert group with planar base be `d` on the fibre, `d ≠ 0`.  Derivations
along the class read modulo `d` show that the homomorphisms of its kernel to `ℚ` form a space of
dimension at least `d` times minus the Euler characteristic of the base.  A presentation with short
relators on generators with small values bounds that dimension, and so bounds `d`.

## Main results

* `LowDimensionalTopology.SeifertBordered.le_finrank_kerHom`: the dimension of the kernel's homomorphisms.
* `LowDimensionalTopology.SeifertBordered.natAbs_fibre_mul_le`: the bound on the degree.

This file contains lemmas and auxiliary definitions only.
-/

open Multiplicative NormalSurfaces.SeifertClass
open LowDimensionalTopology.Tower (IsShiftDerivation KerHom exists_freeDerivation exists_shiftDerivation)

noncomputable section

namespace LowDimensionalTopology.SeifertBordered

variable {d : ℕ}

/-- The sum of a function along `a` steps of length `s`. -/
def stepSum (a : ℕ) (s : ZMod d) : (ZMod d → ℚ) →ₗ[ℚ] (ZMod d → ℚ) where
  toFun v x := ∑ k ∈ Finset.range a, v (x + k • s)
  map_add' _ _ := funext fun _ => Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ => (Finset.mul_sum _ _ _).symm

/-- A derivation on a power. -/
theorem shiftDerivation_pow {G A : Type*} [Group G] [AddCommGroup A] {φ : G →* Multiplicative A}
    {D : G → A → ℚ} (hD : IsShiftDerivation φ D) (c : G) (a : ℕ) (i : A) :
    D (c ^ a) i = ∑ k ∈ Finset.range a, D c (i + k • (φ c).toAdd) := by
  induction a with
  | zero => simp [hD.map_one]
  | succ a ih =>
    rw [pow_succ', hD, ih, map_pow, toAdd_pow, Finset.sum_range_succ, add_comm]

/-- The sum along steps that generate the multiples of `q` has a kernel of codimension at most
`q`. -/
theorem finrank_ker_stepSum_ge [NeZero d] {a q : ℕ} {s : ZMod d} (ha : a • s = 0) {u : ℤ}
    (hu : u • s = (q : ZMod d)) (hq : 0 < q) :
    d ≤ Module.finrank ℚ (LinearMap.ker (stepSum a s)) + q := by
  have hinv : ∀ v x, stepSum a s v (x + s) = stepSum a s v x := fun v x => by
    show ∑ k ∈ Finset.range a, v (x + s + k • s) = ∑ k ∈ Finset.range a, v (x + k • s)
    have h1 := (Finset.sum_range_succ' (fun k => v (x + k • s)) a).symm.trans
      (Finset.sum_range_succ _ a)
    simp only [ha, zero_smul, add_zero, succ_nsmul'] at h1
    simpa [add_assoc] using h1
  have hz : ∀ v x (m : ℤ), stepSum a s v (x + m • s) = stepSum a s v x := fun v x m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [add_smul, one_smul, ← add_assoc, hinv, ih]
    | pred m ih =>
      rw [← hinv v (x + (-(m : ℤ) - 1) • s), sub_smul, one_smul, add_assoc, sub_add_cancel, ih]
  let J : LinearMap.range (stepSum a s) →ₗ[ℚ] (Fin q → ℚ) :=
    { toFun := fun f i => f.1 (i : ℕ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hJ : Function.Injective J := by
    rintro ⟨f, v, rfl⟩ ⟨f', v', rfl⟩ h
    refine Subtype.ext (funext fun x => ?_)
    have hx : x = ((x.val % q : ℕ) : ZMod d) + ((x.val / q : ℕ) * u : ℤ) • s := by
      rw [mul_smul, hu, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add,
        mul_comm _ q, Nat.mod_add_div, ZMod.natCast_zmod_val]
    have h1 := congrFun h ⟨x.val % q, Nat.mod_lt _ hq⟩
    show stepSum a s v x = stepSum a s v' x
    rw [hx, hz, hz]
    exact h1
  have h1 := LinearMap.finrank_range_add_finrank_ker (stepSum a s)
  rw [Module.finrank_fintype_fun_eq_card, ZMod.card] at h1
  have h2 := LinearMap.finrank_le_finrank_of_injective hJ
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
  omega

variable {r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- **The homomorphisms of the kernel.**  There are at least `d` times minus the Euler
characteristic of the base independent ones. -/
theorem le_finrank_kerHom (hα : ∀ i, 0 < α i) (hco : ∀ i, IsCoprime (α i : ℤ) (β i))
    {φ : BorderedGroup true 0 (n + 1) α β →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    [FiniteDimensional ℚ (KerHom φ)] (hd : φ fibre ≠ 1) :
    ((φ fibre).toAdd.natAbs : ℚ) * (n - 1 + ∑ i, (1 - 1 / (α i : ℚ))) ≤
      Module.finrank ℚ (KerHom φ) := by
  classical
  obtain ⟨d, hd'⟩ : ∃ d, d = (φ fibre).toAdd.natAbs := ⟨_, rfl⟩
  rw [← hd']
  have : NeZero d := ⟨fun h0 => hd (toAdd.injective ((Int.natAbs_eq_zero.1
    (hd'.symm.trans h0)).trans toAdd_one.symm))⟩
  set σ : BorderedGroup true 0 (n + 1) α β →* Multiplicative (ZMod d) :=
    (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod d))).comp φ
  have hσ : ∀ x, σ x = ofAdd ((φ x).toAdd : ZMod d) := fun x => rfl
  have hσh : σ fibre = 1 := by
    rw [hσ, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd, hd']
    exact Int.natAbs_dvd.2 dvd_rfl
  -- the multiples of the step at a cone
  set s : Fin r → ZMod d := fun i =>
    (σ (PresentedGroup.of (some (cone (Fin.castAdd (n + 1) i))))).toAdd
  have hrel : ∀ i, (PresentedGroup.of (some (cone (Fin.castAdd (n + 1) i))) :
      BorderedGroup true 0 (n + 1) α β) ^ α i * fibre ^ β i = 1 := fun i => by
    have h := PresentedGroup.one_of_mem (rels := borderedRels true 0 (n + 1) α β)
      (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    simpa [fibre, PresentedGroup.of, fibreGen] using h
  have hs : ∀ i, α i ∣ d ∧ α i • s i = 0 ∧ ∃ u : ℤ, u • s i = ((d / α i : ℕ) : ZMod d) := by
    intro i
    have h := congrArg (fun x => (φ x).toAdd) (hrel i)
    simp only [map_mul, map_pow, map_zpow, toAdd_mul, toAdd_pow, toAdd_zpow, map_one,
      toAdd_one, nsmul_eq_mul, smul_eq_mul] at h
    set m := (φ (PresentedGroup.of (some (cone (Fin.castAdd (n + 1) i))))).toAdd
    set e := (φ fibre).toAdd
    have he : (α i : ℤ) ∣ e :=
      (hco i).dvd_of_dvd_mul_left ⟨-m, by linear_combination h⟩
    have hdvd : α i ∣ d := hd' ▸ Int.natCast_dvd.1 he
    obtain ⟨e', he'⟩ := he
    have hα0 : (α i : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (hα i).ne'
    have hm : m = -β i * e' := mul_left_cancel₀ hα0 (by rw [he'] at h; linear_combination h)
    have hq : ((d / α i : ℕ) : ℤ) = |e'| := by
      rw [hd', he', Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ (hα i),
        Int.natCast_natAbs]
    refine ⟨hdvd, ?_, ?_⟩
    · show α i • ((m : ℤ) : ZMod d) = 0
      rw [nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul,
        ZMod.intCast_zmod_eq_zero_iff_dvd, hd', Int.natAbs_dvd]
      exact ⟨-β i, by linear_combination h⟩
    obtain ⟨a, b, hab⟩ := hco i
    obtain ⟨σ', hσ'⟩ : ∃ σ' : ℤ, |e'| = σ' * e' := ⟨e'.sign, (Int.sign_mul_self_eq_abs e').symm⟩
    refine ⟨-b * σ', ?_⟩
    show _ • ((m : ℤ) : ZMod d) = _
    rw [zsmul_eq_mul, ← Int.cast_natCast (R := ZMod d) (d / α i), hq, ← Int.cast_mul,
      ZMod.intCast_eq_intCast_iff_dvd_sub, hd', Int.natAbs_dvd, hm, hσ']
    exact ⟨a * σ', by rw [show e = α i * e' from he']; linear_combination -σ' * e' * hab⟩
  -- the group is generated by the fibre and all cones but the last
  let π' : FreeGroup (Option (Fin (r + n))) →* BorderedGroup true 0 (n + 1) α β :=
    FreeGroup.lift fun o => o.elim fibre fun j => PresentedGroup.of (some (cone j.castSucc))
  let pre : FreeGroup (Option (Fin (r + n))) :=
    ((List.finRange (r + n)).map fun j => FreeGroup.of (some j)).prod
  let e : FreeGroup (Option (Gen true 0 (r + (n + 1)))) →* FreeGroup (Option (Fin (r + n))) :=
    FreeGroup.lift fun o => o.elim (FreeGroup.of none) (Sum.elim
      (Fin.lastCases (motive := fun _ => _) pre⁻¹ fun j => FreeGroup.of (some j)) fun _ => 1)
  have he : ∀ j, e (FreeGroup.of (some (cone (Fin.castSucc j)))) = FreeGroup.of (some j) :=
    fun j => by simp [e, cone]
  have hbase : liftWord (baseWord true 0 (r + (n + 1))) =
      ((List.finRange (r + n)).map fun j => FreeGroup.of (some (cone j.castSucc))).prod *
        FreeGroup.of (some (cone (Fin.last (r + n)))) := by
    rw [baseWord, show List.finRange (r + (n + 1)) = (List.finRange (r + n)).map Fin.castSucc ++
      [Fin.last (r + n)] from List.finRange_succ_last]
    simp [surfaceWord, liftWord, map_list_prod, List.map_map, Function.comp_def]
  have hpre : π' pre *
      PresentedGroup.of (some (cone (Fin.last (r + n)))) = 1 := by
    have h := PresentedGroup.one_of_mem (rels := borderedRels true 0 (n + 1) α β)
      (Or.inr (Set.mem_insert _ _))
    rw [hbase, map_mul, map_list_prod, List.map_map] at h
    simpa [π', pre, map_list_prod, List.map_map, Function.comp_def, PresentedGroup.of] using h
  have hπe : π'.comp e = PresentedGroup.mk (borderedRels true 0 (n + 1) α β) := by
    refine FreeGroup.ext_hom _ _ fun o => ?_
    rcases o with _ | c | ⟨j, -⟩
    · simp [e, π', fibre, PresentedGroup.of]
    · refine Fin.lastCases ?_ (fun j => ?_) c
      · simp only [e, MonoidHom.comp_apply, FreeGroup.lift_apply_of, Option.elim_some,
          Sum.elim_inl, Fin.lastCases_last, map_inv]
        exact inv_eq_of_mul_eq_one_right hpre
      · simp [e, π', cone, PresentedGroup.of]
    · exact j.elim0
  have hπ' : Function.Surjective π' := fun x => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
    exact ⟨e w, DFunLike.congr_fun hπe w⟩
  -- the values on the generators
  let V := (Fin n → ZMod d → ℚ) × ((i : Fin r) → LinearMap.ker (stepSum (α i) (s i)))
  let val : V → Option (Fin (r + n)) → ZMod d → ℚ := fun p o =>
    o.elim 0 (Fin.addCases (fun i => (p.2 i : ZMod d → ℚ)) p.1)
  have hex : ∀ p, ∃ D, IsShiftDerivation σ D ∧ ∀ o, D (π' (FreeGroup.of o)) = val p o := by
    intro p
    obtain ⟨F, hF, hFv⟩ := exists_freeDerivation (σ.comp π') (val p)
    have hFe : IsShiftDerivation (σ.comp (PresentedGroup.mk (borderedRels true 0 (n + 1) α β)))
        fun w => F (e w) := by
      rw [← hπe]
      exact hF.comp e
    suffices h : ∀ w ∈ borderedRels true 0 (n + 1) α β, ∀ x, F (e w) x = 0 by
      obtain ⟨D, hD, hDF⟩ := exists_shiftDerivation (PresentedGroup.mk_surjective _)
        (R := borderedRels true 0 (n + 1) α β) (QuotientGroup.ker_mk' _).le
        (fun w hw => PresentedGroup.one_of_mem hw) hFe h
      refine ⟨D, hD, fun o => ?_⟩
      rcases o with _ | j
      · have := hDF (FreeGroup.of none)
        simpa [π', e, fibre, PresentedGroup.of, hFv] using this
      · have := hDF (FreeGroup.of (some (cone j.castSucc)))
        simpa [π', he, PresentedGroup.of, hFv] using this
    have hnone : ∀ (m : ℤ) i, F (FreeGroup.of none ^ m) i = 0 := fun m => by
      induction m using Int.induction_on with
      | zero => intro i; rw [zpow_zero, hF.map_one]
      | succ m ih => intro i; rw [zpow_add_one, hF, ih, hFv]; simp [val]
      | pred m ih => intro i; rw [zpow_sub_one, hF, ih, hF.map_inv, hFv]; simp [val]
    have hσnone : (σ.comp π') (FreeGroup.of none) = 1 := by simp [π', hσh]
    rintro w (⟨a, rfl⟩ | rfl | ⟨i, rfl⟩) x
    · simp only [map_mul, map_inv, map_zpow, fibreGen]
      rw [show e (FreeGroup.of none) = FreeGroup.of none by simp [e], hF, hnone,
        hF.map_conj hσnone, hFv]
      simp [val]
    · rw [hbase, map_mul, map_list_prod, List.map_map]
      simp only [Function.comp_def, he]
      simp [e, cone, pre, hF.map_one]
    · rw [map_mul, map_pow, map_zpow, fibreGen,
        show e (FreeGroup.of none) = FreeGroup.of none by simp [e], hF, hnone, zero_add,
        show Fin.castAdd (n + 1) i = (Fin.castAdd n i).castSucc from rfl, he,
        map_zpow, hσnone, one_zpow, toAdd_one, add_zero, shiftDerivation_pow hF, hFv]
      have h0 := congrFun (LinearMap.mem_ker.1 (p.2 i).2) x
      simpa [val, stepSum, π', s,
        show (Fin.castAdd n i).castSucc = Fin.castAdd (n + 1) i from rfl] using h0
  choose D hD hDv using hex
  have hlin : ∀ (c : ℚ) (p p' : V), D (c • p + p') = c • D p + D p' := fun c p p' => by
    refine ((hD _).eq_of_forall ((hD p).add_smul (hD p') c) hπ' fun o i => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, hDv]
    rcases o with _ | j
    · simp [val]
    · refine Fin.addCases (fun i' => ?_) (fun i' => ?_) j <;> simp [val] <;> rfl
  have hadd : ∀ p p' : V, D (p + p') = D p + D p' := fun p p' => by
    simpa using hlin 1 p p'
  have hsmul : ∀ (c : ℚ) (p : V), D (c • p) = c • D p := fun c p => by
    have h0 : D (0 : V) = 0 := by simpa using hlin 1 0 0
    simpa [h0] using hlin c p 0
  let L : V →ₗ[ℚ] KerHom φ :=
    { toFun := fun p => AddMonoidHom.mk'
        (fun z => D p ((z.toMul : φ.ker) : BorderedGroup true 0 (n + 1) α β) 0) fun z w => by
          have hw : σ ((w.toMul : φ.ker) : BorderedGroup true 0 (n + 1) α β) = 1 := by
            simp [hσ, MonoidHom.mem_ker.1 w.toMul.2]
          rw [toMul_add, Subgroup.coe_mul, (hD p).map_mul_of_mem_ker _ hw, add_comm]
      map_add' := fun p p' => AddMonoidHom.ext fun z => by simp [hadd]
      map_smul' := fun c p => AddMonoidHom.ext fun z => by simp [hsmul] }
  obtain ⟨t, ht⟩ := hφ (ofAdd 1)
  -- a derivation without values on the kernel is given by its value at `t`
  let T : V →ₗ[ℚ] KerHom φ × (ZMod d → ℚ) := L.prod
    { toFun := fun p => D p t
      map_add' := fun p p' => by simp [hadd]
      map_smul' := fun c p => by simp [hsmul] }
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun p hp => ?_
    obtain ⟨hp, hDt⟩ : L p = 0 ∧ D p t = 0 := Prod.mk.inj hp
    have htz : ∀ (m : ℤ) i, D p (t ^ m) i = 0 := fun m => by
      induction m using Int.induction_on with
      | zero => intro i; rw [zpow_zero, (hD p).map_one]
      | succ m ih => intro i; rw [zpow_add_one, hD p, ih, hDt]; simp
      | pred m ih => intro i; rw [zpow_sub_one, hD p, ih, (hD p).map_inv, hDt]; simp
    have hker : ∀ y, φ y = 1 → ∀ i, D p y i = 0 := fun y hy i => by
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective i
      have hy' : φ (t ^ (-m) * y * (t ^ (-m))⁻¹) = 1 := by simp [hy]
      have h0 : D p (t ^ (-m) * y * (t ^ (-m))⁻¹) 0 = 0 :=
        DFunLike.congr_fun hp (Additive.ofMul ⟨_, hy'⟩)
      rw [(hD p).map_conj (by simp [hσ, hy])] at h0
      simpa [hσ, ht] using h0
    have hall : ∀ x i, D p x i = 0 := fun x i => by
      have hy : φ (x * (t ^ (φ x).toAdd)⁻¹) = 1 := toAdd.injective (by simp [ht])
      rw [← inv_mul_cancel_right x (t ^ (φ x).toAdd), hD p, htz, hker _ hy, add_zero]
    refine Prod.ext (funext fun j => funext fun i => ?_) (funext fun i => ?_)
    · have := hall (π' (FreeGroup.of (some (Fin.natAdd r j)))) i
      rw [hDv] at this
      simpa [val] using this
    · refine Subtype.ext (funext fun x => ?_)
      have := hall (π' (FreeGroup.of (some (Fin.castAdd n i)))) x
      rw [hDv] at this
      simpa [val] using this
  have h4 : Module.finrank ℚ V =
      n * d + ∑ i, Module.finrank ℚ (LinearMap.ker (stepSum (α i) (s i))) := by
    simp [V, Module.finrank_prod, Module.finrank_pi_fintype,
      Module.finrank_fintype_fun_eq_card, ZMod.card]
  have h5 : ∀ i, (d : ℚ) * (1 - 1 / (α i : ℚ)) ≤
      Module.finrank ℚ (LinearMap.ker (stepSum (α i) (s i))) := fun i => by
    obtain ⟨hdvd, ha, u, hu⟩ := hs i
    have h := finrank_ker_stepSum_ge ha hu
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne d)) hdvd) (hα i))
    rw [mul_sub, mul_one, mul_one_div, ← Nat.cast_div hdvd (Nat.cast_ne_zero.2 (hα i).ne'),
      sub_le_iff_le_add]
    exact_mod_cast h
  have h6 : Module.finrank ℚ V ≤ Module.finrank ℚ (KerHom φ) + d := by
    simpa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, ZMod.card] using
      LinearMap.finrank_le_finrank_of_injective hT
  have h6' : (Module.finrank ℚ V : ℚ) ≤ Module.finrank ℚ (KerHom φ) + d := mod_cast h6
  rw [h4, Nat.cast_add, Nat.cast_mul, Nat.cast_sum] at h6'
  have h7 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h5 i
  rw [← Finset.mul_sum] at h7
  rw [mul_add, mul_sub, mul_one]
  linarith

/-- **The bound on the degree.**  A class of a bordered Seifert group with planar base, at most `M`
on generators with relators of length at most `ℓ`, has on the fibre a degree that times minus the
Euler characteristic of the base is at most `2 ℓ M + 1` times the number of generators. -/
theorem natAbs_fibre_mul_le {κ : Type*} [Fintype κ] (hα : ∀ i, 0 < α i)
    (hco : ∀ i, IsCoprime (α i : ℤ) (β i))
    {φ : BorderedGroup true 0 (n + 1) α β →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    (hd : φ fibre ≠ 1) {π : FreeGroup κ →* BorderedGroup true 0 (n + 1) α β}
    (hπ : Function.Surjective π) {R : Set (FreeGroup κ)}
    (hker : π.ker ≤ Subgroup.normalClosure R) {M ℓ : ℕ}
    (hM : ∀ s, (φ (π (FreeGroup.of s))).toAdd.natAbs ≤ M)
    (hR : ∀ w ∈ R, π w = 1 ∧ ∃ L, FreeGroup.mk L = w ∧ L.length ≤ ℓ) :
    ((φ fibre).toAdd.natAbs : ℚ) * (n - 1 + ∑ i, (1 - 1 / (α i : ℚ))) ≤
      (Fintype.card κ * (2 * (ℓ * M) + 1) : ℕ) := by
  have : Group.FG (BorderedGroup true 0 (n + 1) α β) := Group.fg_of_surjective hπ
  have hsign : (sign : BorderedGroup true 0 (n + 1) α β →* ℤˣ) = 1 :=
    PresentedGroup.ext fun a => by
      rcases a with _ | c | ⟨j, -⟩
      exacts [sign_fibre, sign_of _, j.elim0]
  have hcentral : ∀ x : BorderedGroup true 0 (n + 1) α β, Commute fibre x := fun x => by
    refine (mul_inv_eq_iff_eq_mul.1 ?_).symm
    rw [conj_fibre_bordered, hsign, MonoidHom.one_apply, Units.val_one, zpow_one]
  have : Group.FG φ.ker := LowDimensionalTopology.Tower.fg_ker_of_central hcentral hd
  have := LowDimensionalTopology.Tower.finiteDimensional_kerHom (φ := φ)
  obtain ⟨t, ht⟩ := hφ (ofAdd 1)
  refine (le_finrank_kerHom hα hco hφ hd).trans ?_
  exact_mod_cast LowDimensionalTopology.Tower.finrank_kerHom_le hπ ht hker hM hR

end LowDimensionalTopology.SeifertBordered
