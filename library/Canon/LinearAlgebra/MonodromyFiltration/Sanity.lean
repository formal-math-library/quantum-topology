import Canon.LinearAlgebra.MonodromyFiltration
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring

open scoped TensorProduct

open Module.End

namespace MonodromyFiltrationSanity

/-- The filtration of `ℚ` pure of weight `w`. -/
def pureF (w : ℤ) (a : ℤ) : Submodule ℚ ℚ := if w ≤ a then ⊤ else ⊥

private lemma pureF_mono (w : ℤ) : Monotone (pureF w) := by
  intro a b hab
  simp only [pureF]
  split_ifs <;> first | (exfalso; omega) | simp

private lemma pureF_comap_zero (w : ℤ) :
    ∀ i, pureF w i ≤ (pureF w (i - 2)).comap (0 : Module.End ℚ ℚ) := fun _ _ _ => by simp

private lemma den_le (a j : ℤ) :
    pureF 1 (a - 1) ⊓ pureF 1 j ⊔ pureF 1 a ⊓ pureF 1 (j - 1) ≤ pureF 1 a ⊓ pureF 1 j :=
  sup_le (inf_le_inf_right _ (pureF_mono 1 (by omega)))
    (inf_le_inf_left _ (pureF_mono 1 (by omega)))

private lemma den_eq (a j : ℤ) (h : a ≠ 1 ∨ j ≠ 1) :
    pureF 1 (a - 1) ⊓ pureF 1 j ⊔ pureF 1 a ⊓ pureF 1 (j - 1) = pureF 1 a ⊓ pureF 1 j := by
  simp only [pureF]
  split_ifs <;> first | (exfalso; omega) | simp

private lemma iso_congr {f g : Module.End ℚ ℚ} {A B A' B' : Submodule ℚ ℚ} (hf : f = g)
    (h : LinearMap.InducesSubquotientIso g A B A' B') :
    LinearMap.InducesSubquotientIso f A B A' B' := hf ▸ h

private lemma iso_one {A B : Submodule ℚ ℚ} (h : B ≤ A) :
    LinearMap.InducesSubquotientIso (1 : Module.End ℚ ℚ) A B A B :=
  ⟨h, h, fun _ hx => hx, fun _ hx => hx, fun _ hx => hx.2,
    le_sup_of_le_left fun x hx => ⟨x, hx, rfl⟩⟩

private lemma iso_zero {A B A' B' : Submodule ℚ ℚ} (hA : B = A) (hA' : B' = A') :
    LinearMap.InducesSubquotientIso (0 : Module.End ℚ ℚ) A B A' B' := by
  subst hA hA'
  exact ⟨le_rfl, le_rfl, fun _ _ => by simp, fun _ _ => by simp, fun _ hx => hx.1, le_sup_right⟩

/-- The line `ℚ`, pure of weight `1` for both `W'` and `W''`, with `N = 0` satisfies condition
(L): the relative filtration is centred at the `W'`-weight. -/
theorem conditionL_pure_one :
    ConditionL (A := Unit) (pureF 1) (pureF 1) (fun _ => (0 : Module.End ℚ ℚ)) where
  monotone_left := pureF_mono 1
  monotone_right := pureF_mono 1
  finite_left := ⟨0, 1, by simp [pureF], by simp [pureF]⟩
  finite_right := ⟨0, 1, by simp [pureF], by simp [pureF]⟩
  mapsTo_left _ _ _ _ := by simp
  mapsTo_right _ _ _ _ := by simp
  iso c _ j k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine iso_congr (g := 1) (by simp) ?_
      simp only [Nat.cast_zero, add_zero, sub_zero]
      exact iso_one (den_le j j)
    · exact iso_congr (g := 0) (by simp [zero_pow hk.ne'])
        (iso_zero (den_eq _ _ (by omega)) (den_eq _ _ (by omega)))

/-- Non-instance: with `W'` pure of weight `1`, the filtration `W''` pure of weight `0` (centred
at `0`, not at the `W'`-weight) does not satisfy condition (L) for `N = 0`. -/
theorem not_conditionL_off_centre :
    ¬ ConditionL (A := Unit) (pureF 1) (pureF 0) (fun _ => (0 : Module.End ℚ ℚ)) := by
  intro h
  have hs := (h.iso (fun _ => 1) (fun _ => one_pos) 1 1).surjective
  have h2 := hs (show (1 : ℚ) ∈ _ by simp [pureF])
  simp [pureF] at h2

/-- Non-instance: `N = id` does not lower `W''` by two, so condition (L) fails. -/
theorem not_conditionL_id :
    ¬ ConditionL (A := Unit) (pureF 1) (pureF 1) (fun _ => (1 : Module.End ℚ ℚ)) := by
  intro h
  have h2 := h.mapsTo_right () 1 (show (1 : ℚ) ∈ pureF 1 1 by simp [pureF])
  simp [pureF] at h2

private instance : Subsingleton (Module.Dual ℤ (ZMod 2)) := by
  have key : ∀ h : Module.Dual ℤ (ZMod 2), h = 0 := by
    intro h
    refine LinearMap.ext fun x => ?_
    have h2 : (2 : ℤ) • x = 0 := by
      rw [zsmul_eq_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
    have h3 := congrArg h h2
    rw [map_smul, map_zero, smul_eq_mul] at h3
    rw [LinearMap.zero_apply]
    omega
  exact ⟨fun f g => by rw [key f, key g]⟩

/-- Over `ℤ` with the (non-invertible) ⸢line⸣ `ℤ/2`, `ℤ(1) = ℤ ⊗ ℤ/2 ≠ 0`: positive twists use
the line itself. -/
theorem twist_one_nontrivial : Nontrivial (Module.LineTwist ℤ (ZMod 2) ℤ 1) := by
  have : Nontrivial (ZMod 2) := inferInstanceAs (Nontrivial (Fin 2))
  let e : (ℤ ⊗[ℤ] (⨂[ℤ]^1 (ZMod 2) ⊗[ℤ] ⨂[ℤ]^0 (Module.Dual ℤ (ZMod 2)))) ≃ₗ[ℤ] ZMod 2 :=
    (TensorProduct.lid ℤ _).trans ((TensorProduct.congr (PiTensorProduct.subsingletonEquiv 0)
      (PiTensorProduct.isEmptyEquiv (Fin 0))).trans (TensorProduct.rid ℤ _))
  exact Equiv.nontrivial e.toEquiv

/-- Over `ℤ` with the ⸢line⸣ `ℤ/2`, `ℤ(-1) = ℤ ⊗ Hom(ℤ/2, ℤ) = 0`: negative twists use the dual
line. -/
theorem twist_neg_one_subsingleton : Subsingleton (Module.LineTwist ℤ (ZMod 2) ℤ (-1)) := by
  let e : (ℤ ⊗[ℤ] (⨂[ℤ]^0 (ZMod 2) ⊗[ℤ] ⨂[ℤ]^1 (Module.Dual ℤ (ZMod 2)))) ≃ₗ[ℤ]
      Module.Dual ℤ (ZMod 2) :=
    (TensorProduct.lid ℤ _).trans ((TensorProduct.congr (PiTensorProduct.isEmptyEquiv (Fin 0))
      (PiTensorProduct.subsingletonEquiv 0)).trans (TensorProduct.lid ℤ _))
  exact Equiv.subsingleton e.toEquiv

/-- The Jordan block `N(a, b) = (b, 0)` on `ℚ²`. -/
noncomputable def NJ : Module.End ℚ (ℚ × ℚ) := (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)

/-- The action `t ↦ t • NJ` of the line `ℚ` on `ℚ²`. -/
noncomputable def ρJ : ℚ →ₗ[ℚ] Module.End ℚ (ℚ × ℚ) := LinearMap.smulRight LinearMap.id NJ

/-- The choice-independent `N^1 : V(1) → V` sends `(0, 1) ⊗ 2` to `ρ(2)(0, 1) = (2, 0)`. -/
theorem twistedPow_one_jordan :
    twistedPow ρJ 1 ((Module.twistNatEquiv ℚ ℚ (ℚ × ℚ) 1).symm
      (((0 : ℚ), (1 : ℚ)) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ fun _ : Fin 1 => (2 : ℚ))) = (2, 0) := by
  simp [twistedPow, ρJ, NJ]

/-- Degenerate case: the twisted `N^0 : V(0) → V` is the canonical identification `v ⊗ 1 ↦ v`. -/
theorem twistedPow_zero (v : ℚ × ℚ) :
    twistedPow ρJ 0 ((Module.twistNatEquiv ℚ ℚ (ℚ × ℚ) 0).symm
      (v ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ Fin.elim0)) = v := by
  simp [twistedPow]

private lemma mk_eq_zero_pure (w i : ℤ) (hi : i ≠ w) (x : pureF w i) :
    (Submodule.Quotient.mk x : GradedPiece (pureF w) i) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
  have hx := x.2
  simp only [pureF] at hx ⊢
  split_ifs at hx ⊢ <;> first | (exfalso; omega) | simp_all

private lemma weight_zero : gradedWeight (pureF 0) = 0 := by
  apply DirectSum.linearMap_ext
  intro i
  refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun x => ?_
  simp only [gradedWeight, LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.smul_apply,
    LinearMap.zero_apply]
  by_cases hi : i = 0
  · subst hi
    simp
  · rw [mk_eq_zero_pure 0 i hi x, map_zero, smul_zero]

private lemma nilp_zero (w : ℤ) : gradedNilp (M := pureF w) 0 (pureF_comap_zero w) = 0 := by
  apply DirectSum.linearMap_ext
  intro i
  refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun x => ?_
  simp only [gradedNilp, gradedMap, LinearMap.comp_apply, DirectSum.toModule_lof,
    LinearMap.zero_apply]
  convert map_zero (DirectSum.lof ℚ ℤ (GradedPiece (pureF w)) (i - 2))
  exact (Submodule.Quotient.mk_eq_zero _).mpr (by simp)

private lemma eq_zero_of_two_nsmul {E : Type*} [AddCommMonoid E] [Module ℚ E] {y : E}
    (h : 2 • y = 0) : y = 0 := by
  have h' : (2 : ℚ) • y = 0 := by rw [two_smul, ← two_nsmul, h]
  calc y = (2⁻¹ : ℚ) • (2 : ℚ) • y := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h', smul_zero]

/-- `N̄` has weight `-2` for the weight operator: `H N̄ + 2 N̄ = N̄ H` on `Gr^M V`, for every
filtration and every `N` with `N M_i ⊆ M_{i-2}`. -/
theorem weight_nilp {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (M : ℤ → Submodule R V) (N : Module.End R V) (hN : ∀ i, M i ≤ (M (i - 2)).comap N) :
    gradedWeight M * gradedNilp N hN + 2 • gradedNilp N hN = gradedNilp N hN * gradedWeight M := by
  apply DirectSum.linearMap_ext
  intro i
  refine LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, Module.End.mul_apply,
    LinearMap.smul_apply, gradedNilp, gradedWeight, DirectSum.toModule_lof, map_smul]
  have key : ((i - 2 : ℤ) : R) + 1 + 1 = (i : R) := by push_cast; ring
  rw [← key, add_smul, add_smul, one_smul, two_nsmul, add_assoc]

/-- The trivial case: on the line `ℚ` pure of weight `0` with `N = 0`, the canonical `sl₂` is
the trivial representation (raising operator `0`). -/
theorem monodromySl2_pure_zero : monodromySl2 (M := pureF 0) 0 (pureF_comap_zero 0) = 0 := by
  have hex : IsMonodromySl2 (M := pureF 0) 0 (pureF_comap_zero 0) 0 :=
    ⟨by rw [weight_zero]; simp, by rw [weight_zero, nilp_zero]; simp⟩
  have h := (Classical.epsilon_spec ⟨0, hex⟩).weight_raising
  rw [weight_zero, zero_mul, mul_zero, zero_add] at h
  refine LinearMap.ext fun v => ?_
  have hv := LinearMap.congr_fun h v
  rw [LinearMap.zero_apply, LinearMap.smul_apply] at hv
  rw [LinearMap.zero_apply]
  exact eq_zero_of_two_nsmul hv.symm

/-- Non-instance: on the line `ℚ` pure of weight `1` with `N = 0` there is no `sl₂` (the weight
`1 ≠ 0` is not balanced by `N`). -/
theorem not_isMonodromySl2_pure_one :
    ¬ ∃ X, IsMonodromySl2 (M := pureF 1) 0 (pureF_comap_zero 1) X := by
  rintro ⟨X, hX⟩
  have h := hX.raising_lowering
  rw [nilp_zero, mul_zero, zero_mul, zero_add] at h
  have hv := LinearMap.congr_fun h (DirectSum.lof ℚ ℤ (GradedPiece (pureF 1)) 1
    (Submodule.Quotient.mk ⟨1, by simp [pureF]⟩))
  have hc := congrArg (DirectSum.component ℚ ℤ (GradedPiece (pureF 1)) 1) hv
  simp only [LinearMap.zero_apply, map_zero, gradedWeight, DirectSum.toModule_lof,
    DirectSum.component.lof_self, Int.cast_one, one_smul] at hc
  rw [eq_comm, Submodule.Quotient.mk_eq_zero] at hc
  have h1 : (1 : ℚ) ∈ pureF 1 (1 - 1) := hc
  simp [pureF] at h1

/-- The monodromy filtration of the Jordan block: `0 ⊆ ℚ e₁ ⊆ ℚ²` in degrees `-2, -1..0, 1`. -/
def MJ (i : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if i ≤ -2 then ⊥ else if i ≤ 0 then LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) else ⊤

private lemma mem_MJ {i : ℤ} {x : ℚ × ℚ} : x ∈ MJ i ↔ (i ≤ -2 → x = 0) ∧ (i ≤ 0 → x.2 = 0) := by
  unfold MJ
  split_ifs with h1 h2
  · simp only [Submodule.mem_bot]
    exact ⟨fun h => ⟨fun _ => h, fun _ => by simp [h]⟩, fun h => h.1 h1⟩
  · simp [h1, h2]
  · simp [h1, h2]

private lemma hNJ : ∀ i, MJ i ≤ (MJ (i - 2)).comap NJ := by
  intro i x hx
  rw [mem_MJ] at hx
  rw [Submodule.mem_comap, mem_MJ]
  exact ⟨fun _ => by simp [NJ, hx.2 (by omega)], fun _ => by simp [NJ]⟩

/-- For the Jordan block, `P_1 = 0`: `N̄ : Gr_1 → Gr_{-1}` is injective (top weight vectors are
not primitive). -/
theorem primitivePart_jordan_one : primitivePart NJ hNJ 1 = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  simp [primitivePart, gradedMap, mem_MJ, NJ] at hy
  simp [mem_MJ, hy]

/-- For the Jordan block, `P_{-1} = Gr_{-1}`: the lowest-weight line is primitive. -/
theorem primitivePart_jordan_neg_one : primitivePart NJ hNJ (-1) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  have hx := x.2
  rw [mem_MJ] at hx
  simp [primitivePart, gradedMap, mem_MJ, NJ, hx.2 (by norm_num)]

private lemma MJ_mono : Monotone MJ := by
  intro a b hab x hx
  rw [mem_MJ] at hx ⊢
  exact ⟨fun h => hx.1 (by omega), fun h => hx.2 (by omega)⟩

/-- The Jordan block `N(a, b) = (b, 0)` induces `N : Gr_1^M ≅ Gr_{-1}^M` on its monodromy
filtration, i.e. `M_1 / M_0 ≅ M_{-1} / M_{-2}` (Deligne, Weil II, (1.6.1), (1.6.14)). -/
theorem subquotientIso_jordan :
    LinearMap.InducesSubquotientIso NJ (MJ 1) (MJ 0) (MJ (-1)) (MJ (-2)) where
  le := MJ_mono (by norm_num)
  le' := MJ_mono (by norm_num)
  mapsTo := hNJ 1
  mapsTo_sub := hNJ 0
  injective := by
    rintro ⟨a, b⟩ ⟨-, hx⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mem_MJ] at hx
    have h := congrArg Prod.fst (hx.1 le_rfl)
    simp only [NJ, LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply,
      LinearMap.inl_apply, Prod.fst_zero] at h
    rw [mem_MJ]
    exact ⟨fun h' => absurd h' (by norm_num), fun _ => h⟩
  surjective := by
    rintro ⟨a, b⟩ hx
    rw [mem_MJ] at hx
    have hb : b = 0 := hx.2 (by norm_num)
    refine Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨(0, a), by simp [mem_MJ], ?_⟩)
    simp [NJ, hb]

/-- The filtration of `ℚ²` pure of weight `0`. -/
def W0 (j : ℤ) : Submodule ℚ (ℚ × ℚ) := if 0 ≤ j then ⊤ else ⊥

private lemma W0_mono : Monotone W0 := by
  intro a b hab
  simp only [W0]
  split_ifs <;> first | (exfalso; omega) | simp

/-- Two parallel monodromies on `ℚ²`: `N₀ = NJ` and `N₁ = 2 NJ`. -/
noncomputable def NJ2 : Fin 2 → Module.End ℚ (ℚ × ℚ) := ![NJ, (2 : ℚ) • NJ]

private lemma hsNJ (s : ℚ) : ∀ i, MJ i ≤ (MJ (i - 2)).comap (s • NJ) := fun i _ hx =>
  (MJ (i - 2)).smul_mem s (hNJ i hx)

private lemma pow_mapsTo {g : Module.End ℚ (ℚ × ℚ)} (hg : ∀ i, MJ i ≤ (MJ (i - 2)).comap g)
    (k : ℕ) (i : ℤ) : MJ i ≤ (MJ (i - 2 * k)).comap (g ^ k) := by
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    rw [Submodule.mem_comap, pow_succ', Module.End.mul_apply]
    have h := hg _ (ih hx)
    rw [Submodule.mem_comap] at h
    rwa [show i - 2 * ((k + 1 : ℕ) : ℤ) = i - 2 * k - 2 by push_cast; ring]

private lemma inj_jordan {s : ℚ} (hs : s ≠ 0) (k : ℕ) :
    MJ k ⊓ (MJ (-k - 1)).comap ((s • NJ) ^ k) ≤ MJ (k - 1) := by
  rintro ⟨a, b⟩ ⟨hx, hfx⟩
  rw [SetLike.mem_coe, Submodule.mem_comap] at hfx
  rw [SetLike.mem_coe] at hx
  match k with
  | 0 => simpa using hfx
  | 1 =>
    rw [pow_one, mem_MJ] at hfx
    have h := congrArg Prod.fst (hfx.1 (by norm_num))
    simp [NJ, hs] at h
    rw [mem_MJ]
    exact ⟨fun h' => absurd h' (by norm_num), fun _ => h⟩
  | k + 2 =>
    rw [mem_MJ]
    exact ⟨fun h => by omega, fun h => by omega⟩

private lemma surj_jordan {s : ℚ} (hs : s ≠ 0) (k : ℕ) :
    MJ (-k) ≤ (MJ k).map ((s • NJ) ^ k) ⊔ MJ (-k - 1) := by
  rintro ⟨a, b⟩ hx
  match k with
  | 0 => exact Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨(a, b), by simpa using hx, by simp⟩)
  | 1 =>
    rw [mem_MJ] at hx
    have hb : b = 0 := hx.2 (by norm_num)
    refine Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨(0, a / s), by simp [mem_MJ], ?_⟩)
    simp only [NJ, hb]
    simp [mul_div_cancel₀ a hs]
  | k + 2 =>
    rw [mem_MJ] at hx
    rw [hx.1 (by omega)]
    exact zero_mem _

private lemma iso_jordan {s : ℚ} (hs : s ≠ 0) (j : ℤ) (k : ℕ) :
    LinearMap.InducesSubquotientIso ((s • NJ) ^ k)
      (MJ (j + k) ⊓ W0 j) (MJ (j + k - 1) ⊓ W0 j ⊔ MJ (j + k) ⊓ W0 (j - 1))
      (MJ (j - k) ⊓ W0 j) (MJ (j - k - 1) ⊓ W0 j ⊔ MJ (j - k) ⊓ W0 (j - 1)) := by
  have hmap := pow_mapsTo (hsNJ s) k
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have h1 : W0 j = ⊥ := if_neg (by omega)
    have h2 : W0 (j - 1) = ⊥ := if_neg (by omega)
    rw [h1, h2]
    simp only [inf_bot_eq, sup_bot_eq]
    exact ⟨le_rfl, le_rfl, bot_le, bot_le, inf_le_left, bot_le⟩
  · have h1 : W0 0 = ⊤ := if_pos le_rfl
    have h2 : W0 (0 - 1) = ⊥ := if_neg (by norm_num)
    rw [h1, h2]
    simp only [inf_top_eq, inf_bot_eq, sup_bot_eq, zero_add, zero_sub]
    refine ⟨MJ_mono (by omega), MJ_mono (by omega), ?_, ?_, inj_jordan hs k, surj_jordan hs k⟩
    · have h := hmap k
      rwa [show (k : ℤ) - 2 * k = -k by ring] at h
    · have h := hmap (k - 1)
      rwa [show (k : ℤ) - 1 - 2 * k = -k - 1 by ring] at h
  · have h1 : W0 j = ⊤ := if_pos hj.le
    have h2 : W0 (j - 1) = ⊤ := if_pos (by omega)
    rw [h1, h2]
    simp only [inf_top_eq]
    rw [sup_eq_right.mpr (MJ_mono (by omega)), sup_eq_right.mpr (MJ_mono (by omega))]
    have h := hmap (j + k)
    rw [show j + k - 2 * k = j - k by ring] at h
    exact ⟨le_rfl, le_rfl, h, h, inf_le_left, le_sup_right⟩

/-- Condition (L) for one Jordan block: `W'` pure of weight `0` on `ℚ²`, `W''` the monodromy
filtration `MJ` of `NJ`, and the two parallel monodromies `N₀ = NJ`, `N₁ = 2 NJ`; every
`N = c₀ N₀ + c₁ N₁` with `c_α > 0` is `(c₀ + 2 c₁) NJ`, and `N^k : Gr_k ≅ Gr_{-k}` (Deligne,
Weil II, (1.9.1), with (1.6.1)). -/
theorem conditionL_jordan : ConditionL W0 MJ NJ2 where
  monotone_left := W0_mono
  monotone_right := MJ_mono
  finite_left := ⟨-1, 0, if_neg (by norm_num), if_pos le_rfl⟩
  finite_right := ⟨-2, 1, by simp [MJ], by simp [MJ]⟩
  mapsTo_left _ j x hx := by
    unfold W0 at hx ⊢
    split_ifs at hx ⊢
    · trivial
    · rw [Submodule.mem_bot] at hx
      simp [hx]
  mapsTo_right := Fin.forall_fin_two.mpr ⟨by simpa [NJ2] using hNJ, by simpa [NJ2] using hsNJ 2⟩
  iso c hc j k := by
    have hsum : ∑ α, algebraMap ℚ ℚ (c α) • NJ2 α = (c 0 + 2 * c 1) • NJ := by
      simp [NJ2, Fin.sum_univ_two, smul_smul, add_smul, mul_comm]
    rw [hsum]
    exact iso_jordan (add_pos (hc 0) (mul_pos two_pos (hc 1))).ne' j k

/-- The transpose `S(a, b) = (0, a)` of the Jordan block (degree `+2` for `MJ`). -/
noncomputable def SJ : Module.End ℚ (ℚ × ℚ) := (LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)

private lemma hSJ : ∀ i, MJ i ≤ (MJ (i + 2)).comap SJ := by
  rintro i ⟨a, b⟩ hx
  rw [mem_MJ] at hx
  rw [Submodule.mem_comap, mem_MJ]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [SJ, hx.1 (by omega)]
  · have h0 := congrArg Prod.fst (hx.1 (by omega))
    simp only [Prod.fst_zero] at h0
    simp [SJ, h0]

/-- `S` on the graded pieces, `Gr_i^M → Gr_{i+2}^M`. -/
noncomputable def gradedUpJ (i : ℤ) : GradedPiece MJ i →ₗ[ℚ] GradedPiece MJ (i + 2) :=
  Submodule.mapQ _ _ (SJ.restrict fun _ hx => hSJ i hx) fun x hx => by
    have h := hSJ (i - 1) (show (x : ℚ × ℚ) ∈ MJ (i - 1) from hx)
    rw [show i - 1 + 2 = i + 2 - 1 by omega] at h
    exact h

/-- The raising operator `X` on `Gr^M(ℚ²)` of the Jordan block, induced by `SJ`. -/
noncomputable def XJ : Module.End ℚ (Graded MJ) :=
  DirectSum.toModule ℚ ℤ _ fun i => DirectSum.lof ℚ ℤ (GradedPiece MJ) (i + 2) ∘ₗ gradedUpJ i

private lemma gradedUpJ_mk (i : ℤ) (x : ℚ × ℚ) (hx : x ∈ MJ i) :
    gradedUpJ i (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨SJ x, hSJ i hx⟩ := rfl

private lemma gradedMapJ_mk (i : ℤ) (x : ℚ × ℚ) (hx : x ∈ MJ i) :
    gradedMap NJ hNJ i (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨NJ x, hNJ i hx⟩ :=
  rfl

private lemma lof_mk_congr {i j : ℤ} (h : i = j) (x : ℚ × ℚ) (hi : x ∈ MJ i) :
    DirectSum.lof ℚ ℤ (GradedPiece MJ) i (Submodule.Quotient.mk ⟨x, hi⟩) =
      DirectSum.lof ℚ ℤ (GradedPiece MJ) j (Submodule.Quotient.mk ⟨x, h ▸ hi⟩) := by
  subst h
  rfl

/-- The canonical `sl₂` on `Gr^M(ℚ²) = Gr_1 ⊕ Gr_{-1}` of the Jordan block `NJ`: `XJ` raises
`Gr_{-1} → Gr_1`, `[H, XJ] = 2 XJ`, `[XJ, N̄] = H` — the standard representation `S_1` (Deligne,
Weil II, (1.6.10)). -/
theorem isMonodromySl2_jordan : IsMonodromySl2 NJ hNJ XJ where
  weight_raising := by
    apply DirectSum.linearMap_ext
    intro i
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Module.End.mul_apply,
      LinearMap.smul_apply, XJ, gradedWeight, DirectSum.toModule_lof, map_smul]
    rw [show ((i + 2 : ℤ) : ℚ) = (i : ℚ) + 1 + 1 by push_cast; ring, add_smul, add_smul,
      one_smul, two_nsmul, add_assoc]
  raising_lowering := by
    apply DirectSum.linearMap_ext
    intro i
    refine LinearMap.ext fun y => Submodule.Quotient.induction_on _ y fun x => ?_
    obtain ⟨x, hx⟩ := x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Module.End.mul_apply,
      LinearMap.smul_apply, XJ, gradedNilp, gradedWeight, DirectSum.toModule_lof]
    rw [gradedMapJ_mk, gradedUpJ_mk, gradedUpJ_mk, gradedMapJ_mk,
      lof_mk_congr (show i - 2 + 2 = i by ring), lof_mk_congr (show i + 2 - 2 = i by ring),
      ← map_smul, ← map_add, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
    congr 1
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    obtain ⟨a, b⟩ := x
    rw [mem_MJ] at hx
    simp only [Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul, mem_MJ]
    obtain ⟨h1, h2⟩ := hx
    simp only [SJ, NJ, LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.inl_apply, LinearMap.inr_apply, Prod.smul_mk,
      Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul, Prod.mk_eq_zero] at h1 h2 ⊢
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases (show i = -1 ∨ i ≤ -2 by omega) with rfl | hi
      · rw [h2 (by norm_num)]
        constructor <;> push_cast <;> ring
      · obtain ⟨rfl, rfl⟩ := h1 hi
        constructor <;> ring
    · rcases (show i = 1 ∨ i ≤ 0 by omega) with rfl | hi
      · push_cast
        ring
      · rw [h2 hi]
        ring

end MonodromyFiltrationSanity
