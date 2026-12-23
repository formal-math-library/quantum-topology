import Canon.Lemmas.ComplementaryLemmas.WeilNumber
import Canon.NumberTheory.GaloisRepresentation.WeilDeligne
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

namespace WeilDeligneSanity

open Polynomial FiniteField TensorProduct Representation

/-- `G_K` in the sanity checks: `Gal(F̄₂/F₂)`. -/
abbrev G2 : Type := Gal(AlgebraicClosure (ZMod 2)/ZMod 2)

/-- The reduction map `G_K → Gal(k̄/k)`: the identity of `Gal(F̄₂/F₂)`. -/
noncomputable abbrev π2 : G2 →* Gal(AlgebraicClosure (ZMod 2)/ZMod 2) :=
  MonoidHom.id _

/-- Deligne's degree `ν`, as a homomorphism on `π2.weilGroup`. -/
noncomputable def deg : π2.weilGroup →* Multiplicative ℤ := π2.weilDegree

theorem weilDegree_eq (g : π2.weilGroup) : π2.weilDegree g = deg g := rfl

local notation "ν " g:max => Multiplicative.toAdd (deg g)

/-- The geometric Frobenius as an element of `W_K`. -/
noncomputable def ϕ : π2.weilGroup :=
  ⟨geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)), ⟨Multiplicative.ofAdd 1, by simp⟩⟩

/-- `ν(F) = 1`. -/
theorem weilDegree_ϕ : π2.weilDegree ϕ = Multiplicative.ofAdd 1 := by
  change (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)).weilDegree
    ⟨geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)), ⟨Multiplicative.ofAdd 1, by simp⟩⟩ = _
  simp only [MonoidHom.weilDegree, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_eq]
  apply Subtype.ext
  change geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)) =
    zpowersHom _ (geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2))) (Multiplicative.ofAdd 1)
  simp

/-- `ν(F) = 1`, additively. -/
theorem deg_ϕ : ν ϕ = 1 := by rw [← weilDegree_eq, weilDegree_ϕ, toAdd_ofAdd]

/-- `g = F^{ν(g)}` in `Gal(F̄₂/F₂)` for `g ∈ W_K`. -/
theorem coe_eq_geomFrobenius_zpow
    (g : (zpowersHom G2 (geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)))).range.comap π2) :
    (g : G2) = geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)) ^
      Multiplicative.toAdd (π2.weilDegree g) := by
  have key : ∀ (f : Multiplicative ℤ →* G2) (hf : Function.Injective f) (y : f.range),
      (y : G2) = f ((MonoidHom.ofInjective hf).symm y) := fun f hf y => by
    rw [← MonoidHom.ofInjective_apply hf, MulEquiv.apply_symm_apply]
  change π2 g = _
  simp only [MonoidHom.weilDegree, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [← zpowersHom_apply]
  exact key _ _ (π2.subgroupComap _ g)

/-- Every `g ∈ W_K` is `ϕ'^{ν(g)}` for a lift `ϕ'` of `F` (here `I_K = 1`). -/
theorem eq_zpow_of_weilDegree {ϕ' : π2.weilGroup} (hϕ' : π2.weilDegree ϕ' = Multiplicative.ofAdd 1)
    (g : π2.weilGroup) : g = ϕ' ^ ν g := by
  have h1 : ν ϕ' = 1 := by rw [← weilDegree_eq, hϕ', toAdd_ofAdd]
  apply Subtype.ext
  rw [Subgroup.coe_zpow, coe_eq_geomFrobenius_zpow g, coe_eq_geomFrobenius_zpow ϕ', weilDegree_eq,
    weilDegree_eq, h1, zpow_one]

/-- `I_K = ker π` is trivial in the model. -/
theorem inertia_eq_one (σ : π2.ker.subgroupOf π2.weilGroup) : σ = 1 := by
  have h := σ.2
  rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker] at h
  exact Subtype.ext (Subtype.ext h)

/-- An additive function on the trivial group `I_K` vanishes. -/
theorem additive_eq_zero {A : Type*} [AddCommGroup A] (χ : π2.ker.subgroupOf π2.weilGroup → A)
    (hχ : ∀ σ τ, χ (σ * τ) = χ σ + χ τ) (σ : π2.ker.subgroupOf π2.weilGroup) : χ σ = 0 := by
  have h : χ 1 = 0 := by
    have h := hχ 1 1
    rw [mul_one] at h
    simpa using h
  rw [inertia_eq_one σ, h]

/-- Every representation of `W_K` is continuous here (`I_K = 1`). -/
theorem isWeilContinuous_of_id {E : Type*} [Field E] {V : Type*} [AddCommGroup V]
    [Module E V] (σ : Representation E π2.weilGroup V) : σ.IsWeilContinuous π2 :=
  ⟨Set.univ, isOpen_univ, trivial, fun g _ hg => by rw [show g = 1 from Subtype.ext hg, map_one]⟩

variable (E : Type) [Field E]

/-- The shift `N(v₀, …, v_r) = (v₁, …, v_r, 0)`. -/
def shiftN (r : ℕ) : Module.End E (Fin (r + 1) → E) where
  toFun v i := if h : (i : ℕ) + 1 < r + 1 then v ⟨i + 1, h⟩ else 0
  map_add' v w := by
    ext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem shiftN_apply (r : ℕ) (v : Fin (r + 1) → E) (i : Fin (r + 1)) :
    shiftN E r v i = if h : (i : ℕ) + 1 < r + 1 then v ⟨i + 1, h⟩ else 0 :=
  rfl

variable {E} in
theorem aroots_smul_one (c : E) :
    (c • 1 : Module.End E E).charpoly.aroots (AlgebraicClosure E) = {algebraMap E _ c} := by
  have h : (c • 1 : Module.End E E) = 0 - (-c) • 1 := by ext; simp
  rw [h, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero, Module.finrank_self, pow_one,
    X_comp, C_neg, ← sub_eq_add_neg, aroots_X_sub_C]

variable [CharZero E]

/-- The character `E(-n)`: `g ↦ 2^{nν(g)}`. -/
noncomputable def tw (n : ℤ) : Representation E π2.weilGroup E where
  toFun g := (((2 : E) ^ ν g) ^ n) • 1
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, toAdd_mul, zpow_add₀ (two_ne_zero : (2 : E) ≠ 0), mul_zpow,
      smul_mul_smul_comm, one_mul]

theorem tw_apply (n : ℤ) (g : π2.weilGroup) (y : E) :
    tw E n g y = ((2 : E) ^ ν g) ^ n * y :=
  rfl

/-- `E(-n) ⊗ (E ⊕ E(-1) ⊕ ⋯ ⊕ E(-r))` on `W_K`: component `i` scaled by `2^{(n+i)ν(g)}`. -/
noncomputable def elemρ (n : ℤ) (r : ℕ) :
    Representation E π2.weilGroup (Fin (r + 1) → E) where
  toFun g := LinearMap.pi fun i => (((2 : E) ^ ν g) ^ (n + ((i : ℕ) : ℤ))) • LinearMap.proj i
  map_one' := LinearMap.ext fun v => funext fun i => by simp
  map_mul' g h := LinearMap.ext fun v => funext fun i => by
    simp only [map_mul, toAdd_mul, zpow_add₀ (two_ne_zero : (2 : E) ≠ 0), mul_zpow,
      Module.End.mul_apply, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul]
    ring

theorem elemρ_apply (n : ℤ) (r : ℕ) (g : π2.weilGroup) (v : Fin (r + 1) → E)
    (i : Fin (r + 1)) : elemρ E n r g v i = ((2 : E) ^ ν g) ^ (n + ((i : ℕ) : ℤ)) * v i :=
  rfl

/-- The shift and the twisted action satisfy `N ρ(g) = 2^{ν(g)} ρ(g) N`. -/
theorem elemρ_N_comp (n : ℤ) (r : ℕ) (g : π2.weilGroup) :
    shiftN E r ∘ₗ elemρ E n r g = ((Fintype.card (ZMod 2) : E) ^
      Multiplicative.toAdd (π2.weilDegree g)) • (elemρ E n r g ∘ₗ shiftN E r) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  by_cases h : (i : ℕ) + 1 < r + 1
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, shiftN_apply,
      elemρ_apply, dif_pos h, smul_eq_mul, weilDegree_eq, ZMod.card]
    try simp only [Nat.cast_ofNat]
    try simp only [Fin.val_mk]
    try push_cast
    rw [show n + (((i : ℕ) : ℤ) + 1) = (n + ((i : ℕ) : ℤ)) + 1 by ring,
      zpow_add_one₀ (zpow_ne_zero _ (two_ne_zero : (2 : E) ≠ 0))]
    ring
  · simp [shiftN_apply, elemρ_apply, h]

/-- The elementary WD representation `E(-n) ⊗ (E ⊕ ⋯ ⊕ E(-r))` with the shift `N`. -/
noncomputable def elem (n : ℤ) (r : ℕ) : WeilDeligneRep π2 E (Fin (r + 1) → E) where
  ρ := elemρ E n r
  finiteDimensional := inferInstance
  isWeilContinuous := isWeilContinuous_of_id _
  N := shiftN E r
  N_comp := elemρ_N_comp E n r

theorem elem_ρ (n : ℤ) (r : ℕ) : (elem E n r).ρ = elemρ E n r := rfl

theorem elem_N (n : ℤ) (r : ℕ) : (elem E n r).N = shiftN E r := rfl

/-- The zero WD representation. -/
noncomputable def zeroWD : WeilDeligneRep π2 E (Fin 0 → E) where
  ρ := 1
  finiteDimensional := inferInstance
  isWeilContinuous := isWeilContinuous_of_id _
  N := 0
  N_comp g := by simp

variable {E}

theorem isWeilNumber_algebraMap {K : Type*} [Field K] [CharZero K] (Q : ℕ) (w : ℤ) (r : ℚ) :
    IsWeilNumber Q w (algebraMap ℚ K r) ↔ ‖algebraMap ℚ ℂ r‖ = (Q : ℝ) ^ ((w : ℝ) / 2) := by
  unfold IsWeilNumber
  rw [minpoly.eq_X_sub_C]
  refine ⟨fun h => h.2 _ (by simp), fun h => ⟨isAlgebraic_algebraMap r, fun β hβ => ?_⟩⟩
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at hβ
  rwa [hβ]

/-- The special representation `sp(2) = ℚ ⊕ ℚ(-1)` with `N e₁ = e₀`, `q = 2`. -/
noncomputable def sp2 : WeilDeligneRep π2 ℚ (Fin 2 → ℚ) := elem ℚ 0 1

/-- `sp(2)` is a WD representation: `ρ = ℚ ⊕ ℚ(-1)` (`g ↦ diag(1, 2^{ν(g)})`) with
`N e₁ = e₀`. Catches the Tate twist with the wrong sign (`N : D → D(1)`, `q^{-ν(g)}`) and a
relation without the `q^{ν(g)}` factor.
Catalogue: nt-def-weil-deligne-representation-3. -/
theorem exists_weilDeligneRep_sp2 :
    ∃ D : WeilDeligneRep π2 ℚ (Fin 2 → ℚ), D.ρ = elemρ ℚ 0 1 ∧ D.N = shiftN ℚ 1 :=
  ⟨⟨elemρ ℚ 0 1, inferInstance, isWeilContinuous_of_id _, shiftN ℚ 1, elemρ_N_comp ℚ 0 1⟩,
    rfl, rfl⟩

/-- `sp(2)`: a WD representation with `N ≠ 0` exists, with `N ρ(g) = q^{ν(g)} ρ(g) N`.
Catches the Tate twist with the wrong sign (`N : D → D(1)`), under which no `N ≠ 0` on `sp(2)`
is compatible with `ρ`.
Catalogue: nt-def-weil-deligne-representation-3. -/
theorem exists_weilDeligneRep_N_ne_zero :
    ∃ D : WeilDeligneRep π2 ℚ (Fin 2 → ℚ), D.N ≠ 0 := by
  refine ⟨elem ℚ 0 1, fun h => ?_⟩
  have := congrFun (LinearMap.congr_fun h fun _ => 1) 0
  simp [elem_N, shiftN_apply] at this

/-- `N = id` with trivial `ρ` is not a WD representation: it would force `1 = q`.
Catches a commutation relation without the `q^{ν(g)}` factor (`N ρ(g) = ρ(g) N`).
Catalogue: nt-def-weil-deligne-representation-3. -/
theorem not_weilDeligneRep_N_one : ¬∃ D : WeilDeligneRep π2 ℚ ℚ, D.ρ = 1 ∧ D.N = 1 := by
  rintro ⟨D, hρ, hN⟩
  have h := LinearMap.congr_fun (D.N_comp ϕ) 1
  rw [hρ, hN, weilDegree_ϕ] at h
  norm_num [ZMod.card] at h

/-- `E(-n)` is pure of weight `2n`. Catches purity tested on the arithmetic Frobenius
(`ν(ϕ) = -1`, eigenvalue `2^{-n}`, weight `-2n`) or a weight normalised as `q^w` instead of
`q^{w/2}`.
Catalogue: nt-def-pure-representation-of-a-given-weight. -/
theorem tw_isWeilPureOfWeight (n : ℤ) : (tw E n).IsWeilPureOfWeight (2 * n) := by
  intro g hg α hα
  have hd : ν g = 1 := by rw [← weilDegree_eq, hg, toAdd_ofAdd]
  have ht : tw E n g = ((2 : E) ^ n) • 1 := by
    simp only [tw, MonoidHom.coe_mk, OneHom.coe_mk, hd, zpow_one]
  rw [ht, aroots_smul_one, Multiset.mem_singleton] at hα
  subst hα
  rw [ZMod.card, ComplementaryLemmas.FontaineOuyang.isWeilNumber_algebraMap_iff]
  exact ComplementaryLemmas.FontaineOuyang.isWeilNumber_zpow two_pos n

/-- The cyclotomic-inverse character `ℚ(-1)` is pure of weight `2` (not `-2`).
Catches the arithmetic-Frobenius convention.
Catalogue: nt-def-pure-representation-of-a-given-weight. -/
theorem tw_one_isWeilPureOfWeight_two : (tw ℚ 1).IsWeilPureOfWeight 2 := by
  simpa using tw_isWeilPureOfWeight (E := ℚ) 1

/-- Non-instance: the trivial character is not pure of weight `1`: `|1| ≠ 2^{1/2}`.
Catches a vacuous purity condition (e.g. quantifying over no Frobenius lift).
Catalogue: nt-def-pure-representation-of-a-given-weight. -/
theorem tw_zero_not_isWeilPureOfWeight_one : ¬(tw ℚ 0).IsWeilPureOfWeight 1 := by
  intro h
  have := (h ϕ weilDegree_ϕ (algebraMap ℚ _ 1) (by
    rw [show tw ℚ 0 ϕ = (1 : ℚ) • 1 by simp [tw], aroots_smul_one]
    exact Multiset.mem_singleton_self _)).isWeilNumber
  rw [ZMod.card, isWeilNumber_algebraMap, map_one, norm_one] at this
  have h2 : (1 : ℝ) < ((2 : ℕ) : ℝ) ^ (((1 : ℤ) : ℝ) / 2) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

/-- A one-dimensional representation is semisimple. -/
theorem tw_semisimple (n : ℤ) : (tw E n).IsSemisimpleRepresentation := by
  refine ⟨fun S => ?_⟩
  rcases Ideal.eq_bot_or_top S.toSubmodule with h | h
  · exact ⟨⊤, by rw [show S = ⊥ from Subrepresentation.ext h]; exact isCompl_bot_top⟩
  · exact ⟨⊥, by rw [show S = ⊤ from Subrepresentation.ext h]; exact isCompl_top_bot⟩

/-- `E(-n) ⊗ (E ⊕ ⋯ ⊕ E(-r))` is elementary and pure of weight `2n + r` (`w = 2n`).
Catches component `i` twisted by `V₀(i)` instead of `V₀(-i)`, or `N` shifting the wrong way.
Catalogue: nt-def-elementary-and-pure-representation-of-the-weil-deligne-group. -/
theorem elem_isElementaryPure (n : ℤ) (r : ℕ) :
    (elem E n r).IsElementaryPure (2 * n) r := by
  refine ⟨E, inferInstance, inferInstance, inferInstance, tw E n, isWeilContinuous_of_id _,
    tw_isWeilPureOfWeight n, tw_semisimple n, LinearEquiv.refl E _, fun g v i => ?_,
    fun v i => rfl⟩
  simp only [LinearEquiv.refl_apply, elem_ρ, elemρ_apply, tw_apply, ZMod.card, smul_eq_mul,
    weilDegree_eq]
  try simp only [Nat.cast_ofNat]
  rw [mul_comm ((i : ℕ) : ℤ), zpow_mul, zpow_add₀ (zpow_ne_zero _ (two_ne_zero : (2 : E) ≠ 0))]
  ring

/-- `sp(2) = ℚ ⊕ ℚ(-1)` is elementary and pure with `w = 0`, `r = 1`.
Catches the twist sign of the components.
Catalogue: nt-def-elementary-and-pure-representation-of-the-weil-deligne-group. -/
theorem sp2_isElementaryPure : (elem ℚ 0 1).IsElementaryPure 0 1 := by
  simpa using elem_isElementaryPure (E := ℚ) 0 1

/-- Non-instance: `sp(2)` is not elementary with `r = 0`: that would force `N = 0`.
Catches a definition that forgets the nilpotent shift `N`.
Catalogue: nt-def-elementary-and-pure-representation-of-the-weil-deligne-group. -/
theorem sp2_not_isElementaryPure_zero (w : ℤ) : ¬(elem ℚ 0 1).IsElementaryPure w 0 := by
  rintro ⟨V₀, _, _, _, σ, -, -, -, e, -, hN⟩
  have h : e ((elem ℚ 0 1).N fun _ => 1) = 0 := funext fun i => by
    rw [hN]
    simp
  rw [LinearEquiv.map_eq_zero_iff] at h
  have := congrFun h 0
  simp [elem_N, shiftN_apply] at this

/-- `E(-n) ⊗ (E ⊕ ⋯ ⊕ E(-r))` is geometric and pure of weight `2n + r`.
Catches the weight of a summand read as `w` (the weight of `V₀`) instead of `w + r`.
Catalogue: nt-def-geometric-representation-of-the-weil-deligne-group-pure-of-a. -/
theorem elem_isGeometricPure (n : ℤ) (r : ℕ) : (elem E n r).IsGeometricPure (2 * n + r) :=
  ⟨1, fun _ => Fin (r + 1) → E, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => elem E n r, fun _ => ⟨2 * n, r, rfl, elem_isElementaryPure n r⟩,
    { toFun := fun v _ => v, invFun := fun f => f 0, left_inv := fun _ => rfl,
      right_inv := fun f => funext fun j => by rw [Subsingleton.elim j 0],
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, fun _ _ _ => rfl,
    fun _ _ => rfl⟩

/-- `sp(2)` is geometric and pure of weight `1` (`w + r = 0 + 1`).
Catches the summand weight read as `w`.
Catalogue: nt-def-geometric-representation-of-the-weil-deligne-group-pure-of-a. -/
theorem sp2_isGeometricPure : (elem ℚ 0 1).IsGeometricPure 1 := by
  simpa using elem_isGeometricPure (E := ℚ) 0 1

/-- Degenerate: the zero WD representation is geometric and pure of every weight (the empty
sum). Catches a definition requiring at least one summand.
Catalogue: nt-def-geometric-representation-of-the-weil-deligne-group-pure-of-a. -/
theorem zero_isGeometricPure (m : ℤ) : (zeroWD E).IsGeometricPure m :=
  ⟨0, fun _ => E, fun _ => inferInstance, fun _ => inferInstance, fun j => j.elim0,
    fun j => j.elim0, LinearEquiv.refl E _, fun _ _ j => j.elim0, fun _ j => j.elim0⟩

omit [CharZero E] in
/-- An eigenvector of `ρ(F)` in `D ≅ ⊕ P_j` with `N = 0` gives one in some `P_j`, where `N = 0`. -/
theorem exists_eigen_of_decomp {V : Type} [AddCommGroup V] [Module E V]
    (D : WeilDeligneRep π2 E V) {n : ℕ} {W : Fin n → Type} [∀ j, AddCommGroup (W j)]
    [∀ j, Module E (W j)] (P : ∀ j, WeilDeligneRep π2 E (W j)) (e : V ≃ₗ[E] ∀ j, W j)
    (hρ : ∀ g v j, e (D.ρ g v) j = (P j).ρ g (e v j)) (hN : ∀ v j, e (D.N v) j = (P j).N (e v j))
    (hN0 : D.N = 0) {v : V} (hv : v ≠ 0) {c : E} (hc : D.ρ ϕ v = c • v) :
    ∃ j, ∃ y : W j, y ≠ 0 ∧ (P j).ρ ϕ y = c • y ∧ (P j).N = 0 := by
  have hev : e v ≠ 0 := (LinearEquiv.map_ne_zero_iff e).2 hv
  obtain ⟨j, hj⟩ : ∃ j, e v j ≠ 0 := by
    by_contra h
    exact hev (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
  refine ⟨j, e v j, hj, ?_, LinearMap.ext fun x => ?_⟩
  · rw [← hρ, hc, LinearEquiv.map_smul, Pi.smul_apply]
  · have h := hN (e.symm (Pi.single j x)) j
    rw [hN0, LinearMap.zero_apply, map_zero, LinearEquiv.apply_symm_apply, Pi.single_eq_same] at h
    exact h.symm

/-- An eigenvector of `ρ(F)`, eigenvalue `c`, in an elementary-and-pure `D` with `N = 0`: then
`r = 0` and `c` is a Weil number of weight `w`. -/
theorem elementary_eigen {V : Type} [AddCommGroup V] [Module E V] (D : WeilDeligneRep π2 E V)
    {w : ℤ} {r : ℕ} (hD : D.IsElementaryPure w r) (hN0 : D.N = 0) {y : V} (hy : y ≠ 0) {c : E}
    (hc : D.ρ ϕ y = c • y) :
    r = 0 ∧ IsWeilNumber (Fintype.card (ZMod 2)) w (algebraMap E (AlgebraicClosure E) c) := by
  obtain ⟨V₀, _, _, _, σ, -, hpure, -, f, hfρ, hfN⟩ := hD
  have hvan : ∀ x (i : ℕ) (h : i + 1 < r + 1), f x ⟨i + 1, h⟩ = 0 := fun x i h => by
    have h' := hfN x ⟨i, by omega⟩
    rw [hN0, LinearMap.zero_apply, map_zero, Pi.zero_apply] at h'
    split_ifs at h' with h''
    · exact h'.symm
    · exact absurd h h''
  have hr : r = 0 := by
    by_contra hr
    have hsub : ∀ u : V₀, u = 0 := fun u => by
      have h := hvan (f.symm (Pi.single ⟨1, by omega⟩ u)) 0 (by omega)
      rwa [LinearEquiv.apply_symm_apply, Pi.single_eq_same] at h
    exact hy (f.injective (funext fun i => (hsub _).trans (hsub _).symm))
  subst hr
  refine ⟨rfl, ?_⟩
  have hf0 : f y 0 ≠ 0 := fun h => hy (f.injective (funext fun i => by
    rw [show i = 0 from Fin.ext (by rw [Fin.val_zero]; have := i.isLt; omega), h, map_zero,
      Pi.zero_apply]))
  have hσ : σ ϕ (f y 0) = c • f y 0 := by
    have h := hfρ ϕ y 0
    rw [hc, LinearEquiv.map_smul, Pi.smul_apply] at h
    simpa using h.symm
  have hroot : (σ ϕ).charpoly.IsRoot c :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).1
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hσ, hf0⟩)
  refine (hpure ϕ weilDegree_ϕ _ ?_).isWeilNumber
  rw [mem_aroots]
  refine ⟨(LinearMap.charpoly_monic _).ne_zero, ?_⟩
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, hroot.eq_zero, map_zero]

/-- A geometric, pure of weight `m` WD representation with `N = 0`: every eigenvalue of `ρ(F)` is a
Weil number of weight `m` (the summands are `V₀` with `r = 0`). -/
theorem isWeilNumber_of_isGeometricPure {V : Type} [AddCommGroup V] [Module E V]
    (D : WeilDeligneRep π2 E V) {m : ℤ} (hD : D.IsGeometricPure m) (hN0 : D.N = 0) {v : V}
    (hv : v ≠ 0) {c : E} (hc : D.ρ ϕ v = c • v) :
    IsWeilNumber (Fintype.card (ZMod 2)) m (algebraMap E (AlgebraicClosure E) c) := by
  obtain ⟨n, W, _, _, P, hP, e, hρ, hN⟩ := hD
  obtain ⟨j, y, hy, hyc, hPN⟩ := exists_eigen_of_decomp D P e hρ hN hN0 hv hc
  obtain ⟨w, r, hwr, hE⟩ := hP j
  obtain ⟨rfl, hW⟩ := elementary_eigen (P j) hE hPN hy hyc
  rw [Nat.cast_zero, add_zero] at hwr
  rwa [← hwr]

variable (E) in
/-- `D` with its monodromy replaced by `0`. -/
noncomputable def withZeroN {V : Type} [AddCommGroup V] [Module E V] (D : WeilDeligneRep π2 E V) :
    WeilDeligneRep π2 E V :=
  { D with N := 0, N_comp := fun g => by simp }

variable (E) in
/-- `E(-n)` with `N = 0`, weight filtration `0` below `a` and everything from `a` on. -/
noncomputable def jumpAt (n a : ℤ) : WeightedWeilDeligneRep π2 E (Fin 1 → E) :=
  { elem E n 0 with
    W := fun m => if m < a then ⊥ else ⊤
    monotone_W := fun b c hbc => by
      show (if b < a then ⊥ else ⊤ : Submodule E (Fin 1 → E)) ≤ if c < a then ⊥ else ⊤
      by_cases h1 : b < a
      · rw [if_pos h1]; exact bot_le
      · rw [if_neg h1, if_neg fun h2 => h1 (lt_of_le_of_lt hbc h2)]
    ρ_mem := fun m g {x} hx => by
      by_cases h : m < a
      · simp_all
      · show _ ∈ (if m < a then ⊥ else ⊤ : Submodule E (Fin 1 → E))
        rw [if_neg h]
        exact Submodule.mem_top
    N_mem := fun m {x} hx => by
      by_cases h : m < a
      · simp_all
      · show _ ∈ (if m < a then ⊥ else ⊤ : Submodule E (Fin 1 → E))
        rw [if_neg h]
        exact Submodule.mem_top
    exists_eq_top := ⟨a, if_neg (lt_irrefl _)⟩
    exists_eq_bot := ⟨a - 1, if_pos (by omega)⟩ }

theorem jumpAt_W (n a m : ℤ) :
    (jumpAt E n a).W m = if m < a then ⊥ else ⊤ :=
  rfl

/-- `ℚ(-1)` with its weight filtration (`W_1 = 0`, `W_2 = ℚ(-1)`). -/
noncomputable def qMinusOne : WeightedWeilDeligneRep π2 ℚ (Fin 1 → ℚ) := jumpAt ℚ 1 2

/-- Non-instance: a weight filtration is separated, it cannot be `D` in every degree.
Catches a dropped `W_m = 0 for m ≪ 0`.
Catalogue: nt-def-weighted-representation-of-the-weil-deligne-group. -/
theorem weighted_not_forall_eq_top (D : WeightedWeilDeligneRep π2 ℚ (Fin 2 → ℚ)) :
    ¬∀ m, D.W m = ⊤ := by
  intro h
  obtain ⟨m, hm⟩ := D.exists_eq_bot
  exact top_ne_bot ((h m).symm.trans hm)

/-- Non-instance: the filtration steps are sub-WD-representations: on `sp(2)`, the
`W_K`-stable line `ker v₀` (spanned by `e₁`, with `N e₁ = e₀`) is not a filtration step.
Catches a filtration only required stable under `W_K`, not under `N`.
Catalogue: nt-def-weighted-representation-of-the-weil-deligne-group. -/
theorem weighted_W_ne_ker (D : WeightedWeilDeligneRep π2 ℚ (Fin 2 → ℚ))
    (hN : D.N = shiftN ℚ 1) (m : ℤ) : D.W m ≠ LinearMap.ker (LinearMap.proj 0) := by
  intro h
  have := D.N_mem m (x := fun i : Fin 2 => ((i : ℕ) : ℚ)) (by rw [h]; simp)
  rw [h, hN] at this
  simp [shiftN_apply] at this

/-- The identity morphism of `ℚ(-1)` in `Rep^w_ℚ(WD_K)`. -/
noncomputable def qMinusOneHomSelf : qMinusOne.Hom qMinusOne where
  f := LinearMap.id
  comm_ρ _ := rfl
  comm_N := rfl
  map_W m := by rw [Submodule.map_id]

/-- `sp(2)` with its monodromy weight filtration: `W_m = 0` for `m < 0`, `W_0 = W_1 = ℚ e₀ = ker N`,
`W_m = sp(2)` for `m ≥ 2` (so `gr_0 = ℚ`, `gr_2 = ℚ(-1)`). -/
noncomputable def sp2Weighted : WeightedWeilDeligneRep π2 ℚ (Fin 2 → ℚ) :=
  { elem ℚ 0 1 with
    W := fun m => if m < 0 then ⊥ else if m < 2 then LinearMap.ker (LinearMap.proj 1) else ⊤
    monotone_W := fun b c hbc => by
      show (if b < 0 then ⊥ else if b < 2 then LinearMap.ker (LinearMap.proj 1) else ⊤ :
        Submodule ℚ (Fin 2 → ℚ)) ≤
          if c < 0 then ⊥ else if c < 2 then LinearMap.ker (LinearMap.proj 1) else ⊤
      by_cases h1 : b < 0
      · rw [if_pos h1]; exact bot_le
      rw [if_neg h1, if_neg (by omega : ¬c < 0)]
      by_cases h2 : c < 2
      · rw [if_pos (by omega : b < 2), if_pos h2]
      · rw [if_neg h2]; exact le_top
    ρ_mem := fun m g {x} hx => by
      show _ ∈ (if m < 0 then ⊥ else if m < 2 then LinearMap.ker (LinearMap.proj 1) else ⊤ :
        Submodule ℚ (Fin 2 → ℚ))
      change x ∈ (if m < 0 then ⊥ else if m < 2 then LinearMap.ker (LinearMap.proj 1) else ⊤ :
        Submodule ℚ (Fin 2 → ℚ)) at hx
      split_ifs at hx ⊢ with h1 h2
      · rw [Submodule.mem_bot] at hx ⊢
        rw [hx, map_zero]
      · rw [LinearMap.mem_ker, LinearMap.proj_apply] at hx ⊢
        change elemρ ℚ 0 1 g x 1 = 0
        rw [elemρ_apply, hx, mul_zero]
      · exact Submodule.mem_top
    N_mem := fun m {x} hx => by
      show _ ∈ (if m < 0 then ⊥ else if m < 2 then LinearMap.ker (LinearMap.proj 1) else ⊤ :
        Submodule ℚ (Fin 2 → ℚ))
      change x ∈ (if m < 0 then ⊥ else if m < 2 then LinearMap.ker (LinearMap.proj 1) else ⊤ :
        Submodule ℚ (Fin 2 → ℚ)) at hx
      split_ifs at hx ⊢ with h1 h2
      · rw [Submodule.mem_bot] at hx ⊢
        rw [hx, map_zero]
      · rw [LinearMap.mem_ker, LinearMap.proj_apply]
        change shiftN ℚ 1 x 1 = 0
        simp [shiftN_apply]
      · exact Submodule.mem_top
    exists_eq_top := ⟨2, by simp⟩
    exists_eq_bot := ⟨-1, by simp⟩ }

theorem sp2Weighted_W (m : ℤ) : sp2Weighted.W m =
    if m < 0 then ⊥ else if m < 2 then LinearMap.ker (LinearMap.proj 1) else ⊤ :=
  rfl

/-- The inclusion `ℚ ↪ sp(2)`, `1 ↦ e₀`, of the trivial line (weight filtration jumping at `0`)
onto `ker N = W_0 sp(2)`: a nonzero, injective morphism of `Rep^w_ℚ(WD_K)` between two
different objects, compatible with `ρ`, with `N` and with the weight filtrations. -/
noncomputable def kerNInclSp2 : (jumpAt ℚ 0 0).Hom sp2Weighted where
  f := LinearMap.single ℚ (fun _ : Fin 2 => ℚ) 0 ∘ₗ LinearMap.proj 0
  comm_ρ g := LinearMap.ext fun v => funext fun i => by
    change Pi.single (M := fun _ : Fin 2 => ℚ) 0 (elemρ ℚ 0 0 g v 0) i =
      elemρ ℚ 0 1 g (Pi.single (M := fun _ : Fin 2 => ℚ) 0 (v 0)) i
    rw [elemρ_apply, elemρ_apply]
    fin_cases i <;> simp
  comm_N := LinearMap.ext fun v => funext fun i => by
    change Pi.single (M := fun _ : Fin 2 => ℚ) 0 (shiftN ℚ 0 v 0) i =
      shiftN ℚ 1 (Pi.single (M := fun _ : Fin 2 => ℚ) 0 (v 0)) i
    fin_cases i <;> simp [shiftN_apply]
  map_W m := by
    rw [jumpAt_W, sp2Weighted_W]
    by_cases h1 : m < 0
    · rw [if_pos h1, Submodule.map_bot, if_pos h1]
    rw [if_neg h1, if_neg h1]
    by_cases h2 : m < 2
    · rw [if_pos h2]
      rintro _ ⟨v, -, rfl⟩
      simp
    · rw [if_neg h2]; exact le_top

/-- Characterisation: the identity of `ℚ(-1)` is a morphism from the filtration jumping at `3`
to the one jumping at `2` (`W_m` of the first lies in `W_m` of the second). Catches the
filtration condition reversed (`W'_m ≤ f(W_m)`).
Catalogue: nt-def-weighted-representation-of-the-weil-deligne-group. -/
theorem exists_hom_id_jumpAt : ∃ f : (jumpAt ℚ 1 3).Hom (jumpAt ℚ 1 2), f.f = LinearMap.id := by
  refine ⟨⟨LinearMap.id, fun _ => rfl, rfl, fun m => ?_⟩, rfl⟩
  rw [Submodule.map_id, jumpAt_W, jumpAt_W]
  by_cases h : m < 3
  · rw [if_pos h]; exact bot_le
  · rw [if_neg h, if_neg (by omega)]

/-- Non-instance: the identity of `ℚ(-1)` is not a morphism from the filtration jumping at `2`
to the one jumping at `3` (`W_2 = ℚ(-1)` would map into `W'_2 = 0`). Catches morphisms that
need not respect the filtration.
Catalogue: nt-def-weighted-representation-of-the-weil-deligne-group. -/
theorem not_exists_hom_id_jumpAt :
    ¬∃ f : (jumpAt ℚ 1 2).Hom (jumpAt ℚ 1 3), f.f = LinearMap.id := by
  rintro ⟨f, hf⟩
  have h := f.map_W 2
  rw [hf, Submodule.map_id, jumpAt_W, jumpAt_W, if_neg (lt_irrefl _), if_pos (by norm_num),
    top_le_iff] at h
  exact bot_ne_top h

/-- `E(-n)` with weight filtration jumping at `2n` is geometric weighted:
`gr_{2n} = E(-n)` is pure of weight `2n`, and the other graded pieces are `0`.
Catches `gr_m` asked to be pure of weight `-m` (or of a fixed weight).
Catalogue: nt-def-geometric-weighted-representation-of-the-weil-deligne-group. -/
theorem jumpAt_isGeometric (n : ℤ) : (jumpAt E n (2 * n)).IsGeometric := by
  intro m
  by_cases hm : m = 2 * n
  · subst hm
    have hW0 : (jumpAt E n (2 * n)).W (2 * n) = ⊤ := if_neg (lt_irrefl _)
    have hW1 : (jumpAt E n (2 * n)).W (2 * n - 1) = ⊥ := if_pos (by omega)
    refine ⟨Fin 1 → E, inferInstance, inferInstance, elem E n 0,
      ((jumpAt E n (2 * n)).W (2 * n)).subtype,
      fun y => ⟨⟨y, by rw [hW0]; exact Submodule.mem_top⟩, rfl⟩, ?_, fun _ _ => rfl,
      fun _ => rfl, by simpa using elem_isGeometricPure (E := E) n 0⟩
    rw [Submodule.ker_subtype, hW1, Submodule.comap_bot, Submodule.ker_subtype]
  · refine ⟨Fin 0 → E, inferInstance, inferInstance, zeroWD E, 0,
      fun y => ⟨0, Subsingleton.elim _ _⟩, ?_, fun _ _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _,
      zero_isGeometricPure m⟩
    rw [LinearMap.ker_zero, eq_comm, Submodule.comap_subtype_eq_top]
    by_cases h : m < 2 * n
    · rw [show (jumpAt E n (2 * n)).W m = ⊥ from if_pos h]
      exact bot_le
    · have h' : ¬(m - 1 < 2 * n) := by omega
      rw [show (jumpAt E n (2 * n)).W (m - 1) = ⊤ from if_neg h']
      exact le_top

/-- `ℚ(-1)` with its weight filtration (jumping at `2`) is geometric weighted.
Catches the weight sign of the graded pieces.
Catalogue: nt-def-geometric-weighted-representation-of-the-weil-deligne-group. -/
theorem qMinusOne_isGeometric : qMinusOne.IsGeometric := jumpAt_isGeometric (E := ℚ) 1

/-- Non-instance: `ℚ(-1)` with its weight filtration jumping at `3` is not geometric weighted:
`gr_3 = ℚ(-1)` has weight `2`, not `3`. Catches a geometric condition that ignores the weight of
the graded pieces, or one that every weighted representation satisfies.
Catalogue: nt-def-geometric-weighted-representation-of-the-weil-deligne-group. -/
theorem jumpAt_three_not_isGeometric : ¬(jumpAt ℚ 1 3).IsGeometric := by
  intro h
  obtain ⟨Vm, _, _, Gm, p, hsurj, hker, hρ, hN, hG⟩ := h 3
  have hW3 : (jumpAt ℚ 1 3).W 3 = ⊤ := by rw [jumpAt_W, if_neg (lt_irrefl _)]
  have hW2 : (jumpAt ℚ 1 3).W (3 - 1) = ⊥ := by rw [jumpAt_W, if_pos (by norm_num)]
  let x : (jumpAt ℚ 1 3).W 3 := ⟨fun _ => 1, by rw [hW3]; exact Submodule.mem_top⟩
  have hx : p x ≠ 0 := by
    intro h0
    have hmem : x ∈ LinearMap.ker p := h0
    rw [hker, hW2, Submodule.comap_bot, Submodule.ker_subtype, Submodule.mem_bot] at hmem
    have h1 := congrArg (fun z : (jumpAt ℚ 1 3).W 3 => (z : Fin 1 → ℚ) 0) hmem
    simp [x] at h1
  have hGN : Gm.N = 0 := LinearMap.ext fun y => by
    obtain ⟨z, rfl⟩ := hsurj y
    rw [← hN, LinearMap.zero_apply]
    convert map_zero p
    funext i
    show shiftN ℚ 0 z.1 i = (0 : Fin 1 → ℚ) i
    rw [shiftN_apply, dif_neg (by have := i.isLt; omega)]
    rfl
  have hc : Gm.ρ ϕ (p x) = (2 : ℚ) • p x := by
    rw [← hρ, ← map_smul]
    congr 1
    apply Subtype.ext
    funext i
    show elemρ ℚ 1 0 ϕ (fun _ => 1) i = (2 : ℚ) * 1
    rw [elemρ_apply, deg_ϕ, show ((i : ℕ) : ℤ) = 0 by have := i.isLt; omega]
    norm_num
  have h2 := (isWeilNumber_algebraMap (K := AlgebraicClosure ℚ) 2 3 2).1 (by
    convert isWeilNumber_of_isGeometricPure Gm hG hGN hx hc using 1 <;> simp)
  have h3 : ((2 : ℕ) : ℝ) ^ (1 : ℝ) < ((2 : ℕ) : ℝ) ^ (((3 : ℤ) : ℝ) / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  rw [Real.rpow_one, ← h2] at h3
  norm_num at h3

/-- `ℓ = 3 ≠ 2 = p`. -/
theorem ell_ne_char : ((3 : ℕ) : ZMod 2) ≠ 0 := by decide

/-- `exp(0 · N) = 1` as the finite sum `∑_{i < d} (0 · N)ⁱ/i!`, `d > 0`. -/
theorem expSum_zero {V : Type} [AddCommGroup V] [Module ℚ_[3] V] (N : Module.End ℚ_[3] V)
    {d : ℕ} (hd : 0 < d) :
    ∑ i ∈ Finset.range d, ((0 : ℚ_[3]) ^ i / (i.factorial : ℚ_[3])) • N ^ i = 1 := by
  rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [zero_pow hi, zero_div, zero_smul])
    (fun h => absurd (Finset.mem_range.2 hd) h)]
  simp

/-- In the model (`I_K = 1`, so `t₀ = 0`), `D` is a `D_ℓ(ρ)` exactly when `D.ρ = ρ` on `W_K`, with
`N` free. -/
theorem isWeilDeligneOf_iff {V : Type} [AddCommGroup V] [Module ℚ_[3] V]
    [FiniteDimensional ℚ_[3] V] (ρ : Representation ℚ_[3] G2 V) (D : WeilDeligneRep π2 ℚ_[3] V) :
    ρ.IsWeilDeligneOf D ↔ ∀ g : π2.weilGroup, ρ g = D.ρ g := by
  rcases (Module.finrank ℚ_[3] V).eq_zero_or_pos with h0 | hpos
  · have : Subsingleton V := Module.finrank_zero_iff.1 h0
    have hsub : ∀ f f' : Module.End ℚ_[3] V, f = f' := fun f f' =>
      LinearMap.ext fun _ => Subsingleton.elim _ _
    exact ⟨fun _ g => hsub _ _, fun _ => ⟨ϕ, fun _ => 0, weilDegree_ϕ, continuous_const,
      fun _ _ => by simp, fun χ _ hχ => ⟨0, fun σ => by rw [additive_eq_zero χ hχ, zero_mul]⟩,
      fun _ _ => hsub _ _⟩⟩
  constructor
  · rintro ⟨ϕ', t₀, hϕ', -, hadd, -, hrel⟩ g
    have h := hrel (ν g) 1
    rw [additive_eq_zero t₀ hadd, expSum_zero _ hpos, mul_one, OneMemClass.coe_one, mul_one,
      ← eq_zpow_of_weilDegree hϕ' g] at h
    exact h
  · intro h
    refine ⟨ϕ, fun _ => 0, weilDegree_ϕ, continuous_const, fun _ _ => by simp,
      fun χ _ hχ => ⟨0, fun σ => by rw [additive_eq_zero χ hχ, zero_mul]⟩, fun n σ => ?_⟩
    beta_reduce
    rw [expSum_zero _ hpos, mul_one, h]

/-- A WD representation is determined by `ρ` and `N`. -/
theorem wd_eq {V : Type} [AddCommGroup V] [Module ℚ_[3] V] {D D' : WeilDeligneRep π2 ℚ_[3] V}
    (hρ : D.ρ = D'.ρ) (hN : D.N = D'.N) : D = D' := by
  cases D
  cases D'
  cases hρ
  cases hN
  rfl

/-- The trivial `ℚ₃`-line is pure geometric of weight `0`: its only `D_ℓ` is `(1, 0)`.
Catches `exp(tN)` truncated too early (the empty sum `0` in dimension one).
Catalogue: nt-def-pure-geometric-adic-representation-of-g-k-of-weight-m. -/
theorem trivial_isPureGeometricLAdic :
    (1 : Representation ℚ_[3] G2 (Fin 1 → ℚ_[3])).IsPureGeometricLAdic (π := π2) ell_ne_char 0 := by
  have h1 : ∀ g : π2.weilGroup, (1 : Representation ℚ_[3] G2 (Fin 1 → ℚ_[3])) g =
      (elem ℚ_[3] 0 0).ρ g := fun g => LinearMap.ext fun v => funext fun i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [elem_ρ, elemρ_apply]
  refine ⟨fun x => by
      let _ : TopologicalSpace (Fin 1 → ℚ_[3]) := moduleTopology ℚ_[3] _
      simp only [MonoidHom.one_apply, Module.End.one_apply]
      exact continuous_const,
    ⟨elem ℚ_[3] 0 0, (isWeilDeligneOf_iff _ _).2 h1⟩, fun D hD => ?_⟩
  have hρ := (isWeilDeligneOf_iff _ _).1 hD
  have hN0 : D.N = (elem ℚ_[3] 0 0).N := LinearMap.ext fun v => by
    have h := LinearMap.congr_fun (D.N_comp ϕ) v
    rw [← hρ ϕ, weilDegree_ϕ] at h
    simp only [LinearMap.comp_apply, MonoidHom.one_apply, Module.End.one_apply,
      LinearMap.smul_apply, ZMod.card, toAdd_ofAdd, zpow_one, Nat.cast_ofNat] at h
    have h2 : (2 - 1 : ℚ_[3]) • D.N v = 0 := by
      rw [sub_smul, one_smul, ← h]
      norm_num
    rw [show (2 - 1 : ℚ_[3]) = 1 by norm_num, one_smul] at h2
    rw [h2]
    funext i
    rw [elem_N, shiftN_apply, dif_neg (by have := i.isLt; omega), Pi.zero_apply]
  rw [wd_eq (MonoidHom.ext fun g => (hρ g).symm.trans (h1 g)) hN0]
  simpa using elem_isGeometricPure (E := ℚ_[3]) 0 0

/-- Degenerate: the zero `ℚ₃`-representation is pure geometric of every weight.
Catches a definition that excludes the zero representation.
Catalogue: nt-def-pure-geometric-adic-representation-of-g-k-of-weight-m. -/
theorem zero_isPureGeometricLAdic (m : ℤ) :
    (1 : Representation ℚ_[3] G2 (Fin 0 → ℚ_[3])).IsPureGeometricLAdic (π := π2) ell_ne_char m := by
  have hsub : ∀ f f' : Module.End ℚ_[3] (Fin 0 → ℚ_[3]), f = f' := fun f f' =>
    LinearMap.ext fun _ => Subsingleton.elim _ _
  refine ⟨fun x => by
      let _ : TopologicalSpace (Fin 0 → ℚ_[3]) := moduleTopology ℚ_[3] _
      simp only [MonoidHom.one_apply, Module.End.one_apply]
      exact continuous_const,
    ⟨zeroWD ℚ_[3], (isWeilDeligneOf_iff _ _).2 fun _ => hsub _ _⟩, fun D _ => ?_⟩
  rw [wd_eq (D := D) (D' := zeroWD ℚ_[3]) (MonoidHom.ext fun _ => hsub _ _) (hsub _ _)]
  exact zero_isGeometricPure m

/-- Non-instance: an ℓ-adic `ρ` with `ρ|_{W_K} = ℚ₃ ⊕ ℚ₃(-1)` (weights `0` and `2`) is not pure
geometric of weight `1`. Here `t_ℓ = 0` (`I_K = 1`), so `D_ℓ(ρ) = (ρ, 0)`, which is mixed; the
`sp(2)` monodromy is not the one `ρ` determines. Catches a free `t` (with `t(g) = 2^{ν(g)} - 1`,
`ρ` would pass via `sp(2)`) and an `N` that is not pinned by `ρ`.
Catalogue: nt-def-pure-geometric-adic-representation-of-g-k-of-weight-m. -/
theorem not_isPureGeometricLAdic_one_of_mixed (ρ : Representation ℚ_[3] G2 (Fin 2 → ℚ_[3]))
    (hρ : ∀ g : π2.weilGroup, ρ g = elemρ ℚ_[3] 0 1 g) :
    ¬ρ.IsPureGeometricLAdic (π := π2) ell_ne_char 1 := by
  rintro ⟨-, -, hall⟩
  have hD : ρ.IsWeilDeligneOf (withZeroN ℚ_[3] (elem ℚ_[3] 0 1)) := (isWeilDeligneOf_iff _ _).2 hρ
  have hc : (withZeroN ℚ_[3] (elem ℚ_[3] 0 1)).ρ ϕ (Pi.single 0 1) =
      (1 : ℚ_[3]) • Pi.single 0 1 := by
    rw [one_smul]
    funext i
    show elemρ ℚ_[3] 0 1 ϕ _ i = _
    rw [elemρ_apply, deg_ϕ]
    fin_cases i <;> simp
  have h := (isWeilNumber_algebraMap (K := AlgebraicClosure ℚ_[3]) 2 1 1).1 (by
    convert isWeilNumber_of_isGeometricPure _ (hall _ hD) rfl
      (Pi.single_ne_zero_iff.2 one_ne_zero) hc using 1 <;> simp)
  rw [map_one, norm_one] at h
  have h2 : (1 : ℝ) < ((2 : ℕ) : ℝ) ^ (((1 : ℤ) : ℝ) / 2) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

/-- Characterisation: a pure geometric ℓ-adic representation of weight `m` is geometric (one
summand, of weight `m`). Catches a geometric notion stricter than the pure one (e.g. asking for
summands of several weights, or dropping the empty-or-single-summand case).
Catalogue: nt-def-geometric-galois-representation-2. -/
theorem isGeometricLAdic_of_isPureGeometricLAdic {V : Type} [AddCommGroup V] [Module ℚ_[3] V]
    {ρ : Representation ℚ_[3] G2 V} {m : ℤ} (h : ρ.IsPureGeometricLAdic (π := π2) ell_ne_char m) :
    ρ.IsGeometricLAdic (π := π2) ell_ne_char :=
  ⟨h.1, h.2.1, fun D hD => ⟨1, fun _ => V, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => D, fun _ => ⟨m, h.2.2 D hD⟩,
    { toFun := fun v _ => v, invFun := fun f => f 0, left_inv := fun _ => rfl,
      right_inv := fun f => funext fun j => by rw [Subsingleton.elim j 0],
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, fun _ _ _ => rfl,
    fun _ _ => rfl⟩⟩

/-- The trivial `ℚ₃`-line is a geometric ℓ-adic representation.
Catches a geometric notion that excludes the unramified weight-`0` line.
Catalogue: nt-def-geometric-galois-representation-2. -/
theorem trivial_isGeometricLAdic :
    (1 : Representation ℚ_[3] G2 (Fin 1 → ℚ_[3])).IsGeometricLAdic (π := π2) ell_ne_char :=
  isGeometricLAdic_of_isPureGeometricLAdic trivial_isPureGeometricLAdic

/-- The character `g ↦ c^{ν(g)}` of `W_K`. -/
noncomputable def chr (c : E) (hc : c ≠ 0) : Representation E π2.weilGroup E where
  toFun g := (c ^ ν g) • 1
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, toAdd_mul, zpow_add₀ hc, smul_mul_smul_comm, one_mul]

/-- The character `g ↦ c^{ν(g)}` is pure of weight `w` exactly when `c`, its value at the geometric
Frobenius, is a Weil number of weight `w` relative to the field with two elements.
Catalogue: nt-def-pure-representation-of-a-given-weight. -/
theorem chr_isWeilPureOfWeight_iff (c : E) (hc : c ≠ 0) (w : ℤ) :
    (chr c hc).IsWeilPureOfWeight w ↔ ComplementaryLemmas.FontaineOuyang.IsWeilNumber 2 w c := by
  have hroots (g : π2.weilGroup) (hg : π2.weilDegree g = Multiplicative.ofAdd 1) :
      (chr c hc g).charpoly.aroots (AlgebraicClosure E) = {algebraMap E _ c} := by
    have hd : ν g = 1 := by rw [← weilDegree_eq, hg, toAdd_ofAdd]
    rw [show chr c hc g = c • 1 by simp only [chr, MonoidHom.coe_mk, OneHom.coe_mk, hd, zpow_one],
      aroots_smul_one]
  constructor
  · intro h
    have := h ϕ weilDegree_ϕ (algebraMap E _ c) (by
      rw [hroots ϕ weilDegree_ϕ]; exact Multiset.mem_singleton_self _)
    rwa [ZMod.card, ComplementaryLemmas.FontaineOuyang.isWeilNumber_algebraMap_iff] at this
  · intro h g hg α hα
    rw [hroots g hg, Multiset.mem_singleton] at hα
    rwa [hα, ZMod.card, ComplementaryLemmas.FontaineOuyang.isWeilNumber_algebraMap_iff]

/-- Non-instance: the unramified character with value `(3 + 4 i) / 5` at the geometric Frobenius is
not pure of weight `0`. All conjugates of this number have absolute value `1`, but no multiple by a
power of `q = 2` is an algebraic integer.
Catalogue: nt-def-pure-representation-of-a-given-weight. -/
theorem chr_threeFourFifths_not_isWeilPureOfWeight :
    ¬(chr ComplementaryLemmas.FontaineOuyang.threeFourFifths
      ComplementaryLemmas.FontaineOuyang.threeFourFifths_ne_zero).IsWeilPureOfWeight 0 := fun h =>
  ComplementaryLemmas.FontaineOuyang.not_isWeilNumber_threeFourFifths 0
    ((chr_isWeilPureOfWeight_iff _ _ 0).1 h)

/-- Non-instance: an ℓ-adic character `ρ` with `ρ(F) = 5` (`5 ∈ ℤ₃^×`) is not geometric: `5` is
not a Weil number of any weight for `q = 2` (`25 ≠ 2^m`). Catches a geometric notion that drops
the purity of the summands (every `D` would be a sum of arbitrary WD representations).
Catalogue: nt-def-geometric-galois-representation-2. -/
theorem not_isGeometricLAdic_five (ρ : Representation ℚ_[3] G2 ℚ_[3])
    (hρ : ∀ g : π2.weilGroup, ρ g = ((5 : ℚ_[3]) ^ ν g) • 1) :
    ¬ρ.IsGeometricLAdic (π := π2) ell_ne_char := by
  rintro ⟨-, -, hall⟩
  let D : WeilDeligneRep π2 ℚ_[3] ℚ_[3] :=
    ⟨chr (5 : ℚ_[3]) (by norm_num), inferInstance, isWeilContinuous_of_id _, 0, fun g => by simp⟩
  have hD : ρ.IsWeilDeligneOf D := (isWeilDeligneOf_iff _ _).2 hρ
  obtain ⟨n, W, _, _, P, hP, e, hρe, hNe⟩ := hall D hD
  have hc : D.ρ ϕ (1 : ℚ_[3]) = (5 : ℚ_[3]) • (1 : ℚ_[3]) := by
    show ((5 : ℚ_[3]) ^ ν ϕ) • (1 : Module.End ℚ_[3] ℚ_[3]) 1 = _
    rw [deg_ϕ, zpow_one, Module.End.one_apply]
  obtain ⟨j, y, hy, hyc, hPN⟩ := exists_eigen_of_decomp D P e hρe hNe rfl one_ne_zero hc
  obtain ⟨m, hm⟩ := hP j
  have h := (isWeilNumber_algebraMap (K := AlgebraicClosure ℚ_[3]) 2 m 5).1 (by
    convert isWeilNumber_of_isGeometricPure (P j) hm hPN hy hyc using 1
    · simp
    · exact (map_ofNat (algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3])) 5).symm)
  have h5 : (5 : ℝ) = (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
    rw [← h]
    simp
  have h25 : (2 : ℝ) ^ m = 25 := by
    rw [← Real.rpow_intCast, show (m : ℝ) = (m : ℝ) / 2 * 2 by ring, Real.rpow_mul (by norm_num),
      ← h5]
    norm_num
  rcases le_or_gt m 4 with hm4 | hm4
  · have h16 : (2 : ℝ) ^ m ≤ 2 ^ (4 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hm4
    norm_num at h16
    linarith
  · have h32 : (2 : ℝ) ^ (5 : ℤ) ≤ 2 ^ m := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at h32
    linarith

theorem tensor_subsingleton {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Subsingleton N] : Subsingleton (M ⊗[R] N) :=
  ⟨fun x y => by
    have h : ∀ z : M ⊗[R] N, z = 0 := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul m n => rw [Subsingleton.elim n 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [h x, h y]⟩

section Global

variable {Ks : Type} [Field Ks] [Algebra ℚ Ks] [IsSepClosure ℚ Ks] {ℓ : ℕ} [Fact ℓ.Prime]
  {Kℓs : Type} [NormedField Kℓs] [Algebra ℚ_[ℓ] Kℓs] [IsSepClosure ℚ_[ℓ] Kℓs] [Algebra ℚ Kℓs]
  [IsScalarTower ℚ ℚ_[ℓ] Kℓs] (ι : Ks →ₐ[ℚ] Kℓs) {Bcris BdR : Type} [CommRing Bcris] [Field BdR]
  [Algebra ℚ_[ℓ] Bcris] [Algebra ℚ_[ℓ] BdR] [Algebra Bcris BdR] [Algebra Kℓs BdR]
  [IsScalarTower ℚ_[ℓ] Bcris BdR]
  (P : PAdicHodge.PeriodData ℓ ℚ_[ℓ] ℚ_[ℓ] Kℓs (Field.absoluteGaloisGroupOf ℚ_[ℓ] Kℓs) Bcris BdR)

/-- Degenerate: the zero representation of `G_ℚ` is geometric.
Catches a definition that excludes the zero representation.
Catalogue: nt-def-geometric-galois-representation. -/
theorem zero_isFontaineMazurGeometric : Representation.IsFontaineMazurGeometric ι P
    (1 : Representation ℚ_[ℓ] (Field.absoluteGaloisGroupOf ℚ Ks) (Fin 0 → ℚ_[ℓ])) := by
  refine ⟨fun x => by
      let _ : TopologicalSpace (Fin 0 → ℚ_[ℓ]) := moduleTopology ℚ_[ℓ] _
      simp only [MonoidHom.one_apply, Module.End.one_apply]
      exact continuous_const,
    by simp, ?_⟩
  have : Subsingleton (BdR ⊗[ℚ_[ℓ]] (Fin 0 → ℚ_[ℓ])) := tensor_subsingleton
  unfold PAdicHodge.IsAdmissible
  exact ⟨fun x y _ => @Subsingleton.elim _ tensor_subsingleton x y,
    fun y => ⟨0, Subsingleton.elim _ _⟩⟩

/-- The trivial character `ℚ_ℓ` of `G_ℚ` is geometric (unramified everywhere and de Rham,
`D_dR = B_dR^{G_{ℚ_ℓ}} = ℚ_ℓ`), for period data with `B_dR^{G_{ℚ_ℓ}} = ℚ_ℓ` (`hP`, as for the
source's `B_dR`). Catches a de Rham clause tensoring over the wrong ring, or one that excludes
a nonzero representation.
Catalogue: nt-def-geometric-galois-representation. -/
theorem one_isFontaineMazurGeometric
    (hP : ∀ b : BdR, (∀ g, P.actDR g b = b) → b ∈ Set.range (algebraMap ℚ_[ℓ] BdR)) :
    Representation.IsFontaineMazurGeometric ι P
      (1 : Representation ℚ_[ℓ] (Field.absoluteGaloisGroupOf ℚ Ks) ℚ_[ℓ]) := by
  refine ⟨fun x => by
      let _ : TopologicalSpace ℚ_[ℓ] := moduleTopology ℚ_[ℓ] _
      simp only [MonoidHom.one_apply, Module.End.one_apply]
      exact continuous_const,
    Set.finite_empty.subset fun p ⟨_, _, _, _, _, hσ⟩ => hσ rfl, ?_⟩
  set D := PAdicHodge.PeriodData.invariants ℓ (P.actDRAlgHom ℓ)
    ((1 : Representation ℚ_[ℓ] (Field.absoluteGaloisGroupOf ℚ Ks) ℚ_[ℓ]).comp
      (Field.localToGlobalGalois ℚ_[ℓ] ι)) with hDdef
  unfold PAdicHodge.IsAdmissible
  rw [← hDdef]
  have hu : (1 : BdR) ⊗ₜ[ℚ_[ℓ]] (1 : ℚ_[ℓ]) ∈ D := by
    rw [hDdef, PAdicHodge.PeriodData.invariants, Submodule.mem_iInf]
    intro g
    rw [LinearMap.mem_eqLocus, AlgebraTensorModule.map_tmul]
    simp
  have hspan : ∀ d : D, ∃ a : ℚ_[ℓ], d = a • ⟨_, hu⟩ := by
    rintro ⟨x, hx⟩
    have hxb : x = TensorProduct.rid ℚ_[ℓ] BdR x ⊗ₜ 1 := by
      rw [← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]
    have hinv : ∀ g, P.actDR g (TensorProduct.rid ℚ_[ℓ] BdR x) = TensorProduct.rid ℚ_[ℓ] BdR x :=
      fun g => by
        have h := (Submodule.mem_iInf _).1 hx g
        rw [LinearMap.mem_eqLocus, hxb, AlgebraTensorModule.map_tmul] at h
        have h' := congrArg (TensorProduct.rid ℚ_[ℓ] BdR) h
        simp only [TensorProduct.rid_tmul, MonoidHom.one_comp, MonoidHom.one_apply,
          Module.End.one_apply, one_smul, LinearMap.id_apply, AlgHom.toLinearMap_apply] at h'
        exact h'
    obtain ⟨a, ha⟩ := hP _ hinv
    refine ⟨a, Subtype.ext ?_⟩
    change x = a • ((1 : BdR) ⊗ₜ[ℚ_[ℓ]] (1 : ℚ_[ℓ]))
    rw [hxb, ← ha, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  have hform : ∀ z : BdR ⊗[ℚ_[ℓ]] D, ∃ b : BdR, z = b ⊗ₜ ⟨_, hu⟩ := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
    | tmul b d =>
      obtain ⟨a, rfl⟩ := hspan d
      exact ⟨a • b, (TensorProduct.smul_tmul _ _ _).symm⟩
    | add z w hz hw =>
      obtain ⟨b, rfl⟩ := hz
      obtain ⟨c, rfl⟩ := hw
      exact ⟨b + c, (TensorProduct.add_tmul _ _ _).symm⟩
  have hf : ∀ b : BdR, D.subtype.liftBaseChange BdR (b ⊗ₜ ⟨_, hu⟩) = b ⊗ₜ (1 : ℚ_[ℓ]) :=
    fun b => by
      rw [LinearMap.liftBaseChange_tmul, Submodule.subtype_apply, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
  refine ⟨fun z w hzw => ?_, fun y => ⟨TensorProduct.rid ℚ_[ℓ] BdR y ⊗ₜ ⟨_, hu⟩, ?_⟩⟩
  · obtain ⟨b, rfl⟩ := hform z
    obtain ⟨c, rfl⟩ := hform w
    rw [hf, hf] at hzw
    have h := congrArg (TensorProduct.rid ℚ_[ℓ] BdR) hzw
    simp only [TensorProduct.rid_tmul, one_smul] at h
    rw [h]
  · rw [hf, ← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]

/-- Characterisation: ramification at one prime is allowed: unramified away from `2` and
de Rham at `ℓ` is geometric. Catches ⸢unramified everywhere⸣ in place of ⸢almost everywhere⸣.
Catalogue: nt-def-geometric-galois-representation. -/
theorem isFontaineMazurGeometric_of_unramified_off_two {V : Type} [AddCommGroup V]
    [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (Field.absoluteGaloisGroupOf ℚ Ks) V)
    (hc : ∀ x : V, @Continuous _ V _ (moduleTopology ℚ_[ℓ] V) fun g => ρ g x)
    (hu : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ A : ValuationSubring Ks, ¬IsUnit (p : A) →
      ∀ σ ∈ A.inertiaSubgroup ℚ, ρ σ = 1)
    (hdR : PAdicHodge.IsAdmissible ℓ (P.actDRAlgHom ℓ)
      (ρ.comp (Field.localToGlobalGalois ℚ_[ℓ] ι))) :
    Representation.IsFontaineMazurGeometric ι P ρ := by
  refine ⟨hc, (Set.finite_singleton 2).subset ?_, hdR⟩
  rintro p ⟨hp, A, hA, σ, hσ, hne⟩
  by_contra h
  exact hne (hu p hp h A hA σ hσ)

end Global

/-- Degenerate: every WD representation is compatible with itself.
Catches a compatibility condition unsatisfiable for equal coefficient fields.
Catalogue: nt-def-compatible-system-of-galois-representations. -/
theorem isCompatible_refl {V : Type} [AddCommGroup V] [Module ℚ V]
    (D : WeilDeligneRep π2 ℚ V) : D.IsCompatible D :=
  fun _ _ i₁ i₂ => by
    obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
    exact ⟨LinearEquiv.refl _ _, fun _ => rfl, rfl⟩

/-- `sp(2)` with `N = 0`. -/
noncomputable def sp2Split : WeilDeligneRep π2 ℚ (Fin 2 → ℚ) :=
  { elem ℚ 0 1 with N := 0, N_comp := fun g => by simp }

/-- Non-instance: `sp(2)` is not compatible with its `N = 0` variant: same `W_K`-action,
different monodromy. Catches compatibility that compares only the `W_K`-representations.
Catalogue: nt-def-compatible-system-of-galois-representations. -/
theorem sp2_not_isCompatible_split : ¬(elem ℚ 0 1).IsCompatible sp2Split := by
  intro h
  obtain ⟨e, -, hN⟩ := h ℚ
  have h1 := LinearMap.congr_fun hN ((1 : ℚ) ⊗ₜ fun _ => (1 : ℚ))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul, elem_N,
    show sp2Split.N = 0 from rfl, LinearMap.baseChange_zero, LinearMap.zero_apply] at h1
  have h2 : (1 : ℚ) ⊗ₜ[ℚ] shiftN ℚ 1 (fun _ => 1) = 0 :=
    e.injective (h1.trans e.map_zero.symm)
  have h3 := congrFun (congrArg (TensorProduct.lid ℚ (Fin 2 → ℚ)) h2) 0
  simp [shiftN_apply] at h3

end WeilDeligneSanity
