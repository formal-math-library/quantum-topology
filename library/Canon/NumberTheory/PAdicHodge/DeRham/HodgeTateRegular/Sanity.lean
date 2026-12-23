import Canon.NumberTheory.PAdicHodge.DeRham.HodgeTateRegular
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Real.Basic

open TensorProduct

namespace HodgeTateRegularSanity

/-- The trivial group. -/
def Triv : Type := Unit

/-- The group structure of `Triv`. -/
instance : CommGroup Triv := inferInstanceAs (CommGroup PUnit)

/-- `Triv` acts trivially on `ℚ × ℚ`. -/
instance : MulSemiringAction Triv (ℚ × ℚ) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- The trivial action commutes with `ℚ`. -/
instance : SMulCommClass Triv ℚ (ℚ × ℚ) := ⟨fun _ _ _ => rfl⟩

local notation "K₀" => FixedPoints.subalgebra ℚ (ℚ × ℚ) Triv

/-- The embedding `τ₁ : K = ℚ × ℚ → ℚ`, the first coordinate. -/
def τ₁ : K₀ →ₐ[ℚ] ℚ := (AlgHom.fst ℚ ℚ ℚ).comp (FixedPoints.subalgebra ℚ (ℚ × ℚ) Triv).val

/-- The embedding `τ₂ : K = ℚ × ℚ → ℚ`, the second coordinate. -/
def τ₂ : K₀ →ₐ[ℚ] ℚ := (AlgHom.snd ℚ ℚ ℚ).comp (FixedPoints.subalgebra ℚ (ℚ × ℚ) Triv).val

/-- The idempotent `(1, 0)` of `K`. -/
def e₁ : K₀ := ⟨(1, 0), fun _ => rfl⟩

/-- `0 × ℚ`, the kernel of the first projection. -/
def J : Submodule K₀ (ℚ × ℚ) := (RingHom.ker (RingHom.fst ℚ ℚ)).restrictScalars K₀

/-- The filtration `B ⊇ 0 × ℚ ⊇ 0` of `B = ℚ × ℚ`, with jumps at `0` and `5`. -/
def fil₀ (i : ℤ) : Submodule K₀ (ℚ × ℚ) := if i ≤ 0 then ⊤ else if i ≤ 5 then J else ⊥

/-- The filtration `Fil^i B = B` for all `i`, which never jumps. -/
def filTop (_ : ℤ) : Submodule K₀ (ℚ × ℚ) := ⊤

/-- The trivial one-dimensional representation over `L = ℚ`. -/
def ρ₀ : Representation ℚ Triv ℚ := 1

/-- `V ⊗ B = ℚ ⊗ (ℚ × ℚ) ≅ (ℚ × ℚ) ⊗ ℚ ≅ ℚ × ℚ`. -/
noncomputable def toyEquiv : ℚ ⊗[ℚ] (ℚ × ℚ) ≃ₗ[ℚ] ℚ × ℚ :=
  (TensorProduct.comm ℚ ℚ (ℚ × ℚ)).trans (TensorProduct.rid ℚ (ℚ × ℚ))

/-- The line corresponding to `ℚ × 0`. -/
noncomputable def S₁ : Submodule ℚ (ℚ ⊗[ℚ] (ℚ × ℚ)) := Submodule.span ℚ {toyEquiv.symm (1, 0)}

/-- The line corresponding to `0 × ℚ`. -/
noncomputable def S₂ : Submodule ℚ (ℚ ⊗[ℚ] (ℚ × ℚ)) := Submodule.span ℚ {toyEquiv.symm (0, 1)}

/-- The sign character `ℤˣ → k^×` as a one-dimensional representation over `k`. -/
def signRep (k : Type*) [Field k] : Representation k ℤˣ k where
  toFun g := ((g : ℤ) : k) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_smul, mul_comm]

theorem signRep_neg_one {k : Type*} [Field k] (x : k) : signRep k (-1) x = -x := by
  simp [signRep]

theorem finrank_jump {M : Type*} [AddCommGroup M] [Module ℚ M] (F : ℤ → Submodule ℚ M)
    (S : Submodule ℚ M) (hS : Module.finrank ℚ S = 1) (k : ℤ)
    (hlo : ∀ i, i ≤ k → F i = S) (hhi : ∀ i, k < i → F i = ⊥) (i : ℤ) :
    Module.finrank ℚ (F i) - Module.finrank ℚ ↥(F (i + 1) ⊓ F i) =
      if i ∈ ({k} : Finset ℤ) then 1 else 0 := by
  rcases lt_trichotomy i k with h | h | h
  · rw [hlo i h.le, hlo (i + 1) (by omega), inf_idem, Nat.sub_self,
      if_neg (by rw [Finset.mem_singleton]; exact h.ne)]
  · rw [hlo i h.le, hhi (i + 1) (by omega), bot_inf_eq, finrank_bot, hS, Nat.sub_zero,
      if_pos (Finset.mem_singleton.2 h)]
  · rw [hhi i h, finrank_bot, Nat.zero_sub, if_neg (by rw [Finset.mem_singleton]; exact h.ne')]

theorem coe_e₁ : (e₁ : ℚ × ℚ) = (1, 0) := rfl

theorem mem_J {w : ℚ × ℚ} : w ∈ J ↔ w.1 = 0 := by
  rw [J, Submodule.restrictScalars_mem, RingHom.mem_ker]
  rfl

theorem mem_fil₀_of_le_zero {i : ℤ} (hi : i ≤ 0) (w : ℚ × ℚ) : w ∈ fil₀ i := by
  rw [fil₀, if_pos hi]
  exact Submodule.mem_top

theorem mem_fil₀_of_fst {i : ℤ} (hi : i ≤ 5) {w : ℚ × ℚ} (hw : w.1 = 0) : w ∈ fil₀ i := by
  unfold fil₀
  split_ifs with h0
  · exact Submodule.mem_top
  · exact mem_J.2 hw

theorem fst_eq_zero_of_mem_fil₀ {i : ℤ} (hi : 0 < i) {w : ℚ × ℚ} (hw : w ∈ fil₀ i) :
    w.1 = 0 := by
  unfold fil₀ at hw
  split_ifs at hw with h0 h5
  · omega
  · exact mem_J.1 hw
  · rw [(Submodule.mem_bot K₀).1 hw]
    rfl

theorem eq_zero_of_mem_fil₀ {i : ℤ} (hi : 5 < i) {w : ℚ × ℚ} (hw : w ∈ fil₀ i) : w = 0 := by
  unfold fil₀ at hw
  split_ifs at hw with h0 h5
  · omega
  · omega
  · exact (Submodule.mem_bot K₀).1 hw

theorem mem_range_iff (P : Submodule K₀ (ℚ × ℚ)) (x : (ℚ × ℚ) ⊗[ℚ] ℚ) :
    x ∈ LinearMap.range (AlgebraTensorModule.map P.subtype (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) ↔
      TensorProduct.rid ℚ (ℚ × ℚ) x ∈ P := by
  constructor
  · rintro ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem P
    | tmul p q =>
      rw [AlgebraTensorModule.map_tmul, TensorProduct.rid_tmul]
      exact P.smul_of_tower_mem q p.2
    | add y z hy hz => rw [map_add, map_add]; exact add_mem hy hz
  · intro h
    refine ⟨⟨_, h⟩ ⊗ₜ (1 : ℚ), ?_⟩
    show TensorProduct.rid ℚ (ℚ × ℚ) x ⊗ₜ[ℚ] (1 : ℚ) = x
    rw [← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]

theorem rid_smul (c : K₀) (x : (ℚ × ℚ) ⊗[ℚ] ℚ) :
    TensorProduct.rid ℚ (ℚ × ℚ) (c • x) = (c : ℚ × ℚ) * TensorProduct.rid ℚ (ℚ × ℚ) x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | tmul b q =>
    show TensorProduct.rid ℚ (ℚ × ℚ) ((c • b) ⊗ₜ[ℚ] q) = _
    rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, Subalgebra.smul_def, smul_eq_mul,
      mul_smul_comm]
  | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, mul_add]

theorem embedding_cases (τ : K₀ →ₐ[ℚ] ℚ) :
    (∀ c : K₀, τ c = (c : ℚ × ℚ).1) ∨ (∀ c : K₀, τ c = (c : ℚ × ℚ).2) := by
  have hdec : ∀ c : K₀, c = (c : ℚ × ℚ).1 • e₁ + (c : ℚ × ℚ).2 • (1 - e₁) := fun c =>
    Subtype.ext (Prod.ext (by simp [coe_e₁]) (by simp [coe_e₁]))
  have hidem : τ e₁ * τ e₁ = τ e₁ := by
    rw [← map_mul]
    congr 1
    exact Subtype.ext (Prod.ext (by simp [coe_e₁]) (by simp [coe_e₁]))
  have h01 : τ e₁ = 0 ∨ τ e₁ = 1 := by
    have h : τ e₁ * (τ e₁ - 1) = 0 := by rw [mul_sub, hidem, mul_one, sub_self]
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  rcases h01 with h | h
  · refine Or.inr fun c => ?_
    conv_lhs => rw [hdec c]
    simp [h]
  · refine Or.inl fun c => ?_
    conv_lhs => rw [hdec c]
    simp [h]

theorem eigen_iff_of_fst (τ : K₀ →ₐ[ℚ] ℚ) (hτ : ∀ c : K₀, τ c = (c : ℚ × ℚ).1) (w : ℚ × ℚ) :
    (∀ c : K₀, (c : ℚ × ℚ) * w = τ c • w) ↔ w.2 = 0 := by
  constructor
  · intro h
    simpa [hτ, coe_e₁] using congrArg Prod.snd (h (1 - e₁))
  · intro h c
    ext <;> simp [hτ, h]

theorem eigen_iff_of_snd (τ : K₀ →ₐ[ℚ] ℚ) (hτ : ∀ c : K₀, τ c = (c : ℚ × ℚ).2) (w : ℚ × ℚ) :
    (∀ c : K₀, (c : ℚ × ℚ) * w = τ c • w) ↔ w.1 = 0 := by
  constructor
  · intro h
    simpa [hτ, coe_e₁] using congrArg Prod.fst (h e₁)
  · intro h c
    ext <;> simp [hτ, h]

theorem mem_S₁ (y : ℚ ⊗[ℚ] (ℚ × ℚ)) : y ∈ S₁ ↔ (toyEquiv y).2 = 0 := by
  rw [S₁, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro h
    refine ⟨(toyEquiv y).1, toyEquiv.injective ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply]
    ext <;> simp [h]

theorem mem_S₂ (y : ℚ ⊗[ℚ] (ℚ × ℚ)) : y ∈ S₂ ↔ (toyEquiv y).1 = 0 := by
  rw [S₂, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro h
    refine ⟨(toyEquiv y).2, toyEquiv.injective ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply]
    ext <;> simp [h]

theorem finrank_S₁ : Module.finrank ℚ S₁ = 1 :=
  finrank_span_singleton fun h => by
    simpa using congrArg Prod.fst (toyEquiv.symm.map_eq_zero_iff.1 h)

theorem finrank_S₂ : Module.finrank ℚ S₂ = 1 :=
  finrank_span_singleton fun h => by
    simpa using congrArg Prod.snd (toyEquiv.symm.map_eq_zero_iff.1 h)

/-- Restriction of scalars keeps the action: the sign representation of `ℤˣ` over `ℚ`, seen as a
`ℚ`-representation, still sends `1` to `-1` under `-1` (the trivial representation would not). -/
theorem restrictScalars_signRep_rat :
    (Representation.restrictScalars ℚ (signRep ℚ)) (-1) 1 = -1 :=
  signRep_neg_one 1

/-- Restriction of scalars with `E = ℚ ≠ L = ℝ`: the sign representation of `ℤˣ` over `ℝ`, seen
as a `ℚ`-representation on `ℝ` (a line over `ℝ`, infinite-dimensional over `ℚ`), still sends `1`
to `-1` under `-1` (the trivial representation would send it to `1`). -/
theorem restrictScalars_signRep_real :
    (Representation.restrictScalars ℚ (signRep ℝ)) (-1) (1 : ℝ) = -1 :=
  signRep_neg_one 1

theorem mem_periodModule (x : (ℚ × ℚ) ⊗[ℚ] ℚ) :
    x ∈ Representation.periodModule (ℚ × ℚ) (ρ₀.restrictScalars ℚ) := fun g => by
  rw [show g = 1 from rfl, map_one]
  rfl

/-- Characterisation in the toy: `y ∈ Fil^i D_τ` iff its image in `B` lies in `Fil^i B` and in
the `τ`-eigenspace `{w | c w = τ(c) w for all c ∈ K}` (forgetting the eigen-condition, the
whole `Fil^i D`, makes this false). -/
theorem mem_hodgeFilEmb_iff (Fil : ℤ → Submodule K₀ (ℚ × ℚ)) (τ : K₀ →ₐ[ℚ] ℚ) (i : ℤ)
    (y : ℚ ⊗[ℚ] (ℚ × ℚ)) :
    y ∈ Representation.hodgeFilEmb (ℚ × ℚ) Fil ρ₀ τ i ↔
      toyEquiv y ∈ Fil i ∧ ∀ c : K₀, (c : ℚ × ℚ) * toyEquiv y = τ c • toyEquiv y := by
  have hΦ : ∀ w, toyEquiv w =
      TensorProduct.rid ℚ (ℚ × ℚ) (TensorProduct.comm ℚ ℚ (ℚ × ℚ) w) := fun _ => rfl
  have hfil : ∀ w, TensorProduct.comm ℚ ℚ (ℚ × ℚ) w ∈
      (Representation.hodgeFil (ℚ × ℚ) Fil (ρ₀.restrictScalars ℚ) i).map
        (Representation.periodModule (ℚ × ℚ) (ρ₀.restrictScalars ℚ)).subtype ↔
      toyEquiv w ∈ Fil i := by
    intro w
    rw [hΦ]
    constructor
    · intro hm
      obtain ⟨d, hd, hdw⟩ := Submodule.mem_map.1 hm
      rw [← hdw]
      exact (mem_range_iff (Fil i) d.1).1 hd
    · intro h
      exact Submodule.mem_map.2 ⟨⟨_, mem_periodModule _⟩, (mem_range_iff (Fil i) _).2 h, rfl⟩
  have heig : ∀ w (c : K₀), c • TensorProduct.comm ℚ ℚ (ℚ × ℚ) w =
        TensorProduct.comm ℚ ℚ (ℚ × ℚ) (τ c • w) ↔
      (c : ℚ × ℚ) * toyEquiv w = τ c • toyEquiv w := by
    intro w c
    rw [hΦ, ← (TensorProduct.rid ℚ (ℚ × ℚ)).injective.eq_iff, rid_smul, map_smul, map_smul]
  constructor
  · intro h
    have h1 := h 1
    simp only [one_smul] at h1
    exact ⟨(hfil y).1 h1.1, fun c => (heig y c).1 (h1.2 c)⟩
  · rintro ⟨hy, hc⟩ a
    have ha : toyEquiv (a • y) = a • toyEquiv y := map_smul _ _ _
    refine ⟨(hfil (a • y)).2 ?_, fun c => (heig (a • y) c).2 ?_⟩
    · rw [ha]
      exact (Fil i).smul_of_tower_mem a hy
    · rw [ha, mul_smul_comm, hc c, smul_comm]

theorem hodgeFilEmb_fst_of_le (τ : K₀ →ₐ[ℚ] ℚ) (hτ : ∀ c : K₀, τ c = (c : ℚ × ℚ).1) {i : ℤ}
    (hi : i ≤ 0) : Representation.hodgeFilEmb (ℚ × ℚ) fil₀ ρ₀ τ i = S₁ := by
  ext y
  rw [mem_hodgeFilEmb_iff, eigen_iff_of_fst τ hτ, mem_S₁]
  exact and_iff_right (mem_fil₀_of_le_zero hi _)

theorem hodgeFilEmb_fst_of_lt (τ : K₀ →ₐ[ℚ] ℚ) (hτ : ∀ c : K₀, τ c = (c : ℚ × ℚ).1) {i : ℤ}
    (hi : 0 < i) : Representation.hodgeFilEmb (ℚ × ℚ) fil₀ ρ₀ τ i = ⊥ := by
  refine eq_bot_iff.2 fun y hy => (Submodule.mem_bot ℚ).2 ?_
  rw [mem_hodgeFilEmb_iff, eigen_iff_of_fst τ hτ] at hy
  rw [← toyEquiv.map_eq_zero_iff]
  exact Prod.ext (fst_eq_zero_of_mem_fil₀ hi hy.1) hy.2

theorem hodgeFilEmb_snd_of_le (τ : K₀ →ₐ[ℚ] ℚ) (hτ : ∀ c : K₀, τ c = (c : ℚ × ℚ).2) {i : ℤ}
    (hi : i ≤ 5) : Representation.hodgeFilEmb (ℚ × ℚ) fil₀ ρ₀ τ i = S₂ := by
  ext y
  rw [mem_hodgeFilEmb_iff, eigen_iff_of_snd τ hτ, mem_S₂]
  exact ⟨And.right, fun h => ⟨mem_fil₀_of_fst hi h, h⟩⟩

theorem hodgeFilEmb_snd_of_lt (τ : K₀ →ₐ[ℚ] ℚ) {i : ℤ} (hi : 5 < i) :
    Representation.hodgeFilEmb (ℚ × ℚ) fil₀ ρ₀ τ i = ⊥ := by
  refine eq_bot_iff.2 fun y hy => (Submodule.mem_bot ℚ).2 ?_
  rw [mem_hodgeFilEmb_iff] at hy
  exact toyEquiv.map_eq_zero_iff.1 (eq_zero_of_mem_fil₀ hi hy.1)

/-- `Fil^0 D_{τ₁}` is one-dimensional (`ℚ × 0`), not the two-dimensional `Fil^0 D = D`. -/
theorem finrank_hodgeFilEmb_fst_zero :
    Module.finrank ℚ (Representation.hodgeFilEmb (ℚ × ℚ) fil₀ ρ₀ τ₁ 0) = 1 := by
  rw [hodgeFilEmb_fst_of_le τ₁ (fun _ => rfl) le_rfl, finrank_S₁]

/-- `5` is a `τ₂`-Hodge–Tate number of multiplicity one (the jump of `0 × ℚ` at `5`). -/
theorem hodgeTateMultiplicityEmb_snd_five :
    Representation.hodgeTateMultiplicityEmb (ℚ × ℚ) fil₀ ρ₀ τ₂ 5 = 1 :=
  (finrank_jump (fun j => Representation.hodgeFilEmb (ℚ × ℚ) fil₀ ρ₀ τ₂ j) S₂ finrank_S₂ 5
    (fun _ hj => hodgeFilEmb_snd_of_le τ₂ (fun _ => rfl) hj)
    (fun _ hj => hodgeFilEmb_snd_of_lt τ₂ hj) 5).trans
    (if_pos (Finset.mem_singleton_self 5))

/-- `0` is not a `τ₂`-Hodge–Tate number, although `Fil^• D` jumps at `0` (in the `τ₁`-part). -/
theorem hodgeTateMultiplicityEmb_snd_zero :
    Representation.hodgeTateMultiplicityEmb (ℚ × ℚ) fil₀ ρ₀ τ₂ 0 = 0 :=
  (finrank_jump (fun j => Representation.hodgeFilEmb (ℚ × ℚ) fil₀ ρ₀ τ₂ j) S₂ finrank_S₂ 5
    (fun _ hj => hodgeFilEmb_snd_of_le τ₂ (fun _ => rfl) hj)
    (fun _ hj => hodgeFilEmb_snd_of_lt τ₂ hj) 0).trans
    (if_neg (by simp))

/-- Agreement with `Module.finrank`: at the top jump `5` the multiplicity is
`dim_ℚ Fil^5 D_{τ₂}` (`Fil^6 D_{τ₂} = 0`). -/
theorem hodgeTateMultiplicityEmb_snd_five_eq_finrank :
    Representation.hodgeTateMultiplicityEmb (ℚ × ℚ) fil₀ ρ₀ τ₂ 5 =
      Module.finrank ℚ (Representation.hodgeFilEmb (ℚ × ℚ) fil₀ ρ₀ τ₂ 5) :=
  (finrank_jump (fun j => Representation.hodgeFilEmb (ℚ × ℚ) fil₀ ρ₀ τ₂ j) S₂ finrank_S₂ 5
    (fun _ hj => hodgeFilEmb_snd_of_le τ₂ (fun _ => rfl) hj)
    (fun _ hj => hodgeFilEmb_snd_of_lt τ₂ hj) 5).trans
    ((if_pos (Finset.mem_singleton_self 5)).trans
      (by rw [hodgeFilEmb_snd_of_le τ₂ (fun _ => rfl) le_rfl, finrank_S₂]))

/-- The toy `ρ₀` has regular weights: `HT_{τ₁} = {0}`, `HT_{τ₂} = {5}`, one each for `dim = 1`,
for every embedding `τ` of `K = ℚ × ℚ` (each is `τ₁` or `τ₂`). -/
theorem hasRegularHodgeTateWeights_toy :
    Representation.HasRegularHodgeTateWeights (ℚ × ℚ) fil₀ ρ₀ := by
  intro τ
  rcases embedding_cases τ with hτ | hτ
  · refine ⟨{0}, by rw [Finset.card_singleton, Module.finrank_self], fun i => ?_⟩
    exact finrank_jump (fun j => Representation.hodgeFilEmb (ℚ × ℚ) fil₀ ρ₀ τ j) S₁ finrank_S₁ 0
      (fun _ hj => hodgeFilEmb_fst_of_le τ hτ hj) (fun _ hj => hodgeFilEmb_fst_of_lt τ hτ hj) i
  · refine ⟨{5}, by rw [Finset.card_singleton, Module.finrank_self], fun i => ?_⟩
    exact finrank_jump (fun j => Representation.hodgeFilEmb (ℚ × ℚ) fil₀ ρ₀ τ j) S₂ finrank_S₂ 5
      (fun _ hj => hodgeFilEmb_snd_of_le τ hτ hj) (fun _ hj => hodgeFilEmb_snd_of_lt τ hj) i

/-- Non-instance: a filtration that never jumps gives `HT_τ(ρ₀) = ∅`, which does not consist of
`dim ρ₀ = 1` integers, so `ρ₀` is not regular (dropping the count would call it regular). -/
theorem not_hasRegularHodgeTateWeights_filTop :
    ¬ Representation.HasRegularHodgeTateWeights (ℚ × ℚ) filTop ρ₀ := by
  intro h
  obtain ⟨s, hs, hm⟩ := h τ₁
  rw [Module.finrank_self, Finset.card_eq_one] at hs
  obtain ⟨k, rfl⟩ := hs
  have h1 := hm k
  rw [if_pos (Finset.mem_singleton_self k)] at h1
  have h0 : Representation.hodgeTateMultiplicityEmb (ℚ × ℚ) filTop ρ₀ τ₁ k = 0 := by
    unfold Representation.hodgeTateMultiplicityEmb
    rw [show Representation.hodgeFilEmb (ℚ × ℚ) filTop ρ₀ τ₁ (k + 1) =
      Representation.hodgeFilEmb (ℚ × ℚ) filTop ρ₀ τ₁ k from rfl, inf_idem, Nat.sub_self]
  omega

/-- `g ∈ ℤ` acting on the dual numbers `ℚ[ε]` by `a + bε ↦ a + 2^{-g} bε` (`ε` playing
`t⁻¹`, on which `G_K` acts through `ε_l⁻¹`). -/
def dualSmul (g : Multiplicative ℤ) (x : DualNumber ℚ) : DualNumber ℚ :=
  TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr ((2 : ℚ) ^ (-Multiplicative.toAdd g) * x.snd)

theorem fst_dualSmul (g : Multiplicative ℤ) (x : DualNumber ℚ) : (dualSmul g x).fst = x.fst := by
  simp [dualSmul]

theorem snd_dualSmul (g : Multiplicative ℤ) (x : DualNumber ℚ) :
    (dualSmul g x).snd = (2 : ℚ) ^ (-Multiplicative.toAdd g) * x.snd := by
  simp [dualSmul]

/-- The action `dualSmul` of `ℤ` on `ℚ[ε]` by ring automorphisms. -/
scoped instance dualAction : MulSemiringAction (Multiplicative ℤ) (DualNumber ℚ) where
  smul := dualSmul
  one_smul x := show dualSmul 1 x = x by ext <;> simp [fst_dualSmul, snd_dualSmul]
  mul_smul g h x := show dualSmul (g * h) x = dualSmul g (dualSmul h x) by
    ext
    · simp [fst_dualSmul]
    · simp [snd_dualSmul, zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0)]
      ring
  smul_zero g := show dualSmul g 0 = 0 by ext <;> simp [fst_dualSmul, snd_dualSmul]
  smul_add g x y := show dualSmul g (x + y) = dualSmul g x + dualSmul g y by
    ext <;> simp [fst_dualSmul, snd_dualSmul, mul_add]
  smul_one g := show dualSmul g 1 = 1 by ext <;> simp [fst_dualSmul, snd_dualSmul]
  smul_mul g x y := show dualSmul g (x * y) = dualSmul g x * dualSmul g y by
    ext
    · simp [fst_dualSmul]
    · simp [fst_dualSmul, snd_dualSmul]
      ring

theorem fst_smul (g : Multiplicative ℤ) (x : DualNumber ℚ) : (g • x).fst = x.fst :=
  fst_dualSmul g x

theorem snd_smul (g : Multiplicative ℤ) (x : DualNumber ℚ) :
    (g • x).snd = (2 : ℚ) ^ (-Multiplicative.toAdd g) * x.snd :=
  snd_dualSmul g x

/-- The action of `ℤ` on `ℚ[ε]` is `ℚ`-linear. -/
scoped instance : SMulCommClass (Multiplicative ℤ) ℚ (DualNumber ℚ) :=
  ⟨fun g r x => by ext <;> simp [fst_smul, snd_smul]; ring⟩

local notation "Kε" => FixedPoints.subalgebra ℚ (DualNumber ℚ) (Multiplicative ℤ)

/-- The character `χ(g) = 2^g` (the cyclotomic character in miniature, not self-dual) as a
one-dimensional representation over `ℚ`. -/
noncomputable def chiRep : Representation ℚ (Multiplicative ℤ) ℚ where
  toFun g := ((2 : ℚ) ^ (Multiplicative.toAdd g)) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0), mul_comm]

/-- The filtration `Fil^i B = B ⊇ ℚ·1 ⊇ 0` of `B = ℚ[ε]` (`i ≤ -1`, `i = 0`, `i ≥ 1`), the
image of `t^i B_dR⁺` with `ε = t⁻¹`. -/
noncomputable def filε (i : ℤ) : Submodule Kε (DualNumber ℚ) :=
  if i ≤ -1 then ⊤ else if i = 0 then Submodule.span Kε {1} else ⊥

/-- `V ⊗ B = ℚ ⊗ ℚ[ε] ≅ ℚ[ε]`. -/
noncomputable def toyEquivε : ℚ ⊗[ℚ] DualNumber ℚ ≃ₗ[ℚ] DualNumber ℚ :=
  (TensorProduct.comm ℚ ℚ (DualNumber ℚ)).trans (TensorProduct.rid ℚ (DualNumber ℚ))

/-- The line corresponding to `ℚ·ε`. -/
noncomputable def Sε : Submodule ℚ (ℚ ⊗[ℚ] DualNumber ℚ) :=
  Submodule.span ℚ {toyEquivε.symm DualNumber.eps}

theorem mem_fixedPoints_iff (x : DualNumber ℚ) : x ∈ Kε ↔ x.snd = 0 := by
  constructor
  · intro h
    have h1 := congrArg TrivSqZeroExt.snd (h (Multiplicative.ofAdd 1))
    simp [snd_smul] at h1
    linarith
  · intro h g
    ext <;> simp [fst_smul, snd_smul, h]

theorem coe_eq_algebraMap (c : Kε) :
    (c : DualNumber ℚ) = algebraMap ℚ (DualNumber ℚ) (c : DualNumber ℚ).fst := by
  ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl, (mem_fixedPoints_iff _).1 c.2]

theorem algHom_apply (τ : Kε →ₐ[ℚ] ℚ) (c : Kε) : τ c = (c : DualNumber ℚ).fst := by
  have hc : c = algebraMap ℚ Kε (c : DualNumber ℚ).fst := Subtype.ext (coe_eq_algebraMap c)
  conv_lhs => rw [hc]
  exact τ.commutes _

theorem mem_range_iffε (P : Submodule Kε (DualNumber ℚ)) (x : DualNumber ℚ ⊗[ℚ] ℚ) :
    x ∈ LinearMap.range (AlgebraTensorModule.map P.subtype (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) ↔
      TensorProduct.rid ℚ (DualNumber ℚ) x ∈ P := by
  constructor
  · rintro ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem P
    | tmul p q =>
      rw [AlgebraTensorModule.map_tmul, TensorProduct.rid_tmul]
      exact P.smul_of_tower_mem q p.2
    | add y z hy hz => rw [map_add, map_add]; exact add_mem hy hz
  · intro h
    refine ⟨⟨_, h⟩ ⊗ₜ (1 : ℚ), ?_⟩
    show TensorProduct.rid ℚ (DualNumber ℚ) x ⊗ₜ[ℚ] (1 : ℚ) = x
    rw [← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]

theorem rid_smulε (c : Kε) (x : DualNumber ℚ ⊗[ℚ] ℚ) :
    TensorProduct.rid ℚ (DualNumber ℚ) (c • x) =
      (c : DualNumber ℚ) * TensorProduct.rid ℚ (DualNumber ℚ) x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | tmul b q =>
    show TensorProduct.rid ℚ (DualNumber ℚ) ((c • b) ⊗ₜ[ℚ] q) = _
    rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, Subalgebra.smul_def, smul_eq_mul,
      mul_smul_comm]
  | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, mul_add]

theorem finrank_Sε : Module.finrank ℚ Sε = 1 :=
  finrank_span_singleton fun h => by
    simpa using congrArg TrivSqZeroExt.snd (toyEquivε.symm.map_eq_zero_iff.1 h)

theorem mem_Sε (y : ℚ ⊗[ℚ] DualNumber ℚ) : y ∈ Sε ↔ (toyEquivε y).fst = 0 := by
  rw [Sε, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro h
    refine ⟨(toyEquivε y).snd, toyEquivε.injective ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply]
    ext <;> simp [h]

theorem rid_tprod (g : Multiplicative ℤ) (x : DualNumber ℚ ⊗[ℚ] ℚ) :
    TensorProduct.rid ℚ (DualNumber ℚ)
        ((Representation.ofDistribMulAction ℚ (Multiplicative ℤ) (DualNumber ℚ)).tprod
          (chiRep.restrictScalars ℚ) g x) =
      ((2 : ℚ) ^ Multiplicative.toAdd g) • (g • TensorProduct.rid ℚ (DualNumber ℚ) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b q =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.rid_tmul,
      TensorProduct.rid_tmul, Representation.ofDistribMulAction_apply_apply]
    show ((2 : ℚ) ^ Multiplicative.toAdd g • q) • g • b = _
    rw [smul_comm g q b, smul_smul, smul_eq_mul]
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, smul_add, smul_add]

/-- `D = (B ⊗ ℚ(χ))^G` is the line `ℚ·(ε ⊗ e)`: `1 ⊗ e` is not invariant (`χ` is not trivial). -/
theorem mem_periodModuleε_iff (x : DualNumber ℚ ⊗[ℚ] ℚ) :
    x ∈ Representation.periodModule (DualNumber ℚ) (chiRep.restrictScalars ℚ) ↔
      (TensorProduct.rid ℚ (DualNumber ℚ) x).fst = 0 := by
  have key : ∀ g : Multiplicative ℤ,
      (Representation.ofDistribMulAction ℚ (Multiplicative ℤ) (DualNumber ℚ)).tprod
          (chiRep.restrictScalars ℚ) g x = x ↔
        ((2 : ℚ) ^ Multiplicative.toAdd g) • (g • TensorProduct.rid ℚ (DualNumber ℚ) x) =
          TensorProduct.rid ℚ (DualNumber ℚ) x := fun g => by
    rw [← rid_tprod]
    exact (TensorProduct.rid ℚ (DualNumber ℚ)).injective.eq_iff.symm
  constructor
  · intro h
    have h1 := congrArg TrivSqZeroExt.fst ((key _).1 (h (Multiplicative.ofAdd 1)))
    simp [fst_smul] at h1
    linarith
  · intro h g
    refine (key g).2 ?_
    ext
    · simp [fst_smul, h]
    · rw [TrivSqZeroExt.snd_smul, snd_smul, smul_eq_mul, zpow_neg,
        mul_inv_cancel_left₀ (zpow_ne_zero _ two_ne_zero)]

/-- Characterisation in the toy with a non-trivial action: `y ∈ Fil^i D_τ` iff its image in
`B = ℚ[ε]` lies in `Fil^i B` and in `D = ℚ·ε` (dropping the `G`-invariance of `D`, the second
condition, makes this false). -/
theorem mem_hodgeFilEmbε_iff (Fil : ℤ → Submodule Kε (DualNumber ℚ)) (τ : Kε →ₐ[ℚ] ℚ) (i : ℤ)
    (y : ℚ ⊗[ℚ] DualNumber ℚ) :
    y ∈ Representation.hodgeFilEmb (DualNumber ℚ) Fil chiRep τ i ↔
      toyEquivε y ∈ Fil i ∧ (toyEquivε y).fst = 0 := by
  have hΦ : ∀ w, toyEquivε w =
      TensorProduct.rid ℚ (DualNumber ℚ) (TensorProduct.comm ℚ ℚ (DualNumber ℚ) w) :=
    fun _ => rfl
  have hfil : ∀ w, TensorProduct.comm ℚ ℚ (DualNumber ℚ) w ∈
      (Representation.hodgeFil (DualNumber ℚ) Fil (chiRep.restrictScalars ℚ) i).map
        (Representation.periodModule (DualNumber ℚ) (chiRep.restrictScalars ℚ)).subtype ↔
      toyEquivε w ∈ Fil i ∧ (toyEquivε w).fst = 0 := by
    intro w
    rw [hΦ]
    constructor
    · intro hm
      obtain ⟨d, hd, hdw⟩ := Submodule.mem_map.1 hm
      rw [← hdw]
      exact ⟨(mem_range_iffε (Fil i) d.1).1 hd, (mem_periodModuleε_iff d.1).1 d.2⟩
    · rintro ⟨h1, h0⟩
      exact Submodule.mem_map.2
        ⟨⟨_, (mem_periodModuleε_iff _).2 h0⟩, (mem_range_iffε (Fil i) _).2 h1, rfl⟩
  have heig : ∀ w (c : Kε), c • TensorProduct.comm ℚ ℚ (DualNumber ℚ) w =
      TensorProduct.comm ℚ ℚ (DualNumber ℚ) (τ c • w) := by
    intro w c
    apply (TensorProduct.rid ℚ (DualNumber ℚ)).injective
    rw [rid_smulε, map_smul, map_smul, Algebra.smul_def, algHom_apply, ← coe_eq_algebraMap]
  constructor
  · intro h
    have h1 := h 1
    simp only [one_smul] at h1
    exact (hfil y).1 h1.1
  · rintro ⟨hy, h0⟩ a
    have ha : toyEquivε (a • y) = a • toyEquivε y := map_smul _ _ _
    refine ⟨(hfil (a • y)).2 ⟨?_, ?_⟩, fun c => heig _ c⟩
    · rw [ha]
      exact (Fil i).smul_of_tower_mem a hy
    · rw [ha, TrivSqZeroExt.fst_smul, h0, smul_zero]

theorem eq_zero_of_mem_filε {i : ℤ} (hi : -1 < i) {w : DualNumber ℚ} (hw : w ∈ filε i)
    (h0 : w.fst = 0) : w = 0 := by
  unfold filε at hw
  split_ifs at hw with h1 h2
  · omega
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hw
    have hsnd : w.snd = 0 := by
      rw [← hc, Subalgebra.smul_def, smul_eq_mul, mul_one]
      exact (mem_fixedPoints_iff _).1 c.2
    ext
    · exact h0
    · exact hsnd
  · exact (Submodule.mem_bot Kε).1 hw

theorem hodgeFilEmbε_of_le (τ : Kε →ₐ[ℚ] ℚ) {i : ℤ} (hi : i ≤ -1) :
    Representation.hodgeFilEmb (DualNumber ℚ) filε chiRep τ i = Sε := by
  ext y
  rw [mem_hodgeFilEmbε_iff, mem_Sε, filε, if_pos hi]
  exact and_iff_right Submodule.mem_top

theorem hodgeFilEmbε_of_lt (τ : Kε →ₐ[ℚ] ℚ) {i : ℤ} (hi : -1 < i) :
    Representation.hodgeFilEmb (DualNumber ℚ) filε chiRep τ i = ⊥ := by
  refine eq_bot_iff.2 fun y hy => (Submodule.mem_bot ℚ).2 ?_
  rw [mem_hodgeFilEmbε_iff] at hy
  exact toyEquivε.map_eq_zero_iff.1 (eq_zero_of_mem_filε hi hy.1 hy.2)

/-- Test (BLGGT, Introduction, ⸢Notation⸣: `HT_τ(ε_l) = {-1}`), in a model with a non-trivial
action and a character that is not self-dual: `B = ℚ[ε]` (`ε` playing `t⁻¹`), `G = ℤ` acting by
`ε ↦ 2^{-g} ε`, `Fil^i B = B, ℚ·1, 0` (`i ≤ -1`, `i = 0`, `i ≥ 1`), `ρ = ℚ(χ)`, `χ(g) = 2^g`.
Then `D = ℚ·(ε ⊗ e)`, `HT_τ(ρ) = {-1}` for every `τ` (here `K = B^G = ℚ`) and `ρ` is regular.
Dropping the `G`-invariance of `D` would give `{-1, 0}`; `χ⁻¹` would give `D = 0`. -/
theorem test_cyclotomic_toy :
    (∀ (τ : Kε →ₐ[ℚ] ℚ) (i : ℤ),
      Representation.hodgeTateMultiplicityEmb (DualNumber ℚ) filε chiRep τ i =
        if i = -1 then 1 else 0) ∧
      Representation.HasRegularHodgeTateWeights (DualNumber ℚ) filε chiRep := by
  have key : ∀ (τ : Kε →ₐ[ℚ] ℚ) (i : ℤ),
      Representation.hodgeTateMultiplicityEmb (DualNumber ℚ) filε chiRep τ i =
        if i ∈ ({-1} : Finset ℤ) then 1 else 0 := fun τ =>
    finrank_jump (fun j => Representation.hodgeFilEmb (DualNumber ℚ) filε chiRep τ j) Sε
      finrank_Sε (-1) (fun _ hj => hodgeFilEmbε_of_le τ hj) (fun _ hj => hodgeFilEmbε_of_lt τ hj)
  refine ⟨fun τ i => by simp only [key, Finset.mem_singleton], fun τ => ⟨{-1}, ?_, key τ⟩⟩
  rw [Finset.card_singleton, Module.finrank_self]

end HodgeTateRegularSanity

