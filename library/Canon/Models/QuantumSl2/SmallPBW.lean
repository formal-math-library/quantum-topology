import Canon.Models.QuantumSl2.SmallCentral
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

noncomputable section

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

variable (q ℓ) in
/-- The PBW monomial `F^a K^b E^c` of `u_q(sl₂)` for `(a, b, c) : Fin ℓ × ZMod ℓ × Fin ℓ`, the
power of `K` being `b.val`. -/
def smallPbw (σ : Fin ℓ × ZMod ℓ × Fin ℓ) : SmallU q ℓ :=
  toSmall q ℓ (gen .F ^ (σ.1 : ℕ) * gen .K ^ σ.2.1.val * gen .E ^ (σ.2.2 : ℕ))

namespace SmallBasis

/-- `ℓ ≠ 0` under `IsSmallRoot q ℓ` (a theorem, since `q` cannot be inferred). -/
theorem neZero [IsSmallRoot q ℓ] : NeZero ℓ := ⟨(IsSmallRoot.pos q).ne'⟩

/-- The unit `Kunit` is `K`. -/
theorem Kunit_val : ((Kunit : (U q)ˣ) : U q) = gen .K := rfl

/-- In `u_q`, `K^b = K^{b mod ℓ}` for `b : ℤ`. -/
theorem toSmall_Kunit_zpow [IsSmallRoot q ℓ] (b : ℤ) :
    toSmall q ℓ ((Kunit ^ b : (U q)ˣ) : U q) = toSmall q ℓ (gen .K ^ (b : ZMod ℓ).val) := by
  have := neZero (q := q) (ℓ := ℓ)
  let u : (SmallU q ℓ)ˣ := Units.map (toSmall q ℓ : U q →* SmallU q ℓ) Kunit
  have hu : ∀ n : ℤ, toSmall q ℓ ((Kunit ^ n : (U q)ˣ) : U q) = ((u ^ n : (SmallU q ℓ)ˣ)) := by
    intro n; rw [← map_zpow]; rfl
  have hℓ : u ^ (ℓ : ℤ) = 1 := by
    ext; rw [zpow_natCast, Units.val_pow_eq_pow_val]
    simpa [u, Kunit_val] using Small.toSmall_K_pow (q := q) (ℓ := ℓ)
  rw [hu, zpow_eq_zpow_emod b hℓ, ← ZMod.val_intCast, zpow_natCast, Units.val_pow_eq_pow_val,
    map_pow]
  rfl

/-- The image in `u_q` of a PBW monomial of `U_q`. -/
theorem toSmall_pbw [IsSmallRoot q ℓ] (σ : ℕ × ℤ × ℕ) :
    toSmall q ℓ (pbw σ) = if h : σ.1 < ℓ ∧ σ.2.2 < ℓ then
      smallPbw q ℓ (⟨σ.1, h.1⟩, (σ.2.1 : ZMod ℓ), ⟨σ.2.2, h.2⟩) else 0 := by
  obtain ⟨a, b, c⟩ := σ
  simp only [pbw, map_mul, smallPbw, map_pow, toSmall_Kunit_zpow]
  split_ifs with h
  · rfl
  · rcases not_and_or.mp h with h | h
    · rw [pow_eq_zero_of_le (not_lt.mp h) (by rw [← map_pow]; exact Small.toSmall_F_pow)]
      simp
    · rw [pow_eq_zero_of_le (not_lt.mp h) (by rw [← map_pow]; exact Small.toSmall_E_pow)]
      simp

/-- Every element of `u_q(sl₂)` is in the span of the truncated PBW monomials. -/
theorem toSmall_mem_span [IsSmallRoot q ℓ] (hq : (q : k) ^ 2 ≠ 1) (x : U q) :
    toSmall q ℓ x ∈ Submodule.span k (Set.range (smallPbw q ℓ)) := by
  obtain ⟨v, rfl⟩ := pbwMap_surjective hq x
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add]; exact add_mem hf hg
  | single σ r =>
    simp only [pbwMap, Finsupp.linearCombination_single, map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [toSmall_pbw]
    split_ifs
    · exact Submodule.subset_span ⟨_, rfl⟩
    · exact zero_mem _

/-- For `ℓ = 1`, the quotient map is `algebraMap ∘ ε`. -/
theorem toSmall_eq_of_one [IsSmallRoot q 1] :
    toSmall q 1 = (Algebra.ofId k (SmallU q 1)).comp counitAlgHom := by
  refine algHom_ext fun g => ?_
  have hE := Small.toSmall_E_pow (q := q) (ℓ := 1)
  have hF := Small.toSmall_F_pow (q := q) (ℓ := 1)
  have hK := Small.toSmall_K_pow (q := q) (ℓ := 1)
  have hKi := Small.toSmall_Kinv_pow (q := q) (ℓ := 1)
  simp only [pow_one] at hE hF hK hKi
  cases g <;> simp [← counit_apply, counit_gen, counitGen, hE, hF, hK, hKi]

variable (ℓ) in
/-- Truncation of PBW coordinates: `δ (a, b, c) ↦ δ (a, b mod ℓ, c)` if `a, c < ℓ`, else `0`. -/
def trunc : PBWModule k →ₗ[k] ((Fin ℓ × ZMod ℓ × Fin ℓ) →₀ k) :=
  Finsupp.linearCombination k fun σ =>
    if h : σ.1 < ℓ ∧ σ.2.2 < ℓ then
      Finsupp.single (⟨σ.1, h.1⟩, (σ.2.1 : ZMod ℓ), ⟨σ.2.2, h.2⟩) 1 else 0

variable (ℓ) in
/-- Truncated PBW coordinates of an element of `U_q`. -/
def psi (hq : (q : k) ^ 2 ≠ 1) : U q →ₗ[k] ((Fin ℓ × ZMod ℓ × Fin ℓ) →₀ k) :=
  trunc ℓ ∘ₗ pbwEval hq

/-- `ψ` sends the PBW monomial `F^a K^b E^c` to its truncated coordinate vector. -/
theorem psi_pbw (hq : (q : k) ^ 2 ≠ 1) (σ : ℕ × ℤ × ℕ) :
    psi ℓ hq (pbw σ) = trunc ℓ (Finsupp.single σ 1) := by
  have h := pbwEval_pbwMap hq (Finsupp.single σ 1)
  simp only [pbwMap, Finsupp.linearCombination_single, one_smul] at h
  simp only [psi, LinearMap.coe_comp, Function.comp_apply, h]

/-- `trunc` keeps `δ (a, b, c)` when `a, c < ℓ`, reducing `b` mod `ℓ`, and kills it otherwise. -/
theorem trunc_single (σ : ℕ × ℤ × ℕ) :
    trunc ℓ (Finsupp.single σ (1 : k)) = if h : σ.1 < ℓ ∧ σ.2.2 < ℓ then
      Finsupp.single (⟨σ.1, h.1⟩, (σ.2.1 : ZMod ℓ), ⟨σ.2.2, h.2⟩) 1 else 0 := by
  simp [trunc]

/-- If `ψ` kills `m z` for every PBW monomial `m`, it kills `x z` for every `x`. -/
theorem psi_mul_eq_zero (hq : (q : k) ^ 2 ≠ 1) {z : U q} (hz : ∀ σ, psi ℓ hq (pbw σ * z) = 0)
    (x : U q) : psi ℓ hq (x * z) = 0 := by
  obtain ⟨v, rfl⟩ := pbwMap_surjective hq x
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, add_mul, map_add, hf, hg, add_zero]
  | single σ r =>
    simp only [pbwMap, Finsupp.linearCombination_single, smul_mul_assoc, map_smul, hz, smul_zero]

/-- `ψ` kills every `x E^ℓ`. -/
theorem psi_mul_E_pow (hq : (q : k) ^ 2 ≠ 1) (x : U q) : psi ℓ hq (x * gen .E ^ ℓ) = 0 := by
  refine psi_mul_eq_zero hq (fun ⟨a, b, c⟩ => ?_) x
  have : (pbw (a, b, c) * gen .E ^ ℓ : U q) = pbw (a, b, c + ℓ) := by
    simp only [pbw, mul_assoc, pow_add]
  rw [this, psi_pbw, trunc_single, dif_neg (by dsimp only; omega)]

/-- `ψ` kills every `x F^ℓ`. -/
theorem psi_mul_F_pow [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) (hq : (q : k) ^ 2 ≠ 1) (x : U q) :
    psi ℓ hq (x * gen .F ^ ℓ) = 0 := by
  refine psi_mul_eq_zero hq (fun ⟨a, b, c⟩ => ?_) x
  have : (pbw (a, b, c) * gen .F ^ ℓ : U q) = pbw (ℓ + a, b, c) := by
    rw [← (commute_F_pow hℓ _).eq]
    simp only [pbw, mul_assoc, pow_add]
  rw [this, psi_pbw, trunc_single, dif_neg (by dsimp only; omega)]

/-- `ψ(x K^ℓ) = ψ(x)`. -/
theorem psi_mul_K_pow [IsSmallRoot q ℓ] (hq : (q : k) ^ 2 ≠ 1) (x : U q) :
    psi ℓ hq (x * gen .K ^ ℓ) = psi ℓ hq x := by
  have h : ∀ σ, psi ℓ hq (pbw σ * (gen .K ^ ℓ - 1)) = 0 := by
    rintro ⟨a, b, c⟩
    have : (pbw (a, b, c) * gen .K ^ ℓ : U q) = pbw (a, b + ℓ, c) := by
      simp only [pbw]
      rw [mul_assoc _ (gen .E ^ c), ← (commute_K_pow (gen .E ^ c)).eq, ← mul_assoc,
        mul_assoc (gen .F ^ a), zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
        Kunit_val]
    rw [mul_sub, mul_one, map_sub, this, psi_pbw, psi_pbw, trunc_single, trunc_single, sub_eq_zero]
    simp
  have := psi_mul_eq_zero hq h x
  rwa [mul_sub, mul_one, map_sub, sub_eq_zero] at this

/-- `ψ` vanishes on the kernel of `U_q → u_q`. -/
theorem psi_eq_zero_of_toSmall [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) {x : U q}
    (hx : toSmall q ℓ x = 0) : psi ℓ (SmallBasis.sq_ne_one q ℓ hℓ) x = 0 := by
  set hq := SmallBasis.sq_ne_one q ℓ hℓ
  have key : ∀ a b, RingConGen.Rel (SmallRel q ℓ) a b → ∀ u w, psi ℓ hq (u * (a - b) * w) = 0 := by
    intro a b h
    induction h with
    | of a b h =>
      intro u w
      cases h
      · rw [sub_zero, mul_assoc, (commute_E_pow hℓ w).eq, ← mul_assoc, psi_mul_E_pow]
      · rw [sub_zero, mul_assoc, (commute_F_pow hℓ w).eq, ← mul_assoc, psi_mul_F_pow hℓ]
      · rw [mul_sub, mul_one, sub_mul, mul_assoc, (commute_K_pow w).eq, ← mul_assoc, map_sub,
          psi_mul_K_pow, sub_self]
    | refl => intro u w; simp
    | @symm a b _ ih =>
      intro u w
      rw [show u * (b - a) * w = -(u * (a - b) * w) by simp only [mul_sub, sub_mul, neg_sub],
        map_neg, ih, neg_zero]
    | trans _ _ ih1 ih2 =>
      intro u w; rw [← sub_add_sub_cancel _ _ _, mul_add, add_mul, map_add, ih1, ih2, add_zero]
    | add _ _ ih1 ih2 =>
      intro u w; rw [add_sub_add_comm, mul_add, add_mul, map_add, ih1, ih2, add_zero]
    | @mul a b c d _ _ ih1 ih2 =>
      intro u w
      have e : a * c - b * d = (a - b) * c + b * (c - d) := by
        rw [sub_mul, mul_sub, sub_add_sub_cancel]
      rw [e, mul_add, add_mul, map_add, ← mul_assoc, mul_assoc _ c, ih1, ← mul_assoc u b, ih2,
        add_zero]
  have hx' : toSmall q ℓ x = toSmall q ℓ 0 := by rw [hx, map_zero]
  simp only [RingQuot.mkAlgHom_def, RingQuot.mkRingHom_def] at hx'
  have hr := Quot.eqvGen_exact (RingQuot.mk.inj hx')
  rw [RingQuot.eqvGen_rel_eq] at hr
  simpa using key x 0 hr 1 1

end SmallBasis

open SmallBasis in
/-- The PBW monomials of `u_q(sl₂)` are linearly independent. -/
theorem smallPbw_linearIndependent [IsSmallRoot q ℓ] : LinearIndependent k (smallPbw q ℓ) := by
  rcases Nat.lt_or_ge ℓ 2 with h | hℓ
  · obtain rfl : ℓ = 1 := by have := IsSmallRoot.pos q (ℓ := ℓ); omega
    let _ : Unique (Fin 1 × ZMod 1 × Fin 1) :=
      { default := default, uniq := fun _ => Subsingleton.elim _ _ }
    refine LinearIndependent.of_comp (smallCounit q 1).toLinearMap ?_
    have h1 : ∀ σ, smallPbw q 1 σ = 1 := fun σ => by
      simp [smallPbw, Subsingleton.elim _ (0 : ZMod 1)]
    have h2 : (smallCounit q 1).toLinearMap ∘ smallPbw q 1 = fun _ => 1 := by
      funext σ; simp [h1]
    rw [h2]
    exact linearIndependent_unique_iff.mpr one_ne_zero
  · have := neZero (q := q) (ℓ := ℓ)
    set hq := sq_ne_one q ℓ hℓ
    let mono : Fin ℓ × ZMod ℓ × Fin ℓ → U q :=
      fun σ => pbw ((σ.1 : ℕ), (σ.2.1.val : ℤ), (σ.2.2 : ℕ))
    have hmono : smallPbw q ℓ = (toSmall q ℓ).toLinearMap ∘ mono := by
      funext ⟨a, b, c⟩
      simp only [smallPbw, mono, pbw, Function.comp_apply, AlgHom.toLinearMap_apply,
        zpow_natCast, Units.val_pow_eq_pow_val, Kunit_val]
    have hψ : (psi ℓ hq) ∘ mono = fun σ => Finsupp.single σ 1 := by
      funext ⟨a, b, c⟩; simp [mono, psi_pbw, trunc_single]
    have hinv : ∀ l, psi ℓ hq (Finsupp.linearCombination k mono l) = l := by
      intro l
      rw [Finsupp.apply_linearCombination, hψ]
      induction l using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => rw [map_add, hf, hg]
      | single σ r => simp
    show Function.Injective (Finsupp.linearCombination k (smallPbw q ℓ))
    intro l₁ l₂ h
    rw [hmono, ← Finsupp.apply_linearCombination, ← Finsupp.apply_linearCombination] at h
    have h0 : toSmall q ℓ (Finsupp.linearCombination k mono (l₁ - l₂)) = 0 := by
      rw [map_sub, map_sub]; exact sub_eq_zero.mpr h
    have := psi_eq_zero_of_toSmall hℓ h0
    rw [hinv] at this
    exact sub_eq_zero.mp this

open SmallBasis in
/-- The PBW monomials span `u_q(sl₂)`. -/
theorem smallPbw_span [IsSmallRoot q ℓ] : ⊤ ≤ Submodule.span k (Set.range (smallPbw q ℓ)) := by
  rintro y -
  obtain ⟨x, rfl⟩ := Small.toSmall_surjective (q := q) (ℓ := ℓ) y
  rcases Nat.lt_or_ge ℓ 2 with h | hℓ
  · obtain rfl : ℓ = 1 := by have := IsSmallRoot.pos q (ℓ := ℓ); omega
    have h1 : smallPbw q 1 (0, 0, 0) = 1 := by simp [smallPbw]
    rw [toSmall_eq_of_one, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
      ← h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · exact toSmall_mem_span (sq_ne_one q ℓ hℓ) x

variable (q ℓ) in
/-- The PBW basis `{F^a K^b E^c : a, c < ℓ, b ∈ ℤ/ℓ}` of `u_q(sl₂)`. -/
def smallPbwBasis [IsSmallRoot q ℓ] : Module.Basis (Fin ℓ × ZMod ℓ × Fin ℓ) k (SmallU q ℓ) :=
  .mk smallPbw_linearIndependent smallPbw_span

/-- The basis vector at `(a, b, c)` is the class of `F^a K^b E^c`. -/
theorem smallPbwBasis_apply [IsSmallRoot q ℓ] (σ : Fin ℓ × ZMod ℓ × Fin ℓ) :
    smallPbwBasis q ℓ σ =
      toSmall q ℓ (gen .F ^ (σ.1 : ℕ) * gen .K ^ σ.2.1.val * gen .E ^ (σ.2.2 : ℕ)) :=
  Module.Basis.mk_apply _ _ σ

/-- The basis `smallPbwBasis` is the family `smallPbw`. -/
theorem smallPbwBasis_eq [IsSmallRoot q ℓ] : ⇑(smallPbwBasis q ℓ) = smallPbw q ℓ :=
  funext fun σ => Module.Basis.mk_apply _ _ σ

/-- `u_q(sl₂)` is finite-dimensional. -/
instance SmallU.finite [IsSmallRoot q ℓ] : Module.Finite k (SmallU q ℓ) :=
  have := SmallBasis.neZero (q := q) (ℓ := ℓ)
  .of_basis (smallPbwBasis q ℓ)

/-- `dim u_q(sl₂) = ℓ³`. -/
theorem finrank_smallU [IsSmallRoot q ℓ] : Module.finrank k (SmallU q ℓ) = ℓ ^ 3 := by
  have := SmallBasis.neZero (q := q) (ℓ := ℓ)
  rw [Module.finrank_eq_card_basis (smallPbwBasis q ℓ)]
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  ring

/-- `K^b E^c = q^{2bc} E^c K^b` in `U q`. -/
theorem K_pow_mul_E_pow (b c : ℕ) :
    (gen .K ^ b * gen .E ^ c : U q) = qp q ^ (b * c) • (gen .E ^ c * gen .K ^ b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, K_mul_E_pow, smul_mul_assoc,
      smul_smul, mul_assoc, ← pow_succ', ← pow_add, Nat.succ_mul, add_comm (b * c)]

/-- `K^b F^a = q^{-2ba} F^a K^b` in `U q`. -/
theorem K_pow_mul_F_pow (b a : ℕ) :
    (gen .K ^ b * gen .F ^ a : U q) = qm q ^ (b * a) • (gen .F ^ a * gen .K ^ b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, K_mul_F_pow, smul_mul_assoc,
      smul_smul, mul_assoc, ← pow_succ', ← pow_add, Nat.succ_mul, add_comm (b * a)]

/-- `K (F^a K^n E^c) = q^{-2a} F^a K^{n+1} E^c` in `U q`. -/
theorem K_mul_mono (a n c : ℕ) : (gen .K * (gen .F ^ a * gen .K ^ n * gen .E ^ c) : U q) =
    qm q ^ a • (gen .F ^ a * gen .K ^ (n + 1) * gen .E ^ c) := by
  rw [← mul_assoc, ← mul_assoc, K_mul_F_pow, smul_mul_assoc, smul_mul_assoc,
    mul_assoc (gen .F ^ a) (gen .K), ← pow_succ']

/-- `(F^a K^n E^c) K = q^{-2c} F^a K^{n+1} E^c` in `U q`. -/
theorem mono_mul_K (a n c : ℕ) : (gen .F ^ a * gen .K ^ n * gen .E ^ c * gen .K : U q) =
    qm q ^ c • (gen .F ^ a * gen .K ^ (n + 1) * gen .E ^ c) := by
  rw [pow_succ]
  simp only [mul_assoc]
  rw [K_mul_E_pow]
  simp only [mul_smul_comm, smul_smul, ← mul_pow, qm2_mul_q2, one_pow, one_smul]

/-- In `u_q`, `K^n = K^{n mod ℓ}`. -/
theorem toSmall_K_pow_natCast [IsSmallRoot q ℓ] (n : ℕ) :
    toSmall q ℓ (gen .K ^ n : U q) = toSmall q ℓ (gen .K ^ (n : ZMod ℓ).val) := by
  have h := SmallBasis.toSmall_Kunit_zpow (q := q) (ℓ := ℓ) (n : ℤ)
  rwa [zpow_natCast, Units.val_pow_eq_pow_val, SmallBasis.Kunit_val, Int.cast_natCast] at h

/-- In `u_q(sl₂)` the exponent of `K` in `F^a K^n E^c` only matters mod `ℓ`. -/
theorem toSmall_mono_natCast [IsSmallRoot q ℓ] (a n c : ℕ) (b : ZMod ℓ) (h : (n : ZMod ℓ) = b) :
    toSmall q ℓ (gen .F ^ a * gen .K ^ n * gen .E ^ c : U q) =
      toSmall q ℓ (gen .F ^ a * gen .K ^ b.val * gen .E ^ c) := by
  rw [map_mul, map_mul, toSmall_K_pow_natCast, h, ← map_mul, ← map_mul]

/-- `K^b K^{b'} = K^{b + b'}` in `u_q`, exponents in `ℤ/ℓ`. -/
theorem toSmall_K_pow_val_mul [IsSmallRoot q ℓ] (b b' : ZMod ℓ) :
    toSmall q ℓ (gen .K ^ b.val * gen .K ^ b'.val : U q) = toSmall q ℓ (gen .K ^ (b + b').val) := by
  have := SmallBasis.neZero (q := q) (ℓ := ℓ)
  rw [← pow_add, toSmall_K_pow_natCast]
  simp

/-- `F · F^a K^b E^c = F^{a+1} K^b E^c`, zero if `a + 1 = ℓ`. -/
theorem F_mul_smallPbw [IsSmallRoot q ℓ] (σ : Fin ℓ × ZMod ℓ × Fin ℓ) :
    toSmall q ℓ (gen .F) * smallPbw q ℓ σ = if h : (σ.1 : ℕ) + 1 < ℓ then
      smallPbw q ℓ (⟨σ.1 + 1, h⟩, σ.2.1, σ.2.2) else 0 := by
  have := SmallBasis.neZero (q := q) (ℓ := ℓ)
  have e : (gen .F * (gen .F ^ (σ.1 : ℕ) * gen .K ^ σ.2.1.val * gen .E ^ (σ.2.2 : ℕ)) : U q) =
      pbw ((σ.1 : ℕ) + 1, (σ.2.1.val : ℤ), (σ.2.2 : ℕ)) := by
    simp only [pbw, zpow_natCast, Units.val_pow_eq_pow_val, SmallBasis.Kunit_val,
      pow_succ', mul_assoc]
  rw [smallPbw, ← map_mul, e, SmallBasis.toSmall_pbw]
  simp only [Fin.is_lt, and_true, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- `F^a K^b E^c · E = F^a K^b E^{c+1}`, zero if `c + 1 = ℓ`. -/
theorem smallPbw_mul_E [IsSmallRoot q ℓ] (σ : Fin ℓ × ZMod ℓ × Fin ℓ) :
    smallPbw q ℓ σ * toSmall q ℓ (gen .E) = if h : (σ.2.2 : ℕ) + 1 < ℓ then
      smallPbw q ℓ (σ.1, σ.2.1, ⟨σ.2.2 + 1, h⟩) else 0 := by
  have := SmallBasis.neZero (q := q) (ℓ := ℓ)
  have e : (gen .F ^ (σ.1 : ℕ) * gen .K ^ σ.2.1.val * gen .E ^ (σ.2.2 : ℕ) * gen .E : U q) =
      pbw ((σ.1 : ℕ), (σ.2.1.val : ℤ), (σ.2.2 : ℕ) + 1) := by
    simp only [pbw, zpow_natCast, Units.val_pow_eq_pow_val, SmallBasis.Kunit_val,
      pow_succ, mul_assoc]
  rw [smallPbw, ← map_mul, e, SmallBasis.toSmall_pbw]
  simp only [Fin.is_lt, true_and, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- `K · F^a K^b E^c = q^{-2a} F^a K^{b+1} E^c`. -/
theorem K_mul_smallPbw [IsSmallRoot q ℓ] (σ : Fin ℓ × ZMod ℓ × Fin ℓ) :
    toSmall q ℓ (gen .K) * smallPbw q ℓ σ =
      qm q ^ (σ.1 : ℕ) • smallPbw q ℓ (σ.1, σ.2.1 + 1, σ.2.2) := by
  have := SmallBasis.neZero (q := q) (ℓ := ℓ)
  rw [smallPbw, smallPbw, ← map_mul, K_mul_mono, map_smul, toSmall_mono_natCast]
  simp

/-- `F^a K^b E^c · K = q^{-2c} F^a K^{b+1} E^c`. -/
theorem smallPbw_mul_K [IsSmallRoot q ℓ] (σ : Fin ℓ × ZMod ℓ × Fin ℓ) :
    smallPbw q ℓ σ * toSmall q ℓ (gen .K) =
      qm q ^ (σ.2.2 : ℕ) • smallPbw q ℓ (σ.1, σ.2.1 + 1, σ.2.2) := by
  have := SmallBasis.neZero (q := q) (ℓ := ℓ)
  rw [smallPbw, smallPbw, ← map_mul, mono_mul_K, map_smul, toSmall_mono_natCast]
  simp

end UqSl2
