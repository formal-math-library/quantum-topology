import Canon.NumberTheory.ModularForms.HeckeAlgebra.Eisenstein
import Canon.NumberTheory.ModularForms.HeckeAlgebra.Integral
import Canon.Lemmas.ComplementaryLemmas.LFunction.Continuation
import Canon.Lemmas.ComplementaryLemmas.SymSquare.Newform
import Canon.Lemmas.ComplementaryLemmas.SymSquare.Value
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

open scoped MatrixGroups ModularForm TensorProduct Pointwise
open UpperHalfPlane CongruenceSubgroup ConjAct

noncomputable section

namespace EisensteinSanity

/-- `γ₅ = (2 1; 5 3) ∈ SL(2, ℤ)`. -/
def gammaFive : SL(2, ℤ) := ⟨!![2, 1; 5, 3], by norm_num [Matrix.det_fin_two_of]⟩

/-- `γ₄ = (4 1; 15 4) ∈ SL(2, ℤ)`. -/
def gammaFour : SL(2, ℤ) := ⟨!![4, 1; 15, 4], by norm_num [Matrix.det_fin_two_of]⟩

/-- `H = {±1} ≤ (ℤ/5ℤ)ˣ`. -/
def plusMinusOne : Subgroup (ZMod 5)ˣ := Subgroup.zpowers (-1)

/-- `Γ_⊥(N) = Γ₁(N)`. -/
theorem gammaH_bot (N : ℕ) : GammaH N ⊥ = Gamma1 N := by
  ext γ
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_bot, Units.ext_iff,
      MonoidHom.coe_toHomUnits, Units.val_one] at hx
    exact ⟨⟨x, Gamma1_mem'.2 hx⟩, trivial, rfl⟩
  · rintro ⟨x, -, rfl⟩
    refine ⟨x.1, ?_, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_bot]
    exact Units.ext (Gamma1_mem'.1 x.2)

/-- `Γ_⊤(N) = Γ₀(N)`. -/
theorem gammaH_top (N : ℕ) : GammaH N ⊤ = Gamma0 N := by
  ext γ
  constructor
  · rintro ⟨x, -, rfl⟩
    exact x.2
  · intro h
    exact ⟨⟨γ, h⟩, by simp, rfl⟩

/-- `γ₄ = (4 1; 15 4)`, with `d = 4 ≡ -1`, lies in `Γ_{±1}(5)`. -/
theorem gammaFour_mem_gammaH : gammaFour ∈ GammaH 5 plusMinusOne := by
  refine ⟨⟨gammaFour, by rw [Gamma0_mem]; decide⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap, plusMinusOne, Subgroup.mem_zpowers_iff]
  refine ⟨1, Units.ext ?_⟩
  simp [Gamma0Map, gammaFour]
  decide

/-- `γ₅ = (2 1; 5 3)`, with `d = 3 ≢ ±1`, does not lie in `Γ_{±1}(5)`. -/
theorem gammaFive_not_mem_gammaH : gammaFive ∉ GammaH 5 plusMinusOne := by
  rintro ⟨x, hx, hxγ⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_comap.1 hx)
  have hx1 : (x : SL(2, ℤ)) = gammaFive := hxγ
  have h3 : ((Gamma0Map 5).toHomUnits x : ZMod 5) = 3 := by
    simp [Gamma0Map, hx1, gammaFive]
  rcases Int.even_or_odd n with he | ho
  · rw [← hn, he.neg_one_zpow] at h3
    revert h3
    decide
  · rw [← hn, ho.neg_one_zpow] at h3
    revert h3
    decide

/-- In `X_{±1}(5)`, `γ₄ x` and `x` are the same point for every `x ∈ ℍ*`. -/
theorem xH_gammaFour_smul (x : ExtendedUpperHalfPlane) :
    (Quotient.mk _ ((⟨gammaFour, gammaFour_mem_gammaH⟩ : GammaH 5 plusMinusOne) • x) :
      ModularCurve.XH 5 plusMinusOne) = Quotient.mk _ x :=
  Quotient.sound ⟨⟨gammaFour, gammaFour_mem_gammaH⟩, rfl⟩

/-- `γ₅ ∈ Γ₁(1, 5) = Γ₀(5)`. -/
theorem gammaFive_mem_gamma1Gamma0 : gammaFive ∈ Gamma1Gamma0 1 5 :=
  ⟨(Gamma1_mem 1 _).2 (by simp [gammaFive]; decide), Gamma0_mem.2 (by simp [gammaFive]; decide)⟩

/-- `γ₅ ∉ Γ₁(5, 1) = Γ₁(5)` (its upper-left entry is `2 ≢ 1 mod 5`). -/
theorem gammaFive_not_mem_gamma1Gamma0 : gammaFive ∉ Gamma1Gamma0 5 1 := by
  intro h
  have h1 := ((Gamma1_mem 5 gammaFive).1 h.1).1
  revert h1
  simp [gammaFive]
  decide

/-- `Γ₁(N, 1) = Γ₁(N)`. -/
theorem gamma1Gamma0_one_right (N : ℕ) : Gamma1Gamma0 N 1 = Gamma1 N := by
  ext γ
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, Gamma0_mem.2 ?_⟩⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

/-- In `Y₁(1, 5) = Γ₀(5) \ ℍ`, `γ₅ z` and `z` are the same point. -/
theorem y1Gamma0_gammaFive_smul (z : ℍ) :
    (Quotient.mk _ ((⟨gammaFive, gammaFive_mem_gamma1Gamma0⟩ : Gamma1Gamma0 1 5) • z) :
      ModularCurve.Y1Gamma0 1 5) = Quotient.mk _ z :=
  Quotient.sound ⟨⟨gammaFive, gammaFive_mem_gamma1Gamma0⟩, rfl⟩

/-- In `X₁(1, 5) = Γ₀(5) \ ℍ*`, `γ₅ x` and `x` are the same point for every `x ∈ ℍ*`. -/
theorem x1Gamma0_gammaFive_smul (x : ExtendedUpperHalfPlane) :
    (Quotient.mk _ ((⟨gammaFive, gammaFive_mem_gamma1Gamma0⟩ : Gamma1Gamma0 1 5) • x) :
      ModularCurve.X1Gamma0 1 5) = Quotient.mk _ x :=
  Quotient.sound ⟨⟨gammaFive, gammaFive_mem_gamma1Gamma0⟩, rfl⟩

/-- If `g` normalises `Γ` (`Γ ≤ g⁻¹Γg`), `[Γ g Γ] f = f ∣[k] g`. -/
theorem heckeDoubleCoset_apply_of_le (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ)
    (g₀ : GL (Fin 2) ℚ) (hdet : 0 < (g₀.map (Rat.castHom ℝ)).det.val)
    (hle : (Γ : Subgroup (GL (Fin 2) ℝ)) ≤
      toConjAct (g₀.map (Rat.castHom ℝ))⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ)))
    (f : ModularForm Γ k) :
    ⇑(ModularForm.heckeDoubleCoset Γ k g₀ hdet f) = ⇑f ∣[k] g₀.map (Rat.castHom ℝ) := by
  have : Subsingleton ((Γ : Subgroup (GL (Fin 2) ℝ)) ⧸ (toConjAct (g₀.map (Rat.castHom ℝ))⁻¹ •
      (Γ : Subgroup (GL (Fin 2) ℝ))).subgroupOf Γ) := by
    rw [Subgroup.subgroupOf_eq_top.2 hle]
    exact QuotientGroup.subsingleton_quotient_top
  simp only [ModularForm.heckeDoubleCoset, LinearMap.coe_mk, AddHom.coe_mk, ModularForm.coe_trace]
  refine Eq.trans (Finset.sum_eq_single ⟦1⟧ ?_ ?_) ?_
  · intro b _ hb
    exact absurd (Subsingleton.elim b _) hb
  · intro h
    exact absurd (@Finset.mem_univ _ (Fintype.ofFinite _) _) h
  · rw [SlashInvariantForm.quotientFunc_mk]
    simp
    rfl

/-- `Γ_H(N)` is normalised by `Γ₀(N)`. -/
theorem gammaH_conj_mem {N : ℕ} {H : Subgroup (ZMod N)ˣ} {γ h : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (hh : h ∈ GammaH N H) : γ * h * γ⁻¹ ∈ GammaH N H := by
  obtain ⟨x, hx, rfl⟩ := hh
  refine ⟨⟨γ, hγ⟩ * x * ⟨γ, hγ⟩⁻¹, ?_, by simp⟩
  have hχ : (Gamma0Map N).toHomUnits (⟨γ, hγ⟩ * x * ⟨γ, hγ⟩⁻¹) = (Gamma0Map N).toHomUnits x := by
    rw [map_mul, map_mul, map_inv, mul_comm ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩), mul_assoc,
      mul_inv_cancel, mul_one]
  rw [SetLike.mem_coe, Subgroup.mem_comap, hχ]
  exact hx

/-- `γ_d = diamondMatrix N d ∈ Γ₀(N)`. -/
theorem diamondMatrix_mem_gamma0 (N : ℕ) [NeZero N] (d : (ZMod N)ˣ) :
    diamondMatrix N d ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [diamondMatrix]

/-- `γ_d ∈ Γ_H(N)` when `d ∈ H`: its lower-right entry is `≡ d mod N`. -/
theorem diamondMatrix_mem_gammaH {N : ℕ} [NeZero N] {H : Subgroup (ZMod N)ˣ} {d : (ZMod N)ˣ}
    (hd : d ∈ H) : diamondMatrix N d ∈ GammaH N H := by
  refine ⟨⟨_, diamondMatrix_mem_gamma0 N d⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap]
  convert hd
  exact Units.ext (by simp [Gamma0Map, diamondMatrix])

/-- `⟨d⟩ f = f ∣[k] γ_d`: the double coset `[Γ γ_d Γ]` collapses to one term. -/
theorem diamondOp_apply (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (k : ℤ) (d : (ZMod N)ˣ)
    (f : ModularForm (GammaH N H) k) :
    ⇑(ModularForm.diamondOp N H k d f) = ⇑f ∣[k] diamondMatrix N d := by
  have hg : (Matrix.SpecialLinearGroup.mapGL ℚ (diamondMatrix N d)).map (Rat.castHom ℝ) =
      Matrix.SpecialLinearGroup.mapGL ℝ (diamondMatrix N d) := by
    rw [show Rat.castHom ℝ = algebraMap ℚ ℝ from RingHom.ext_rat _ _,
      Matrix.SpecialLinearGroup.map_mapGL]
  refine (heckeDoubleCoset_apply_of_le _ _ _ _ ?_ f).trans ?_
  · rintro _ ⟨h, hh, rfl⟩
    rw [Subgroup.mem_smul_pointwise_iff_exists]
    refine ⟨Matrix.SpecialLinearGroup.mapGL ℝ (diamondMatrix N d * h * (diamondMatrix N d)⁻¹),
      Subgroup.mem_map_of_mem _ (gammaH_conj_mem (diamondMatrix_mem_gamma0 N d) hh), ?_⟩
    rw [hg, toConjAct_smul, map_mul, map_mul, map_inv]
    group
  · rw [hg]
    rfl

/-- `⟨d⟩ = 1` on `M_k(Γ_H(N))` for `d ∈ H`. -/
theorem diamondOp_eq_one_of_mem {N : ℕ} [NeZero N] {H : Subgroup (ZMod N)ˣ} (k : ℤ)
    {d : (ZMod N)ˣ} (hd : d ∈ H) : ModularForm.diamondOp N H k d = 1 := by
  refine LinearMap.ext fun f ↦ DFunLike.coe_injective ?_
  rw [diamondOp_apply, Module.End.one_apply]
  exact SlashInvariantFormClass.slash_action_eq f _
    (Subgroup.mem_map_of_mem _ (diamondMatrix_mem_gammaH hd))

/-- Every `⟨d⟩` lies in `T̃_ℤ`. -/
theorem diamondOp_mem_fullHeckeRing (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (d : (ZMod N)ˣ) : ModularForm.diamondOp N H 2 d ∈ ModularForm.fullHeckeRing N H :=
  Algebra.subset_adjoin (Or.inl ⟨d, rfl⟩)

/-- `T_p ∈ T̃_ℤ` for `p ∤ N` prime. -/
theorem heckeTp_mem_fullHeckeRing {N : ℕ} [NeZero N] (H : Subgroup (ZMod N)ˣ) {p : ℕ}
    (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ModularForm.heckeTp N H 2 p ∈ ModularForm.fullHeckeRing N H :=
  Algebra.subset_adjoin (Or.inr ⟨p, ⟨hp, hpN⟩, rfl⟩)

theorem heckeTp_apply_eq_heckeT {N : ℕ} [NeZero N] (H : Subgroup (ZMod N)ˣ) (p : Nat.Primes)
    (f : ModularForm (GammaH N H) 2) (f' : CuspForm (GammaH N H) 2) (hff' : ⇑f = ⇑f') :
    ⇑(ModularForm.heckeTp N H 2 p f) = ⇑(CuspForm.heckeT (GammaH N H) 2 p f') := by
  simp only [ModularForm.heckeTp, ModularForm.heckeDoubleCoset, CuspForm.heckeT,
    CuspForm.doubleCoset, LinearMap.coe_mk, AddHom.coe_mk, ModularForm.coe_trace,
    CuspForm.coe_trace]
  ext z
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  induction q using Quotient.inductionOn with
  | h r =>
    simp only [SlashInvariantForm.quotientFunc_mk, ModularForm.coe_translate, hff']
    rfl

/-- `f ∈ M₂(Γ_H(N), ℤ)` iff every `q`-coefficient of `f` at `∞` is an integer. -/
theorem mem_integralForms_iff (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (f : ModularForm (GammaH N H) 2) :
    f ∈ ModularForm.integralForms N H ↔ ∀ n, ∃ z : ℤ, (qExpansion 1 f).coeff n = z := by
  simp only [ModularForm.integralForms, AddSubgroup.mem_comap, Subring.mem_toAddSubgroup,
    RingHom.mem_range]
  change (∃ P, PowerSeries.map (Int.castRingHom ℂ) P = qExpansion 1 f) ↔ _
  constructor
  · rintro ⟨P, hP⟩ n
    exact ⟨P.coeff n, by rw [← hP, PowerSeries.coeff_map, eq_intCast]⟩
  · intro h
    choose z hz using h
    exact ⟨PowerSeries.mk z, by ext n; simp [hz]⟩

/-- A form with `a₁ = 1/2` is not in `M₂(Γ_H(N), ℤ)`. -/
theorem not_mem_integralForms_of_coeff_half (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (f : ModularForm (GammaH N H) 2) (hf : (qExpansion 1 f).coeff 1 = 1 / 2) :
    f ∉ ModularForm.integralForms N H := by
  intro hmem
  obtain ⟨z, hz⟩ := (mem_integralForms_iff N H f).1 hmem 1
  rw [hf] at hz
  have h2 : ((2 * z : ℤ) : ℂ) = 1 := by
    push_cast
    rw [← hz]
    norm_num
  have h2' : 2 * z = 1 := by exact_mod_cast h2
  omega

/-- A prime `p ≡ 1 mod N` does not divide `N`. -/
theorem not_dvd_of_modEq_one {N p : ℕ} (hp : p.Prime) (h : p ≡ 1 [MOD N]) : ¬ p ∣ N := by
  intro hpN
  have h1 : N ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_le).1 h.symm
  have h0 := Nat.eq_zero_of_dvd_of_lt (hpN.trans h1) (Nat.sub_lt hp.pos one_pos)
  have := hp.two_le
  omega

/-- `𝔫` is Eisenstein iff it is maximal and `1 ⊗ T_p - (p + 1) ∈ 𝔫` for all primes `p ≡ 1 mod N`. -/
theorem isEisensteinIdeal_iff {N : ℕ} [NeZero N] {H : Subgroup (ZMod N)ˣ} {A : Type*} [CommRing A]
    (n : Ideal (A ⊗[ℤ] ModularForm.fullHeckeRing N H)) :
    ModularForm.IsEisensteinIdeal N H A n ↔ n.IsMaximal ∧ ∀ (p : ℕ) (hp : p.Prime)
      (hpN : p ≡ 1 [MOD N]), (1 : A) ⊗ₜ[ℤ] (⟨_, heckeTp_mem_fullHeckeRing H hp
        (not_dvd_of_modEq_one hp hpN)⟩ : ModularForm.fullHeckeRing N H) -
        ((p + 1 : ℕ) : A ⊗[ℤ] ModularForm.fullHeckeRing N H) ∈ n := by
  refine ⟨fun h ↦ ⟨h.1, fun p hp hpN ↦ h.2 p hp hpN _ rfl⟩, fun h ↦ ⟨h.1, fun p hp hpN t ht ↦ ?_⟩⟩
  obtain rfl : t = ⟨_, heckeTp_mem_fullHeckeRing H hp (not_dvd_of_modEq_one hp hpN)⟩ :=
    Subtype.ext ht
  exact h.2 p hp hpN

/-- The unit ideal is not Eisenstein. -/
theorem not_isEisensteinIdeal_top {N : ℕ} [NeZero N] {H : Subgroup (ZMod N)ˣ} {A : Type*}
    [CommRing A] : ¬ ModularForm.IsEisensteinIdeal N H A ⊤ :=
  fun h ↦ h.1.ne_top rfl

/-- The kernel of a character `φ` of `T̃_k` with `φ(1 ⊗ T_p) = p + 1` for all primes `p ≡ 1 mod N`
is Eisenstein. -/
theorem isEisensteinIdeal_ker {N : ℕ} [NeZero N] {H : Subgroup (ZMod N)ˣ} {k : Type*} [Field k]
    (φ : k ⊗[ℤ] ModularForm.fullHeckeRing N H →+* k) (hφ : Function.Surjective φ)
    (hT : ∀ p : ℕ, p.Prime → p ≡ 1 [MOD N] → ∀ t : ModularForm.fullHeckeRing N H,
      (t : Module.End ℂ (ModularForm (GammaH N H) 2)) = ModularForm.heckeTp N H 2 p →
        φ ((1 : k) ⊗ₜ[ℤ] t) = ((p + 1 : ℕ) : k)) :
    ModularForm.IsEisensteinIdeal N H k (RingHom.ker φ) := by
  refine ⟨RingHom.ker_isMaximal_of_surjective φ hφ, fun p hp hpN t ht ↦ ?_⟩
  rw [RingHom.mem_ker, φ.map_sub, map_natCast φ, hT p hp hpN t ht, sub_self]

/-- The kernel of a character `φ` of `T̃_k` with `φ(1 ⊗ T_p) ≠ p + 1` for one prime `p ≡ 1 mod N`
is not Eisenstein, although it is maximal. -/
theorem not_isEisensteinIdeal_ker {N : ℕ} [NeZero N] {H : Subgroup (ZMod N)ˣ} {k : Type*}
    [Field k] (φ : k ⊗[ℤ] ModularForm.fullHeckeRing N H →+* k) (_hφ : Function.Surjective φ)
    {p : ℕ} (hp : p.Prime) (hpN : p ≡ 1 [MOD N]) (t : ModularForm.fullHeckeRing N H)
    (ht : (t : Module.End ℂ (ModularForm (GammaH N H) 2)) = ModularForm.heckeTp N H 2 p)
    (hne : φ ((1 : k) ⊗ₜ[ℤ] t) ≠ ((p + 1 : ℕ) : k)) :
    ¬ ModularForm.IsEisensteinIdeal N H k (RingHom.ker φ) := by
  rintro ⟨-, h⟩
  have := h p hp hpN t ht
  rw [RingHom.mem_ker, φ.map_sub, map_natCast φ, sub_eq_zero] at this
  exact hne this

/-- `G₂(Γ₁(N)) = E₂(Γ₁(N))`, the Eisenstein subspace of `nt-def-eisenstein-subspace`. -/
theorem eisensteinSubspaceOf_gamma1 (N : ℕ) :
    ModularForm.eisensteinSubspaceOf N (Gamma1 N) le_rfl = ModularForm.eisensteinSubspace N 2 := by
  ext f
  constructor
  · rintro ⟨g, hg, hgf⟩
    obtain rfl := DFunLike.coe_injective hgf
    exact hg
  · intro hf
    exact ⟨f, hf, rfl⟩

/-- Level change: a form of `G₂(Γ')` read at another level `Γ ⊇ Γ₁(N)` lies in `G₂(Γ)`. -/
theorem eisensteinSubspaceOf_of_coe_eq {N : ℕ} {Γ Γ' : Subgroup SL(2, ℤ)} (hΓ : Gamma1 N ≤ Γ)
    (hΓ' : Gamma1 N ≤ Γ') {f : ModularForm Γ' 2}
    (hf : f ∈ ModularForm.eisensteinSubspaceOf N Γ' hΓ')
    {f' : ModularForm Γ 2} (hff' : ⇑f' = ⇑f) : f' ∈ ModularForm.eisensteinSubspaceOf N Γ hΓ := by
  obtain ⟨g, hg, hgf⟩ := hf
  exact ⟨g, hg, hgf.trans hff'.symm⟩

/-- Degenerate level one: `G₂(SL(2, ℤ)) = 0`, as `M₂(SL(2, ℤ)) = 0`. -/
theorem eisensteinSubspaceOf_levelOne : ModularForm.eisensteinSubspaceOf 1 ⊤ le_top = ⊥ := by
  have e : Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ)) = 𝒮ℒ :=
    (MonoidHom.range_eq_map _).symm
  have : Subsingleton (ModularForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (⊤ : Subgroup SL(2, ℤ))) 2) := by
    rw [e]
    exact rank_zero_iff.1 ModularForm.levelOne_weight_two_rank_zero
  exact Subsingleton.elim _ _

/-- `G₂(Γ)` meets `S₂(Γ)` in `0` whenever `E₂(Γ₁(N))` meets `S₂(Γ₁(N))` in `0`. -/
theorem eisensteinSubspaceOf_inf_cuspFormSubmodule {N : ℕ} {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Gamma1 N ≤ Γ)
    (h : ModularForm.eisensteinSubspace N 2 ⊓ ModularForm.cuspFormSubmodule (Gamma1 N) 2 = ⊥) :
    ModularForm.eisensteinSubspaceOf N Γ hΓ ⊓ ModularForm.cuspFormSubmodule Γ 2 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
  obtain ⟨⟨g, hg, hgf⟩, hf⟩ := Submodule.mem_inf.1 hf
  have hg' : g ∈ ModularForm.cuspFormSubmodule (Gamma1 N) 2 := by
    rw [ModularForm.mem_cuspFormSubmodule_iff, ModularForm.isCuspForm_iff] at hf ⊢
    intro c hc
    rw [hgf]
    exact hf (hc.mono (Subgroup.map_mono hΓ))
  have hg0 : g = 0 := (Submodule.eq_bot_iff _).1 h g (Submodule.mem_inf.2 ⟨hg, hg'⟩)
  refine DFunLike.coe_injective ?_
  rw [← hgf, hg0]
  rfl

/-- For `p ∤ N`, `αβ = p`, so
`L_p(Sym² f, s) = ((1 - α²p^{-s})(1 - p^{1-s})(1 - β²p^{-s}))⁻¹`. -/
theorem symSquareEulerFactor_of_not_dvd {N : ℕ} (f : CuspForm (Gamma0 N) 2) {p : ℕ}
    (hp : p.Prime) (hpN : ¬ p ∣ N) (s α β : ℂ) (hsum : α + β = (qExpansion 1 f).coeff p)
    (hprod : α * β = p) :
    CuspForm.symSquareEulerFactor N f p s = ((1 - α ^ 2 * (p : ℂ) ^ (-s)) *
      (1 - (p : ℂ) ^ (1 - s)) * (1 - β ^ 2 * (p : ℂ) ^ (-s)))⁻¹ := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  rw [show (1 : ℂ) - s = 1 + -s by ring, Complex.cpow_add _ _ hp0, Complex.cpow_one]
  simp only [CuspForm.symSquareEulerFactor, if_neg hpN, ← hsum]
  generalize (p : ℂ) ^ (-s) = x
  rw [← hprod]
  congr 1
  ring

/-- Degenerate case: for `p ∣ N`, `L_p(Sym² f, s) = (1 - a_p² p^{-s})⁻¹`. -/
theorem symSquareEulerFactor_of_dvd {N : ℕ} (f : CuspForm (Gamma0 N) 2) {p : ℕ} (hpN : p ∣ N)
    (s : ℂ) : CuspForm.symSquareEulerFactor N f p s =
      (1 - (qExpansion 1 f).coeff p ^ 2 * (p : ℂ) ^ (-s))⁻¹ := by
  simp only [CuspForm.symSquareEulerFactor, if_pos hpN]
  congr 1
  ring

end EisensteinSanity

namespace ComplementaryLemmas.SymSquare

open CuspForm

variable {N : ℕ} (f : CuspForm (Gamma0 N) 2)

/-- For `Re s > 2` the symmetric square L-function is the Euler product.
Catalogue: nt-def-symmetric-square-l-function. -/
theorem symSquareLFunction_eq_tprod {s : ℂ} (hs : 2 < s.re) :
    symSquareLFunction N f s = ∏' p : Nat.Primes, symSquareEulerFactor N f p s := by
  rw [symSquareLFunction]
  split_ifs with h
  · rw [toMeromorphicNFOn_univ_apply h.choose_spec.1 (h.choose_spec.2 s hs).1,
      (h.choose_spec.2 s hs).2]
  · rfl

/-- Independence of the continuation: `L(Sym² f, s)` is the normal form of every `F` that is
meromorphic on `ℂ`, holomorphic for `Re s > 2`, and equal to the Euler product there.
Catalogue: nt-def-symmetric-square-l-function. -/
theorem symSquareLFunction_eq_toMeromorphicNFOn {F : ℂ → ℂ} (hF : MeromorphicOn F Set.univ)
    (h : ∀ s : ℂ, 2 < s.re →
      AnalyticAt ℂ F s ∧ F s = ∏' p : Nat.Primes, symSquareEulerFactor N f p s) :
    symSquareLFunction N f = toMeromorphicNFOn F Set.univ := by
  have h' : ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧ ∀ s : ℂ, 2 < s.re →
    AnalyticAt ℂ F s ∧ F s = ∏' p : Nat.Primes, symSquareEulerFactor N f p s := ⟨F, hF, h⟩
  rw [symSquareLFunction, dif_pos h']
  exact toMeromorphicNFOn_univ_congr h'.choose_spec.1 hF 2 fun s hs =>
    (h'.choose_spec.2 s hs).2.trans (h s hs).2.symm

/-- If an entire function `F` continues the Euler product, then `L(Sym² f, s) = F(s)` for every `s`,
as in the source.
Catalogue: nt-def-symmetric-square-l-function. -/
theorem symSquareLFunction_eq_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h : ∀ s : ℂ, 2 < s.re → F s = ∏' p : Nat.Primes, symSquareEulerFactor N f p s) :
    symSquareLFunction N f = F := by
  have hF' (s : ℂ) : AnalyticAt ℂ F s := hF.analyticAt s
  have hm : MeromorphicOn F Set.univ := fun s _ => (hF' s).meromorphicAt
  rw [symSquareLFunction_eq_toMeromorphicNFOn f hm fun s hs => ⟨hF' s, h s hs⟩]
  exact funext fun s => toMeromorphicNFOn_univ_apply hm (hF' s)

/-- The Euler factor of the zero form of level one. -/
theorem symSquareEulerFactor_one_zero (p : Nat.Primes) (s : ℂ) :
    symSquareEulerFactor 1 0 p s =
      ((1 - ((p : ℕ) : ℂ) ^ (-(s - 1))) * (1 + ((p : ℕ) : ℂ) ^ (-(s - 1))) ^ 2)⁻¹ := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.2.ne_zero
  have hp1 : ¬ (p : ℕ) ∣ 1 := fun h => p.2.one_lt.ne' (Nat.dvd_one.1 h)
  have ha : (qExpansion 1 (0 : CuspForm (Gamma0 1) 2)).coeff p = 0 :=
    congrArg (PowerSeries.coeff p) (qExpansion_zero 1)
  simp only [symSquareEulerFactor, if_neg hp1, ha]
  rw [show -(s - 1) = 1 + -s by ring, Complex.cpow_add _ _ hp0, Complex.cpow_one]
  congr 1
  ring

/-- The zero form of level one: for `Re s > 2` the Euler product is `ζ(2s - 2)² / ζ(s - 1)`. -/
theorem tprod_symSquareEulerFactor_one_zero {s : ℂ} (hs : 2 < s.re) :
    ∏' p : Nat.Primes, symSquareEulerFactor 1 0 p s =
      riemannZeta (2 * s - 2) * riemannZeta (2 * s - 2) / riemannZeta (s - 1) := by
  have h1 : 1 < (s - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have h2 : 1 < (2 * s - 2).re := by
    rw [Complex.sub_re, Complex.re_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
    linarith
  have key := ((riemannZeta_eulerProduct_hasProd h2).mul
    (riemannZeta_eulerProduct_hasProd h2)).div₀ (riemannZeta_eulerProduct_hasProd h1)
      (riemannZeta_ne_zero_of_one_lt_re h1)
  rw [← key.tprod_eq]
  refine tprod_congr fun p => ?_
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.2.ne_zero
  rw [symSquareEulerFactor_one_zero,
    show -(2 * s - 2) = ((2 : ℕ) : ℂ) * -(s - 1) by push_cast; ring, Complex.cpow_nat_mul]
  have hu : ‖((p : ℕ) : ℂ) ^ (-(s - 1))‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos]
    refine Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.2 p.2.one_lt) ?_
    rw [Complex.neg_re]
    linarith
  have h3 : 1 - ((p : ℕ) : ℂ) ^ (-(s - 1)) ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at hu
    exact lt_irrefl _ hu
  have h4 : 1 + ((p : ℕ) : ℂ) ^ (-(s - 1)) ≠ 0 := fun h => by
    rw [← neg_eq_of_add_eq_zero_right h, norm_neg, norm_one] at hu
    exact lt_irrefl _ hu
  rw [show 1 - (((p : ℕ) : ℂ) ^ (-(s - 1))) ^ 2 =
    (1 - ((p : ℕ) : ℂ) ^ (-(s - 1))) * (1 + ((p : ℕ) : ℂ) ^ (-(s - 1))) by ring]
  field_simp

/-- The value at `s = 1` for the zero form of level one is `ζ(0) = -1/2`, though every factor of the
Euler product vanishes there.
Catalogue: nt-def-symmetric-square-l-function. -/
theorem symSquareLFunction_one_zero_one : symSquareLFunction 1 0 1 = -1 / 2 := by
  let F (s : ℂ) : ℂ := riemannZeta (2 * s - 2) * riemannZeta (2 * s - 2) / riemannZeta (s - 1)
  have h2 (s : ℂ) : AnalyticAt ℂ (fun s : ℂ => 2 * s - 2) s :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  have h1 (s : ℂ) : AnalyticAt ℂ (fun s : ℂ => s - 1) s := analyticAt_id.sub analyticAt_const
  have hm : MeromorphicOn F Set.univ := fun s _ =>
    (((meromorphicAt_riemannZeta _).comp_analyticAt (h2 s)).mul
      ((meromorphicAt_riemannZeta _).comp_analyticAt (h2 s))).div
        ((meromorphicAt_riemannZeta _).comp_analyticAt (h1 s))
  have ha {s : ℂ} (h3 : 2 * s - 2 ≠ 1) (h4 : s - 1 ≠ 1) (h5 : riemannZeta (s - 1) ≠ 0) :
      AnalyticAt ℂ F s :=
    have h6 := AnalyticAt.comp (f := fun s : ℂ => 2 * s - 2) (analyticAt_riemannZeta h3) (h2 s)
    (h6.mul h6).div
      (AnalyticAt.comp (f := fun s : ℂ => s - 1) (analyticAt_riemannZeta h4) (h1 s)) h5
  have hF (s : ℂ) (hs : 2 < s.re) :
      AnalyticAt ℂ F s ∧ F s = ∏' p : Nat.Primes, symSquareEulerFactor 1 0 p s := by
    refine ⟨ha (fun h => ?_) (fun h => ?_) (riemannZeta_ne_zero_of_one_lt_re ?_),
      (tprod_symSquareEulerFactor_one_zero hs).symm⟩
    · have := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero, Complex.one_re] at this
      linarith
    · have := congrArg Complex.re h
      rw [Complex.sub_re, Complex.one_re] at this
      linarith
    · rw [Complex.sub_re, Complex.one_re]
      linarith
  have h0 : riemannZeta (1 - 1) = -1 / 2 := by rw [sub_self, riemannZeta_zero]
  rw [symSquareLFunction_eq_toMeromorphicNFOn 0 hm hF, toMeromorphicNFOn_univ_apply hm
    (ha (by norm_num) (by norm_num) (by rw [h0]; norm_num))]
  change riemannZeta (2 * 1 - 2) * riemannZeta (2 * 1 - 2) / riemannZeta (1 - 1) = -1 / 2
  rw [mul_one, sub_self, sub_self, riemannZeta_zero]
  norm_num

/-- **Real example.** For the newform `f` of weight two and level `32`, which has complex
multiplication by `ℤ[i]`, `L(Sym² f, s)` is the entire function `L(g, s) L(χ, s - 1)`, with `g` the
theta series of the squares of the primary Gaussian integers and `χ` the character modulo `4`.
Catalogue: nt-def-symmetric-square-l-function. -/
theorem symSquareLFunction_form :
    IsNewform CMForm.form ∧ symSquareLFunction 32 CMForm.form = CMForm.symSquareL :=
  ⟨CMForm.isNewform_form, symSquareLFunction_eq_of_differentiable _
    CMForm.differentiable_symSquareL fun _ hs => CMForm.symSquareL_eq_tprod hs⟩

/-- The value at `s = 2`, which the source uses, is not zero for this form.
Catalogue: nt-def-symmetric-square-l-function. -/
theorem symSquareLFunction_form_two_ne_zero : symSquareLFunction 32 CMForm.form 2 ≠ 0 := by
  rw [symSquareLFunction_form.2]
  exact CMForm.symSquareL_two_ne_zero

end ComplementaryLemmas.SymSquare

namespace EisensteinSanity

open ComplementaryLemmas.SymSquare CuspForm in
/-- The source's formula: for `Re s > 2`, `L(Sym² f, s)` is the product over primes of the factors
written with any roots `α_p, β_p` of `X² - a_p X + δ_p p`.
Catalogue: nt-def-symmetric-square-l-function. -/
theorem symSquareLFunction_eq_tprod_roots {N : ℕ} (f : CuspForm (Gamma0 N) 2) {s : ℂ}
    (hs : 2 < s.re) (α β : Nat.Primes → ℂ)
    (hsum : ∀ p, α p + β p = (qExpansion 1 f).coeff p)
    (hprod : ∀ p : Nat.Primes, α p * β p = if (p : ℕ) ∣ N then 0 else ((p : ℕ) : ℂ)) :
    symSquareLFunction N f s = ∏' p : Nat.Primes,
      ((1 - α p ^ 2 * ((p : ℕ) : ℂ) ^ (-s)) * (1 - α p * β p * ((p : ℕ) : ℂ) ^ (-s)) *
        (1 - β p ^ 2 * ((p : ℕ) : ℂ) ^ (-s)))⁻¹ := by
  rw [symSquareLFunction_eq_tprod f hs]
  refine tprod_congr fun p ↦ ?_
  simp only [symSquareEulerFactor, ← hsum p, ← hprod p]
  congr 1
  ring

end EisensteinSanity
