import Canon.NumberTheory.Iwasawa.EllipticUnits
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.TensorProduct.Free

noncomputable section

open ComplexConjugate NumberField PeriodPair
open scoped TensorProduct nonZeroDivisors

namespace EllipticUnitsSanity

/-- The periods of a `PeriodPair` are not real multiples of each other: `Im(ω₁ ω̄₂) ≠ 0`. -/
theorem im_mul_conj_ne_zero (L : PeriodPair) : (L.ω₁ * conj L.ω₂).im ≠ 0 := by
  intro hD
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hD
  have h := LinearIndependent.pair_iff.mp L.indep (L.ω₂.re * L.ω₂.re + L.ω₂.im * L.ω₂.im)
    (-(L.ω₁.re * L.ω₂.re + L.ω₁.im * L.ω₂.im)) (by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.zero_re]
        linear_combination (-L.ω₂.im) * hD
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.zero_im]
        linear_combination L.ω₂.re * hD)
  have hc : L.ω₂.re * L.ω₂.re = 0 := by
    nlinarith [h.1, mul_self_nonneg L.ω₂.re, mul_self_nonneg L.ω₂.im]
  have hd : L.ω₂.im * L.ω₂.im = 0 := by
    nlinarith [h.1, mul_self_nonneg L.ω₂.re, mul_self_nonneg L.ω₂.im]
  have h2 : L.ω₂ = 0 := Complex.ext (by simpa using hc) (by simpa using hd)
  exact L.indep.ne_zero 1 (by simpa using h2)

/-- `1` and `z` are `ℝ`-independent when `z` is not real. -/
theorem linearIndependent_one (z : ℂ) (hz : z.im ≠ 0) : LinearIndependent ℝ ![1, z] := by
  refine LinearIndependent.pair_iff.mpr fun s t h => ?_
  have h2 : t * z.im = 0 := by simpa using congrArg Complex.im h
  have ht : t = 0 := (mul_eq_zero.mp h2).resolve_right hz
  subst ht
  have h1 : s = 0 := by simpa using congrArg Complex.re h
  exact ⟨h1, rfl⟩

/-- If multiplication by a root of unity `u` preserves `L`, then `G_n(L) = 0` unless `uⁿ = 1`. -/
theorem G_eq_zero_of_mul_mem (L : PeriodPair) (u : ℂ) (k n : ℕ) (hk : u ^ (k + 1) = 1)
    (hmul : ∀ x ∈ L.lattice, u * x ∈ L.lattice) (hn : u ^ n ≠ 1) : L.G n = 0 := by
  have hpow : ∀ j : ℕ, ∀ x ∈ L.lattice, u ^ j * x ∈ L.lattice := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih => intro x hx; rw [pow_succ', mul_assoc]; exact hmul _ (ih x hx)
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨u * l, hmul _ l.2⟩
      invFun := fun l => ⟨u ^ k * l, hpow k _ l.2⟩
      left_inv := fun l => Subtype.ext (show u ^ k * (u * (l : ℂ)) = l by
        rw [← mul_assoc, ← pow_succ, hk, one_mul])
      right_inv := fun l => Subtype.ext (show u * (u ^ k * (l : ℂ)) = l by
        rw [← mul_assoc, ← pow_succ', hk, one_mul]) }
  have h : L.G n = (u ^ n)⁻¹ * L.G n := by
    calc L.G n = ∑' l : L.lattice, ((e l : ℂ) ^ n)⁻¹ :=
          (e.tsum_eq fun l : L.lattice => ((l : ℂ) ^ n)⁻¹).symm
      _ = ∑' l : L.lattice, (u ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹ :=
          tsum_congr fun l => show ((u * (l : ℂ)) ^ n)⁻¹ = _ by rw [mul_pow, mul_inv]
      _ = (u ^ n)⁻¹ * L.G n := tsum_mul_left
  have h' : (1 - (u ^ n)⁻¹) * L.G n = 0 := by linear_combination h
  refine (mul_eq_zero.mp h').resolve_left ?_
  rw [sub_eq_zero, eq_comm, inv_eq_one]
  exact hn

/-- The lattice `cL` spanned by `c ω₁, c ω₂` (`c ≠ 0`). -/
def scale (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) : PeriodPair where
  ω₁ := c * L.ω₁
  ω₂ := c * L.ω₂
  indep := LinearIndependent.pair_iff.mpr fun s t h => LinearIndependent.pair_iff.mp L.indep s t
    ((mul_eq_zero.mp (show c * (s • L.ω₁ + t • L.ω₂) = 0 by
      rw [← h]; simp only [Complex.real_smul]; ring)).resolve_left hc)

theorem scale_ω₁ (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) : (scale L c hc).ω₁ = c * L.ω₁ := rfl

theorem scale_ω₂ (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) : (scale L c hc).ω₂ = c * L.ω₂ := rfl

theorem mul_mem_scale (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) {x : ℂ} (hx : x ∈ L.lattice) :
    c * x ∈ (scale L c hc).lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx
  exact PeriodPair.mem_lattice.mpr ⟨m, n, by rw [scale_ω₁, scale_ω₂]; ring⟩

theorem inv_mul_mem_of_mem_scale (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) {x : ℂ}
    (hx : x ∈ (scale L c hc).lattice) : c⁻¹ * x ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx
  refine PeriodPair.mem_lattice.mpr ⟨m, n, ?_⟩
  rw [scale_ω₁, scale_ω₂, show (m : ℂ) * (c * L.ω₁) + n * (c * L.ω₂) =
    c * (m * L.ω₁ + n * L.ω₂) by ring, inv_mul_cancel_left₀ hc]

/-- `L ≃ cL`, `l ↦ c l`. -/
def scaleEquiv (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) : L.lattice ≃ (scale L c hc).lattice where
  toFun l := ⟨c * l, mul_mem_scale L c hc l.2⟩
  invFun l := ⟨c⁻¹ * l, inv_mul_mem_of_mem_scale L c hc l.2⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ hc (l : ℂ))
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ hc (l : ℂ))

theorem tsum_scale (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (f : ℂ → ℂ) :
    ∑' l : (scale L c hc).lattice, f l = ∑' l : L.lattice, f (c * l) :=
  ((scaleEquiv L c hc).tsum_eq fun l => f l).symm

theorem tprod_scale (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (f : ℂ → ℂ) :
    ∏' l : (scale L c hc).lattice, f l = ∏' l : L.lattice, f (c * l) :=
  ((scaleEquiv L c hc).tprod_eq fun l => f l).symm

theorem G_scale (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (n : ℕ) :
    (scale L c hc).G n = (c ^ n)⁻¹ * L.G n := by
  refine (tsum_scale L c hc fun x => (x ^ n)⁻¹).trans ?_
  rw [PeriodPair.G, ← tsum_mul_left]
  exact tsum_congr fun l => by simp only [mul_pow, mul_inv]

/-- The square lattice `ℤ + ℤi`. -/
def squareLattice : PeriodPair := ⟨1, Complex.I, linearIndependent_one _ (by simp)⟩

theorem squareLattice_ω₁ : squareLattice.ω₁ = 1 := rfl

theorem squareLattice_ω₂ : squareLattice.ω₂ = Complex.I := rfl

theorem mul_I_mem (x : ℂ) (hx : x ∈ squareLattice.lattice) :
    Complex.I * x ∈ squareLattice.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx
  refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
  rw [squareLattice_ω₁, squareLattice_ω₂]
  push_cast
  linear_combination (-(n : ℂ)) * Complex.I_sq

/-- `ρ = (-1 + i√3)/2 = e^{2πi/3}`. -/
def rho : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem rho_sq : rho ^ 2 = -1 - rho := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [rho, pow_two] <;> nlinarith [h3]

theorem rho_cube : rho ^ 3 = 1 := by linear_combination (rho - 1) * rho_sq

theorem rho_im_ne_zero : rho.im ≠ 0 := by
  show Real.sqrt 3 / 2 ≠ 0
  positivity

theorem rho_ne_one : rho ≠ 1 := fun h => rho_im_ne_zero (by rw [h, Complex.one_im])

/-- The hexagonal lattice `ℤ + ℤρ`. -/
def hexLattice : PeriodPair := ⟨1, rho, linearIndependent_one rho rho_im_ne_zero⟩

theorem hexLattice_ω₁ : hexLattice.ω₁ = 1 := rfl

theorem hexLattice_ω₂ : hexLattice.ω₂ = rho := rfl

theorem mul_rho_mem (x : ℂ) (hx : x ∈ hexLattice.lattice) : rho * x ∈ hexLattice.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx
  refine PeriodPair.mem_lattice.mpr ⟨-n, m - n, ?_⟩
  rw [hexLattice_ω₁, hexLattice_ω₂]
  push_cast
  linear_combination (-(n : ℂ)) * rho_sq

/-- `p` lies in the Jacobson radical of `ℤ_p ⊗_ℤ 𝒪_F`: every maximal ideal lies over `(p)`. -/
theorem natCast_mem_jacobson (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] :
    (p : ℤ_[p] ⊗[ℤ] 𝓞 F) ∈ (⊥ : Ideal (ℤ_[p] ⊗[ℤ] 𝓞 F)).jacobson := by
  rw [Ideal.jacobson, Submodule.mem_sInf]
  rintro m ⟨-, hm⟩
  have hc := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ_[p]) m
  have hp : (p : ℤ_[p]) ∈ Ideal.comap (algebraMap ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 F)) m := by
    rw [IsLocalRing.eq_maximalIdeal hc]; exact PadicInt.p_nonunit
  simpa using hp

/-- `ℤ_p ⊗_ℤ 𝒪_F` is `p`-adically separated for a number field `F`. -/
theorem eq_zero_of_forall_mem_span_pow (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [NumberField F] (x : ℤ_[p] ⊗[ℤ] 𝓞 F)
    (hx : ∀ k : ℕ, x ∈ Ideal.span {(p : ℤ_[p] ⊗[ℤ] 𝓞 F) ^ k}) : x = 0 := by
  let b := Algebra.TensorProduct.basis ℤ_[p] (RingOfIntegers.basis F)
  refine b.repr.injective ?_
  ext i
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hI : Ideal.span {(p : ℤ_[p])} ≠ ⊤ := by
    rw [← PadicInt.maximalIdeal_eq_span_p]; exact Ideal.IsMaximal.ne_top inferInstance
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ hI, Submodule.mem_iInf]
  intro k
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (hx k)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  refine ⟨b.repr y i, ?_⟩
  rw [← hy, ← map_natCast (algebraMap ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 F)), ← map_pow, mul_comm y,
    ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_comm _ _

/-- `ℤ_p ⊗_ℤ 𝒪_F` is a nonzero ring for a number field `F`. -/
theorem nontrivial_tensor (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [NumberField F] :
    Nontrivial (ℤ_[p] ⊗[ℤ] 𝓞 F) := by
  let b := Algebra.TensorProduct.basis ℤ_[p] (RingOfIntegers.basis F)
  have : Nonempty (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) := by
    rw [← Fintype.card_pos_iff, ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
    exact Module.finrank_pos
  obtain ⟨i⟩ := this
  exact nontrivial_of_ne _ _ (b.ne_zero i)

/-- A unit lies in the kernel of reduction modulo `p^k` iff it is `≡ 1 mod p^k`. -/
theorem mem_ker_span_pow_iff (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] (k : ℕ)
    (u : (ℤ_[p] ⊗[ℤ] 𝓞 F)ˣ) :
    u ∈ MonoidHom.ker (Units.map (Ideal.Quotient.mk
      (Ideal.span {(p : ℤ_[p] ⊗[ℤ] 𝓞 F) ^ k})).toMonoidHom) ↔
      (u : ℤ_[p] ⊗[ℤ] 𝓞 F) - 1 ∈ Ideal.span {(p : ℤ_[p] ⊗[ℤ] 𝓞 F) ^ k} := by
  rw [MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]
  change Ideal.Quotient.mk _ (u : ℤ_[p] ⊗[ℤ] 𝓞 F) = 1 ↔ _
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]

/-- In an imaginary quadratic `K ⊆ ℂ` the elements with real image are the rationals. -/
theorem exists_rat_eq_of_im_eq_zero (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra K ℂ] (hK : Module.finrank ℚ K = 2) (x : K) (hx : (algebraMap K ℂ x).im = 0) :
    ∃ q : ℚ, x = q := by
  by_contra hq
  simp only [not_exists] at hq
  have hli : LinearIndependent ℚ ![(1 : K), x] := by
    refine LinearIndependent.pair_iff.mpr fun s t h => ?_
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, Rat.smul_def, mul_one] at h
      exact ⟨by exact_mod_cast h, rfl⟩
    · exfalso
      apply hq (-s / t)
      rw [Rat.smul_def, Rat.smul_def, mul_one] at h
      push_cast
      field_simp
      linear_combination h
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [hK])
  apply IsTotallyComplex.complexEmbedding_not_isReal (algebraMap K ℂ)
  rw [ComplexEmbedding.isReal_iff]
  ext y
  have hy : y ∈ Submodule.span ℚ (Set.range ![(1 : K), x]) := hspan ▸ Submodule.mem_top
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.union_singleton, Set.pair_comm, Submodule.mem_span_pair] at hy
  obtain ⟨a, c, rfl⟩ := hy
  rw [ComplexEmbedding.conjugate_coe_eq, Complex.conj_eq_iff_im]
  simp [Rat.smul_def, hx]

/-- For `K` imaginary quadratic, every nonzero fractional ideal of `K` is, in `ℂ`, the lattice of a
`PeriodPair`: a `ℤ`-basis of it is `ℝ`-independent in `ℂ`. -/
theorem exists_periodPair_lattice_eq (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra K ℂ] (hK : Module.finrank ℚ K = 2) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ L : PeriodPair,
      (L.lattice : Set ℂ) = algebraMap K ℂ '' ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) := by
  set b := basisOfFractionalIdeal K I
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ I) = 2 := by
    rw [← Module.finrank_eq_card_basis b, hK]
  let e : Fin 2 ≃ Module.Free.ChooseBasisIndex ℤ I := (Fintype.equivFinOfCardEq hcard).symm
  have hb := b.linearIndependent.comp e e.injective
  have hb01 : LinearIndependent ℚ ![b (e 0), b (e 1)] := by
    convert hb using 1; ext j; fin_cases j <;> rfl
  have hne : algebraMap K ℂ (b (e 0)) ≠ 0 :=
    (map_ne_zero _).mpr (hb01.ne_zero 0)
  have indep : LinearIndependent ℝ ![algebraMap K ℂ (b (e 0)), algebraMap K ℂ (b (e 1))] := by
    refine LinearIndependent.pair_iff.mpr fun s t h => ?_
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, smul_eq_zero] at h
      exact ⟨h.resolve_right hne, rfl⟩
    · exfalso
      obtain ⟨q, hq⟩ := exists_rat_eq_of_im_eq_zero K hK (b (e 1) / b (e 0)) (by
        have h2 : algebraMap K ℂ (b (e 1)) = (-(s / t) : ℝ) * algebraMap K ℂ (b (e 0)) := by
          rw [Complex.real_smul, Complex.real_smul] at h
          have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
          push_cast
          rw [neg_mul, eq_neg_iff_add_eq_zero, div_mul_eq_mul_div, add_div' _ _ _ htc,
            div_eq_zero_iff]
          left
          linear_combination h
        rw [map_div₀, h2, mul_div_cancel_right₀ _ hne, Complex.ofReal_im])
      have := LinearIndependent.pair_iff.mp hb01 q (-1) (by
        rw [div_eq_iff (show b (e 0) ≠ 0 from hb01.ne_zero 0)] at hq
        rw [hq, Rat.smul_def, neg_one_smul]; ring)
      norm_num at this
  refine ⟨⟨_, _, indep⟩, ?_⟩
  have hr : Set.range b = {b (e 0), b (e 1)} := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  have hI : ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
      (Submodule.span ℤ {b (e 0), b (e 1)} : Set K) := by
    ext x
    rw [← hr, SetLike.mem_coe]
    exact (mem_span_basisOfFractionalIdeal K).symm
  let f : K →ₗ[ℤ] ℂ := (algebraMap K ℂ).toIntAlgHom.toLinearMap
  have hf : ({algebraMap K ℂ (b (e 0)), algebraMap K ℂ (b (e 1))} : Set ℂ) =
      f '' {b (e 0), b (e 1)} := (Set.image_pair _ _ _).symm
  rw [hI]
  change ((Submodule.span ℤ _ : Submodule ℤ ℂ) : Set ℂ) = f '' _
  rw [hf, Submodule.span_image, Submodule.map_coe]

/-- The finite part of a modulus is a nonzero ideal. -/
theorem finiteIdeal_ne_bot {K : Type*} [Field K] [NumberField K] (m : Modulus K) :
    m.finiteIdeal ≠ ⊥ := by
  rw [Modulus.finiteIdeal, Finsupp.prod, ← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  exact fun v _ => pow_ne_zero _ v.ne_bot

/-- `Δ(ℤ[i]) = g₂(ℤ[i])³`: the square lattice has `g₃ = 0`. -/
theorem discriminant_square : squareLattice.discriminant = squareLattice.g₂ ^ 3 := by
  have h6 : squareLattice.G 6 = 0 :=
    G_eq_zero_of_mul_mem squareLattice Complex.I 3 6 Complex.I_pow_four mul_I_mem (by
      rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, Complex.I_pow_four, one_mul, Complex.I_sq]
      norm_num)
  rw [PeriodPair.discriminant, PeriodPair.g₃, h6]
  ring

/-- `Δ(ℤ[ρ]) = -27 g₃(ℤ[ρ])²`: the hexagonal lattice has `g₂ = 0`. -/
theorem discriminant_hexagonal : hexLattice.discriminant = -27 * hexLattice.g₃ ^ 2 := by
  have h4 : hexLattice.G 4 = 0 :=
    G_eq_zero_of_mul_mem hexLattice rho 2 4 rho_cube mul_rho_mem (by
      rw [show rho ^ 4 = rho by linear_combination rho * rho_cube]
      exact rho_ne_one)
  rw [PeriodPair.discriminant, PeriodPair.g₂, h4]
  ring

/-- `Δ` has weight `12`: `Δ(cL) = c⁻¹² Δ(L)`. -/
theorem discriminant_scale (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) :
    (scale L c hc).discriminant = (c ^ 12)⁻¹ * L.discriminant := by
  simp only [PeriodPair.discriminant, PeriodPair.g₂, PeriodPair.g₃, G_scale]
  ring

/-- `ζ` is homogeneous of degree `-1`: `ζ(cz; cL) = c⁻¹ ζ(z; L)`. -/
theorem weierstrassZeta_scale (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    (scale L c hc).weierstrassZeta (c * z) = c⁻¹ * L.weierstrassZeta z := by
  refine (tsum_scale L c hc fun x => 1 / (c * z - x) + 1 / x + c * z / x ^ 2).trans ?_
  rw [PeriodPair.weierstrassZeta, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  simp only [div_eq_mul_inv, ← mul_sub, mul_inv, mul_pow]
  linear_combination (z * c⁻¹ * ((l : ℂ) ^ 2)⁻¹) * mul_inv_cancel₀ hc

/-- `ζ` is odd: `ζ(-z; L) = -ζ(z; L)`. -/
theorem weierstrassZeta_neg (L : PeriodPair) (z : ℂ) :
    L.weierstrassZeta (-z) = -L.weierstrassZeta z := by
  rw [PeriodPair.weierstrassZeta, PeriodPair.weierstrassZeta, ← tsum_neg,
    ← (Equiv.neg L.lattice).tsum_eq]
  refine tsum_congr fun l => ?_
  have hl : -z - -(l : ℂ) = -(z - l) := by ring
  simp only [Equiv.neg_apply, NegMemClass.coe_neg, hl, div_eq_mul_inv, inv_neg, neg_sq]
  ring

/-- `ζ(0; ℤ[i]) = 0` (the value at the pole is the junk value of the sum). -/
theorem weierstrassZeta_square_zero : squareLattice.weierstrassZeta 0 = 0 := by
  simp [PeriodPair.weierstrassZeta]

/-- `σ` vanishes on the lattice. -/
theorem weierstrassSigma_eq_zero_of_mem (L : PeriodPair) {w : ℂ} (hw : w ∈ L.lattice) :
    L.weierstrassSigma w = 0 := by
  rcases eq_or_ne w 0 with rfl | h0
  · rw [PeriodPair.weierstrassSigma, zero_mul]
  · rw [PeriodPair.weierstrassSigma, tprod_of_exists_eq_zero, mul_zero]
    exact ⟨⟨w, hw⟩, by simp [div_self h0]⟩

/-- `σ(1; ℤ[i]) = 0` (a non-multipliable product would give `1`). -/
theorem weierstrassSigma_square_one : squareLattice.weierstrassSigma 1 = 0 :=
  weierstrassSigma_eq_zero_of_mem _ squareLattice.ω₁_mem_lattice

/-- `σ` is homogeneous of degree `1`: `σ(cz; cL) = c σ(z; L)`. -/
theorem weierstrassSigma_scale (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    (scale L c hc).weierstrassSigma (c * z) = c * L.weierstrassSigma z := by
  have h1 : ∀ x : ℂ, c * z / (c * x) = z / x := fun x => mul_div_mul_left z x hc
  have h2 : ∀ x : ℂ, (c * z) ^ 2 / (2 * (c * x) ^ 2) = z ^ 2 / (2 * x ^ 2) := fun x => by
    rw [mul_pow, mul_pow, show 2 * (c ^ 2 * x ^ 2) = c ^ 2 * (2 * x ^ 2) by ring]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)
  have key : ∏' l : (scale L c hc).lattice,
      (1 - c * z / l) * Complex.exp (c * z / l + (c * z) ^ 2 / (2 * (l : ℂ) ^ 2)) =
      ∏' l : L.lattice, (1 - z / l) * Complex.exp (z / l + z ^ 2 / (2 * (l : ℂ) ^ 2)) :=
    (tprod_scale L c hc fun x =>
      (1 - c * z / x) * Complex.exp (c * z / x + (c * z) ^ 2 / (2 * x ^ 2))).trans
      (tprod_congr fun l => by simp only [h1, h2])
  rw [PeriodPair.weierstrassSigma, PeriodPair.weierstrassSigma, key, mul_assoc]

/-- `η(ω_i; L) = 2 ζ(ω_i/2; L)`: the `ℝ`-linear extension takes the quasi-periods at the periods. -/
theorem quasiPeriod_periods (L : PeriodPair) :
    L.quasiPeriod L.ω₁ = 2 * L.weierstrassZeta (L.ω₁ / 2) ∧
      L.quasiPeriod L.ω₂ = 2 * L.weierstrassZeta (L.ω₂ / 2) := by
  have hD : ((L.ω₁ * conj L.ω₂).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (im_mul_conj_ne_zero L)
  have h11 : (L.ω₁ * conj L.ω₁).im = 0 := by rw [Complex.mul_conj]; exact Complex.ofReal_im _
  have h22 : (L.ω₂ * conj L.ω₂).im = 0 := by rw [Complex.mul_conj]; exact Complex.ofReal_im _
  constructor
  · rw [PeriodPair.quasiPeriod, h11, Complex.ofReal_zero, zero_mul, add_zero,
      mul_div_cancel_left₀ _ hD]
  · rw [PeriodPair.quasiPeriod, h22, Complex.ofReal_zero, zero_mul, zero_add,
      mul_div_cancel_left₀ _ hD]

/-- `η(1; ℤ[i]) = 2 ζ(1/2; ℤ[i])`. -/
theorem quasiPeriod_square_one :
    squareLattice.quasiPeriod 1 = 2 * squareLattice.weierstrassZeta (1 / 2) :=
  (quasiPeriod_periods squareLattice).1

/-- `η` is homogeneous of degree `-1`: `η(cz; cL) = c⁻¹ η(z; L)`. -/
theorem quasiPeriod_scale (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    (scale L c hc).quasiPeriod (c * z) = c⁻¹ * L.quasiPeriod z := by
  have him : ∀ a b : ℂ, (c * a * conj (c * b)).im = Complex.normSq c * (a * conj b).im := by
    intro a b
    simp only [map_mul, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  have hN : (Complex.normSq c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hc).ne'
  have hD : ((L.ω₁ * conj L.ω₂).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (im_mul_conj_ne_zero L)
  have hz1 : c * L.ω₁ / 2 = c * (L.ω₁ / 2) := by ring
  have hz2 : c * L.ω₂ / 2 = c * (L.ω₂ / 2) := by ring
  rw [PeriodPair.quasiPeriod, PeriodPair.quasiPeriod, scale_ω₁, scale_ω₂, him, him, him, hz1, hz2,
    weierstrassZeta_scale, weierstrassZeta_scale]
  push_cast
  rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero hN hD) hD]
  ring

/-- `θ` is homogeneous of degree `0`: `θ(cz; cL) = θ(z; L)`. -/
theorem robertTheta_scale (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    (scale L c hc).robertTheta (c * z) = L.robertTheta z := by
  rw [PeriodPair.robertTheta, PeriodPair.robertTheta, discriminant_scale, quasiPeriod_scale,
    weierstrassSigma_scale,
    show -6 * (c⁻¹ * L.quasiPeriod z) * (c * z) = -6 * L.quasiPeriod z * z * (c⁻¹ * c) by ring,
    inv_mul_cancel₀ hc, mul_one, mul_pow]
  linear_combination (L.discriminant * Complex.exp (-6 * L.quasiPeriod z * z) *
    L.weierstrassSigma z ^ 12) * inv_mul_cancel₀ (pow_ne_zero 12 hc)

/-- `θ` vanishes on the lattice. -/
theorem robertTheta_eq_zero_of_mem (L : PeriodPair) {w : ℂ} (hw : w ∈ L.lattice) :
    L.robertTheta w = 0 := by
  rw [PeriodPair.robertTheta, weierstrassSigma_eq_zero_of_mem L hw]
  simp

/-- `θ(1; ℤ[i]) = 0`. -/
theorem robertTheta_square_one : squareLattice.robertTheta 1 = 0 :=
  robertTheta_eq_zero_of_mem _ squareLattice.ω₁_mem_lattice

/-- Over `K = ℚ` no lattice `𝔤 ⊆ ℚ ⊆ ℂ` is a period lattice, so the generating set is empty. -/
theorem ellipticUnits_rat_eq_comap_bot (F : IntermediateField ℚ ℂ) :
    ellipticUnits ℚ F =
      Subgroup.comap (Units.map ((algebraMap F ℂ).comp (algebraMap (𝓞 F) F)).toMonoidHom) ⊥ := by
  rw [ellipticUnits]
  congr 1
  refine le_antisymm ((Subgroup.closure_le (K := ⊥)).mpr ?_) bot_le
  rintro u ⟨m, 𝔞, L, L', hΘ, σ, -, -, -, hL, -, -⟩
  exfalso
  have h1 : L.ω₁ ∈ (L.lattice : Set ℂ) := L.ω₁_mem_lattice
  have h2 : L.ω₂ ∈ (L.lattice : Set ℂ) := L.ω₂_mem_lattice
  rw [hL] at h1 h2
  obtain ⟨q₁, -, hq₁⟩ := h1
  obtain ⟨q₂, -, hq₂⟩ := h2
  apply im_mul_conj_ne_zero L
  rw [← hq₁, ← hq₂, eq_ratCast, eq_ratCast]
  simp

/-- Over `K = ℚ` (outside the imaginary quadratic regime) the group of elliptic units is trivial. -/
theorem ellipticUnits_rat (F : IntermediateField ℚ ℂ) : ellipticUnits ℚ F = ⊥ := by
  rw [ellipticUnits_rat_eq_comap_bot, MonoidHom.comap_bot, MonoidHom.ker_eq_bot_iff]
  exact Units.map_injective ((algebraMap F ℂ).injective.comp RingOfIntegers.coe_injective)

/-- API (the definition's membership in a generator; not a test of it): a unit of `𝒪_F` equal to a
generator `N_{K(𝔤)/K(𝔤) ∩ F}(σ Θ(1; 𝔤, 𝔞))` is an elliptic unit. -/
theorem mem_ellipticUnits_of_eq (K : Type*) [Field K] [NumberField K] [Algebra K ℂ]
    (F : IntermediateField K ℂ) (m : Modulus K) (𝔞 : Ideal (𝓞 K)) (L L' : PeriodPair)
    (hΘ : L.robertTheta 1 ^ Ideal.absNorm 𝔞 / L'.robertTheta 1 ∈ m.rayClassField ℂ)
    (σ : m.rayClassField ℂ ≃ₐ[K] m.rayClassField ℂ) (hm : m.infinite = ∅)
    (hg : m.finiteIdeal ≠ ⊤) (ha : 𝔞 ⊔ Ideal.span {(6 : 𝓞 K)} * m.finiteIdeal = ⊤)
    (hL : (L.lattice : Set ℂ) = algebraMap K ℂ '' (algebraMap (𝓞 K) K '' m.finiteIdeal))
    (hL' : (L'.lattice : Set ℂ) = algebraMap K ℂ '' {x : K | ∀ a ∈ 𝔞,
        x * algebraMap (𝓞 K) K a ∈ algebraMap (𝓞 K) K '' m.finiteIdeal})
    (u : (𝓞 F)ˣ)
    (hu : ((Units.map ((algebraMap F ℂ).comp (algebraMap (𝓞 F) F)).toMonoidHom u : ℂˣ) : ℂ) =
      Algebra.norm ↥(m.rayClassField ℂ ⊓ F)
        (⟨σ ⟨_, hΘ⟩, (σ ⟨_, hΘ⟩).2⟩ : IntermediateField.extendScalars
          (inf_le_left : m.rayClassField ℂ ⊓ F ≤ m.rayClassField ℂ))) :
    u ∈ ellipticUnits K F :=
  Subgroup.subset_closure ⟨m, 𝔞, L, L', hΘ, σ, hm, hg, ha, hL, hL', hu⟩

/-- In the regime (`K` imaginary quadratic) the lattice clauses of a generator hold together: for
every modulus `m` and nonzero `𝔞` there are period pairs with lattices `𝔤` and `(𝔤 : 𝔞) = 𝔞⁻¹𝔤`. -/
theorem exists_periodPair_generator_lattices (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] [Algebra K ℂ] (hK : Module.finrank ℚ K = 2) (m : Modulus K)
    (𝔞 : Ideal (𝓞 K)) (h𝔞 : 𝔞 ≠ ⊥) :
    ∃ L L' : PeriodPair,
      (L.lattice : Set ℂ) = algebraMap K ℂ '' (algebraMap (𝓞 K) K '' m.finiteIdeal) ∧
      (L'.lattice : Set ℂ) = algebraMap K ℂ '' {x : K | ∀ a ∈ 𝔞,
        x * algebraMap (𝓞 K) K a ∈ algebraMap (𝓞 K) K '' m.finiteIdeal} := by
  have hg : (m.finiteIdeal : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (finiteIdeal_ne_bot m)
  have ha : (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr h𝔞
  have hgs : ((m.finiteIdeal : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
      algebraMap (𝓞 K) K '' m.finiteIdeal := by
    ext x; exact FractionalIdeal.mem_coeIdeal _
  obtain ⟨L, hL⟩ := exists_periodPair_lattice_eq K hK (Units.mk0 _ hg)
  obtain ⟨L', hL'⟩ := exists_periodPair_lattice_eq K hK (Units.mk0 _ (div_ne_zero hg ha))
  refine ⟨L, L', hL.trans (by rw [Units.val_mk0, hgs]), hL'.trans ?_⟩
  rw [Units.val_mk0]
  congr 1
  ext x
  rw [SetLike.mem_coe, FractionalIdeal.mem_div_iff_of_ne_zero ha, Set.mem_ofPred_eq, ← hgs]
  constructor
  · intro h a ha'
    exact h _ ((FractionalIdeal.mem_coeIdeal _).mpr ⟨a, ha', rfl⟩)
  · rintro h _ hy
    obtain ⟨a, ha', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
    exact h a ha'

/-- In the regime the generators are basis-free: if for every pair of period pairs realising `𝔤`
and `𝔞⁻¹𝔤` the value `Θ(1; 𝔤, 𝔞)` lies in `K(𝔤)` and the unit `u` is the norm of its conjugate by
`σ`, then `u` is an elliptic unit. (Outside the regime no period pair realises `𝔤` and the
hypothesis is empty: see `ellipticUnits_rat`.) -/
theorem mem_ellipticUnits_of_forall_lattices (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] [Algebra K ℂ] (hK : Module.finrank ℚ K = 2) (F : IntermediateField K ℂ)
    (m : Modulus K) (𝔞 : Ideal (𝓞 K)) (σ : m.rayClassField ℂ ≃ₐ[K] m.rayClassField ℂ)
    (hm : m.infinite = ∅) (hg : m.finiteIdeal ≠ ⊤)
    (ha : 𝔞 ⊔ Ideal.span {(6 : 𝓞 K)} * m.finiteIdeal = ⊤) (h𝔞 : 𝔞 ≠ ⊥) (u : (𝓞 F)ˣ)
    (hu : ∀ L L' : PeriodPair,
      (L.lattice : Set ℂ) = algebraMap K ℂ '' (algebraMap (𝓞 K) K '' m.finiteIdeal) →
      (L'.lattice : Set ℂ) = algebraMap K ℂ '' {x : K | ∀ a ∈ 𝔞,
        x * algebraMap (𝓞 K) K a ∈ algebraMap (𝓞 K) K '' m.finiteIdeal} →
      ∃ hΘ : L.robertTheta 1 ^ Ideal.absNorm 𝔞 / L'.robertTheta 1 ∈ m.rayClassField ℂ,
        ((Units.map ((algebraMap F ℂ).comp (algebraMap (𝓞 F) F)).toMonoidHom u : ℂˣ) : ℂ) =
          Algebra.norm ↥(m.rayClassField ℂ ⊓ F)
            (⟨σ ⟨_, hΘ⟩, (σ ⟨_, hΘ⟩).2⟩ : IntermediateField.extendScalars
              (inf_le_left : m.rayClassField ℂ ⊓ F ≤ m.rayClassField ℂ))) :
    u ∈ ellipticUnits K F := by
  obtain ⟨L, L', hL, hL'⟩ := exists_periodPair_generator_lattices K hK m 𝔞 h𝔞
  obtain ⟨hΘ, hu'⟩ := hu L L' hL hL'
  exact mem_ellipticUnits_of_eq K F m 𝔞 L L' hΘ σ hm hg ha hL hL' u hu'

/-- For `E/F` Galois the layer `F_0` is `⊥ : IntermediateField F Ω`, as a subfield of `Ω/K`. -/
theorem zpLayerLift_zero_eq_restrictScalars_bot {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (p : ℕ) (F : IntermediateField K Ω) (E : IntermediateField F Ω) [IsGalois F E] :
    IntermediateField.zpLayerLift p F E 0 =
      IntermediateField.restrictScalars K (⊥ : IntermediateField F Ω) := by
  have h0 : IntermediateField.zpLayer p F E 0 = ⊥ := by
    simp only [IntermediateField.zpLayer, pow_zero, pow_one, Set.range_id', Subgroup.closure_univ]
    exact InfiniteGalois.fixedField_bot
  rw [IntermediateField.zpLayerLift, h0, IntermediateField.lift_bot]

/-- For `E/F` Galois the layer `F_0` is `F` itself. -/
theorem zpLayerLift_zero {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (p : ℕ) (F : IntermediateField K Ω) (E : IntermediateField F Ω) [IsGalois F E] :
    IntermediateField.zpLayerLift p F E 0 = F := by
  rw [zpLayerLift_zero_eq_restrictScalars_bot, IntermediateField.restrictScalars_bot_eq_self]

/-- The layers increase: `F_n ⊆ F_{n+1}`. -/
theorem zpLayerLift_le_succ {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (p : ℕ) (F : IntermediateField K Ω) (E : IntermediateField F Ω) (n : ℕ) :
    IntermediateField.zpLayerLift p F E n ≤ IntermediateField.zpLayerLift p F E (n + 1) := by
  refine (IntermediateField.restrictScalars_le_iff K).mpr (IntermediateField.map_mono _
    (IntermediateField.fixedField_antitone ((Subgroup.closure_le _).mpr ?_)))
  rintro _ ⟨σ, rfl⟩
  exact Subgroup.subset_closure ⟨σ ^ p, by simp only [← pow_mul, ← pow_succ']⟩

/-- `u ∈ U_F` iff `u - 1` lies in the Jacobson radical. -/
theorem mem_principalLocalUnits_iff (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    (u : (ℤ_[p] ⊗[ℤ] 𝓞 F)ˣ) :
    u ∈ principalLocalUnits p F ↔ (u : ℤ_[p] ⊗[ℤ] 𝓞 F) - 1 ∈ (⊥ : Ideal _).jacobson := by
  rw [principalLocalUnits, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]
  change Ideal.Quotient.mk _ (u : ℤ_[p] ⊗[ℤ] 𝓞 F) = 1 ↔ _
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]

/-- The units `≡ 1 mod p` are principal: `p` lies in every maximal ideal of `ℤ_p ⊗ 𝒪_F`. -/
theorem ker_mod_p_le_principalLocalUnits (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] :
    MonoidHom.ker (Units.map (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p] ⊗[ℤ] 𝓞 F)})).toMonoidHom)
      ≤ principalLocalUnits p F := by
  intro u hu
  rw [MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one] at hu
  change Ideal.Quotient.mk _ (u : ℤ_[p] ⊗[ℤ] 𝓞 F) = 1 at hu
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hu
  obtain ⟨a, ha⟩ := hu
  rw [mem_principalLocalUnits_iff, ← ha]
  exact Ideal.mul_mem_left _ _ (natCast_mem_jacobson p F)

/-- For `p` odd, `-1` is not a principal unit (`U_F` is a pro-`p` group). -/
theorem neg_one_not_mem_principalLocalUnits (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (F : Type*)
    [Field F] [NumberField F] : (-1 : (ℤ_[p] ⊗[ℤ] 𝓞 F)ˣ) ∉ principalLocalUnits p F := by
  have := nontrivial_tensor p F
  intro h
  rw [mem_principalLocalUnits_iff] at h
  have h2 : (2 : ℤ_[p] ⊗[ℤ] 𝓞 F) ∈ (⊥ : Ideal _).jacobson := by
    have := Submodule.neg_mem _ h
    rw [Units.val_neg, Units.val_one] at this
    convert this using 1
    ring
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  obtain ⟨k, hk⟩ := hodd
  have h1 : (1 : ℤ_[p] ⊗[ℤ] 𝓞 F) ∈ (⊥ : Ideal _).jacobson := by
    have hc : (p : ℤ_[p] ⊗[ℤ] 𝓞 F) = ((2 * k + 1 : ℕ) : ℤ_[p] ⊗[ℤ] 𝓞 F) :=
      congrArg (fun n : ℕ => (n : ℤ_[p] ⊗[ℤ] 𝓞 F)) hk
    push_cast at hc
    have : (1 : ℤ_[p] ⊗[ℤ] 𝓞 F) = (p : ℤ_[p] ⊗[ℤ] 𝓞 F) - k * 2 := by
      linear_combination -hc
    rw [this]
    exact sub_mem (natCast_mem_jacobson p F) (Ideal.mul_mem_left _ _ h2)
  rw [← Ideal.eq_top_iff_one, Ideal.jacobson_eq_top_iff] at h1
  exact bot_ne_top h1

/-- Over `ℚ` at `p = 3` (`ℤ_3 ⊗ ℤ = ℤ_3`): `-1 ∉ U` and `1 + 3 = 4 ∈ U`. -/
theorem principalLocalUnits_three_rat :
    (-1 : (ℤ_[3] ⊗[ℤ] 𝓞 ℚ)ˣ) ∉ principalLocalUnits 3 ℚ ∧
      (IsUnit.unit (Ideal.mem_jacobson_bot.mp (natCast_mem_jacobson 3 ℚ) 1)) ∈
        principalLocalUnits 3 ℚ := by
  refine ⟨neg_one_not_mem_principalLocalUnits 3 (by norm_num) ℚ, ?_⟩
  rw [mem_principalLocalUnits_iff, IsUnit.unit_spec, mul_one, add_sub_cancel_right]
  exact natCast_mem_jacobson 3 ℚ

/-- Along the identity the semi-local norm is `Algebra.norm` of `ℤ_p ⊗ 𝒪_F` over itself. -/
theorem layerNorm_self (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] :
    layerNorm p (RingHom.id F) = Algebra.norm (ℤ_[p] ⊗[ℤ] 𝓞 F) := by
  have h : (RingOfIntegers.mapRingHom (RingHom.id F)).toIntAlgHom = AlgHom.id ℤ (𝓞 F) := by
    ext x; rfl
  unfold layerNorm
  congr
  rw [h, Algebra.TensorProduct.map_id]
  rfl

/-- Along the identity (an extension of degree `1`) the norm is the identity, not the junk `1`. -/
theorem layerNorm_id (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] :
    layerNorm p (RingHom.id F) = MonoidHom.id _ := by
  rw [layerNorm_self, Algebra.norm_self]

/-- `C̄_F ⊆ U_F`: the closure is taken inside the principal units. -/
theorem ellipticUnitsClosure_le_principalLocalUnits (K : Type*) [Field K] [NumberField K]
    [Algebra K ℂ] (p : ℕ) [Fact p.Prime] (F : IntermediateField K ℂ) :
    ellipticUnitsClosure K p F ≤ principalLocalUnits p F := by
  intro u hu
  have h1 := (Subgroup.mem_iInf.mp hu) 1
  refine (show _ ≤ principalLocalUnits p F from sup_le inf_le_right ?_) h1
  intro v hv
  rw [mem_ker_span_pow_iff, pow_one, Ideal.mem_span_singleton'] at hv
  obtain ⟨a, ha⟩ := hv
  rw [mem_principalLocalUnits_iff, ← ha]
  exact Ideal.mul_mem_left _ _ (natCast_mem_jacobson p F)

/-- Over `K = ℚ` and `F` a number field, `C̄_F` is trivial: the `p`-adic closure of `{1}` is
`{1}`, as `ℤ_p ⊗ 𝒪_F` is `p`-adically separated. -/
theorem ellipticUnitsClosure_rat (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ F] : ellipticUnitsClosure ℚ p F = ⊥ := by
  have : NumberField F := {}
  refine (Subgroup.eq_bot_iff_forall _).mpr fun u hu => ?_
  have hk : ∀ k : ℕ, (u : ℤ_[p] ⊗[ℤ] 𝓞 F) - 1 ∈ Ideal.span {(p : ℤ_[p] ⊗[ℤ] 𝓞 F) ^ k} := by
    intro k
    have h := (Subgroup.mem_iInf.mp hu) k
    rw [ellipticUnits_rat, Subgroup.map_bot, bot_inf_eq, bot_sup_eq] at h
    exact (mem_ker_span_pow_iff p F k u).mp h
  exact Units.ext (sub_eq_zero.mp (eq_zero_of_forall_mem_span_pow p F _ hk))

/-- `C_∞ ⊆ ∏_n U_{F_n}`: each component of `C_∞` is a principal local unit. -/
theorem ellipticUnitsInfty_le_pi (K : Type*) [Field K] [NumberField K] [Algebra K ℂ] (p : ℕ)
    [Fact p.Prime] (F : IntermediateField K ℂ) (E : IntermediateField F ℂ) :
    ellipticUnitsInfty K p F E ≤
      Subgroup.pi Set.univ fun n => principalLocalUnits p (IntermediateField.zpLayerLift p F E n) :=
  fun _ hx n _ => ellipticUnitsClosure_le_principalLocalUnits K p _ (hx.1 n (Set.mem_univ n))

/-- The components of an element of `C_∞` are norm-coherent: `N(u_{n+1}) = u_n`. -/
theorem ellipticUnitsInfty_norm (K : Type*) [Field K] [NumberField K] [Algebra K ℂ] (p : ℕ)
    [Fact p.Prime] (F : IntermediateField K ℂ) (E : IntermediateField F ℂ)
    (x : ∀ n, (ℤ_[p] ⊗[ℤ] 𝓞 (IntermediateField.zpLayerLift p F E n))ˣ)
    (hx : x ∈ ellipticUnitsInfty K p F E) (n : ℕ) :
    Units.map (layerNorm p (IntermediateField.inclusion (zpLayerLift_le_succ p F E n)).toRingHom)
      (x (n + 1)) = x n :=
  congrFun hx.2 n

/-- Over `K = ℚ`, with every layer a number field, `C_∞` is trivial. -/
theorem ellipticUnitsInfty_rat (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ ℂ)
    (E : IntermediateField F ℂ)
    (hE : ∀ n, FiniteDimensional ℚ (IntermediateField.zpLayerLift p F E n)) :
    ellipticUnitsInfty ℚ p F E = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx => funext fun n => ?_
  have := hE n
  have h : x n ∈ ellipticUnitsClosure ℚ p _ := hx.1 n (Set.mem_univ n)
  rw [ellipticUnitsClosure_rat] at h
  exact (Subgroup.mem_bot.mp h)

end EllipticUnitsSanity
