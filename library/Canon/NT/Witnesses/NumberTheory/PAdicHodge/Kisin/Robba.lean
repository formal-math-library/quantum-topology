import Canon.NumberTheory.PAdicHodge.Kisin.Robba.Sanity
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

noncomputable section

open Filter Topology PowerSeries PowerSeries.openUnitDiscAlgebra CategoryTheory

namespace NT.Witnesses.NumberTheory.PAdicHodge.Kisin.Robba

/-- `σ = id`, the Frobenius of `ℚ_2 = W(𝔽_2)[1/2]`. -/
abbrev σ₂ : ℚ_[2] →+* ℚ_[2] := RingHom.id ℚ_[2]

theorem hσ₂ : ∀ a : ℚ_[2], ‖σ₂ a‖ = ‖a‖ := fun _ => rfl

/-- The Eisenstein polynomial `E(u) = u - 2` of the uniformiser `π = 2` of `K = ℚ_2`. -/
abbrev E₂ : Polynomial ℚ_[2] := Polynomial.X - Polynomial.C 2

local notation "𝒪" => openUnitDiscAlgebra ℚ_[2]

local notation "φ₂" => openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2

/-- A product of two null families is null on the product index. -/
theorem tendsto_mul_prod {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ}
    (hx : Tendsto x cofinite (𝓝 0)) (hy : Tendsto y cofinite (𝓝 0)) :
    Tendsto (fun q : ι × κ => x q.1 * y q.2) cofinite (𝓝 0) := by
  obtain ⟨A, hA⟩ := hx.norm.bddAbove_range_of_cofinite
  obtain ⟨B, hB⟩ := hy.norm.bddAbove_range_of_cofinite
  rw [← Filter.coprod_cofinite, Filter.coprod, Filter.tendsto_sup]
  constructor
  · exact (hx.comp tendsto_comap).zero_mul_isBoundedUnder_le
      (isBoundedUnder_of ⟨B, fun q => hB ⟨q.2, rfl⟩⟩)
  · exact isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of ⟨A, fun q => hA ⟨q.1, rfl⟩⟩)
      (hy.comp tendsto_comap)

/-- `‖aₙ‖ ρⁿ → 0` as `|n| → ∞`. -/
def NullAt (a : ℤ → ℚ_[2]) (ρ : ℝ) : Prop :=
  Tendsto (fun n : ℤ => ‖a n‖ * ρ ^ n) cofinite (𝓝 0)

theorem exists_nullAt {a b c : ℤ → ℚ_[2]} (ha : a ∈ robbaSeries ℚ_[2])
    (hb : b ∈ robbaSeries ℚ_[2]) (hc : c ∈ robbaSeries ℚ_[2]) :
    ∃ ρ : ℝ, 0 < ρ ∧ NullAt a ρ ∧ NullAt b ρ ∧ NullAt c ρ := by
  obtain ⟨r, hr, ha⟩ := ha
  obtain ⟨s, hs, hb⟩ := hb
  obtain ⟨t, ht, hc⟩ := hc
  have hrm : r ≤ max (max r s) t := (le_max_left r s).trans (le_max_left _ t)
  have hsm : s ≤ max (max r s) t := (le_max_right r s).trans (le_max_left _ t)
  have htm : t ≤ max (max r s) t := le_max_right _ t
  have hm1 : max (max r s) t < 1 := max_lt (max_lt hr.2 hs.2) ht.2
  refine ⟨(max (max r s) t + 1) / 2, by linarith [hr.1], ha _ ⟨?_, ?_⟩, hb _ ⟨?_, ?_⟩,
    hc _ ⟨?_, ?_⟩⟩ <;> linarith

theorem summable_of_norm_le {ι : Type*} {f : ι → ℚ_[2]} {g : ι → ℝ}
    (hg : Tendsto g cofinite (𝓝 0)) (h : ∀ i, ‖f i‖ ≤ g i) : Summable f :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm h hg)

theorem norm_mul_sub (a b : ℚ_[2]) {ρ : ℝ} (hρ : 0 < ρ) (i n : ℤ) :
    ‖a * b‖ = ‖a‖ * ρ ^ i * (‖b‖ * ρ ^ (n - i)) / ρ ^ n := by
  rw [norm_mul, zpow_sub₀ hρ.ne']
  have h1 : ρ ^ i ≠ 0 := (zpow_pos hρ i).ne'
  have h2 : ρ ^ n ≠ 0 := (zpow_pos hρ n).ne'
  field_simp

/-- The convolution `(ab)ₙ = Σᵢ aᵢ b_{n-i}`. -/
def conv (a b : ℤ → ℚ_[2]) (n : ℤ) : ℚ_[2] := ∑' i, a i * b (n - i)

theorem tendsto_conv_terms {a b : ℤ → ℚ_[2]} {ρ : ℝ} (ha : NullAt a ρ) (hb : NullAt b ρ)
    (n : ℤ) : Tendsto (fun i => ‖a i‖ * ρ ^ i * (‖b (n - i)‖ * ρ ^ (n - i)) / ρ ^ n) cofinite
      (𝓝 0) := by
  have hinj : Function.Injective fun i : ℤ => (i, n - i) := fun i j h => (Prod.ext_iff.1 h).1
  have h := ((tendsto_mul_prod ha hb).comp hinj.tendsto_cofinite).div_const (ρ ^ n)
  rw [zero_div] at h
  exact h

theorem summable_conv {a b : ℤ → ℚ_[2]} (ha : a ∈ robbaSeries ℚ_[2])
    (hb : b ∈ robbaSeries ℚ_[2]) (n : ℤ) : Summable fun i => a i * b (n - i) := by
  obtain ⟨ρ, hρ, hx, hy, -⟩ := exists_nullAt ha hb hb
  exact summable_of_norm_le (tendsto_conv_terms hx hy n) fun i => (norm_mul_sub _ _ hρ i n).le

theorem conv_mem {a b : ℤ → ℚ_[2]} (ha : a ∈ robbaSeries ℚ_[2])
    (hb : b ∈ robbaSeries ℚ_[2]) : conv a b ∈ robbaSeries ℚ_[2] := by
  obtain ⟨r, hr, ha⟩ := ha
  obtain ⟨s, hs, hb⟩ := hb
  refine ⟨max r s, ⟨lt_max_of_lt_left hr.1, max_lt hr.2 hs.2⟩, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := hr.1.trans ((le_max_left r s).trans_lt hρ.1)
  have hx := ha ρ ⟨(le_max_left r s).trans_lt hρ.1, hρ.2⟩
  have hy := hb ρ ⟨(le_max_right r s).trans_lt hρ.1, hρ.2⟩
  have hF := tendsto_mul_prod hx hy
  rw [Metric.tendsto_nhds] at hF ⊢
  intro ε hε
  have hS : {q : ℤ × ℤ | ε / 2 ≤ ‖a q.1‖ * ρ ^ q.1 * (‖b q.2‖ * ρ ^ q.2)}.Finite := by
    have := hF (ε / 2) (by linarith)
    rw [Filter.eventually_cofinite] at this
    refine this.subset fun q hq => ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hq ⊢
    exact hq.trans (le_abs_self _)
  rw [Filter.eventually_cofinite]
  refine (hS.image fun q => q.1 + q.2).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hn
  by_contra hnot
  have hpow : 0 < ρ ^ n := zpow_pos hρ0 n
  have hb' : ∀ i, ‖a i * b (n - i)‖ ≤ ε / 2 / ρ ^ n := fun i => by
    rw [norm_mul_sub _ _ hρ0 i n, div_le_div_iff_of_pos_right hpow]
    by_contra h
    exact hnot ⟨(i, n - i), (not_le.1 h).le, by simp⟩
  have ht := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (div_nonneg (by linarith) hpow.le) hb'
  have hle : ‖conv a b n‖ * ρ ^ n ≤ ε / 2 := by
    calc ‖conv a b n‖ * ρ ^ n ≤ ε / 2 / ρ ^ n * ρ ^ n :=
          mul_le_mul_of_nonneg_right ht hpow.le
      _ = ε / 2 := div_mul_cancel₀ _ hpow.ne'
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) hpow.le)] at hn
  linarith

theorem conv_comm (a b : ℤ → ℚ_[2]) (n : ℤ) : conv a b n = conv b a n := by
  refine Eq.trans ?_ ((Equiv.subLeft n).tsum_eq fun i => b i * a (n - i))
  refine tsum_congr fun i => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  ring

theorem conv_add {a b c : ℤ → ℚ_[2]} (ha : a ∈ robbaSeries ℚ_[2]) (hb : b ∈ robbaSeries ℚ_[2])
    (hc : c ∈ robbaSeries ℚ_[2]) (n : ℤ) : conv a (b + c) n = conv a b n + conv a c n := by
  simp only [conv, Pi.add_apply, mul_add]
  exact (summable_conv ha hb n).tsum_add (summable_conv ha hc n)

theorem conv_one_left (b : ℤ → ℚ_[2]) (n : ℤ) : conv (Pi.single 0 1) b n = b n := by
  rw [conv, tsum_eq_single 0 fun i hi => by simp [hi]]
  simp

theorem conv_assoc {a b c : ℤ → ℚ_[2]} (ha : a ∈ robbaSeries ℚ_[2])
    (hb : b ∈ robbaSeries ℚ_[2]) (hc : c ∈ robbaSeries ℚ_[2]) (n : ℤ) :
    conv (conv a b) c n = conv a (conv b c) n := by
  obtain ⟨ρ, hρ, hx, hy, hz⟩ := exists_nullAt ha hb hc
  set G : ℤ → ℤ → ℚ_[2] := fun j i => a i * b (j - i) * c (n - j) with hGdef
  have hinj : Function.Injective fun q : ℤ × ℤ => ((q.2, q.1 - q.2), n - q.1) := by
    intro q q' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hG : Tendsto (fun q : ℤ × ℤ => ‖a q.2‖ * ρ ^ q.2 * (‖b (q.1 - q.2)‖ * ρ ^ (q.1 - q.2)) *
      (‖c (n - q.1)‖ * ρ ^ (n - q.1)) / ρ ^ n) cofinite (𝓝 0) := by
    have h := ((tendsto_mul_prod (tendsto_mul_prod hx hy) hz).comp
      hinj.tendsto_cofinite).div_const (ρ ^ n)
    rw [zero_div] at h
    exact h
  have hGn : ∀ q : ℤ × ℤ, ‖Function.uncurry G q‖ ≤ ‖a q.2‖ * ρ ^ q.2 *
      (‖b (q.1 - q.2)‖ * ρ ^ (q.1 - q.2)) * (‖c (n - q.1)‖ * ρ ^ (n - q.1)) / ρ ^ n := by
    intro q
    refine le_of_eq ?_
    simp only [Function.uncurry, hGdef, norm_mul]
    rw [zpow_sub₀ hρ.ne', zpow_sub₀ hρ.ne']
    have h1 : ρ ^ q.1 ≠ 0 := (zpow_pos hρ _).ne'
    have h2 : ρ ^ q.2 ≠ 0 := (zpow_pos hρ _).ne'
    have h3 : ρ ^ n ≠ 0 := (zpow_pos hρ _).ne'
    field_simp
  have hsum : Summable (Function.uncurry G) := summable_of_norm_le hG hGn
  have hrow : ∀ j, Summable (G j) := fun j =>
    hsum.comp_injective (i := fun i : ℤ => (j, i)) fun i i' h => (Prod.ext_iff.1 h).2
  have hcol : ∀ i, Summable fun j => G j i := fun i =>
    hsum.comp_injective (i := fun j : ℤ => (j, i)) fun j j' h => (Prod.ext_iff.1 h).1
  have hL : conv (conv a b) c n = ∑' j, ∑' i, G j i := by
    refine tsum_congr fun j => ?_
    rw [conv, ← tsum_mul_right]
  have hR : conv a (conv b c) n = ∑' i, ∑' j, G j i := by
    refine tsum_congr fun i => ?_
    rw [conv, ← tsum_mul_left]
    refine ((Equiv.subRight i).tsum_eq fun k => a i * (b k * c (n - i - k))).symm.trans ?_
    refine tsum_congr fun j => ?_
    simp only [hGdef, Equiv.subRight_apply, show n - i - (j - i) = n - j by ring]
    ring
  rw [hL, hR]
  exact (hsum.tsum_comm' hrow hcol).symm

/-- The carrier of the Robba ring over `ℚ_2`: the series of `robbaSeries`. -/
abbrev Rob : Type := ↥(robbaSeries ℚ_[2])

instance : Mul Rob := ⟨fun a b => ⟨conv a.1 b.1, conv_mem a.2 b.2⟩⟩

instance : One Rob := ⟨⟨Pi.single 0 1, single_mem_robbaSeries 0⟩⟩

theorem mul_val (a b : Rob) : (a * b).1 = conv a.1 b.1 := rfl

instance : CommRing Rob :=
  { (inferInstance : AddCommGroup Rob) with
    mul := (· * ·)
    one := 1
    mul_assoc := fun a b c => Subtype.ext (funext fun n => conv_assoc a.2 b.2 c.2 n)
    one_mul := fun a => Subtype.ext (funext fun n => conv_one_left a.1 n)
    mul_one := fun a => Subtype.ext (funext fun n => by
      change conv a.1 (Pi.single 0 1) n = a.1 n
      rw [conv_comm]
      exact conv_one_left a.1 n)
    zero_mul := fun a => Subtype.ext (funext fun n => by
      change conv 0 a.1 n = 0
      simp [conv])
    mul_zero := fun a => Subtype.ext (funext fun n => by
      change conv a.1 0 n = 0
      simp [conv])
    left_distrib := fun a b c => Subtype.ext (funext fun n => conv_add a.2 b.2 c.2 n)
    right_distrib := fun a b c => Subtype.ext (funext fun n => by
      change conv (a.1 + b.1) c.1 n = conv a.1 c.1 n + conv b.1 c.1 n
      rw [conv_comm, conv_add c.2 a.2 b.2, conv_comm, conv_comm c.1])
    mul_comm := fun a b => Subtype.ext (funext fun n => conv_comm a.1 b.1 n) }

instance : Algebra ℚ_[2] Rob :=
  Algebra.ofModule
    (fun r x y => Subtype.ext (funext fun n => by
      change ∑' i, r * x.1 i * y.1 (n - i) = r * ∑' i, x.1 i * y.1 (n - i)
      rw [← tsum_mul_left]
      exact tsum_congr fun i => mul_assoc _ _ _))
    (fun r x y => Subtype.ext (funext fun n => by
      change ∑' i, x.1 i * (r * y.1 (n - i)) = r * ∑' i, x.1 i * y.1 (n - i)
      rw [← tsum_mul_left]
      exact tsum_congr fun i => mul_left_comm _ _ _))

/-- The coefficients of `f ∈ 𝒪` as a bi-infinite series. -/
def ofDisc (f : 𝒪) : ℤ → ℚ_[2] := fun n =>
  if 0 ≤ n then PowerSeries.coeff n.toNat (f : ℚ_[2]⟦X⟧) else 0

theorem ofDisc_mem (f : 𝒪) : ofDisc f ∈ robbaSeries ℚ_[2] := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have h := (isRestricted_iff' ρ _).1 (f.2 ρ hρ0 hρ.2)
  rw [← Nat.cofinite_eq_atTop] at h
  have hnat : Tendsto Int.natAbs cofinite cofinite :=
    Filter.Tendsto.cofinite_of_finite_preimage_singleton fun m =>
      ((Set.toFinite {(m : ℤ), -(m : ℤ)}).subset fun n hn => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff] at hn ⊢
        omega).to_subtype
  refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (zpow_nonneg hρ0.le _))
    (fun n => ?_) (h.comp hnat)
  simp only [ofDisc, Function.comp_apply]
  split_ifs with hn
  · lift n to ℕ using hn
    simp
  · rw [norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg hρ0.le _)

theorem ofDisc_one (n : ℤ) : ofDisc 1 n = (Pi.single 0 1 : ℤ → ℚ_[2]) n := by
  simp only [ofDisc, OneMemClass.coe_one, PowerSeries.coeff_one, Pi.single_apply]
  split_ifs <;> first | rfl | omega

theorem ofDisc_mul (f g : 𝒪) (n : ℤ) : ofDisc (f * g) n = conv (ofDisc f) (ofDisc g) n := by
  unfold conv
  rcases lt_or_ge n 0 with hn | hn
  · rw [show ofDisc (f * g) n = 0 from if_neg (not_le.2 hn)]
    refine (tsum_congr fun i => ?_).trans tsum_zero |>.symm
    simp only [ofDisc]
    split_ifs <;> first | omega | simp
  · lift n to ℕ using hn with N
    have hs : ∀ i ∉ (Finset.range (N + 1)).map Nat.castEmbedding,
        ofDisc f i * ofDisc g (N - i) = 0 := by
      intro i hi
      simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, not_exists,
        not_and] at hi
      simp only [ofDisc]
      split_ifs with h1 h2
      · exact absurd (by omega : ((i.toNat : ℕ) : ℤ) = i) (hi i.toNat (by omega))
      · simp
      · simp
      · simp
    rw [tsum_eq_sum hs, Finset.sum_map]
    simp only [ofDisc, Nat.castEmbedding_apply, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
      MulMemClass.coe_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [if_pos (by omega)]
    exact congrArg (fun m => PowerSeries.coeff k (f : ℚ_[2]⟦X⟧) *
      PowerSeries.coeff m (g : ℚ_[2]⟦X⟧)) (by omega)

/-- The inclusion `𝒪 → R`, `Σ aₙ uⁿ ↦ Σ aₙ uⁿ`. -/
def discHom : 𝒪 →+* Rob where
  toFun f := ⟨ofDisc f, ofDisc_mem f⟩
  map_one' := Subtype.ext (funext fun n => ofDisc_one n)
  map_mul' f g := Subtype.ext (funext fun n => ofDisc_mul f g n)
  map_zero' := Subtype.ext (funext fun n => by
    change ofDisc 0 n = 0
    simp [ofDisc])
  map_add' f g := Subtype.ext (funext fun n => by
    change ofDisc (f + g) n = ofDisc f n + ofDisc g n
    simp only [ofDisc, AddMemClass.coe_add, map_add]
    split_ifs <;> simp)

instance : Algebra 𝒪 Rob := discHom.toAlgebra

instance : IsScalarTower ℚ_[2] 𝒪 Rob :=
  IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (funext fun n => by
    rw [Algebra.algebraMap_eq_smul_one]
    change c * (Pi.single 0 1 : ℤ → ℚ_[2]) n = ofDisc (algebraMap ℚ_[2] 𝒪 c) n
    simp only [ofDisc, Pi.single_apply, Subalgebra.coe_algebraMap, PowerSeries.algebraMap_eq,
      PowerSeries.coeff_C]
    split_ifs <;> first | omega | simp)

/-- The Robba ring `R` over `K₀ = ℚ_2`: the bi-infinite series `Σ_{n ∈ ℤ} aₙ uⁿ` over `ℚ_2`
converging on some annulus `r < |u| < 1`, with the convolution product and `𝒪 ⊆ R`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.3, p. 164. -/
def robba₂ : RobbaRing ℚ_[2] where
  carrier := Rob
  coeff := (robbaSeries ℚ_[2]).subtype
  coeff_injective := Subtype.val_injective
  range_coeff := Submodule.range_subtype _
  hasSum_coeff_mul f g n := (summable_conv f.2 g.2 n).hasSum
  coeff_algebraMap _ _ := rfl

/-- The coefficients of `φ_R(f)`: `Σ aₙ uⁿ ↦ Σ aₙ u^{2n}`. -/
def frobSeq (a : ℤ → ℚ_[2]) (n : ℤ) : ℚ_[2] := if (2 : ℤ) ∣ n then a (n / 2) else 0

theorem frobSeq_mem {a : ℤ → ℚ_[2]} (ha : a ∈ robbaSeries ℚ_[2]) :
    frobSeq a ∈ robbaSeries ℚ_[2] := by
  obtain ⟨r, hr, ha⟩ := ha
  have hr0 := hr.1
  have hr1 := hr.2
  refine ⟨1 - (1 - r) / 2, ⟨by linarith, by linarith⟩, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hsq : r ≤ (1 - (1 - r) / 2) ^ 2 := by nlinarith [sq_nonneg (1 - r)]
  have hlt : (1 - (1 - r) / 2) ^ 2 < ρ ^ 2 := by
    have h0 : 0 ≤ 1 - (1 - r) / 2 := by linarith
    nlinarith [hρ.1]
  have hρ2 : ρ ^ 2 ∈ Set.Ioo r 1 := ⟨hsq.trans_lt hlt, by nlinarith [hρ.2]⟩
  have h := ha _ hρ2
  have hdiv : Tendsto (fun n : ℤ => n / 2) cofinite cofinite :=
    Filter.Tendsto.cofinite_of_finite_preimage_singleton fun m =>
      ((Set.toFinite {2 * m, 2 * m + 1}).subset fun n hn => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff] at hn ⊢
        omega).to_subtype
  refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (zpow_nonneg hρ0.le _))
    (fun n => ?_) (h.comp hdiv)
  simp only [frobSeq, Function.comp_apply]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    rw [Int.mul_ediv_cancel_left m two_ne_zero, zpow_mul]
    norm_num
  · rw [norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (zpow_nonneg (pow_nonneg hρ0.le 2) _)

theorem frobSeq_one (n : ℤ) : frobSeq (Pi.single 0 1) n = (Pi.single 0 1 : ℤ → ℚ_[2]) n := by
  simp only [frobSeq, Pi.single_apply]
  split_ifs <;> first | rfl | omega

theorem conv_frobSeq (a b : ℤ → ℚ_[2]) (n : ℤ) :
    conv (frobSeq a) (frobSeq b) n = frobSeq (conv a b) n := by
  unfold conv
  by_cases hn : (2 : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [frobSeq, if_pos (dvd_mul_right 2 m), Int.mul_ediv_cancel_left m two_ne_zero]
    have hinj : Function.Injective fun k : ℤ => 2 * k := fun x y h => by simpa using h
    have hsupp : Function.support (fun i => frobSeq a i * frobSeq b (2 * m - i)) ⊆
        Set.range fun k : ℤ => 2 * k := by
      intro i hi
      rw [Function.mem_support] at hi
      by_cases h1 : (2 : ℤ) ∣ i
      · obtain ⟨k, rfl⟩ := h1
        exact ⟨k, rfl⟩
      · simp only [frobSeq, if_neg h1, zero_mul] at hi
        exact absurd rfl hi
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun k => ?_
    simp only [frobSeq]
    rw [if_pos (dvd_mul_right 2 k), if_pos ⟨m - k, by ring⟩, Int.mul_ediv_cancel_left k two_ne_zero,
      show (2 * m - 2 * k) / 2 = m - k by omega]
  · rw [frobSeq, if_neg hn]
    refine (tsum_congr fun i => ?_).trans tsum_zero
    simp only [frobSeq]
    split_ifs <;> first | omega | simp

/-- The Frobenius `φ_R` of the Robba ring over `ℚ_2`, as a ring endomorphism. -/
def frobR : Rob →+* Rob where
  toFun a := ⟨frobSeq a.1, frobSeq_mem a.2⟩
  map_one' := Subtype.ext (funext fun n => frobSeq_one n)
  map_mul' a b := Subtype.ext (funext fun n => (conv_frobSeq a.1 b.1 n).symm)
  map_zero' := Subtype.ext (funext fun n => by
    change frobSeq 0 n = 0
    simp [frobSeq])
  map_add' a b := Subtype.ext (funext fun n => by
    change frobSeq (a.1 + b.1) n = frobSeq a.1 n + frobSeq b.1 n
    simp only [frobSeq, Pi.add_apply]
    split_ifs <;> simp)

theorem frobSeq_ofDisc (f : 𝒪) (n : ℤ) : frobSeq (ofDisc f) n = ofDisc (φ₂ f) n := by
  simp only [frobSeq, ofDisc]
  rw [show ((φ₂ f : 𝒪) : ℚ_[2]⟦X⟧) = expand 2 two_ne_zero (f : ℚ_[2]⟦X⟧) from rfl]
  simp only [coeff_expand]
  split_ifs <;> first
    | rfl
    | omega
    | exact congrArg (fun k => PowerSeries.coeff k (f : ℚ_[2]⟦X⟧)) (by omega)

theorem frobR_mem_bounded (x : robba₂.carrier) (hx : x ∈ robba₂.bounded) :
    frobR x ∈ robba₂.bounded := by
  obtain ⟨C, hC⟩ := hx
  refine show ∃ C : ℝ, ∀ n, ‖robba₂.coeff (frobR x) n‖ ≤ C from ⟨C, fun n => ?_⟩
  change ‖frobSeq x.1 n‖ ≤ C
  simp only [frobSeq]
  split_ifs
  · exact hC _
  · rw [norm_zero]
    exact (norm_nonneg _).trans (hC 0)

/-- The Frobenius `φ_R : Σ aₙ uⁿ ↦ Σ aₙ u^{2n}` of the Robba ring over `K₀ = ℚ_2` (`σ = id`,
`p = 2`), with its restriction to `R_b`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.3, p. 164. -/
def frob₂ : robba₂.Frobenius σ₂ hσ₂ 2 where
  toRingHom := frobR
  coeff_apply _ _ := rfl
  apply_algebraMap f := Subtype.ext (funext fun n => frobSeq_ofDisc f n)
  bounded := frobR.restrict robba₂.bounded robba₂.bounded frobR_mem_bounded
  coe_bounded _ := rfl

/-- The unit object `(R, φ_R)` of `Mod^φ_{/R}` over the Robba ring of `ℚ_2`: `R` free of rank one,
with `φ_R(1) = 1` generating.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.3.2. -/
def unitRobbaPhiModule : PhiModuleOver robba₂.carrier frob₂.toRingHom where
  carrier := robba₂.carrier
  phi := frob₂.toRingHom.toSemilinearMap
  span_range_phi := by
    rw [eq_top_iff]
    intro m _
    have h1 : (1 : robba₂.carrier) ∈
        Submodule.span robba₂.carrier (Set.range frob₂.toRingHom.toSemilinearMap) :=
      Submodule.subset_span ⟨1, by simp⟩
    simpa using Submodule.smul_mem _ m h1

/-- Multiplication by `2` is an endomorphism of the unit object `(R, φ_R)` of `Mod^φ_{/R}`
(`φ_R(2) = 2`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.3.2. -/
def twoRobbaHom : PhiModuleOver.Hom unitRobbaPhiModule unitRobbaPhiModule where
  toLinearMap := (2 : robba₂.carrier) • LinearMap.id
  map_phi := fun (m : robba₂.carrier) => by
    change (2 : robba₂.carrier) * frob₂.toRingHom m = frob₂.toRingHom (2 * m)
    rw [map_mul, map_ofNat]

theorem frobenius_injective : Function.Injective φ₂ := by
  intro f g h
  apply Subtype.ext
  ext n
  have := congrArg (fun x : 𝒪 => PowerSeries.coeff (2 * n) (x : ℚ_[2]⟦X⟧)) h
  change PowerSeries.coeff (2 * n) (expand 2 two_ne_zero (f : ℚ_[2]⟦X⟧)) =
    PowerSeries.coeff (2 * n) (expand 2 two_ne_zero (g : ℚ_[2]⟦X⟧)) at this
  rwa [coeff_expand_mul, coeff_expand_mul] at this

theorem isUnit_two : IsUnit (2 : 𝒪) := by
  have := (isUnit_iff_ne_zero.2 (two_ne_zero : (2 : ℚ_[2]) ≠ 0)).map (algebraMap ℚ_[2] 𝒪)
  rwa [map_ofNat] at this

/-- `φ(a e₁ + b e₂) = φ_𝒪(a) e₁ + 2 φ_𝒪(b) e₂` on `𝒪 e₁ ⊕ 𝒪 e₂`. -/
def tatePhi : (𝒪 × 𝒪) →ₛₗ[φ₂] (𝒪 × 𝒪) where
  toFun m := (φ₂ m.1, 2 * φ₂ m.2)
  map_add' a b := Prod.ext (by simp) (by simp [mul_add])
  map_smul' c m := Prod.ext (by simp) (by simp; ring)

/-- The object `𝒪 e₁ ⊕ 𝒪 e₂` of `Mod^φ_{/𝒪}` with `φ(e₁) = e₁`, `φ(e₂) = 2 e₂`; `E`-height `0`. -/
def tatePhiModule : PhiModule σ₂ hσ₂ 2 E₂ where
  carrier := 𝒪 × 𝒪
  phi := tatePhi
  phi_injective x y h := Prod.ext (frobenius_injective (congrArg Prod.fst h))
    (frobenius_injective (isUnit_two.mul_left_cancel (congrArg Prod.snd h)))
  exists_pow_smul_mem := ⟨0, fun m => by
    rw [pow_zero, one_smul]
    have hv : (2 : 𝒪) * ↑isUnit_two.unit⁻¹ = 1 := isUnit_two.mul_val_inv
    have e : m = m.1 • tatePhi (1, 0) + (m.2 * ↑isUnit_two.unit⁻¹) • tatePhi (0, 1) :=
      Prod.ext (by simp [tatePhi]) (by
        simp only [tatePhi, LinearMap.coe_mk, AddHom.coe_mk, map_one, map_zero, mul_zero,
          mul_one, Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_add]
        linear_combination (-m.2) * hv)
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))⟩

/-- `N(a e₁ + b e₂) = b e₁` on `𝒪 e₁ ⊕ 𝒪 e₂`. -/
def tateN : (𝒪 × 𝒪) →ₗ[𝒪] (𝒪 × 𝒪) := (LinearMap.inl 𝒪 𝒪 𝒪).comp (LinearMap.snd 𝒪 𝒪 𝒪)

/-- The monodromy `N(e₂) = e₁`, `N(e₁) = 0` on `D(M) = M/uM`. -/
def tateFiberN : fiber σ₂ hσ₂ 2 E₂ tatePhiModule →ₗ[ℚ_[2]] fiber σ₂ hσ₂ 2 E₂ tatePhiModule :=
  Submodule.mapQ _ _ (tateN.restrictScalars ℚ_[2]) fun _ hm =>
    Submodule.smul_top_le_comap_smul_top _ tateN hm

/-- `Nφ = 2φN` already on `M = 𝒪 e₁ ⊕ 𝒪 e₂`. -/
theorem tateN_tatePhi (m : 𝒪 × 𝒪) :
    tateN (tatePhi m) = ((2 : ℕ) : ℚ_[2]) • tatePhi (tateN m) := by
  obtain ⟨a, b⟩ := m
  refine Prod.ext ?_ ?_ <;> simp [tateN, tatePhi, two_smul, two_mul]

/-- The `(φ, N)`-module of the Tate curve as an object of `Mod^{φ,N}_{/𝒪}` over `K₀ = ℚ_2`
(`σ = id`, `p = 2`, `E = u - 2`): `M = 𝒪 e₁ ⊕ 𝒪 e₂`, `φ(e₁) = e₁`, `φ(e₂) = 2 e₂`, and on
`D(M) = M/uM` the monodromy `N(e₂) = e₁`, `N(e₁) = 0`, so `Nφ = 2φN`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.4.1. -/
def tateFiberPhiNModule : FiberPhiNModule σ₂ hσ₂ 2 E₂ where
  toPhiModule := tatePhiModule
  monodromy := tateFiberN
  monodromy_fiberPhi x := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk (tateN_tatePhi m)

/-- Multiplication by `2` on `𝒪 e₁ ⊕ 𝒪 e₂`, an endomorphism in `Mod^φ_{/𝒪}`. -/
def tateTwoPhiHom : tatePhiModule ⟶ tatePhiModule :=
  (⟨(2 : 𝒪) • LinearMap.id, fun (m : 𝒪 × 𝒪) => by
    change (2 : 𝒪) • tatePhi m = tatePhi ((2 : 𝒪) • m)
    rw [map_smulₛₗ, map_ofNat]⟩ : PhiModule.Hom σ₂ hσ₂ 2 E₂ tatePhiModule tatePhiModule)

/-- Multiplication by `2` is an endomorphism of the `(φ, N)`-module of the Tate curve in
`Mod^{φ,N}_{/𝒪}` (it commutes with `φ` and with `N` on `D(M)`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.4.1. -/
def tateTwoHom : FiberPhiNModule.Hom σ₂ hσ₂ 2 E₂ tateFiberPhiNModule tateFiberPhiNModule where
  hom := tateTwoPhiHom
  map_monodromy x := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk (map_smul tateN (2 : 𝒪) m).symm

end NT.Witnesses.NumberTheory.PAdicHodge.Kisin.Robba
