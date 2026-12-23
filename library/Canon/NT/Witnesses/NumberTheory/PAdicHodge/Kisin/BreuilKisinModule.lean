import Canon.NumberTheory.PAdicHodge.Kisin.BreuilKisinModule
import Canon.NumberTheory.PAdicHodge.Kisin.BreuilKisinModule.Sanity
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

noncomputable section

open TensorProduct CategoryTheory

namespace NT.Witnesses.NumberTheory.PAdicHodge.Kisin.BreuilKisinModule

/-- The Breuil–Kisin ring `𝔖 = W(𝔽₃)⟦u⟧`. -/
abbrev S₃ : Type := BreuilKisinRing 3 (ZMod 3)

/-- `W(𝔽₃)`. -/
abbrev W₃ : Type := WittVector 3 (ZMod 3)

/-- The Eisenstein polynomial `E = u - 3`. -/
abbrev E₃ : Polynomial W₃ := eisensteinP 3

/-- `E = u - 3` evaluated in `𝔖`. -/
theorem aeval_E₃ : Polynomial.aeval (PowerSeries.X : S₃) E₃ = PowerSeries.X - 3 := by
  simp [E₃, eisensteinP, map_ofNat PowerSeries.C 3]

/-- The Frobenius `φ(a, b) = (-φ_𝔖 a, E φ_𝔖 b)` of `𝔖 e₁ ⊕ 𝔖 e₂`. -/
def tatePhi : (S₃ × S₃) →ₛₗ[BreuilKisinRing.frobenius 3 (ZMod 3)] (S₃ × S₃) where
  toFun m := (-BreuilKisinRing.frobenius 3 (ZMod 3) m.1,
    Polynomial.aeval (PowerSeries.X : S₃) E₃ * BreuilKisinRing.frobenius 3 (ZMod 3) m.2)
  map_add' a b := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, mul_add]
  map_smul' r m := by
    refine Prod.ext ?_ ?_ <;> simp [mul_left_comm]

theorem tatePhi_apply (m : S₃ × S₃) : tatePhi m = (-BreuilKisinRing.frobenius 3 (ZMod 3) m.1,
    Polynomial.aeval (PowerSeries.X : S₃) E₃ * BreuilKisinRing.frobenius 3 (ZMod 3) m.2) := rfl

/-- The rank-2 Breuil–Kisin module `(𝔖², φ)`, `φ(e₁) = -e₁`, `φ(e₂) = E e₂`, of `E`-height `1`. -/
abbrev tateBK : BreuilKisinModule 3 (ZMod 3) E₃ where
  carrier := S₃ × S₃
  phi := tatePhi
  exists_pow_smul_mem := ⟨1, fun m => by
    have h1 : tatePhi (1, 0) = (-1, 0) := by
      simp [tatePhi_apply]
    have h2 : tatePhi (0, 1) = (0, Polynomial.aeval (PowerSeries.X : S₃) E₃) := by
      simp [tatePhi_apply]
    have hm : Polynomial.aeval (PowerSeries.X : S₃) E₃ ^ 1 • m =
        (-(Polynomial.aeval (PowerSeries.X : S₃) E₃ * m.1)) • tatePhi (1, 0) +
          m.2 • tatePhi (0, 1) := by
      rw [h1, h2]
      ext <;> simp [mul_comm]
    rw [hm]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))⟩

/-- The nilpotent `n(a, b) = (b, 0)` of `𝔖²`, `n(e₂) = e₁`. -/
def tateN : (S₃ × S₃) →ₗ[S₃] (S₃ × S₃) := (LinearMap.inl S₃ S₃ S₃).comp (LinearMap.snd S₃ S₃ S₃)

/-- `n` preserves `u M`. -/
theorem tateN_le : (Ideal.span {(PowerSeries.X : S₃)} • ⊤ : Submodule S₃ (S₃ × S₃)) ≤
    (Ideal.span {(PowerSeries.X : S₃)} • ⊤ : Submodule S₃ (S₃ × S₃)).comap tateN :=
  Submodule.smul_top_le_comap_smul_top _ tateN

/-- The monodromy `N = 1 ⊗ (n mod u)` on `ℚ₃ ⊗_{W(𝔽₃)} M/uM`. -/
def tateFiberN : ℚ_[3] ⊗[W₃] tateBK.fiber →ₗ[ℚ_[3]] ℚ_[3] ⊗[W₃] tateBK.fiber :=
  TensorProduct.AlgebraTensorModule.lTensor ℚ_[3] ℚ_[3]
    (Submodule.mapQ _ _ (tateN.restrictScalars W₃) fun _ hm => tateN_le hm)

/-- Mod `u`, `n φ = 3 φ n`: `n φ(a, b) - 3 φ n(a, b) = (u φ_𝔖(b), 0)`. -/
theorem tateN_tatePhi (m : tateBK.carrier) :
    (Submodule.Quotient.mk (tateN (tatePhi m)) : tateBK.fiber) =
      (3 : ℕ) • Submodule.Quotient.mk (tatePhi (tateN m)) := by
  rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
  have h : tateN (tatePhi m) - (3 : ℕ) • tatePhi (tateN m) =
      (PowerSeries.X : S₃) • (BreuilKisinRing.frobenius 3 (ZMod 3) m.2, 0) := by
    simp only [tateN, tatePhi_apply, aeval_E₃, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.inl_apply, map_zero, mul_zero]
    refine Prod.ext ?_ ?_ <;> simp [nsmul_eq_mul]
    ring
  rw [h]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- The semistable object `(𝔖², φ, N)` of `Mod^{φ,N}_{/𝔖}` (`N(e₂) = e₁`, `N(e₁) = 0`), of
Tate-curve type: `φ = -1, 3` on `e₁, e₂` mod `u`, and `N ≠ 0`. -/
def tatePhiN : BreuilKisinPhiNModule 3 (ZMod 3) E₃ ℚ_[3] (RingHom.id ℚ_[3])
    (id_algebraMap_wittZMod 3) where
  toBreuilKisinModule := tateBK
  monodromy := tateFiberN
  monodromy_baseFiberPhi x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | tmul c z =>
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      change c ⊗ₜ (Submodule.Quotient.mk (tateN (tatePhi m)) : tateBK.fiber) =
        (3 : ℚ_[3]) • (c ⊗ₜ Submodule.Quotient.mk (tatePhi (tateN m)))
      rw [tateN_tatePhi, TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul ℚ_[3]]
      norm_num
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]

/-- The monodromy of `tatePhiN` is not zero: `N(1 ⊗ ē₂) = 1 ⊗ ē₁ ≠ 0`. -/
theorem tateFiberN_ne_zero : tateFiberN ≠ 0 := by
  intro h0
  have hx := LinearMap.congr_fun h0
    (1 ⊗ₜ (Submodule.Quotient.mk ((0, 1) : S₃ × S₃) : tateBK.fiber))
  change (1 : ℚ_[3]) ⊗ₜ (Submodule.Quotient.mk (tateN (0, 1)) : tateBK.fiber) = 0 at hx
  let g : tateBK.fiber →ₗ[W₃] W₃ :=
    Submodule.liftQ _ ((PowerSeries.coeff 0).comp ((LinearMap.fst S₃ S₃ S₃).restrictScalars W₃))
      fun y hy => by
        rw [Submodule.restrictScalars_mem] at hy
        rw [LinearMap.mem_ker]
        change PowerSeries.coeff 0 y.1 = 0
        refine Submodule.smul_induction_on (p := fun y => PowerSeries.coeff 0 y.1 = 0) hy
          (fun r hr n _ => ?_) fun a b ha hb => by
            rw [Prod.fst_add, map_add, ha, hb, add_zero]
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
        rw [Prod.smul_fst, smul_eq_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_mul]
  have h3 := congrArg (TensorProduct.rid W₃ ℚ_[3] ∘ LinearMap.lTensor ℚ_[3] g) hx
  simp only [Function.comp_apply, LinearMap.lTensor_tmul, map_zero, g,
    TensorProduct.rid_tmul] at h3
  have h4 : PowerSeries.coeff 0 (tateN ((0, 1) : S₃ × S₃)).1 • (1 : ℚ_[3]) = 0 := h3
  simp [tateN] at h4

/-- The rank-1 Breuil–Kisin module `(𝔖, -φ_𝔖)`, of `E`-height `0`. -/
abbrev unitNegBK : BreuilKisinModule 3 (ZMod 3) E₃ where
  carrier := S₃
  phi := (-1 : S₃) • BreuilKisinRing.frobeniusSL 3 (ZMod 3)
  exists_pow_smul_mem := ⟨0, fun m => by
    have h := neg_mem (BreuilKisinRing.mul_mem_span_twist (p := 3) (k := ZMod 3) (-1) m)
    rwa [neg_one_mul, neg_neg, ← one_smul S₃ m,
      ← pow_zero (Polynomial.aeval (PowerSeries.X : S₃) E₃)] at h⟩

/-- The inclusion `(𝔖, -φ_𝔖) → (𝔖², φ)`, `e ↦ e₁`, a morphism of `Mod^φ_{/𝔖}`. -/
def inclHom : BreuilKisinModule.Hom 3 (ZMod 3) E₃ unitNegBK tateBK where
  toLinearMap := LinearMap.inl S₃ S₃ S₃
  map_phi a := by
    change ((-1 : S₃) * BreuilKisinRing.frobenius 3 (ZMod 3) a, (0 : S₃)) = tatePhi (a, 0)
    rw [tatePhi_apply]
    simp

/-- `(𝔖, -φ_𝔖)` with `N = 0`, an object of `Mod^{φ,N}_{/𝔖}`. -/
def unitNegPhiN : BreuilKisinPhiNModule 3 (ZMod 3) E₃ ℚ_[3] (RingHom.id ℚ_[3])
    (id_algebraMap_wittZMod 3) where
  toBreuilKisinModule := unitNegBK
  monodromy := 0
  monodromy_baseFiberPhi x := by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]

/-- `N ∘ (incl mod u) = 0`: the image of `e₁` is killed by `N`. -/
theorem tateFiberN_baseFiberMap_inclHom (x : ℚ_[3] ⊗[W₃] unitNegBK.fiber) :
    tateFiberN (BreuilKisinModule.baseFiberMap ℚ_[3] (M := unitNegBK) (N := tateBK) inclHom x) =
      0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c z =>
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    change c ⊗ₜ (Submodule.Quotient.mk (tateN (m, 0)) : tateBK.fiber) = 0
    simp [tateN, Prod.mk_zero_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- The inclusion `(𝔖, -φ_𝔖, 0) → (𝔖², φ, N)`, `e ↦ e₁`, a morphism of `Mod^{φ,N}_{/𝔖}`. -/
def inclPhiNHom : BreuilKisinPhiNModule.Hom 3 (ZMod 3) E₃ ℚ_[3] (RingHom.id ℚ_[3])
    (id_algebraMap_wittZMod 3) unitNegPhiN tatePhiN where
  hom := inclHom
  map_monodromy x := by
    exact (congrArg _ (LinearMap.zero_apply x)).trans
      ((map_zero _).trans (tateFiberN_baseFiberMap_inclHom x).symm)

section Robba

open Filter Topology PowerSeries PowerSeries.openUnitDiscAlgebra
/-- `σ = id`, the Frobenius of `ℚ_2 = W(𝔽_2)[1/2]`. -/
abbrev σ₂ : ℚ_[2] →+* ℚ_[2] := RingHom.id ℚ_[2]

theorem hσ₂ : ∀ a : ℚ_[2], ‖σ₂ a‖ = ‖a‖ := fun _ => rfl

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

theorem single_mem_robbaSeries (m : ℤ) : (Pi.single m 1 : ℤ → ℚ_[2]) ∈ robbaSeries ℚ_[2] := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun ρ _ => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [(Set.finite_singleton m).compl_mem_cofinite] with n hn
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hn
  simp [hn]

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

theorem frobenius_injective : Function.Injective φ₂ := by
  intro f g h
  apply Subtype.ext
  ext n
  have := congrArg (fun x : 𝒪 => PowerSeries.coeff (2 * n) (x : ℚ_[2]⟦X⟧)) h
  change PowerSeries.coeff (2 * n) (expand 2 two_ne_zero (f : ℚ_[2]⟦X⟧)) =
    PowerSeries.coeff (2 * n) (expand 2 two_ne_zero (g : ℚ_[2]⟦X⟧)) at this
  rwa [coeff_expand_mul, coeff_expand_mul] at this

end Robba

section Theta

open PowerSeries.openUnitDiscAlgebra TensorProduct CategoryTheory

local notation "𝒪" => PowerSeries.openUnitDiscAlgebra ℚ_[2]

local notation "φ₂" => PowerSeries.openUnitDiscAlgebra.frobenius σ₂ hσ₂ 2

/-- `W(𝔽₂) = ℤ₂`. -/
abbrev W₂ : Type := WittVector 2 (ZMod 2)

/-- The Breuil–Kisin ring `𝔖 = W(𝔽₂)⟦u⟧`. -/
abbrev S₂ : Type := BreuilKisinRing 2 (ZMod 2)

/-- The Eisenstein polynomial `E = u - 2 ∈ W(𝔽₂)[u]` of `π = 2`, `K = ℚ₂`. -/
abbrev E₂W : Polynomial W₂ := eisensteinP 2

/-- `‖W(𝔽₂)‖ ≤ 1` in `ℚ₂`. -/
instance factNormW₂ : Fact (∀ w : W₂, ‖algebraMap W₂ ℚ_[2] w‖ ≤ 1) :=
  ⟨fun w => PadicInt.norm_le_one (WittVector.equiv 2 w)⟩

/-- `𝔖` and `ℚ₂` act compatibly on `𝒪`. -/
instance smulCommClassS₂ : SMulCommClass S₂ ℚ_[2] 𝒪 :=
  ⟨fun s c f => by simp only [Algebra.smul_def]; ring⟩

/-- `Mod^{φ,N}_{/𝔖}` over `p = 2`, `k = 𝔽₂`, `E = u - 2`, `K₀ = ℚ₂`, `σ = id`. -/
abbrev PhiN₂ : Type 1 :=
  BreuilKisinPhiNModule 2 (ZMod 2) E₂W ℚ_[2] σ₂ (id_algebraMap_wittZMod 2)

theorem coe_algebraMap_S₂ (s : S₂) :
    ((algebraMap S₂ 𝒪 s : 𝒪) : PowerSeries ℚ_[2]) = PowerSeries.map (algebraMap W₂ ℚ_[2]) s := rfl

theorem frob_algebraMap_S₂ (s : S₂) :
    φ₂ (algebraMap S₂ 𝒪 s) = algebraMap S₂ 𝒪 (BreuilKisinRing.frobenius 2 (ZMod 2) s) := by
  apply Subtype.ext
  change PowerSeries.expand 2 two_ne_zero (PowerSeries.map (algebraMap W₂ ℚ_[2]) s) =
    PowerSeries.map (algebraMap W₂ ℚ_[2])
      (PowerSeries.expand 2 two_ne_zero (PowerSeries.map WittVector.frobenius s))
  rw [PowerSeries.map_expand]
  congr 2
  ext n
  simp [WittVector.frobenius_zmodp]

theorem constantCoeff_algebraMap_S₂ (s : S₂) :
    PowerSeries.constantCoeff ((algebraMap S₂ 𝒪 s : 𝒪) : PowerSeries ℚ_[2]) =
      algebraMap W₂ ℚ_[2] (PowerSeries.constantCoeff s) := by
  rw [coe_algebraMap_S₂, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem algebraMap_E₂W :
    Polynomial.aeval (coordinate ℚ_[2]) (E₂W.map (algebraMap W₂ ℚ_[2])) =
      algebraMap S₂ 𝒪 (Polynomial.aeval PowerSeries.X E₂W) := by
  simp only [eisensteinP, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_natCast,
    map_sub, Polynomial.aeval_X, map_natCast]
  rw [← BreuilKisinRing.toOpenUnitDisc_X (p := 2) (k := ZMod 2) Fact.out]
  rfl

variable (M : BreuilKisinModule 2 (ZMod 2) E₂W)

theorem mk_smul_fiber (s : S₂) (m : M.carrier) :
    (Submodule.Quotient.mk (s • m) : M.fiber) =
      PowerSeries.constantCoeff s • (Submodule.Quotient.mk m : M.fiber) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.restrictScalars_mem,
    ← algebraMap_smul S₂ (PowerSeries.constantCoeff s) m, ← sub_smul]
  refine Submodule.smul_mem_smul (Ideal.mem_span_singleton.2 ?_) Submodule.mem_top
  rw [PowerSeries.X_dvd_iff, map_sub]
  simp

/-- `φ_𝒪 ⊗ φ_M` on `𝒪 ⊗_𝔖 M`, as an additive map. -/
def thetaPhiAdd : 𝒪 ⊗[S₂] M.carrier →+ 𝒪 ⊗[S₂] M.carrier :=
  TensorProduct.liftAddHom
    { toFun := fun r => (TensorProduct.mk S₂ 𝒪 M.carrier (φ₂ r)).toAddMonoidHom.comp
        M.phi.toAddMonoidHom
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp }
    fun s r m => by
      change φ₂ (s • r) ⊗ₜ M.phi m = φ₂ r ⊗ₜ M.phi (s • m)
      rw [Algebra.smul_def, map_mul, frob_algebraMap_S₂, ← Algebra.smul_def,
        TensorProduct.smul_tmul, map_smulₛₗ]

theorem thetaPhiAdd_tmul (r : 𝒪) (m : M.carrier) :
    thetaPhiAdd M (r ⊗ₜ m) = φ₂ r ⊗ₜ M.phi m := rfl

/-- `φ_𝒪 ⊗ φ_M` on `𝒪 ⊗_𝔖 M`, a `φ_𝒪`-semilinear map. -/
def thetaPhi : 𝒪 ⊗[S₂] M.carrier →ₛₗ[φ₂] 𝒪 ⊗[S₂] M.carrier where
  toFun := thetaPhiAdd M
  map_add' := map_add _
  map_smul' c x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r m =>
      rw [TensorProduct.smul_tmul', thetaPhiAdd_tmul, thetaPhiAdd_tmul, smul_eq_mul, map_mul,
        TensorProduct.smul_tmul']
      rfl
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem thetaPhi_tmul (r : 𝒪) (m : M.carrier) : thetaPhi M (r ⊗ₜ m) = φ₂ r ⊗ₜ M.phi m := rfl

/-- The rank of `M`. -/
abbrev bkRank : ℕ := Fintype.card (Module.Free.ChooseBasisIndex S₂ M.carrier)

/-- An `𝔖`-basis of `M`. -/
def bkBasis : Module.Basis (Fin (bkRank M)) S₂ M.carrier :=
  (Module.Free.chooseBasis S₂ M.carrier).reindex (Fintype.equivFin _)

/-- The matrix of `φ_M` in `bkBasis`. -/
def phiMatrix : Matrix (Fin (bkRank M)) (Fin (bkRank M)) S₂ :=
  Matrix.of fun i j => (bkBasis M).repr (M.phi (bkBasis M j)) i

theorem phi_eq_sum (m : M.carrier) : M.phi m =
    ∑ j, BreuilKisinRing.frobenius 2 (ZMod 2) ((bkBasis M).repr m j) • M.phi (bkBasis M j) := by
  conv_lhs => rw [← (bkBasis M).sum_repr m]
  rw [map_sum]
  simp only [map_smulₛₗ]

theorem exists_mul_eq : ∃ (h : ℕ) (B : Matrix (Fin (bkRank M)) (Fin (bkRank M)) S₂),
    phiMatrix M * B = (Polynomial.aeval (PowerSeries.X : S₂) E₂W) ^ h • (1 : Matrix _ _ S₂) := by
  obtain ⟨h, hh⟩ := M.exists_pow_smul_mem
  have hspan : Submodule.span S₂ (Set.range M.phi) ≤
      Submodule.span S₂ (Set.range fun l => M.phi (bkBasis M l)) := by
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    rw [phi_eq_sum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun S₂).1
    (hspan (hh (bkBasis M j)))
  refine ⟨h, Matrix.of fun l j => c j l, Matrix.ext fun i j => ?_⟩
  have := congrArg (fun x => (bkBasis M).repr x i) (hc j)
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at this
  simp only [Matrix.mul_apply, phiMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [Finset.sum_congr rfl fun l _ => mul_comm _ _, this]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- The `𝒪`-basis `1 ⊗ eᵢ` of `𝒪 ⊗_𝔖 M`. -/
def thetaBasis : Module.Basis (Fin (bkRank M)) 𝒪 (𝒪 ⊗[S₂] M.carrier) :=
  Algebra.TensorProduct.basis 𝒪 (bkBasis M)

theorem thetaBasis_repr_one_tmul (m : M.carrier) (i : Fin (bkRank M)) :
    (thetaBasis M).repr (1 ⊗ₜ m) i = algebraMap S₂ 𝒪 ((bkBasis M).repr m i) := by
  simp [thetaBasis, Algebra.TensorProduct.basis_repr_tmul]

theorem thetaPhi_thetaBasis (j : Fin (bkRank M)) :
    thetaPhi M (thetaBasis M j) = 1 ⊗ₜ M.phi (bkBasis M j) := by
  rw [thetaBasis, Algebra.TensorProduct.basis_apply, thetaPhi_tmul, map_one]

theorem thetaBasis_repr_thetaPhi (x : 𝒪 ⊗[S₂] M.carrier) (i : Fin (bkRank M)) :
    (thetaBasis M).repr (thetaPhi M x) i =
      ∑ j, algebraMap S₂ 𝒪 (phiMatrix M i j) * φ₂ ((thetaBasis M).repr x j) := by
  conv_lhs => rw [← (thetaBasis M).sum_repr x]
  simp only [map_sum, map_smulₛₗ, thetaPhi_thetaBasis, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, thetaBasis_repr_one_tmul, phiMatrix,
    Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem algebraMap_E₂W_ne_zero :
    algebraMap S₂ 𝒪 (Polynomial.aeval (PowerSeries.X : S₂) E₂W) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : 𝒪 => PowerSeries.constantCoeff (f : PowerSeries ℚ_[2])) h
  simp only [constantCoeff_algebraMap_S₂] at h1
  simp [eisensteinP] at h1
  rw [map_ofNat] at h1
  exact two_ne_zero h1

theorem det_phiMatrix_ne_zero : algebraMap S₂ 𝒪 (phiMatrix M).det ≠ 0 := by
  obtain ⟨h, B, hB⟩ := exists_mul_eq M
  intro h0
  have h1 := congrArg (fun A => algebraMap S₂ 𝒪 A.det) hB
  simp only [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, map_mul, map_pow,
    h0, zero_mul] at h1
  exact pow_ne_zero _ (pow_ne_zero _ algebraMap_E₂W_ne_zero) h1.symm

theorem thetaPhi_injective : Function.Injective (thetaPhi M) := by
  intro x y hxy
  set A := (algebraMap S₂ 𝒪).mapMatrix (phiMatrix M)
  set w : Fin (bkRank M) → 𝒪 :=
    fun j => φ₂ ((thetaBasis M).repr x j) - φ₂ ((thetaBasis M).repr y j)
  have hAw : A.mulVec w = 0 := funext fun i => by
    have := congrArg (fun z => (thetaBasis M).repr z i) hxy
    simp only [thetaBasis_repr_thetaPhi] at this
    simp only [Matrix.mulVec, dotProduct, A, w, RingHom.mapMatrix_apply, Matrix.map_apply,
      mul_sub, Finset.sum_sub_distrib, this, sub_self, Pi.zero_apply]
  have hdw : A.det • w = 0 := by
    rw [← Matrix.one_mulVec w, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul,
      ← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_zero]
  have hdet : A.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact det_phiMatrix_ne_zero M
  refine (thetaBasis M).repr.injective (Finsupp.ext fun j => ?_)
  have hj := congrFun hdw j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, hdet, false_or, w,
    sub_eq_zero] at hj
  exact frobenius_injective hj

theorem thetaPhi_height : ∃ h : ℕ, ∀ x : 𝒪 ⊗[S₂] M.carrier,
    Polynomial.aeval (coordinate ℚ_[2]) (E₂W.map (algebraMap W₂ ℚ_[2])) ^ h • x ∈
      Submodule.span 𝒪 (Set.range (thetaPhi M)) := by
  obtain ⟨h, hh⟩ := M.exists_pow_smul_mem
  refine ⟨h, fun x => ?_⟩
  have hmk : ∀ m ∈ Submodule.span S₂ (Set.range M.phi),
      (1 : 𝒪) ⊗ₜ[S₂] m ∈ (Submodule.span 𝒪 (Set.range (thetaPhi M))).restrictScalars S₂ := by
    intro m hm
    refine Submodule.span_induction (fun y hy => ?_) (by simp) (fun a b _ _ ha hb => ?_)
      (fun s a _ ha => ?_) hm
    · obtain ⟨m', rfl⟩ := hy
      refine Submodule.subset_span ⟨1 ⊗ₜ m', ?_⟩
      rw [thetaPhi_tmul, map_one]
    · rw [tmul_add]; exact add_mem ha hb
    · rw [tmul_smul]; exact Submodule.smul_mem _ s ha
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r m =>
    have h2 : r ⊗ₜ[S₂] m = r • ((1 : 𝒪) ⊗ₜ m) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [h2, smul_comm, algebraMap_E₂W, ← map_pow, algebraMap_smul, ← tmul_smul]
    exact Submodule.smul_mem _ r (hmk _ (hh m))
  | add x y hx hy => rw [smul_add]; exact add_mem hx hy

/-- `𝒪 ⊗_𝔖 M` as an object of `Mod^φ_{/𝒪}` (`E = u - 2`). -/
abbrev thetaPhiModule : PhiModule σ₂ hσ₂ 2 (E₂W.map (algebraMap W₂ ℚ_[2])) where
  carrier := 𝒪 ⊗[S₂] M.carrier
  phi := thetaPhi M
  phi_injective := thetaPhi_injective M
  exists_pow_smul_mem := thetaPhi_height M

/-- `f - f(0) = u g` in `𝒪`. -/
theorem exists_sub_eq_coordinate_mul (f : 𝒪) : ∃ g : 𝒪,
    f - algebraMap ℚ_[2] 𝒪 (PowerSeries.constantCoeff (f : PowerSeries ℚ_[2])) =
      coordinate ℚ_[2] * g := by
  refine ⟨⟨PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (f : PowerSeries ℚ_[2]),
    fun r h0 h1 => ?_⟩, Subtype.ext ?_⟩
  · have hf := (PowerSeries.isRestricted_iff' r _).1 (f.2 r h0 h1)
    refine (PowerSeries.isRestricted_iff' r _).2 ?_
    have h2 := ((hf.comp (Filter.tendsto_add_atTop_nat 1)).div_const r)
    rw [zero_div] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, PowerSeries.coeff_mk, pow_succ]
    field_simp
  · exact PowerSeries.sub_const_eq_X_mul_shift _

/-- `D(Θ M) = (𝒪 ⊗_𝔖 M)/u`. -/
abbrev thetaFiber : Type :=
  fiber σ₂ hσ₂ 2 (E₂W.map (algebraMap W₂ ℚ_[2])) (thetaPhiModule M)

theorem algebraMap_S₂_C (w : W₂) :
    algebraMap S₂ 𝒪 (algebraMap W₂ S₂ w) = algebraMap ℚ_[2] 𝒪 (algebraMap W₂ ℚ_[2] w) :=
  Subtype.ext (by
    rw [coe_algebraMap_S₂]
    simp [PowerSeries.algebraMap_eq])

theorem one_tmul_smul_W (w : W₂) (m : M.carrier) :
    (1 : 𝒪) ⊗ₜ[S₂] (w • m) = algebraMap W₂ ℚ_[2] w • ((1 : 𝒪) ⊗ₜ[S₂] m) := by
  rw [← algebraMap_smul S₂ w m, tmul_smul, ← algebraMap_smul 𝒪 (algebraMap W₂ S₂ w),
    algebraMap_S₂_C, algebraMap_smul]

/-- `m̄ ↦ 1 ⊗ m mod u`, `M/uM → (𝒪 ⊗ M)/u`. -/
def fiberIncl : M.fiber →+ thetaFiber M :=
  letI : Module W₂ (thetaFiber M) := Module.compHom _ (algebraMap W₂ ℚ_[2])
  (Submodule.liftQ _
    { toFun := fun m => Submodule.Quotient.mk ((1 : 𝒪) ⊗ₜ[S₂] m)
      map_add' := fun a b => (congrArg _ (tmul_add _ a b)).trans (Submodule.Quotient.mk_add _)
      map_smul' := fun w m => by
        change _ = algebraMap W₂ ℚ_[2] w • _
        exact (congrArg _ (one_tmul_smul_W M w m)).trans (Submodule.Quotient.mk_smul _ _ _) }
    fun m hm => by
      rw [Submodule.restrictScalars_mem] at hm
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
      refine Submodule.smul_induction_on (p := fun x => (1 : 𝒪) ⊗ₜ[S₂] x ∈
        (Ideal.span {coordinate ℚ_[2]} • ⊤ : Submodule 𝒪 (𝒪 ⊗[S₂] M.carrier))) hm
        (fun r hr n _ => ?_) fun x y hx hy => by rw [tmul_add]; exact add_mem hx hy
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      rw [tmul_smul, ← algebraMap_smul 𝒪, map_mul]
      refine Submodule.smul_mem_smul (Ideal.mul_mem_left _ _ ?_) Submodule.mem_top
      rw [← BreuilKisinRing.toOpenUnitDisc_X (p := 2) (k := ZMod 2) Fact.out]
      exact Ideal.mem_span_singleton_self _).toAddMonoidHom

theorem fiberIncl_mk (m : M.carrier) :
    fiberIncl M (Submodule.Quotient.mk m) = Submodule.Quotient.mk ((1 : 𝒪) ⊗ₜ[S₂] m) := rfl

theorem fiberIncl_smul (w : W₂) (z : M.fiber) :
    fiberIncl M (w • z) = algebraMap W₂ ℚ_[2] w • fiberIncl M z := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [← Submodule.Quotient.mk_smul, fiberIncl_mk, fiberIncl_mk]
  exact (congrArg _ (one_tmul_smul_W M w m)).trans (Submodule.Quotient.mk_smul _ _ _)

/-- `c ⊗ m̄ ↦ c · (1 ⊗ m mod u)`, additively. -/
def fiberFwdAdd : ℚ_[2] ⊗[W₂] M.fiber →+ thetaFiber M :=
  TensorProduct.liftAddHom
    { toFun := fun c => (DistribSMul.toAddMonoidHom (thetaFiber M) c).comp (fiberIncl M)
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp [add_smul] }
    fun w c z => by
      change (w • c) • fiberIncl M z = c • fiberIncl M (w • z)
      rw [fiberIncl_smul, smul_smul, Algebra.smul_def, mul_comm]

theorem fiberFwdAdd_tmul (c : ℚ_[2]) (z : M.fiber) :
    fiberFwdAdd M (c ⊗ₜ z) = c • fiberIncl M z := rfl

/-- `K₀ ⊗_{W(k)} M/uM → D(Θ M)`. -/
def fiberFwd : ℚ_[2] ⊗[W₂] M.fiber →ₗ[ℚ_[2]] thetaFiber M where
  toFun := fiberFwdAdd M
  map_add' := map_add _
  map_smul' c x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a z =>
      rw [TensorProduct.smul_tmul', fiberFwdAdd_tmul, fiberFwdAdd_tmul, smul_eq_mul, mul_smul]
      rfl
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem fiberFwd_tmul (c : ℚ_[2]) (m : M.carrier) :
    fiberFwd M (c ⊗ₜ Submodule.Quotient.mk m) =
      c • Submodule.Quotient.mk ((1 : 𝒪) ⊗ₜ[S₂] m) := rfl

/-- `r ⊗ m ↦ r(0) ⊗ m̄`, additively. -/
def fiberBwdAdd : 𝒪 ⊗[S₂] M.carrier →+ ℚ_[2] ⊗[W₂] M.fiber :=
  TensorProduct.liftAddHom
    { toFun := fun r => (TensorProduct.mk W₂ ℚ_[2] M.fiber
          (PowerSeries.constantCoeff (r : PowerSeries ℚ_[2]))).toAddMonoidHom.comp
        (Submodule.mkQ _).toAddMonoidHom
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp }
    fun s r m => by
      change PowerSeries.constantCoeff ((s • r : 𝒪) : PowerSeries ℚ_[2]) ⊗ₜ
          (Submodule.Quotient.mk m : M.fiber) =
        PowerSeries.constantCoeff (r : PowerSeries ℚ_[2]) ⊗ₜ Submodule.Quotient.mk (s • m)
      rw [mk_smul_fiber, tmul_smul, smul_tmul', Algebra.smul_def, Algebra.smul_def,
        Subalgebra.coe_mul, map_mul, constantCoeff_algebraMap_S₂]

theorem fiberBwdAdd_tmul (r : 𝒪) (m : M.carrier) :
    fiberBwdAdd M (r ⊗ₜ m) = PowerSeries.constantCoeff (r : PowerSeries ℚ_[2]) ⊗ₜ
      (Submodule.Quotient.mk m : M.fiber) := rfl

/-- `r ⊗ m ↦ r(0) ⊗ m̄`, `ℚ₂`-linearly. -/
def fiberBwdLin : 𝒪 ⊗[S₂] M.carrier →ₗ[ℚ_[2]] ℚ_[2] ⊗[W₂] M.fiber where
  toFun := fiberBwdAdd M
  map_add' := map_add _
  map_smul' c x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r m =>
      rw [TensorProduct.smul_tmul', fiberBwdAdd_tmul, fiberBwdAdd_tmul, smul_tmul',
        Algebra.smul_def, Subalgebra.coe_mul, map_mul]
      simp
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem fiberBwdLin_tmul (r : 𝒪) (m : M.carrier) :
    fiberBwdLin M (r ⊗ₜ m) = PowerSeries.constantCoeff (r : PowerSeries ℚ_[2]) ⊗ₜ
      (Submodule.Quotient.mk m : M.fiber) := rfl

/-- `D(Θ M) → K₀ ⊗_{W(k)} M/uM`. -/
def fiberBwd : thetaFiber M →ₗ[ℚ_[2]] ℚ_[2] ⊗[W₂] M.fiber :=
  Submodule.liftQ _ (fiberBwdLin M) fun x hx => by
    rw [Submodule.restrictScalars_mem] at hx
    rw [LinearMap.mem_ker]
    refine Submodule.smul_induction_on (p := fun x => fiberBwdLin M x = 0) hx
      (fun r hr n hn => ?_) fun x y hx hy => by rw [map_add, hx, hy, add_zero]
    clear hn
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    induction n using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero]
    | tmul r m =>
      refine ((congrArg (fiberBwdLin M) (smul_tmul' _ r m)).trans
        (fiberBwdLin_tmul M _ m)).trans ?_
      simp [coordinate]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, add_zero]

/-- `D(Θ M) ≅ K₀ ⊗_{W(k)} M/uM`. -/
def fiberEquiv₂ : ℚ_[2] ⊗[W₂] M.fiber ≃ₗ[ℚ_[2]] thetaFiber M :=
  LinearEquiv.ofLinearMap (fiberFwd M) (fiberBwd M)
    (LinearMap.ext fun y => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul r m =>
        change fiberFwd M (fiberBwdAdd M (r ⊗ₜ m)) = _
        rw [fiberBwdAdd_tmul, fiberFwd_tmul, ← Submodule.Quotient.mk_smul, smul_tmul',
          LinearMap.id_apply]
        refine (Submodule.Quotient.eq _).2 ?_
        rw [Submodule.restrictScalars_mem, ← sub_tmul]
        obtain ⟨g, hg⟩ := exists_sub_eq_coordinate_mul r
        rw [Algebra.smul_def, mul_one, ← neg_sub, hg, neg_tmul, ← smul_eq_mul, ← smul_tmul']
        exact neg_mem (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _)
          Submodule.mem_top)
      | add x y hx hy =>
        rw [Submodule.Quotient.mk_add, map_add, map_add, hx, hy])
    (LinearMap.ext fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul c z =>
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        change fiberBwd M (fiberFwd M (c ⊗ₜ Submodule.Quotient.mk m)) = _
        rw [fiberFwd_tmul, ← Submodule.Quotient.mk_smul, smul_tmul', LinearMap.id_apply]
        exact (fiberBwdLin_tmul M _ m).trans (by simp [Algebra.smul_def])
      | add x y hx hy => rw [map_add, hx, hy, map_add])

theorem fiberEquiv₂_tmul (c : ℚ_[2]) (m : M.carrier) :
    fiberEquiv₂ M (c ⊗ₜ Submodule.Quotient.mk m) =
      c • Submodule.Quotient.mk ((1 : 𝒪) ⊗ₜ[S₂] m) := rfl

theorem fiberPhi_fiberEquiv₂ (x : ℚ_[2] ⊗[W₂] M.fiber) :
    fiberPhi σ₂ hσ₂ 2 (E₂W.map (algebraMap W₂ ℚ_[2])) (thetaPhiModule M) (fiberEquiv₂ M x) =
      fiberEquiv₂ M (M.baseFiberPhi ℚ_[2] σ₂ (id_algebraMap_wittZMod 2) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c z =>
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [fiberEquiv₂_tmul, map_smulₛₗ]
    change c • Submodule.Quotient.mk (thetaPhi M (1 ⊗ₜ m)) =
      fiberEquiv₂ M (c ⊗ₜ Submodule.Quotient.mk (M.phi m))
    rw [thetaPhi_tmul, map_one, fiberEquiv₂_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `𝔖 → 𝒪 → R`. -/
def κ₀ : S₂ →+* robba₂.carrier := (algebraMap 𝒪 robba₂.carrier).comp (algebraMap S₂ 𝒪)

theorem κ₀_coeff (s : S₂) (n : ℤ) : robba₂.coeff (κ₀ s) n =
    if 0 ≤ n then algebraMap W₂ ℚ_[2] (PowerSeries.coeff n.toNat s) else 0 := by
  rw [κ₀, RingHom.comp_apply, robba₂.coeff_algebraMap, coe_algebraMap_S₂, PowerSeries.coeff_map]

theorem κ₀_mem (s : S₂) : κ₀ s ∈ robba₂.integral := fun n => by
  rw [κ₀_coeff]
  split_ifs
  · exact factNormW₂.out _
  · simp

/-- `𝔖 → R^int`. -/
def κ : S₂ →+* robba₂.integral := κ₀.codRestrict _ κ₀_mem

/-- The coefficients of `(u - 2)⁻¹ = Σ_{k ≥ 0} 2^k u^{-k-1}` in `R^int`. -/
def invSeq (n : ℤ) : ℚ_[2] := if n < 0 then 2 ^ (-n - 1).toNat else 0

theorem norm_two_pow (k : ℕ) : ‖(2 : ℚ_[2]) ^ k‖ = (1 / 2) ^ k := by
  rw [norm_pow]
  congr 1
  have := Padic.norm_p (p := 2)
  simpa using this

theorem norm_invSeq_le (n : ℤ) : ‖invSeq n‖ ≤ 1 := by
  unfold invSeq
  split_ifs
  · rw [norm_two_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · simp

theorem invSeq_mem : invSeq ∈ robbaSeries ℚ_[2] := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  set q : ℝ := (2 * ρ)⁻¹ with hq
  have hq0 : 0 ≤ q := inv_nonneg.2 (by linarith)
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (by linarith [hρ.1])
  have hnat : Filter.Tendsto Int.natAbs Filter.cofinite Filter.atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Filter.Tendsto.cofinite_of_finite_preimage_singleton fun m =>
      ((Set.toFinite {(m : ℤ), -(m : ℤ)}).subset fun n hn => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff] at hn ⊢
        omega).to_subtype
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hnat).const_mul 2
  rw [mul_zero] at hlim
  refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (zpow_nonneg hρ0.le n))
    (fun n => ?_) hlim
  simp only [Function.comp_apply]
  by_cases hn : n < 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    have hk : (-(-((k : ℤ) + 1)) - 1).toNat = k := by omega
    have hk' : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
    rw [invSeq, if_pos hn, hk, norm_two_pow, hk', zpow_neg, ← Nat.cast_succ, zpow_natCast, hq]
    apply le_of_eq
    rw [Nat.succ_eq_add_one, mul_inv, mul_pow, inv_pow, inv_pow, one_div, inv_pow,
      pow_succ (2 : ℝ) k]
    field_simp
  · rw [invSeq, if_neg hn, norm_zero, zero_mul]
    exact mul_nonneg (by norm_num) (pow_nonneg hq0 _)

/-- `(u - 2)⁻¹ ∈ R^int`. -/
def invE : robba₂.integral := ⟨⟨invSeq, invSeq_mem⟩, fun n => norm_invSeq_le n⟩

theorem κ₀_E_coeff (n : ℤ) : robba₂.coeff (κ₀ (Polynomial.aeval PowerSeries.X E₂W)) n =
    if n = 0 then -2 else if n = 1 then 1 else 0 := by
  rw [κ₀_coeff]
  simp only [eisensteinP, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    PowerSeries.algebraMap_eq]
  split_ifs with h0 h1 h2 <;> first | omega | skip
  · subst h1; simpa using map_ofNat (algebraMap W₂ ℚ_[2]) 2
  · subst h2; simp
  · rw [PowerSeries.coeff_X, PowerSeries.coeff_C, if_neg (by omega), if_neg (by omega),
      map_zero, sub_zero]
  · rfl

theorem isUnit_κ_E : IsUnit (κ (Polynomial.aeval PowerSeries.X E₂W)) := by
  refine IsUnit.of_mul_eq_one invE (Subtype.ext (Subtype.ext (funext fun n => ?_)))
  change conv (robba₂.coeff (κ₀ (Polynomial.aeval PowerSeries.X E₂W))) invSeq n =
    (Pi.single 0 1 : ℤ → ℚ_[2]) n
  unfold conv
  rw [tsum_eq_sum (s := {0, 1}) fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [κ₀_E_coeff, if_neg hi.1, if_neg hi.2, zero_mul], Finset.sum_pair zero_ne_one,
    κ₀_E_coeff, κ₀_E_coeff]
  simp only [if_true, one_ne_zero, if_false, one_mul, sub_zero, Pi.single_apply, invSeq]
  rcases lt_trichotomy n 0 with hn | hn | hn
  · rw [if_pos hn, if_pos (by omega), if_neg (by omega)]
    rw [show (-(n - 1) - 1).toNat = (-n - 1).toNat + 1 by omega, pow_succ]
    ring
  · subst hn
    simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp

theorem isUnit_κ_det : IsUnit (κ (phiMatrix M).det) := by
  obtain ⟨h, B, hB⟩ := exists_mul_eq M
  have h1 := congrArg (fun A => κ A.det) hB
  simp only [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, map_mul, map_pow] at h1
  exact isUnit_of_mul_isUnit_left (h1 ▸ (isUnit_κ_E.pow _).pow _)

instance nontrivial_robba₂ : Nontrivial robba₂.carrier :=
  ⟨⟨1, 0, fun h => by
    have h1 := congrArg (fun x : robba₂.carrier => robba₂.coeff x 0) h
    change (Pi.single 0 1 : ℤ → ℚ_[2]) 0 = 0 at h1
    simp at h1⟩⟩

/-- The `R`-basis `1 ⊗ 1 ⊗ eᵢ` of `R ⊗_𝒪 (𝒪 ⊗_𝔖 M)`. -/
def robbaBasis : Module.Basis (Fin (bkRank M)) robba₂.carrier
    (robba₂.carrier ⊗[𝒪] (thetaPhiModule M).carrier) :=
  Algebra.TensorProduct.basis robba₂.carrier (thetaBasis M)

theorem twistMatrix_robbaBasis (i j : Fin (bkRank M)) :
    robba₂.twistMatrix 2 (frob₂.baseChange (thetaPhiModule M)) 0 (robbaBasis M)
      i j = κ₀ (phiMatrix M i j) := by
  simp only [RobbaRing.twistMatrix, Matrix.of_apply, Rat.num_zero, neg_zero, zpow_zero, map_one,
    one_smul, Rat.den_zero, Function.iterate_one]
  rw [robbaBasis, Algebra.TensorProduct.basis_apply]
  change (Algebra.TensorProduct.basis robba₂.carrier (thetaBasis M)).repr
    (frob₂.toRingHom 1 ⊗ₜ thetaPhi M (thetaBasis M j)) i = _
  rw [map_one, Algebra.TensorProduct.basis_repr_tmul, thetaPhi_thetaBasis]
  simp [thetaBasis_repr_one_tmul, κ₀, phiMatrix]

theorem thetaPhiModule_pureSlopeZero (hn : bkRank M ≠ 0) :
    (thetaPhiModule M).IsPureOfSlope frob₂ 0 := by
  have : Nontrivial (robba₂.carrier ⊗[𝒪] (thetaPhiModule M).carrier) :=
    nontrivial_of_ne _ _ ((robbaBasis M).ne_zero ⟨0, Nat.pos_of_ne_zero hn⟩)
  have hA : robba₂.twistMatrix 2 (frob₂.baseChange (thetaPhiModule M)) 0
      (robbaBasis M) = κ₀.mapMatrix (phiMatrix M) := Matrix.ext (twistMatrix_robbaBasis M)
  obtain ⟨v, hv⟩ := isUnit_κ_det M
  refine ⟨this, bkRank M, robbaBasis M, fun i j => ?_, v, ?_⟩
  · rw [twistMatrix_robbaBasis]
    exact κ₀_mem _
  · rw [hA, ← RingHom.map_det, hv]
    rfl

variable (X : PhiN₂)

/-- `N` on `D(Θ M)`, transported from `K₀ ⊗ M/uM`. -/
def thetaMonodromy : thetaFiber X.toBreuilKisinModule →ₗ[ℚ_[2]] thetaFiber X.toBreuilKisinModule :=
  (fiberEquiv₂ X.toBreuilKisinModule).toLinearMap ∘ₗ X.monodromy ∘ₗ
    (fiberEquiv₂ X.toBreuilKisinModule).symm.toLinearMap

theorem thetaMonodromy_fiberEquiv₂ (x : ℚ_[2] ⊗[W₂] X.toBreuilKisinModule.fiber) :
    thetaMonodromy X (fiberEquiv₂ _ x) = fiberEquiv₂ _ (X.monodromy x) := by
  simp [thetaMonodromy]

/-- `Θ(M) = (𝒪 ⊗_𝔖 M, φ_𝒪 ⊗ φ_M, N)` in `Mod^{φ,N}_{/𝒪}`. -/
def thetaObj : FiberPhiNModule σ₂ hσ₂ 2 (E₂W.map (algebraMap W₂ ℚ_[2])) where
  toPhiModule := thetaPhiModule X.toBreuilKisinModule
  monodromy := thetaMonodromy X
  monodromy_fiberPhi y := by
    obtain ⟨x, rfl⟩ := (fiberEquiv₂ _).surjective y
    rw [fiberPhi_fiberEquiv₂, thetaMonodromy_fiberEquiv₂, thetaMonodromy_fiberEquiv₂,
      X.monodromy_baseFiberPhi, map_smul, fiberPhi_fiberEquiv₂]

theorem thetaObj_pureSlopeZero :
    FiberPhiNModule.pureSlopeZero σ₂ hσ₂ 2 (E₂W.map (algebraMap W₂ ℚ_[2])) frob₂ (thetaObj X) := by
  by_cases hn : bkRank X.toBreuilKisinModule = 0
  · exact Or.inl ⟨fun x y => (thetaBasis _).repr.injective
      (Finsupp.ext fun i => absurd i.2 (by omega))⟩
  · exact Or.inr (thetaPhiModule_pureSlopeZero _ hn)

variable {X} {Y : PhiN₂}

theorem phi_algebraMap_Q (c : ℚ_[2]) : φ₂ (algebraMap ℚ_[2] 𝒪 c) = algebraMap ℚ_[2] 𝒪 c :=
  Subtype.ext (by
    change PowerSeries.expand 2 two_ne_zero (PowerSeries.map (RingHom.id ℚ_[2])
      (PowerSeries.C c)) = PowerSeries.C c
    rw [PowerSeries.map_C, PowerSeries.expand_C]
    rfl)

/-- `c · (1 ⊗ f)` as a morphism `Θ(X) → Θ(Y)` of `Mod^φ_{/𝒪}`. -/
def thetaPhiHom (c : ℚ_[2]) (f : X.toBreuilKisinModule ⟶ Y.toBreuilKisinModule) :
    thetaPhiModule X.toBreuilKisinModule ⟶ thetaPhiModule Y.toBreuilKisinModule :=
  ⟨algebraMap ℚ_[2] 𝒪 c • f.toLinearMap.baseChange 𝒪, fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r m =>
      change algebraMap ℚ_[2] 𝒪 c • f.toLinearMap.baseChange 𝒪 (thetaPhi _ (r ⊗ₜ m)) =
        thetaPhi _ (algebraMap ℚ_[2] 𝒪 c • f.toLinearMap.baseChange 𝒪 (r ⊗ₜ m))
      rw [map_smulₛₗ, phi_algebraMap_Q, thetaPhi_tmul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, thetaPhi_tmul, f.map_phi]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]⟩

theorem thetaPhiHom_apply (c : ℚ_[2]) (f : X.toBreuilKisinModule ⟶ Y.toBreuilKisinModule)
    (x : 𝒪 ⊗[S₂] X.toBreuilKisinModule.carrier) :
    (thetaPhiHom c f).toLinearMap x = c • f.toLinearMap.baseChange 𝒪 x :=
  algebraMap_smul 𝒪 c _

theorem fiberMap_thetaPhiHom (c : ℚ_[2]) (f : X.toBreuilKisinModule ⟶ Y.toBreuilKisinModule)
    (x : ℚ_[2] ⊗[W₂] X.toBreuilKisinModule.fiber) :
    fiberMap σ₂ hσ₂ 2 _ (thetaPhiHom c f) (fiberEquiv₂ _ x) =
      c • fiberEquiv₂ _ (BreuilKisinModule.baseFiberMap ℚ_[2] f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul a z =>
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [fiberEquiv₂_tmul, map_smul]
    change a • Submodule.Quotient.mk ((thetaPhiHom c f).toLinearMap (1 ⊗ₜ m)) =
      c • fiberEquiv₂ _ (a ⊗ₜ Submodule.Quotient.mk (f.toLinearMap m))
    rw [thetaPhiHom_apply, LinearMap.baseChange_tmul, fiberEquiv₂_tmul, Submodule.Quotient.mk_smul,
      smul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]

/-- `c · (1 ⊗ f)` as a morphism `Θ(X) → Θ(Y)` of `Mod^{φ,N}_{/𝒪}`. -/
def thetaHom (c : ℚ_[2]) (f : X ⟶ Y) : thetaObj X ⟶ thetaObj Y :=
  ⟨thetaPhiHom c f.hom, fun y => by
    obtain ⟨x, rfl⟩ := (fiberEquiv₂ _).surjective y
    change fiberMap σ₂ hσ₂ 2 _ (thetaPhiHom c f.hom) (thetaMonodromy X (fiberEquiv₂ _ x)) =
      thetaMonodromy Y (fiberMap σ₂ hσ₂ 2 _ (thetaPhiHom c f.hom) (fiberEquiv₂ _ x))
    rw [thetaMonodromy_fiberEquiv₂, fiberMap_thetaPhiHom, fiberMap_thetaPhiHom, map_smul,
      thetaMonodromy_fiberEquiv₂, f.map_monodromy]⟩

theorem thetaHom_apply (c : ℚ_[2]) (f : X ⟶ Y) (x : 𝒪 ⊗[S₂] X.toBreuilKisinModule.carrier) :
    (thetaHom c f).hom.toLinearMap x = c • f.hom.toLinearMap.baseChange 𝒪 x :=
  thetaPhiHom_apply c f.hom x

theorem thetaObj_hom_ext {A B : FiberPhiNModule σ₂ hσ₂ 2 (E₂W.map (algebraMap W₂ ℚ_[2]))}
    {f g : A ⟶ B} (h : ∀ x, f.hom.toLinearMap x = g.hom.toLinearMap x) : f = g :=
  FiberPhiNModule.Hom.ext (PhiModule.Hom.ext (LinearMap.ext h))

theorem thetaHom_ext' {f g : thetaObj X ⟶ thetaObj Y}
    (h : ∀ x : 𝒪 ⊗[S₂] X.toBreuilKisinModule.carrier, f.hom.toLinearMap x = g.hom.toLinearMap x) :
    f = g :=
  thetaObj_hom_ext h

/-- The target `Mod^{φ,N,0}_{/𝒪}` over `ℚ₂`. -/
abbrev Target₂ : Type 1 :=
  (FiberPhiNModule.pureSlopeZero σ₂ hσ₂ 2 (E₂W.map (algebraMap W₂ ℚ_[2])) frob₂).FullSubcategory

/-- `Θ : Mod^{φ,N}_{/𝔖} → Mod^{φ,N,0}_{/𝒪}`, `M ↦ 𝒪 ⊗_𝔖 M`. -/
def thetaFunctor : PhiN₂ ⥤ Target₂ where
  obj X := ⟨thetaObj X, thetaObj_pureSlopeZero X⟩
  map f := ObjectProperty.homMk (thetaHom 1 f)
  map_id X := ObjectProperty.hom_ext _ (thetaObj_hom_ext fun x => by
    refine (thetaHom_apply 1 (𝟙 X) x).trans ?_
    rw [one_smul]
    change (LinearMap.id : X.toBreuilKisinModule.carrier →ₗ[S₂] _).baseChange 𝒪 x = x
    rw [LinearMap.baseChange_id]
    rfl)
  map_comp f g := ObjectProperty.hom_ext _ (thetaObj_hom_ext fun x => by
    refine (thetaHom_apply 1 (f ≫ g) x).trans ?_
    refine Eq.trans ?_ ((congrArg (thetaHom 1 g).hom.toLinearMap (thetaHom_apply 1 f x)).trans
      (thetaHom_apply 1 g _)).symm
    rw [one_smul, one_smul, one_smul]
    change (g.hom.toLinearMap ∘ₗ f.hom.toLinearMap).baseChange 𝒪 x = _
    rw [LinearMap.baseChange_comp]
    rfl)

theorem baseChange_isogeny {A B : BreuilKisinModule 2 (ZMod 2) E₂W} (f : A ⟶ B) (g : B ⟶ A)
    (n : ℕ) (h : g.toLinearMap ∘ₗ f.toLinearMap = 2 ^ n • LinearMap.id)
    (x : 𝒪 ⊗[S₂] A.carrier) :
    ((2 : ℚ_[2]) ^ n)⁻¹ • g.toLinearMap.baseChange 𝒪 (f.toLinearMap.baseChange 𝒪 x) = x := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r m =>
    rw [LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.id_apply, tmul_smul,
      ← Nat.cast_smul_eq_nsmul ℚ_[2], smul_smul]
    simp
  | add x y hx hy => rw [map_add, smul_add, hx, hy]

/-- `Θ` inverts the `p`-isogenies: `Θ(f)⁻¹ = 2^{-n} Θ(g)` when `g f = f g = 2^n`. -/
theorem thetaFunctor_inverts : (BreuilKisinPhiNModule.isogeny 2 (ZMod 2) E₂W ℚ_[2] σ₂
    (id_algebraMap_wittZMod 2)).IsInvertedBy thetaFunctor := by
  rintro X Y f ⟨g, n, hgf, hfg⟩
  rw [← ObjectProperty.isIso_hom_iff]
  refine ⟨⟨thetaHom ((2 : ℚ_[2]) ^ n)⁻¹ g, thetaHom_ext' fun x => ?_, thetaHom_ext' fun x => ?_⟩⟩
  · change (thetaHom _ g).hom.toLinearMap ((thetaHom 1 f).hom.toLinearMap x) = x
    rw [thetaHom_apply, thetaHom_apply, one_smul]
    exact baseChange_isogeny f.hom g.hom n hgf x
  · change (thetaHom 1 f).hom.toLinearMap ((thetaHom _ g).hom.toLinearMap x) = x
    rw [thetaHom_apply, thetaHom_apply, one_smul, ← algebraMap_smul 𝒪, map_smul, algebraMap_smul]
    exact baseChange_isogeny g.hom f.hom n hfg x

/-- `Θ : Mod^{φ,N}_{/𝔖} → Mod^{φ,N,0}_{/𝒪}`, `M ↦ 𝒪 ⊗_𝔖 M` with `φ_𝒪 ⊗ φ_M`, the monodromy
carried along `D(Θ M) ≅ ℚ₂ ⊗_{ℤ₂} M/uM`, and `Θ(f) = 1 ⊗ f`, over `p = 2`, `k = 𝔽₂`,
`E = u - 2`, `K₀ = ℚ₂`, `σ = id`, with the Robba ring `R` of `ℚ₂` and `φ_R`. Every `Θ(M)` is
pure of slope `0` (the `𝔖`-matrix of `φ_M` lies in `GL_n(R^int)`), and `Θ` inverts
`p`-isogenies.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, (10.4.4), p. 170. -/
def theta₂ : BreuilKisinPhiNModule.Theta 2 (ZMod 2) E₂W σ₂ (id_algebraMap_wittZMod 2) hσ₂
    frob₂ where
  functor := thetaFunctor
  equiv _ := LinearEquiv.refl 𝒪 _
  phi_equiv_symm _ _ _ := rfl
  fiberEquiv X := fiberEquiv₂ X.toBreuilKisinModule
  fiberEquiv_tmul _ m := (fiberEquiv₂_tmul _ 1 m).trans (one_smul _ _)
  monodromy_fiberEquiv X x := thetaMonodromy_fiberEquiv₂ X x
  equiv_map g x := (thetaHom_apply 1 g x).trans (one_smul _ _)
  inverts := thetaFunctor_inverts

end Theta

end NT.Witnesses.NumberTheory.PAdicHodge.Kisin.BreuilKisinModule
