/-
The Laurent series of meromorphic germs and their even parts.
-/
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus
import Canon.Lemmas.TopologicalRecursion.Symmetry.Support

/-!
# Laurent series of germs

A meromorphic germ at `0` has a Laurent series, compatibly with products, and its residue is a
coefficient.  Every series in `ζ` is `P (ζ ^ 2) + ζ Q (ζ ^ 2)`.  In the residue of an odd germ times
the product of two germs at `ζ` and `-ζ` only the parts `P` matter if the parts `Q` are regular.

## Main definitions

* `TopologicalRecursion.Symmetry.HasLaurent`: a Laurent series of a germ.
* `TopologicalRecursion.Symmetry.sq`: the substitution of `ζ ^ 2` for the variable.
* `TopologicalRecursion.Symmetry.HasParts`: the parts `P` and `Q`.

## Main result

* `TopologicalRecursion.Symmetry.HasParts.residue_mul`: the residue of the product.
-/

noncomputable section

namespace TopologicalRecursion.Symmetry

open Filter HahnSeries
open scoped Topology

variable {f g f' g' k : ℂ → ℂ} {L M P P' : LaurentSeries ℂ}

/-- The meromorphic germ `f` at `0` has the Laurent series `L`. -/
def HasLaurent (f : ℂ → ℂ) (L : LaurentSeries ℂ) : Prop :=
  ∃ (n : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g 0 ∧ (∀ᶠ z in 𝓝[≠] 0, f z = g z / z ^ n) ∧
    L = single (-n : ℤ) 1 * ofPowerSeries ℤ ℂ (taylorSeries g)

namespace HasLaurent

theorem meromorphicAt (hf : HasLaurent f L) : MeromorphicAt f 0 := by
  obtain ⟨n, g, hg, he, -⟩ := hf
  exact (hg.meromorphicAt.fun_div ((MeromorphicAt.id 0).fun_pow n)).congr
    (he.mono fun z hz => hz.symm)

theorem congr (hf : HasLaurent f L) (h : ∀ᶠ z in 𝓝[≠] 0, f' z = f z) : HasLaurent f' L := by
  obtain ⟨n, g, hg, he, hL⟩ := hf
  exact ⟨n, g, hg, by filter_upwards [he, h] with z h1 h2; rw [h2, h1], hL⟩

theorem of_analyticAt (hf : AnalyticAt ℂ f 0) :
    HasLaurent f (ofPowerSeries ℤ ℂ (taylorSeries f)) :=
  ⟨0, f, hf, by simp, by simp⟩

theorem mul (hf : HasLaurent f L) (hf' : HasLaurent f' M) :
    HasLaurent (fun z => f z * f' z) (L * M) := by
  obtain ⟨n, g, hg, he, rfl⟩ := hf
  obtain ⟨m, g', hg', he', rfl⟩ := hf'
  refine ⟨n + m, fun z => g z * g' z, hg.fun_mul hg', ?_, ?_⟩
  · filter_upwards [he, he'] with z h1 h2
    rw [h1, h2, pow_add, div_mul_div_comm]
  · rw [taylorSeries_mul hg hg', map_mul, Nat.cast_add, neg_add, ← mul_one (1 : ℂ),
      ← single_mul_single, mul_one]
    ring

theorem inv_pow (n : ℕ) : HasLaurent (fun z => (z ^ n)⁻¹) (single (-n : ℤ) 1) :=
  ⟨n, fun _ => 1, analyticAt_const, .of_forall fun z => (one_div _).symm, by
    rw [taylorSeries_const, RingHom.map_one, RingHom.map_one, mul_one]⟩

theorem const (c : ℂ) : HasLaurent (fun _ => c) (C c) := by
  simpa [taylorSeries_const] using of_analyticAt (analyticAt_const (v := c) (x := (0 : ℂ)))

theorem const_mul (c : ℂ) (hf : HasLaurent f L) : HasLaurent (fun z => c * f z) (C c * L) :=
  (const c).mul hf

theorem add (hf : HasLaurent f L) (hf' : HasLaurent f' M) :
    HasLaurent (fun z => f z + f' z) (L + M) := by
  obtain ⟨n, g, hg, he, rfl⟩ := hf
  obtain ⟨m, g', hg', he', rfl⟩ := hf'
  have hp : ∀ j : ℕ, AnalyticAt ℂ (fun z : ℂ => z ^ j) 0 := fun j => analyticAt_id.fun_pow j
  have ht : ∀ j : ℕ, taylorSeries (fun z => z ^ j) = PowerSeries.X ^ j := fun j => by
    induction j with
    | zero => simpa using taylorSeries_const 1
    | succ j ih =>
      rw [pow_succ, ← ih, ← taylorSeries_id,
        ← taylorSeries_mul (g := fun z => z) (hp j) analyticAt_id]
      simp only [pow_succ]
  have hs : ∀ j : ℕ, single (-(j : ℤ)) (1 : ℂ) * single (j : ℤ) 1 = 1 := fun j => by
    rw [single_mul_single, neg_add_cancel, mul_one]
    rfl
  refine ⟨n + m, fun z => g z * z ^ m + g' z * z ^ n,
    (hg.fun_mul (hp m)).fun_add (hg'.fun_mul (hp n)), ?_, ?_⟩
  · filter_upwards [he, he', self_mem_nhdsWithin] with z h1 h2 (h3 : z ≠ 0)
    rw [h1, h2, pow_add]
    field_simp
  · rw [taylorSeries_add (hg.fun_mul (hp m)) (hg'.fun_mul (hp n)), taylorSeries_mul hg (hp m),
      taylorSeries_mul hg' (hp n), ht, ht, map_add, map_mul, map_mul, ofPowerSeries_X_pow,
      ofPowerSeries_X_pow, Nat.cast_add, neg_add, ← mul_one (1 : ℂ), ← single_mul_single, mul_one]
    linear_combination -(single (-(n : ℤ)) (1 : ℂ) * ofPowerSeries ℤ ℂ (taylorSeries g)) * hs m -
      single (-(m : ℤ)) (1 : ℂ) * ofPowerSeries ℤ ℂ (taylorSeries g') * hs n

/-- **The residue** is the coefficient of `ζ⁻¹`. -/
theorem residue_eq (hf : HasLaurent f L) : residue f 0 = L.coeff (-1) := by
  obtain ⟨n, g, hg, he, rfl⟩ := hf
  rw [residue_congr he, coeff_single_mul, one_mul]
  obtain - | n := n
  · simp only [pow_zero, div_one]
    rw [residue_eq_zero_of_analyticAt hg, ofPowerSeries_mem_orderGE _ _ (by simp)]
  · rw [show (-1 : ℤ) - -((n + 1 : ℕ) : ℤ) = n by push_cast; ring, ofPowerSeries_apply_coeff,
      coeff_taylorSeries hg]

end HasLaurent

/-- The substitution of `ζ ^ 2` for the variable. -/
def sq : LaurentSeries ℂ →+* LaurentSeries ℂ :=
  embDomainRingHom (AddMonoidHom.mulLeft (2 : ℤ)) (fun a b h => by simpa using h)
    fun a b => by simp

theorem sq_single (r : ℤ) (c : ℂ) : sq (single r c) = single (2 * r) c :=
  embDomain_single

theorem coeff_sq_two_mul (P : LaurentSeries ℂ) (r : ℤ) : (sq P).coeff (2 * r) = P.coeff r :=
  embDomain_coeff

theorem coeff_sq_odd (P : LaurentSeries ℂ) (r : ℤ) : (sq P).coeff (2 * r + 1) = 0 :=
  embDomain_of_notMem_range fun ⟨s, hs⟩ => by
    have hs : 2 * s = 2 * r + 1 := hs
    omega

theorem coeff_ofPowerSeries_of_neg (Q : PowerSeries ℂ) {r : ℤ} (h : r < 0) :
    (ofPowerSeries ℤ ℂ Q).coeff r = 0 :=
  ofPowerSeries_mem_orderGE Q r h

/-- The germ `f` is `P (ζ ^ 2) + ζ Q (ζ ^ 2)`. -/
def HasParts (f : ℂ → ℂ) (P : LaurentSeries ℂ) (Q : PowerSeries ℂ) : Prop :=
  HasLaurent f (sq P + single 1 1 * sq (ofPowerSeries ℤ ℂ Q)) ∧
    HasLaurent (fun z => f (-z)) (sq P - single 1 1 * sq (ofPowerSeries ℤ ℂ Q))

namespace HasParts

variable {Q Q' K : PowerSeries ℂ}

theorem congr (h : HasParts f P Q) (h' : ∀ᶠ z in 𝓝[≠] 0, f' z = f z) : HasParts f' P Q := by
  refine ⟨h.1.congr h', h.2.congr ?_⟩
  have h1 : Tendsto (fun z : ℂ => -z) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto' continuous_neg _ _ neg_zero |>.mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => neg_ne_zero.2 hz⟩
  exact h1.eventually h'

theorem const (c : ℂ) : HasParts (fun _ => c) (C c) 0 := by
  have h : sq (C c) = C c := embDomainRingHom_C
  rw [HasParts, h, map_zero, map_zero, mul_zero, add_zero, sub_zero]
  exact ⟨.const c, .const c⟩

/-- The values of a germ at opposite points. -/
theorem const_mul_add (r s : ℂ) (h : HasParts f P Q) : HasLaurent (fun z => r * f z + s * f (-z))
    (C (r + s) * sq P + C (r - s) * (single 1 1 * sq (ofPowerSeries ℤ ℂ Q))) := by
  convert (h.1.const_mul r).add (h.2.const_mul s) using 1
  rw [C.map_add, map_sub C]
  ring

theorem add (h : HasParts f P Q) (h' : HasParts f' P' Q') :
    HasParts (fun z => f z + f' z) (P + P') (Q + Q') := by
  refine ⟨?_, ?_⟩
  · convert h.1.add h'.1 using 1
    simp only [map_add]
    ring
  · convert h.2.add h'.2 using 1
    simp only [map_add]
    ring

theorem const_mul (c : ℂ) (h : HasParts f P Q) :
    HasParts (fun z => c * f z) (C c * P) (PowerSeries.C c * Q) := by
  have hc : sq (C c) = C c := embDomainRingHom_C
  refine ⟨?_, ?_⟩
  · convert h.1.const_mul c using 1
    simp only [map_mul, hc, ofPowerSeries_C]
    ring
  · convert h.2.const_mul c using 1
    simp only [map_mul, hc, ofPowerSeries_C]
    ring

/-- An even pole. -/
theorem inv_pow (n : ℕ) : HasParts (fun z => (z ^ (2 * n))⁻¹) (single (-n : ℤ) 1) 0 := by
  have h := HasLaurent.inv_pow (2 * n)
  have h1 : sq (single (-n : ℤ) 1) = single (-(2 * n : ℕ) : ℤ) 1 := by
    rw [sq_single, Nat.cast_mul, Nat.cast_ofNat, mul_neg]
  refine ⟨by simpa [h1] using h, ?_⟩
  simpa [h1, (even_two_mul n).neg_pow] using h

/-- The parts of an analytic germ. -/
theorem of_analyticAt (hf : AnalyticAt ℂ f 0) : HasParts f
    (ofPowerSeries ℤ ℂ (PowerSeries.mk fun m => PowerSeries.coeff (2 * m) (taylorSeries f)))
    (PowerSeries.mk fun m => PowerSeries.coeff (2 * m + 1) (taylorSeries f)) := by
  have hf' : AnalyticAt ℂ (fun z => f (-z)) 0 := AnalyticAt.fun_comp (by simpa) analyticAt_id.neg
  have key : ∀ (P Q : PowerSeries ℂ) (s : ℂ) (F : PowerSeries ℂ),
      (∀ m, PowerSeries.coeff (2 * m) F = PowerSeries.coeff m P) →
      (∀ m, PowerSeries.coeff (2 * m + 1) F = s * PowerSeries.coeff m Q) →
      ofPowerSeries ℤ ℂ F = sq (ofPowerSeries ℤ ℂ P) +
        single 1 s * sq (ofPowerSeries ℤ ℂ Q) := by
    intro P Q s F h0 h1
    ext n
    rw [coeff_add, coeff_single_mul]
    obtain ⟨r, rfl | rfl⟩ := Int.even_or_odd' n
    · rw [coeff_sq_two_mul, show 2 * r - 1 = 2 * (r - 1) + 1 by ring, coeff_sq_odd, mul_zero,
        add_zero]
      rcases lt_or_ge r 0 with hr | hr
      · rw [coeff_ofPowerSeries_of_neg _ hr, coeff_ofPowerSeries_of_neg _ (by omega)]
      · lift r to ℕ using hr
        rw [ofPowerSeries_apply_coeff, ← h0, ← Nat.cast_ofNat, ← Nat.cast_mul,
          ofPowerSeries_apply_coeff]
    · rw [coeff_sq_odd, add_sub_cancel_right, coeff_sq_two_mul, zero_add]
      rcases lt_or_ge r 0 with hr | hr
      · rw [coeff_ofPowerSeries_of_neg _ hr, coeff_ofPowerSeries_of_neg _ (by omega), mul_zero]
      · lift r to ℕ using hr
        rw [ofPowerSeries_apply_coeff, ← h1, show 2 * (r : ℤ) + 1 = ((2 * r + 1 : ℕ) : ℤ) by simp,
          ofPowerSeries_apply_coeff]
  have hneg : ∀ n, PowerSeries.coeff n (taylorSeries fun z => f (-z)) =
      (-1) ^ n * PowerSeries.coeff n (taylorSeries f) := fun n => by
    simp only [taylorSeries, PowerSeries.coeff_mk, iteratedDeriv_comp_neg, neg_zero, smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [← key _ _ 1 (taylorSeries f) (fun m => by simp) fun m => by simp]
    exact .of_analyticAt hf
  · have h1 : single 1 (-1 : ℂ) = -(single 1 1 : LaurentSeries ℂ) := single_neg 1 1
    have h2 := key (PowerSeries.mk fun m => PowerSeries.coeff (2 * m) (taylorSeries f))
      (PowerSeries.mk fun m => PowerSeries.coeff (2 * m + 1) (taylorSeries f)) (-1)
      (taylorSeries fun z => f (-z)) (fun m => ?_) fun m => ?_
    · convert HasLaurent.of_analyticAt hf' using 1
      rw [h2, h1]
      ring
    · rw [hneg, PowerSeries.coeff_mk, (even_two_mul m).neg_one_pow, one_mul]
    · rw [hneg, PowerSeries.coeff_mk, (odd_two_mul_add_one m).neg_one_pow]

/-- **The residue of the product** of an odd germ and two germs at opposite points: only the even
parts of the two germs matter. -/
theorem residue_mul (hk : HasLaurent k (single (-1) 1 * sq (ofPowerSeries ℤ ℂ K)))
    (h : HasParts f P Q) (h' : HasParts f' P' Q') :
    residue (fun z => k z * (f z * f' (-z))) 0 = (ofPowerSeries ℤ ℂ K * (P * P')).coeff 0 := by
  rw [(hk.mul (h.1.mul h'.2)).residue_eq]
  have h1 : (single 1 1 * single 1 1 : LaurentSeries ℂ) = sq (single 1 1) := by
    rw [single_mul_single, sq_single]
    norm_num
  have h2 : (single (-1) 1 * single 1 1 : LaurentSeries ℂ) = 1 := by
    rw [single_mul_single]
    norm_num
  have h3 : single (-1) 1 * sq (ofPowerSeries ℤ ℂ K) *
      ((sq P + single 1 1 * sq (ofPowerSeries ℤ ℂ Q)) *
        (sq P' - single 1 1 * sq (ofPowerSeries ℤ ℂ Q'))) =
      single (-1) 1 * sq (ofPowerSeries ℤ ℂ K * (P * P') -
        single 1 1 * ofPowerSeries ℤ ℂ (K * Q * Q')) +
      sq (ofPowerSeries ℤ ℂ K * (ofPowerSeries ℤ ℂ Q * P' - P * ofPowerSeries ℤ ℂ Q')) := by
    simp only [map_mul, map_sub, ← h1]
    linear_combination sq (ofPowerSeries ℤ ℂ K) * (sq (ofPowerSeries ℤ ℂ Q) * sq P' -
      sq P * sq (ofPowerSeries ℤ ℂ Q')) * h2
  rw [h3, coeff_add, coeff_single_mul, one_mul, show (-1 : ℤ) - -1 = 2 * 0 by norm_num,
    coeff_sq_two_mul, show (-1 : ℤ) = 2 * (-1) + 1 by norm_num, coeff_sq_odd, add_zero, coeff_sub,
    coeff_single_mul, one_mul, coeff_ofPowerSeries_of_neg _ (by norm_num), sub_zero]

end HasParts

end TopologicalRecursion.Symmetry
