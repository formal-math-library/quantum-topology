import Canon.AlgebraicGeometry.RigidAnalytic.Basic
import Canon.AlgebraicGeometry.RigidAnalytic.Basic.Sanity
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.MvPowerSeries.Restricted
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.Polynomial.Basic

open Filter Topology

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.RigidAnalytic.Basic

section Abstract

variable {A : Type*} [CommRing A] (p : A)

/-- Complete Nakayama for `(p)`: in a `p`-adically separated and complete ring, if every `x ∈ N`
is `∑ cᵢ gᵢ + p y` with `y ∈ N`, then `N ⊆ (g)`. -/
theorem le_span_of_complete (hsep : ∀ x : A, (∀ n, p ^ n ∣ x) → x = 0)
    (hcomp : ∀ f : ℕ → A, (∀ n, p ^ n ∣ f (n + 1) - f n) → ∃ L, ∀ n, p ^ n ∣ L - f n)
    (N : Ideal A) {r : ℕ} (g : Fin r → A)
    (hN : ∀ y ∈ N, ∃ c : Fin r → A, ∃ y' ∈ N, y = ∑ i, c i * g i + p * y') :
    N ≤ Ideal.span (Set.range g) := by
  intro x hx
  have hN' : ∀ y : N, ∃ c : Fin r → A, ∃ y' : N, (y : A) = ∑ i, c i * g i + p * y' :=
    fun y => by
      obtain ⟨c, y', hy', h⟩ := hN y y.2
      exact ⟨c, ⟨y', hy'⟩, h⟩
  choose c y' hy using hN'
  let Y : ℕ → N := fun k => Nat.rec ⟨x, hx⟩ (fun _ z => y' z) k
  let C : ℕ → Fin r → A := fun k i => ∑ j ∈ Finset.range k, p ^ j * c (Y j) i
  have hY : ∀ k, x = ∑ i, C k i * g i + p ^ k * (Y k).1 := by
    intro k
    induction k with
    | zero => simp [C, Y]
    | succ k ih =>
      have hk : (Y (k + 1)).1 = (y' (Y k)).1 := rfl
      rw [ih, hy (Y k), ← hk]
      simp only [C, Finset.sum_range_succ, add_mul, Finset.sum_add_distrib, mul_add,
        Finset.mul_sum]
      ring_nf
  have hstep : ∀ i n, p ^ n ∣ C (n + 1) i - C n i := fun i n =>
    ⟨c (Y n) i, by simp [C, Finset.sum_range_succ]⟩
  choose L hL using fun i => hcomp (fun k => C k i) (hstep i)
  have hz : x - ∑ i, L i * g i = 0 := by
    apply hsep
    intro n
    have : x - ∑ i, L i * g i = ∑ i, (C n i - L i) * g i + p ^ n * (Y n).1 := by
      conv_lhs => rw [hY n]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [this]
    refine dvd_add (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left ?_ _) (dvd_mul_right _ _)
    have := hL i n
    rw [← neg_sub]
    exact (dvd_neg).2 this
  rw [sub_eq_zero] at hz
  rw [hz]
  exact (Ideal.mem_span_range_iff_exists_fun).2 ⟨L, rfl⟩

/-- A `p`-adically separated and complete ring whose reduction mod `p` is noetherian (the target
of a surjection `π` with kernel `(p)`) is noetherian. -/
theorem isNoetherianRing_of_complete (hsep : ∀ x : A, (∀ n, p ^ n ∣ x) → x = 0)
    (hcomp : ∀ f : ℕ → A, (∀ n, p ^ n ∣ f (n + 1) - f n) → ∃ L, ∀ n, p ^ n ∣ L - f n)
    {B : Type*} [CommRing B] [IsNoetherianRing B] (π : A →+* B) (hπ : Function.Surjective π)
    (hker : ∀ a, π a = 0 ↔ p ∣ a) : IsNoetherianRing A := by
  classical
  refine IsNoetherianRing.of_prime fun P hP => ?_
  obtain ⟨T, hT⟩ := (isNoetherianRing_iff_ideal_fg B).1 inferInstance (P.map π)
  have hlift : ∀ t : T, ∃ a ∈ P, π a = t := fun t => by
    have ht : (t : B) ∈ P.map π := hT ▸ Ideal.subset_span t.2
    exact (Ideal.mem_map_iff_of_surjective π hπ).1 ht
  choose a haP ha using hlift
  let e := T.equivFin
  let g : Fin T.card → A := fun i => a (e.symm i)
  have hgP : ∀ i, g i ∈ P := fun i => haP _
  have hdec : ∀ x ∈ P, ∃ c : Fin T.card → A, ∃ y, x = ∑ i, c i * g i + p * y := by
    intro x hx
    have hx' : π x ∈ Ideal.span (Set.range (π ∘ g)) := by
      have hr : Set.range (π ∘ g) = (T : Set B) := by
        ext b
        simp only [Set.mem_range, Function.comp_apply, g, ha, Finset.mem_coe]
        constructor
        · rintro ⟨i, rfl⟩
          exact (e.symm i).2
        · intro hb
          exact ⟨e ⟨b, hb⟩, by simp⟩
      rw [hr, hT]
      exact Ideal.mem_map_of_mem π hx
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hx'
    choose c' hc' using fun i => hπ (c i)
    have h0 : π (x - ∑ i, c' i * g i) = 0 := by
      simp [map_sub, map_sum, map_mul, hc', ← hc]
    obtain ⟨y, hy⟩ := (hker _).1 h0
    exact ⟨c', y, by rw [← hy]; ring⟩
  by_cases hpP : p ∈ P
  · refine ⟨insert p (Finset.univ.image g), le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro z hz
      simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range] at hz
      rcases hz with rfl | ⟨i, rfl⟩
      · exact hpP
      · exact hgP i
    · intro x hx
      obtain ⟨c, y, rfl⟩ := hdec x hx
      have hsub : Ideal.span (Set.range g) ≤
          Ideal.span (↑(insert p (Finset.univ.image g)) : Set A) :=
        Ideal.span_mono (by
          rintro _ ⟨i, rfl⟩
          rw [Finset.coe_insert]
          exact Set.mem_insert_of_mem _ (by simp))
      refine add_mem (hsub ((Ideal.mem_span_range_iff_exists_fun).2 ⟨c, rfl⟩)) ?_
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · refine ⟨Finset.univ.image g, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro z hz
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz
      obtain ⟨i, rfl⟩ := hz
      exact hgP i
    · have hle := le_span_of_complete p hsep hcomp P g fun y hy => by
        obtain ⟨c, y', h⟩ := hdec y hy
        refine ⟨c, y', ?_, h⟩
        have hmem : p * y' ∈ P := by
          have : p * y' = y - ∑ i, c i * g i := by rw [h]; ring
          rw [this]
          exact sub_mem hy (sum_mem fun i _ => Ideal.mul_mem_left _ _ (hgP i))
        exact (hP.mem_or_mem hmem).resolve_left hpP
      simpa using hle

end Abstract

section Restricted

open MvPowerSeries

/-- Restricted for the radii `1` means: the coefficients tend to `0`. -/
theorem isRestricted_one_iff {R : Type*} [NormedRing R] {σ : Type*} (f : MvPowerSeries σ R) :
    IsRestricted (fun _ => (1 : ℝ)) f ↔ Tendsto (fun t => coeff t f) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, IsRestricted]
  simp

end Restricted

/-- The power series with coefficient function `q`. -/
def ofFun {σ R : Type*} [CommRing R] (q : (σ →₀ ℕ) → R) : MvPowerSeries σ R := q

theorem coeff_ofFun {σ R : Type*} [CommRing R] (q : (σ →₀ ℕ) → R) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (ofFun q) = q m := rfl

section PadicInt

variable (p : ℕ) [hp : Fact p.Prime]

/-- `pᵏ ∣ x` in `ℤ_p` iff `‖x‖ ≤ ‖p‖ᵏ`. -/
theorem padicInt_dvd_iff (x : ℤ_[p]) (k : ℕ) :
    (p : ℤ_[p]) ^ k ∣ x ↔ ‖x‖ ≤ ‖(p : ℤ_[p])‖ ^ k := by
  rw [← norm_pow, PadicInt.norm_p_pow, PadicInt.norm_le_pow_iff_mem_span_pow,
    Ideal.mem_span_singleton]

theorem padicInt_norm_p_pos : 0 < ‖(p : ℤ_[p])‖ := by
  rw [PadicInt.norm_p]
  exact inv_pos.2 (by exact_mod_cast hp.out.pos)

theorem padicInt_norm_p_lt_one : ‖(p : ℤ_[p])‖ < 1 := by
  rw [PadicInt.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

/-- `ℤ_p` is `p`-adically separated. -/
theorem padicInt_eq_zero_of_dvd (a : ℤ_[p]) (h : ∀ k, (p : ℤ_[p]) ^ k ∣ a) : a = 0 := by
  have ht : Tendsto (fun k : ℕ => ‖(p : ℤ_[p])‖ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (padicInt_norm_p_lt_one p)
  exact norm_le_zero_iff.1 (ge_of_tendsto' ht fun k => (padicInt_dvd_iff p a k).1 (h k))

/-- `ℤ_p` is `p`-adically complete. -/
theorem padicInt_complete (a : ℕ → ℤ_[p]) (h : ∀ k, (p : ℤ_[p]) ^ k ∣ a (k + 1) - a k) :
    ∃ L, ∀ k, (p : ℤ_[p]) ^ k ∣ L - a k := by
  set ρ := ‖(p : ℤ_[p])‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρ1 : ρ < 1 := (padicInt_norm_p_lt_one p)
  have hb : ∀ k j, k ≤ j → ‖a j - a k‖ ≤ ρ ^ k := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => simp [pow_nonneg hρ0]
    | succ j hkj ih =>
      have h1 : ‖a (j + 1) - a j‖ ≤ ρ ^ k :=
        ((padicInt_dvd_iff p _ j).1 (h j)).trans (pow_le_pow_of_le_one hρ0 hρ1.le hkj)
      calc ‖a (j + 1) - a k‖ = ‖(a (j + 1) - a j) + (a j - a k)‖ := by ring_nf
        _ ≤ max ‖a (j + 1) - a j‖ ‖a j - a k‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ ρ ^ k := max_le h1 ih
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hρ1
    exact ⟨N, fun j hj => by rw [dist_eq_norm]; exact (hb N j hj).trans_lt hN⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun k => (padicInt_dvd_iff p _ k).2 ?_⟩
  have ht : Tendsto (fun j => ‖a j - a k‖) atTop (𝓝 ‖L - a k‖) :=
    (hL.sub_const (a k)).norm
  exact le_of_tendsto ht (eventually_atTop.2 ⟨k, fun j hj => hb k j hj⟩)

end PadicInt

section IntTate

open MvPowerSeries

variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)

/-- `ℤ_p⟨T₁, …, Tₙ⟩`: power series over `ℤ_p` whose coefficients tend to `0`. -/
abbrev intTate : Subring (MvPowerSeries (Fin n) ℤ_[p]) :=
  IsRestricted.subring (fun _ => (1 : ℝ))

variable {p n}

theorem mem_intTate {f : MvPowerSeries (Fin n) ℤ_[p]} :
    f ∈ intTate p n ↔ Tendsto (fun t => coeff t f) cofinite (𝓝 0) :=
  isRestricted_one_iff f

theorem coe_p_pow_intTate (k : ℕ) :
    (((p : intTate p n) ^ k : intTate p n) : MvPowerSeries (Fin n) ℤ_[p]) =
      C ((p : ℤ_[p]) ^ k) := by
  simp [map_pow, map_natCast]

/-- Divisibility by `pᵏ` in `ℤ_p⟨T⟩` is coefficientwise. -/
theorem dvd_intTate_iff (k : ℕ) (f : intTate p n) :
    (p : intTate p n) ^ k ∣ f ↔
      ∀ m, (p : ℤ_[p]) ^ k ∣ coeff m (f : MvPowerSeries (Fin n) ℤ_[p]) := by
  constructor
  · rintro ⟨g, rfl⟩ m
    rw [Subring.coe_mul, coe_p_pow_intTate, coeff_C_mul]
    exact dvd_mul_right _ _
  · intro h
    choose q hq using h
    have hG : ofFun q ∈ intTate p n := by
      rw [mem_intTate, tendsto_zero_iff_norm_tendsto_zero]
      have hf := (mem_intTate.1 f.2)
      rw [tendsto_zero_iff_norm_tendsto_zero] at hf
      have hpk : 0 < ‖(p : ℤ_[p]) ^ k‖ := by
        rw [norm_pow]; exact pow_pos (padicInt_norm_p_pos p) k
      have := hf.div_const ‖(p : ℤ_[p]) ^ k‖
      rw [zero_div] at this
      refine this.congr fun m => ?_
      rw [coeff_ofFun, hq m, norm_mul, mul_div_cancel_left₀ _ hpk.ne']
    refine ⟨⟨_, hG⟩, Subtype.ext (ext fun m => ?_)⟩
    rw [Subring.coe_mul, coe_p_pow_intTate, coeff_C_mul, hq m, coeff_ofFun]

theorem intTate_sep (x : intTate p n) (h : ∀ k, (p : intTate p n) ^ k ∣ x) : x = 0 :=
  Subtype.ext (ext fun m =>
    padicInt_eq_zero_of_dvd p _ fun k => (dvd_intTate_iff k x).1 (h k) m)

theorem intTate_complete (f : ℕ → intTate p n)
    (h : ∀ k, (p : intTate p n) ^ k ∣ f (k + 1) - f k) :
    ∃ L, ∀ k, (p : intTate p n) ^ k ∣ L - f k := by
  have h' : ∀ m k, (p : ℤ_[p]) ^ k ∣
      coeff m (f (k + 1) : MvPowerSeries (Fin n) ℤ_[p]) -
        coeff m (f k : MvPowerSeries (Fin n) ℤ_[p]) :=
    fun m k => by
      have := (dvd_intTate_iff k _).1 (h k) m
      rwa [AddSubgroupClass.coe_sub, map_sub] at this
  choose L hL using fun m => padicInt_complete p _ (h' m)
  set ρ := ‖(p : ℤ_[p])‖
  have hLmem : ofFun L ∈ intTate p n := by
    rw [mem_intTate, NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (padicInt_norm_p_lt_one p)
    have hfk := NormedAddGroup.tendsto_nhds_zero.1 (mem_intTate.1 (f k).2) ε hε
    filter_upwards [hfk] with m hm
    have h1 : ‖L m - coeff m (f k : MvPowerSeries (Fin n) ℤ_[p])‖ ≤ ρ ^ k :=
      (padicInt_dvd_iff p _ k).1 (hL m k)
    set c := coeff m (f k : MvPowerSeries (Fin n) ℤ_[p])
    calc ‖coeff m (ofFun L)‖ = ‖(L m - c) + c‖ := by rw [sub_add_cancel, coeff_ofFun]
      _ ≤ max ‖L m - c‖ ‖c‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < ε := max_lt (h1.trans_lt hk) hm
  refine ⟨⟨_, hLmem⟩, fun k => (dvd_intTate_iff k _).2 fun m => ?_⟩
  rw [AddSubgroupClass.coe_sub, map_sub, coeff_ofFun]
  exact hL m k

end IntTate

section Reduction

open MvPowerSeries

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

theorem toZMod_eq_zero_iff (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

variable (p n) in
/-- Reduction mod `p` of a series in `ℤ_p⟨T⟩`. -/
def redSeries : intTate p n →+* MvPowerSeries (Fin n) (ZMod p) :=
  (MvPowerSeries.map PadicInt.toZMod).comp (intTate p n).subtype

theorem finite_support_red (f : intTate p n) :
    (Function.support fun m =>
      PadicInt.toZMod (coeff m (f : MvPowerSeries (Fin n) ℤ_[p]))).Finite := by
  have hf := NormedAddGroup.tendsto_nhds_zero.1 (mem_intTate.1 f.2) 1 one_pos
  refine (Filter.eventually_cofinite.1 hf).subset fun m hm h => hm ?_
  exact (toZMod_eq_zero_iff _).2 ((PadicInt.norm_lt_one_iff_dvd _).1 h)

/-- The reduction of `f ∈ ℤ_p⟨T⟩` is a polynomial. -/
def redPoly (f : intTate p n) : MvPolynomial (Fin n) (ZMod p) :=
  ∑ m ∈ (finite_support_red f).toFinset,
    MvPolynomial.monomial m (PadicInt.toZMod (coeff m (f : MvPowerSeries (Fin n) ℤ_[p])))

theorem redSeries_eq (f : intTate p n) :
    redSeries p n f = MvPolynomial.coeToMvPowerSeries.ringHom (redPoly f) := by
  classical
  ext m
  rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe, redPoly,
    MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Set.Finite.mem_toFinset, Function.mem_support, ne_eq, ite_not]
  show PadicInt.toZMod (coeff m (f : MvPowerSeries (Fin n) ℤ_[p])) = _
  split_ifs with h
  · exact h
  · rfl

variable (p n) in
/-- `𝔽_p[T₁, …, Tₙ]` inside `𝔽_p⟦T₁, …, Tₙ⟧`. -/
abbrev polyRange : Subring (MvPowerSeries (Fin n) (ZMod p)) :=
  (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial (Fin n) (ZMod p) →+* _).range

variable (p n) in
/-- Reduction mod `p`, `ℤ_p⟨T⟩ → 𝔽_p[T]`. -/
def red : intTate p n →+* polyRange p n :=
  (redSeries p n).codRestrict _ fun f => ⟨redPoly f, (redSeries_eq f).symm⟩

theorem red_surjective : Function.Surjective (red p n) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rintro ⟨y, q, hq⟩
  let F := ofFun fun m => (((MvPolynomial.coeff m q).val : ℕ) : ℤ_[p])
  have hF : F ∈ intTate p n := by
    rw [mem_intTate]
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_cofinite.2 ((q.support.finite_toSet).subset fun m hm => ?_)
    simp only [Set.mem_ofPred_eq] at hm
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    intro h0
    apply hm
    rw [coeff_ofFun, h0]
    simp
  refine ⟨⟨F, hF⟩, Subtype.ext (ext fun m => ?_)⟩
  show coeff m (redSeries p n ⟨F, hF⟩) = coeff m y
  rw [← hq, redSeries, RingHom.comp_apply, coeff_map, Subring.coe_subtype, coeff_ofFun,
    map_natCast, ZMod.natCast_zmod_val, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coeff_coe]

theorem red_eq_zero_iff (f : intTate p n) : red p n f = 0 ↔ (p : intTate p n) ∣ f := by
  rw [← pow_one (p : intTate p n), dvd_intTate_iff]
  simp only [pow_one, ← toZMod_eq_zero_iff]
  constructor
  · intro h m
    have := congrArg (fun g : polyRange p n => coeff m (g : MvPowerSeries (Fin n) (ZMod p))) h
    simpa [red, redSeries, coeff_map] using this
  · intro h
    refine Subtype.ext (ext fun m => ?_)
    simpa [red, redSeries, coeff_map] using h m

/-- `ℤ_p⟨T₁, …, Tₙ⟩` is noetherian. -/
theorem isNoetherianRing_intTate : IsNoetherianRing (intTate p n) :=
  isNoetherianRing_of_complete (p : intTate p n) intTate_sep intTate_complete (red p n)
    red_surjective red_eq_zero_iff

end Reduction

section RatTate

open MvPowerSeries

variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)

/-- `ℚ_p⟨T₁, …, Tₙ⟩`: power series over `ℚ_p` whose coefficients tend to `0`. -/
abbrev ratTate : Subring (MvPowerSeries (Fin n) ℚ_[p]) :=
  IsRestricted.subring (fun _ => (1 : ℝ))

variable {p n}

theorem mem_ratTate {f : MvPowerSeries (Fin n) ℚ_[p]} :
    f ∈ ratTate p n ↔ Tendsto (fun t => coeff t f) cofinite (𝓝 0) :=
  isRestricted_one_iff f

variable (p n) in
/-- `ℤ_p⟨T⟩ → ℚ_p⟨T⟩`. -/
def intToRat : intTate p n →+* ratTate p n :=
  ((MvPowerSeries.map PadicInt.Coe.ringHom).comp (intTate p n).subtype).codRestrict _
    fun f => by
      rw [mem_ratTate, tendsto_zero_iff_norm_tendsto_zero]
      have hf := mem_intTate.1 f.2
      rw [tendsto_zero_iff_norm_tendsto_zero] at hf
      refine hf.congr fun m => ?_
      show _ = ‖coeff m (MvPowerSeries.map PadicInt.Coe.ringHom
        (f : MvPowerSeries (Fin n) ℤ_[p]))‖
      rw [coeff_map]
      rfl

theorem coeff_intToRat (f : intTate p n) (m : Fin n →₀ ℕ) :
    coeff m (intToRat p n f : MvPowerSeries (Fin n) ℚ_[p]) =
      ((coeff m (f : MvPowerSeries (Fin n) ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
  show coeff m (MvPowerSeries.map PadicInt.Coe.ringHom (f : MvPowerSeries (Fin n) ℤ_[p])) = _
  rw [coeff_map]
  rfl

theorem intToRat_injective : Function.Injective (intToRat p n) := by
  intro f g h
  refine Subtype.ext (ext fun m => ?_)
  have := congrArg (fun x : ratTate p n => coeff m (x : MvPowerSeries (Fin n) ℚ_[p])) h
  simp only [coeff_intToRat] at this
  exact Subtype.ext this

theorem padic_norm_p_pos : 0 < ‖(p : ℚ_[p])‖ := by
  rw [Padic.norm_p]
  exact inv_pos.2 (by exact_mod_cast hp.out.pos)

theorem isLocalization_ratTate :
    letI := (intToRat p n).toAlgebra
    IsLocalization (Submonoid.powers (p : intTate p n)) (ratTate p n) := by
  let := (intToRat p n).toAlgebra
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpC : ((p : ratTate p n) : MvPowerSeries (Fin n) ℚ_[p]) = C (p : ℚ_[p]) := by
    simp [map_natCast]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    rw [map_pow, map_natCast]
    refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨C (p : ℚ_[p])⁻¹, ?_⟩, Subtype.ext ?_⟩)
    · exact MvPowerSeries.isRestricted_C _ _
    · rw [Subring.coe_mul, hpC, ← map_mul, mul_inv_cancel₀ hp0, map_one]
      rfl
  · intro z
    have hz := mem_ratTate.1 z.2
    rw [tendsto_zero_iff_norm_tendsto_zero] at hz
    obtain ⟨B, hB⟩ := hz.bddAbove_range_of_cofinite
    set ρ := ‖(p : ℚ_[p])‖
    have hB' : 0 < max B 1 := lt_max_of_lt_right one_pos
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hB') (Padic.norm_p_lt_one (p := p))
    have hbd : ∀ m, ‖(p : ℚ_[p]) ^ k * coeff m (z : MvPowerSeries (Fin n) ℚ_[p])‖ ≤ 1 := by
      intro m
      rw [norm_mul, norm_pow]
      have h1 : ‖coeff m (z : MvPowerSeries (Fin n) ℚ_[p])‖ ≤ max B 1 :=
        (hB ⟨m, rfl⟩).trans (le_max_left _ _)
      calc ρ ^ k * ‖coeff m (z : MvPowerSeries (Fin n) ℚ_[p])‖ ≤ (max B 1)⁻¹ * max B 1 :=
            mul_le_mul hk.le h1 (norm_nonneg _) (inv_pos.2 hB').le
        _ = 1 := inv_mul_cancel₀ hB'.ne'
    let F := ofFun (σ := Fin n) (R := ℤ_[p]) fun m =>
      (⟨(p : ℚ_[p]) ^ k * coeff m (z : MvPowerSeries (Fin n) ℚ_[p]), hbd m⟩ : ℤ_[p])
    have hF : F ∈ intTate p n := by
      rw [mem_intTate, tendsto_zero_iff_norm_tendsto_zero]
      have := hz.const_mul (ρ ^ k)
      rw [mul_zero] at this
      refine this.congr fun m => ?_
      show _ = ‖(p : ℚ_[p]) ^ k * coeff m (z : MvPowerSeries (Fin n) ℚ_[p])‖
      rw [norm_mul, norm_pow]
    have h1 : (algebraMap (intTate p n) (ratTate p n) ((p : intTate p n) ^ k) :
        MvPowerSeries (Fin n) ℚ_[p]) = C ((p : ℚ_[p]) ^ k) := by
      rw [map_pow, map_natCast, Subring.coe_pow, hpC, map_pow]
    refine ⟨⟨⟨F, hF⟩, ⟨_, k, rfl⟩⟩, Subtype.ext (ext fun m => ?_)⟩
    show coeff m ((z : MvPowerSeries (Fin n) ℚ_[p]) *
        (algebraMap (intTate p n) (ratTate p n) ((p : intTate p n) ^ k) :
          MvPowerSeries (Fin n) ℚ_[p])) =
      coeff m (intToRat p n ⟨F, hF⟩ : MvPowerSeries (Fin n) ℚ_[p])
    rw [h1, coeff_mul_C, coeff_intToRat, mul_comm]
    rfl
  · intro x y h
    exact ⟨1, by rw [intToRat_injective h]⟩

/-- `ℚ_p⟨T₁, …, Tₙ⟩` is noetherian. -/
theorem isNoetherianRing_ratTate : IsNoetherianRing (ratTate p n) := by
  let := (intToRat p n).toAlgebra
  have := isLocalization_ratTate (p := p) (n := n)
  exact IsLocalization.isNoetherianRing (Submonoid.powers (p : intTate p n)) (ratTate p n)
    isNoetherianRing_intTate

end RatTate

section Completion

open MvPowerSeries UniformSpace

variable (p : ℕ) [hp : Fact p.Prime]

/-- `ℚ_p → ℚ̂_p` is surjective (`ℚ_p` is complete). -/
theorem coe_surjective_padic : Function.Surjective ((↑) : ℚ_[p] → Completion ℚ_[p]) := by
  intro y
  have hcl : IsClosed (Set.range ((↑) : ℚ_[p] → Completion ℚ_[p])) :=
    (Completion.isUniformInducing_coe ℚ_[p]).isComplete_range.isClosed
  have hy : y ∈ closure (Set.range ((↑) : ℚ_[p] → Completion ℚ_[p])) := by
    rw [Completion.denseRange_coe.closure_range]
    exact Set.mem_univ y
  rwa [hcl.closure_eq] at hy

/-- `ℚ_p ≃ ℚ̂_p` as rings. -/
def padicCompl : ℚ_[p] ≃+* Completion ℚ_[p] :=
  RingEquiv.ofBijective (Completion.coeRingHom : ℚ_[p] →+* Completion ℚ_[p])
    ⟨Completion.coe_injective ℚ_[p], coe_surjective_padic p⟩

theorem padicCompl_apply (x : ℚ_[p]) : padicCompl p x = (x : Completion ℚ_[p]) := rfl

theorem norm_padicCompl (x : ℚ_[p]) : ‖padicCompl p x‖ = ‖x‖ := Completion.norm_coe x

theorem norm_padicCompl_symm (y : Completion ℚ_[p]) : ‖(padicCompl p).symm y‖ = ‖y‖ := by
  conv_rhs => rw [← (padicCompl p).apply_symm_apply y]
  rw [norm_padicCompl]

/-- Restricted power series over `ℚ̂_p` are the image of `ℚ_p⟨T⟩`. -/
theorem exists_isNoetherianRing_restricted_completion (n : ℕ) :
    ∃ R : Subring (MvPowerSeries (Fin n) (Completion ℚ_[p])),
      (R : Set (MvPowerSeries (Fin n) (Completion ℚ_[p]))) = {f | f.CoeffsTendstoZero} ∧
        IsNoetherianRing R := by
  let φ : MvPowerSeries (Fin n) ℚ_[p] →+* MvPowerSeries (Fin n) (Completion ℚ_[p]) :=
    MvPowerSeries.map (padicCompl p).toRingHom
  have hφ : Function.Injective φ := fun f g h => ext fun m => by
    have := congrArg (coeff m) h
    simp only [φ, coeff_map] at this
    exact (padicCompl p).injective this
  refine ⟨(ratTate p n).map φ, ?_, ?_⟩
  · ext f
    rw [Subring.coe_map, Set.mem_image, Set.mem_ofPred_eq, MvPowerSeries.CoeffsTendstoZero]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have := mem_ratTate.1 hg
      rw [tendsto_zero_iff_norm_tendsto_zero] at this
      refine this.congr fun m => ?_
      simp only [φ, coeff_map, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, norm_padicCompl]
    · intro hf
      refine ⟨MvPowerSeries.map (padicCompl p).symm.toRingHom f, ?_, ext fun m => ?_⟩
      · rw [SetLike.mem_coe, mem_ratTate, tendsto_zero_iff_norm_tendsto_zero]
        rw [tendsto_zero_iff_norm_tendsto_zero] at hf
        refine hf.congr fun m => ?_
        simp only [coeff_map, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          norm_padicCompl_symm]
      · simp only [φ, coeff_map, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.apply_symm_apply]
  · have := isNoetherianRing_ratTate (p := p) (n := n)
    exact isNoetherianRing_of_ringEquiv _ ((ratTate p n).equivMapOfInjective φ hφ)

instance : NormOneClass (Completion ℚ_[p]) :=
  ⟨by rw [← Completion.coe_one, Completion.norm_coe, norm_one]⟩

instance : IsUltrametricDist (Completion ℚ_[p]) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    obtain ⟨a, rfl⟩ := (padicCompl p).surjective x
    obtain ⟨b, rfl⟩ := (padicCompl p).surjective y
    rw [← map_add, norm_padicCompl, norm_padicCompl, norm_padicCompl]
    exact IsUltrametricDist.norm_add_le_max a b

theorem norm_p_mul_completion (x : Completion ℚ_[p]) :
    ‖padicCompl p p * x‖ = ‖(p : ℚ_[p])‖ * ‖x‖ := by
  obtain ⟨a, rfl⟩ := (padicCompl p).surjective x
  rw [← map_mul, norm_padicCompl, norm_padicCompl, norm_mul]

/-- `ℚ̂_p` is a Tate ring, with ring of definition its unit ball and pseudo-uniformizer `p`. -/
theorem isTateRing_completion : IsTateRing (Completion ℚ_[p]) := by
  have hu : padicCompl p p * padicCompl p (p : ℚ_[p])⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (by exact_mod_cast hp.out.ne_zero), map_one]
  exact
    { toIsHuberRing :=
        { toIsTopologicalRing := inferInstance
          exists_isRingOfDefinition := ⟨_, RigidAnalyticSanity.unitBall_isRingOfDefinition hu
            (padic_norm_p_pos (p := p)) Padic.norm_p_lt_one (norm_p_mul_completion p)⟩ }
      exists_isPseudoUniformizer := ⟨padicCompl p p, IsUnit.of_mul_eq_one _ hu,
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
          rw [norm_padicCompl]; exact Padic.norm_p_lt_one)⟩ }

/-- `ℚ_p` is a Tate ring. -/
theorem isTateRing_padic : IsTateRing ℚ_[p] :=
  { toIsHuberRing := (RigidAnalyticSanity.huberPair_padic p).isHuberRing
    exists_isPseudoUniformizer := ⟨p, isUnit_iff_ne_zero.2 (by exact_mod_cast hp.out.ne_zero),
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one⟩ }

end Completion

section Model

attribute [local instance] isNonarchimedeanField_padic

variable (p : ℕ) [Fact p.Prime]

/-- `ℚ_p` is a strongly noetherian Tate `ℚ_p`-algebra: `ℚ_p⟨T₁, …, Tₙ⟩` is noetherian for all `n`.
See more: Scholze, *Perfectoid spaces*, Definition 2.16 (the Tate algebra `k⟨T₁, …, Tₙ⟩` over
`k = ℚ_p`, `n = 0`). -/
theorem stronglyNoeth_padic : IsStronglyNoetherianTateAlgebra ℚ_[p] ℚ_[p] where
  isTateRing := isTateRing_padic p
  continuous_algebraMap := continuous_id
  isStronglyNoetherianTateRing_completion :=
    { toIsTateRing := isTateRing_completion p
      exists_isNoetherianRing_restricted := exists_isNoetherianRing_restricted_completion p }

/-- The strongly noetherian Tate `ℚ₂`-algebra `ℚ₂`: `ℚ₂⟨T₁, …, Tₙ⟩` is noetherian for all `n`.
See more: Scholze, *Perfectoid spaces*, Definition 2.16 (pdf p. 10). -/
theorem stronglyNoeth_padic_two : IsStronglyNoetherianTateAlgebra ℚ_[2] ℚ_[2] :=
  stronglyNoeth_padic 2

end Model

end NT.Witnesses.AlgebraicGeometry.RigidAnalytic.Basic
