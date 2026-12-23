/-
Continued sequences of series and the field of a point as an example.
-/
import Canon.Lemmas.Homfly.TorusKnot.ShiftParts
import Canon.Lemmas.TopologicalVertex.Continuation.PointSeries
import Canon.Lemmas.TopologicalVertex.Continuation.RationalPair

/-!
# Continued sequences of series

Two sequences of Laurent series in the coupling are continued if their powers are bounded below
and each coefficient is continued.  Such pairs are stable under a factor whose coefficients are
polynomials in the linear forms.  The coefficient of `y^(m+d)` of the field of `q^(ν+ρ)` at
`b = β m` and that of `y^(l-d)` of the field of `q^(ν'+ρ)` at `b = β' l` are such a pair, as each
order of the field is a polynomial in `g = y / (1 - y)` times `(1 - y)^(-b)` and `g` at `∞` is
`-1 - g`.

## Main results

* `TopologicalVertex.Continuation.IsSeriesContinued.mul_laurentMap`: stability.
* `TopologicalVertex.Continuation.isSeriesContinued_fieldTerm`: the field.
-/

noncomputable section

open Finset SymmetricFunction Homfly.TorusKnot

namespace TopologicalVertex.Continuation

variable {K : Type*} [Field K]

/-- A coefficient of a product of series that are bounded below. -/
theorem coeff_mul_eq_sum_Icc {R : Type*} [CommRing R] {x y : LaurentSeries R} {a c : ℤ}
    (hx : ∀ j < a, x.coeff j = 0) (hy : ∀ j < c, y.coeff j = 0) (n : ℤ) :
    (x * y).coeff n = ∑ p ∈ Icc a (n - c), x.coeff p * y.coeff (n - p) := by
  rw [HahnSeries.coeff_mul]
  refine sum_of_injOn Prod.fst (fun u hu v hv huv => ?_) (fun u hu => ?_) (fun p _ hp => ?_)
    fun u hu => ?_
  · have h1 := (Finset.mem_antidiagonal.1 (Finset.mem_coe.1 hu)).2.2
    have h2 := (Finset.mem_antidiagonal.1 (Finset.mem_coe.1 hv)).2.2
    exact Prod.ext huv (by omega)
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 (Finset.mem_coe.1 hu)
    have e1 : a ≤ u.1 := le_of_not_gt fun h => h1 (hx _ h)
    have e2 : c ≤ u.2 := le_of_not_gt fun h => h2 (hy _ h)
    exact Finset.mem_coe.2 (mem_Icc.2 ⟨e1, by omega⟩)
  · by_contra hne
    exact hp ⟨(p, n - p), Finset.mem_coe.2 (Finset.mem_antidiagonal.2
      ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, by simp⟩), rfl⟩
  · have h3 := (Finset.mem_antidiagonal.1 hu).2.2
    rw [show n - u.1 = u.2 by omega]

/-- Coefficientwise maps of power series as Laurent series. -/
theorem laurentMap_ofPowerSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : PowerSeries R) : laurentMap φ (HahnSeries.ofPowerSeries ℤ R P) =
      HahnSeries.ofPowerSeries ℤ S (PowerSeries.map φ P) := by
  ext n
  change φ _ = _
  rw [show (HahnSeries.ofPowerSeries ℤ R P).coeff n = _ from PowerSeries.coeff_coe P n,
    show (HahnSeries.ofPowerSeries ℤ S (PowerSeries.map φ P)).coeff n = _ from
      PowerSeries.coeff_coe _ n]
  split_ifs <;> simp

/-- A constant series with polynomial coefficients. -/
theorem laurentMap_eval_C (b : K) (x : LaurentSeries K) :
    laurentMap (Polynomial.evalRingHom b) (laurentMap Polynomial.C x) = x := by
  ext n
  exact Polynomial.eval_C

/-- The powers of the variable of Laurent series. -/
theorem single_one_zpow (a z : ℤ) :
    (HahnSeries.single a (1 : K)) ^ z = HahnSeries.single (z * a) (1 : K) := by
  obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg <;>
    simp [HahnSeries.single_pow, HahnSeries.inv_single]

/-- The expansion at `∞` of `y / (1 - y)`. -/
theorem expandInfty_geom :
    expandInfty (RatFunc.X / (1 - RatFunc.X) : RatFunc K) = -1 - toLaurent geomTail := by
  have hx : HahnSeries.single (1 : ℤ) (1 : K) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have h1 : (1 : LaurentSeries K) - HahnSeries.single 1 1 ≠ 0 := fun h => by
    have := congrArg (fun F : LaurentSeries K => F.coeff 0) h
    simp [HahnSeries.coeff_single_of_ne (show (0 : ℤ) ≠ 1 by omega)] at this
  have h2 : HahnSeries.single (1 : ℤ) (1 : K) - 1 ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 h1).symm
  rw [map_div₀, map_sub, map_one expandInfty, expandInfty_X, toLaurent_geomTail,
    show HahnSeries.single (-1 : ℤ) (1 : K) = (HahnSeries.single (1 : ℤ) (1 : K))⁻¹ by
      rw [HahnSeries.inv_single, inv_one]]
  field_simp
  ring

/-- The expansion at `0` of `y / (1 - y)`. -/
theorem expandZero_geom :
    expandZero (RatFunc.X / (1 - RatFunc.X) : RatFunc K) = toLaurent geomTail := by
  rw [map_div₀, map_sub, map_one expandZero, expandZero_X, toLaurent_geomTail]

variable [Algebra ℚ K]

/-- Two sequences of series are continued if their powers are bounded below and each coefficient
is continued. -/
def IsSeriesContinued (β : K) (F G : ℕ → LaurentSeries K) : Prop :=
  ∃ n₀ : ℤ, (∀ m, 0 < m → ∀ j < n₀, (F m).coeff j = 0 ∧ (G m).coeff j = 0) ∧
    ∀ n, IsContinued β (fun m => (F m).coeff n) fun m => (G m).coeff n

variable {β : K} {F G F' G' : ℕ → LaurentSeries K}

/-- The property concerns positive indices. -/
theorem IsSeriesContinued.congr (h : IsSeriesContinued β F G) (hF : ∀ m, 0 < m → F' m = F m)
    (hG : ∀ m, 0 < m → G' m = G m) : IsSeriesContinued β F' G' := by
  obtain ⟨n₀, h0, h1⟩ := h
  exact ⟨n₀, fun m hm j hj => by rw [hF m hm, hG m hm]; exact h0 m hm j hj,
    fun n => (h1 n).congr (fun m hm => by rw [hF m hm]) fun m hm => by rw [hG m hm]⟩

/-- The zero pair. -/
theorem IsSeriesContinued.zero : IsSeriesContinued β (fun _ => 0) fun _ => 0 :=
  ⟨0, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ => IsContinued.zero⟩

/-- Sums of two pairs. -/
theorem IsSeriesContinued.add (h : IsSeriesContinued β F G) (h' : IsSeriesContinued β F' G') :
    IsSeriesContinued β (fun m => F m + F' m) fun m => G m + G' m := by
  obtain ⟨n₀, h0, h1⟩ := h
  obtain ⟨n₀', h0', h1'⟩ := h'
  refine ⟨min n₀ n₀', fun m hm j hj => ?_,
    fun n => ((h1 n).add (h1' n)).congr (fun _ _ => HahnSeries.coeff_add) fun _ _ =>
      HahnSeries.coeff_add⟩
  obtain ⟨a, b⟩ := h0 m hm j (hj.trans_le (min_le_left _ _))
  obtain ⟨a', b'⟩ := h0' m hm j (hj.trans_le (min_le_right _ _))
  simp [HahnSeries.coeff_add, a, b, a', b']

/-- Finite sums. -/
theorem IsSeriesContinued.sum {ι : Type*} (s : Finset ι) {f g : ι → ℕ → LaurentSeries K}
    (h : ∀ i ∈ s, IsSeriesContinued β (f i) (g i)) :
    IsSeriesContinued β (fun m => ∑ i ∈ s, f i m) fun m => ∑ i ∈ s, g i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSeriesContinued.zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- **Stability** under series whose coefficients are polynomials in the linear forms. -/
theorem IsSeriesContinued.mul_laurentMap (hβ : 1 + β ≠ 0) (W : LaurentSeries (Polynomial K))
    (h : IsSeriesContinued β F G) :
    IsSeriesContinued β (fun m => laurentMap (Polynomial.evalRingHom (β * (m : K))) W * F m)
      fun m => laurentMap (Polynomial.evalRingHom (nextFraming β * (m : K))) W * G m := by
  obtain ⟨n₀, h0, h1⟩ := h
  have hW : ∀ (b : K), ∀ j < W.order,
      (laurentMap (Polynomial.evalRingHom b) W).coeff j = 0 := fun b j hj => by
    change Polynomial.evalRingHom b (W.coeff j) = 0
    rw [HahnSeries.coeff_eq_zero_of_lt_order hj, map_zero]
  refine ⟨W.order + n₀, fun m hm j hj => ⟨?_, ?_⟩, fun n => ?_⟩
  · rw [coeff_mul_eq_sum_Icc (hW _) (fun i hi => (h0 m hm i hi).1),
      Icc_eq_empty (by omega), sum_empty]
  · rw [coeff_mul_eq_sum_Icc (hW _) (fun i hi => (h0 m hm i hi).2),
      Icc_eq_empty (by omega), sum_empty]
  · refine (IsContinued.sum (Icc W.order (n - n₀)) fun p _ =>
      (h1 (n - p)).mul_polynomial hβ (W.coeff p)).congr (fun m hm => ?_) fun m hm => ?_
    · exact coeff_mul_eq_sum_Icc (hW _) (fun i hi => (h0 m hm i hi).1) n
    · exact coeff_mul_eq_sum_Icc (hW _) (fun i hi => (h0 m hm i hi).2) n

/-- A constant series as a factor. -/
theorem IsSeriesContinued.const_mul (hβ : 1 + β ≠ 0) (c : LaurentSeries K)
    (h : IsSeriesContinued β F G) :
    IsSeriesContinued β (fun m => c * F m) fun m => c * G m := by
  simpa only [laurentMap_eval_C] using h.mul_laurentMap hβ (laurentMap Polynomial.C c)

/-- The coefficient of `y^N` of the field of `q^(ν+ρ)`, for an integer `N`. -/
def fieldTerm (ν : YoungDiagram) (b : K) (N : ℤ) : LaurentSeries K :=
  if 0 ≤ N then HahnSeries.ofPowerSeries ℤ K
    (completeOfPowerSum (fun k => PowerSeries.rescale (k : K) (pointSeries ν b)) N.toNat) else 0

/-- The coefficients of the field. -/
theorem coeff_fieldTerm (ν : YoungDiagram) (b : K) (N : ℤ) (n : ℕ) :
    (fieldTerm ν b N).coeff n = (toLaurent (fieldOrder ν b n)).coeff N := by
  rw [fieldTerm]
  split_ifs with hN
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hN
    rw [Int.toNat_natCast, HahnSeries.ofPowerSeries_apply_coeff,
      coeff_completeOfPowerSum_pointSeries, toLaurent, HahnSeries.ofPowerSeries_apply_coeff]
  · rw [coeff_toLaurent_of_neg _ (not_le.1 hN), HahnSeries.coeff_zero]

/-- The field has no negative powers of the coupling. -/
theorem coeff_fieldTerm_of_neg (ν : YoungDiagram) (b : K) (N : ℤ) {j : ℤ} (hj : j < 0) :
    (fieldTerm ν b N).coeff j = 0 := by
  rw [fieldTerm]
  split_ifs
  · exact coeff_toLaurent_of_neg _ hj
  · rfl

/-- **The field gives a continued pair.** -/
theorem isSeriesContinued_fieldTerm (hβ : 1 + β ≠ 0) (ν : YoungDiagram) (d : ℤ) :
    IsSeriesContinued β (fun m => fieldTerm ν (β * (m : K)) ((m : ℤ) + d))
      fun l => fieldTerm ν.transpose (nextFraming β * (l : K)) ((l : ℤ) - d) := by
  refine ⟨0, fun m _ j hj => ⟨coeff_fieldTerm_of_neg _ _ _ hj, coeff_fieldTerm_of_neg _ _ _ hj⟩,
    fun n => ?_⟩
  rcases lt_or_ge n 0 with hn | hn
  · exact IsContinued.zero.congr (fun m _ => coeff_fieldTerm_of_neg _ _ _ hn)
      fun m _ => coeff_fieldTerm_of_neg _ _ _ hn
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  set P := fieldPoly ν (Polynomial.X : Polynomial K) s with hP
  have key : ∀ (b : K) (g : PowerSeries K), Polynomial.aeval g (fieldPoly ν b s) =
      ∑ r ∈ range (P.natDegree + 1), PowerSeries.C ((P.coeff r).eval b) * g ^ r := fun b g => by
    have hb : fieldPoly ν b s = P.map (Polynomial.evalRingHom b) := by
      rw [hP, map_fieldPoly]
      simp
    rw [hb, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    refine sum_congr rfl fun r _ => ?_
    rw [Polynomial.coeff_map, PowerSeries.smul_eq_C_mul]
    rfl
  have hterm : ∀ (γ : K) (e : ℤ) (m : ℕ) (p : PowerSeries K),
      (toLaurent (p * powOneSub (-(γ * (m : K))))).coeff ((m : ℤ) - e) =
        framedCoeff γ m (HahnSeries.single e 1 * toLaurent p) := fun γ e m p => by
    rw [framedCoeff_apply, mul_assoc, HahnSeries.coeff_single_mul, one_mul, ← map_mul,
      Int.cast_natCast]
  refine (IsContinued.sum (range (P.natDegree + 1)) fun r _ =>
    IsContinued.mul_polynomial hβ (P.coeff r) (φ := fun m => framedCoeff β m
      (expandZero (RatFunc.X ^ (-d) * (RatFunc.X / (1 - RatFunc.X)) ^ r)))
      (ψ := fun m => framedCoeff (nextFraming β) m
        (expandInfty (RatFunc.X ^ (-d) * (RatFunc.X / (1 - RatFunc.X)) ^ r)))
      ⟨_, fun _ _ => ⟨rfl, rfl⟩⟩).congr (fun m _ => ?_) fun m _ => ?_
  · rw [coeff_fieldTerm, fieldOrder, key, ← sub_neg_eq_add (m : ℤ) d, hterm, map_sum, mul_sum,
      map_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [map_mul toLaurent, map_pow toLaurent, HahnSeries.ofPowerSeries_C, mul_left_comm,
      framedCoeff_C_mul, map_mul expandZero, map_pow expandZero, expandZero_geom, map_zpow₀,
      expandZero_X, single_one_zpow, mul_one]
  · rw [coeff_fieldTerm, fieldOrder, fieldPoly_transpose, Polynomial.aeval_comp, key, hterm,
      map_sum, mul_sum, map_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [map_mul toLaurent, map_pow toLaurent, HahnSeries.ofPowerSeries_C, mul_left_comm,
      framedCoeff_C_mul, map_mul expandInfty, map_pow expandInfty, expandInfty_geom, map_zpow₀,
      expandInfty_X, single_one_zpow, mul_neg_one, neg_neg]
    simp

end TopologicalVertex.Continuation
