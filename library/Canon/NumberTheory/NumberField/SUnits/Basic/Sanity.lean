import Canon.NumberTheory.NumberField.SUnits.Basic
import Mathlib.RingTheory.DedekindDomain.SInteger

noncomputable section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

namespace NumberField.Place

variable {K : Type*} [Field K] [NumberField K]

/-- The place of an infinite place. -/
def ofInfinite (w : InfinitePlace K) : Place K := ⟨w.1, Or.inl w.2⟩

/-- The place of a finite place. -/
def ofFinite (v : FinitePlace K) : Place K := ⟨v.1, Or.inr v.2⟩

omit [NumberField K] in
/-- An archimedean representative takes the value `2` at `2`. -/
theorem apply_two_of_isInfinitePlace {w : AbsoluteValue K ℝ} (h : IsInfinitePlace w) :
    w 2 = 2 := by
  have h1 : w ((2 : ℕ) : K) = ((2 : ℕ) : ℝ) :=
    InfinitePlace.map_natCast (⟨w, h⟩ : InfinitePlace K) 2
  exact_mod_cast h1

/-- A finite-place representative is at most `1` at `2`. -/
theorem apply_two_le_one_of_isFinitePlace {w : AbsoluteValue K ℝ} (h : IsFinitePlace w) :
    w 2 ≤ 1 := by
  have h1 : w (1 + 1) ≤ max (w 1) (w 1) := FinitePlace.add_le (⟨w, h⟩ : FinitePlace K) 1 1
  rw [map_one, max_self, one_add_one_eq_two] at h1
  exact h1

/-- No absolute value is both an infinite and a finite place. -/
theorem not_isInfinitePlace_of_isFinitePlace {w : AbsoluteValue K ℝ} (hf : IsFinitePlace w) :
    ¬ IsInfinitePlace w := fun hi => by
  have h1 := apply_two_of_isInfinitePlace hi
  have h2 := apply_two_le_one_of_isFinitePlace hf
  rw [h1] at h2
  norm_num at h2

/-- At an archimedean place `p`, `|x|_p = p(x)^{mult p}`: the square of the modulus at a complex
place.
Catalogue: nt-def-normalized-absolute-value-product-formula-normalization. -/
theorem normalizedAbs_of_isInfinitePlace {p : Place K} (hp : IsInfinitePlace p.1) (x : K) :
    p.normalizedAbs x = p.1 x ^ InfinitePlace.mult (⟨p.1, hp⟩ : InfinitePlace K) := by
  rw [normalizedAbs_apply, dif_pos hp]

/-- `|x|_p` at the place of an infinite place. -/
theorem normalizedAbs_ofInfinite (w : InfinitePlace K) (x : K) :
    (ofInfinite w).normalizedAbs x = w x ^ w.mult :=
  normalizedAbs_of_isInfinitePlace (p := ofInfinite w) w.2 x

/-- `|x|_p` at a finite place. -/
theorem normalizedAbs_of_isFinitePlace {p : Place K} (hp : IsFinitePlace p.1) (x : K) :
    p.normalizedAbs x = p.1 x := by
  rw [normalizedAbs_apply, dif_neg (not_isInfinitePlace_of_isFinitePlace hp), pow_one]

/-- `|x|_p` at the place of a finite place. -/
theorem normalizedAbs_ofFinite (v : FinitePlace K) (x : K) :
    (ofFinite v).normalizedAbs x = v x :=
  normalizedAbs_of_isFinitePlace (p := ofFinite v) v.2 x

/-- A product over all places splits into the archimedean and the finite part. -/
theorem finprod_place_eq (g : Place K → ℝ)
    (hg : (fun v : FinitePlace K => g (ofFinite v)).HasFiniteMulSupport) :
    ∏ᶠ p, g p =
      (∏ w : InfinitePlace K, g (ofInfinite w)) * ∏ᶠ v : FinitePlace K, g (ofFinite v) := by
  have hinf : Function.Injective (ofInfinite (K := K)) := fun a b h => by
    have := congrArg Subtype.val h
    exact Subtype.ext this
  have hfin : Function.Injective (ofFinite (K := K)) := fun a b h => by
    have := congrArg Subtype.val h
    exact Subtype.ext this
  have hU : (Set.univ : Set (Place K)) = Set.range ofInfinite ∪ Set.range ofFinite := by
    ext p
    simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    rcases p.2 with h | h
    · exact Or.inl ⟨⟨p.1, h⟩, rfl⟩
    · exact Or.inr ⟨⟨p.1, h⟩, rfl⟩
  have hD : Disjoint (Set.range (ofInfinite (K := K))) (Set.range ofFinite) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ ⟨v, hv⟩
    have h1 : v.1 = w.1 := congrArg Subtype.val hv
    exact not_isInfinitePlace_of_isFinitePlace v.2 (h1 ▸ w.2)
  rw [← finprod_mem_univ, hU, finprod_mem_union' hD ?_ ?_, finprod_mem_range hinf,
    finprod_mem_range hfin, finprod_eq_prod_of_fintype]
  · exact (Set.finite_range _).inter_of_left _
  · refine (Set.Finite.image ofFinite hg).subset ?_
    rintro _ ⟨⟨v, rfl⟩, hp⟩
    exact ⟨v, hp, rfl⟩

/-- Every place is a nontrivial absolute value.
Catalogue: nt-def-place-of-a-number-field. -/
theorem isNontrivial (p : Place K) : p.1.IsNontrivial := by
  rcases p.2 with h | h
  · exact InfinitePlace.isNontrivial (⟨p.1, h⟩ : InfinitePlace K)
  · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (FinitePlace.maximalIdeal (⟨p.1, h⟩ : FinitePlace K)).ne_bot
    refine ⟨algebraMap (𝓞 K) K y,
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hy0, ?_⟩
    rw [← FinitePlace.norm_lt_one_iff_mem K] at hy
    have hy' : p.1 (algebraMap (𝓞 K) K y) < 1 :=
      (FinitePlace.norm_embedding_eq (⟨p.1, h⟩ : FinitePlace K)
        (algebraMap (𝓞 K) K y)).symm.trans_lt hy
    exact hy'.ne

/-- Distinct places are inequivalent: a place is determined by its equivalence class.
Catalogue: nt-def-place-of-a-number-field. -/
theorem eq_of_isEquiv {p q : Place K} (h : p.1.IsEquiv q.1) : p = q := by
  rcases p.2 with hp | hp <;> rcases q.2 with hq | hq
  · have := (InfinitePlace.eq_iff_isEquiv (w := ⟨p.1, hp⟩) (v := ⟨q.1, hq⟩)).2 h
    have h' : p.1 = q.1 := congrArg (fun w : InfinitePlace K => w.1) this
    exact Subtype.ext h'
  · have h2 := (h 2 1).2 (by rw [map_one]; exact apply_two_le_one_of_isFinitePlace hq)
    rw [map_one, apply_two_of_isInfinitePlace hp] at h2
    norm_num at h2
  · have h2 := (h 2 1).1 (by rw [map_one]; exact apply_two_le_one_of_isFinitePlace hp)
    rw [map_one, apply_two_of_isInfinitePlace hq] at h2
    norm_num at h2
  · set v₁ : FinitePlace K := ⟨p.1, hp⟩
    set v₂ : FinitePlace K := ⟨q.1, hq⟩
    by_cases he : v₁.maximalIdeal = v₂.maximalIdeal
    · have : v₁ = v₂ := by
        rw [← FinitePlace.mk_maximalIdeal v₁, he, FinitePlace.mk_maximalIdeal]
      have h' : p.1 = q.1 := congrArg (fun w : FinitePlace K => w.1) this
      exact Subtype.ext h'
    · obtain ⟨x, hx1, hx2⟩ : ∃ x : 𝓞 K, x ∈ v₁.maximalIdeal.asIdeal ∧
          x ∉ v₂.maximalIdeal.asIdeal := by
        by_contra! H
        exact he <| HeightOneSpectrum.ext_iff.mpr <|
          Ideal.IsMaximal.eq_of_le (HeightOneSpectrum.isMaximal _) Ideal.IsPrime.ne_top' H
      rw [← FinitePlace.norm_lt_one_iff_mem K, FinitePlace.norm_embedding_eq] at hx1
      rw [← FinitePlace.norm_eq_one_iff_notMem K, FinitePlace.norm_embedding_eq] at hx2
      have h3 := (h 1 (algebraMap (𝓞 K) K x)).2 (by
        rw [map_one]; exact hx2.symm.le)
      rw [map_one] at h3
      exact absurd hx1 (not_lt.2 h3)

/-- `S∞` is exactly the set of archimedean places (those whose absolute values are not
non-archimedean).
Catalogue: nt-def-place-of-a-number-field. -/
theorem mem_archimedean_iff (p : Place K) :
    p ∈ archimedean K ↔ ¬ IsNonarchimedean p.1 := by
  constructor
  · intro hp hna
    have h1 := hna 1 1
    rw [map_one, max_self, one_add_one_eq_two, apply_two_of_isInfinitePlace hp] at h1
    norm_num at h1
  · intro hna
    by_contra hp
    exact hna fun x y => FinitePlace.add_le (⟨p.1, p.2.resolve_left hp⟩ : FinitePlace K) x y

/-- A number field has an archimedean place.
Catalogue: nt-def-place-of-a-number-field. -/
theorem archimedean_nonempty : (archimedean K).Nonempty := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact ⟨ofInfinite w, w.2⟩

/-- The norm of a non-archimedean place exceeds `1`.
Catalogue: nt-def-place-of-a-number-field. -/
theorem one_lt_absNorm (p : Place K) (hp : IsFinitePlace p.1) : 1 < p.absNorm hp := by
  rw [absNorm, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  exact NumberField.HeightOneSpectrum.one_lt_absNorm _

/-- At a non-archimedean place, `|x|_p = 𝔑p^{-v_p(x)}` for `x ∈ 𝓞 K \ {0}`, `v_p(x)` the exponent
of `𝔭` in `(x)`.
Catalogue: nt-def-place-of-a-number-field. -/
theorem normalizedAbs_mul_absNorm_pow (p : Place K) (hp : IsFinitePlace p.1) {x : 𝓞 K}
    (hx : x ≠ 0) :
    p.normalizedAbs (x : K) * (p.absNorm hp : ℝ) ^
      multiplicity (FinitePlace.maximalIdeal ⟨p.1, hp⟩).asIdeal (Ideal.span {x}) = 1 := by
  rw [normalizedAbs_of_isFinitePlace hp, absNorm, ← Submodule.cardQuot_apply,
    ← Ideal.absNorm_apply]
  exact FinitePlace.apply_mul_absNorm_pow_eq_one (⟨p.1, hp⟩ : FinitePlace K) hx

/-- At a real place `|2|_p = 2`.
Catalogue: nt-def-normalized-absolute-value-product-formula-normalization. -/
theorem normalizedAbs_two_of_isReal (w : InfinitePlace K) (hw : w.IsReal) :
    (ofInfinite w).normalizedAbs 2 = 2 := by
  rw [normalizedAbs_ofInfinite, hw.mult_eq_one, pow_one]
  exact apply_two_of_isInfinitePlace w.2

/-- At a complex place `|2|_p = 4`.
Catalogue: nt-def-normalized-absolute-value-product-formula-normalization. -/
theorem normalizedAbs_two_of_isComplex (w : InfinitePlace K) (hw : w.IsComplex) :
    (ofInfinite w).normalizedAbs 2 = 4 := by
  rw [normalizedAbs_ofInfinite, hw.mult_eq_two]
  rw [show w 2 = 2 from apply_two_of_isInfinitePlace w.2]
  norm_num

/-- The product formula: `∏_p |x|_p = 1` for `x ∈ K^×`.
Catalogue: nt-def-normalized-absolute-value-product-formula-normalization. -/
theorem finprod_normalizedAbs_eq_one {x : K} (hx : x ≠ 0) :
    ∏ᶠ p : Place K, p.normalizedAbs x = 1 := by
  rw [finprod_place_eq _ ?_]
  · simp only [normalizedAbs_ofInfinite, normalizedAbs_ofFinite]
    exact prod_abs_eq_one hx
  · simp only [normalizedAbs_ofFinite]
    exact FinitePlace.hasFiniteMulSupport hx

/-- The Weil height is `H(x) = ∏_p max{1, |x|_p}` with these normalised absolute values.
Catalogue: nt-def-normalized-absolute-value-product-formula-normalization. -/
theorem mulHeight₁_eq_finprod_normalizedAbs (x : K) :
    Height.mulHeight₁ x = ∏ᶠ p : Place K, max (p.normalizedAbs x) 1 := by
  rw [finprod_place_eq _ ?_, NumberField.mulHeight₁_eq]
  · simp only [normalizedAbs_ofInfinite, normalizedAbs_ofFinite]
    congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    rcases le_total (w x) 1 with h | h
    · rw [max_eq_right h, one_pow, max_eq_right (pow_le_one₀ (apply_nonneg w x) h)]
    · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]
  · simp only [normalizedAbs_ofFinite]
    by_cases hx : x = 0
    · simp only [hx, map_zero, zero_le_one, max_eq_right]
      exact Function.hasFiniteMulSupport_one
    · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) ?_
      intro v hv
      rw [Function.mem_mulSupport] at hv ⊢
      intro hv1
      exact hv (by rw [hv1, max_self])

/-- Northcott: only finitely many elements of `K` have height at most `B`.
Catalogue: nt-def-weil-height. -/
theorem finite_setOf_mulHeight₁_le (B : ℝ) : {x : K | Height.mulHeight₁ x ≤ B}.Finite :=
  NumberField.finite_setOfPred_mulHeight₁_le K B

/-- `K_{S∞} = 𝓞_K^×`: the `S∞`-units are exactly the units of the ring of integers.
Catalogue: nt-def-group-of-s-units. -/
theorem sUnits_archimedean :
    sUnits (archimedean K) = (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)).range := by
  ext x
  rw [mem_sUnits, MonoidHom.mem_range]
  have hval : ∀ v : HeightOneSpectrum (𝓞 K),
      (FinitePlace.mk v) (x : K) = 1 ↔ v.valuation K (x : K) = 1 := fun v => by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', NNReal.coe_eq_one,
      WithZeroMulInt.toNNReal_eq_one_iff _ _
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v).ne']
  have key : (∀ p ∉ archimedean K, p.normalizedAbs (x : K) = 1) ↔
      ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (x : K) = 1 := by
    constructor
    · intro h v
      rw [← hval]
      have := h (ofFinite (FinitePlace.mk v))
        (not_isInfinitePlace_of_isFinitePlace (FinitePlace.mk v).2)
      rwa [normalizedAbs_ofFinite] at this
    · intro h p hp
      have hf : IsFinitePlace p.1 := p.2.resolve_left hp
      rw [normalizedAbs_of_isFinitePlace hf]
      obtain ⟨v, hv⟩ := hf
      have hv' : (FinitePlace.mk v).1 = p.1 := hv
      rw [← hv']
      exact (hval v).2 (h v)
  rw [key]
  constructor
  · intro h
    have h2 : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K ((x⁻¹ : Kˣ) : K) ≤ 1 := fun v => by
      rw [Units.val_inv_eq_inv_val, map_inv₀, h v, inv_one]
    obtain ⟨a, ha⟩ := RingHom.mem_range.1
      (IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K _
        fun v => (h v).le)
    obtain ⟨b, hb⟩ := RingHom.mem_range.1
      (IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K _ h2)
    have hab : a * b = 1 := IsFractionRing.injective (𝓞 K) K (by
      rw [map_mul, ha, hb, map_one, Units.mul_inv])
    exact ⟨⟨a, b, hab, by rw [mul_comm, hab]⟩, Units.ext ha⟩
  · rintro ⟨u, rfl⟩ v
    change v.valuation K (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact fun hu => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hu u.isUnit)

/-- `K_S = K^×` when `S` is the set of all places.
Catalogue: nt-def-group-of-s-units. -/
theorem sUnits_univ : sUnits (Set.univ : Set (Place K)) = ⊤ :=
  eq_top_iff.2 fun _ _ p hp => absurd (Set.mem_univ p) hp

/-- For `S∞ ⊆ S`, `K_S` is Mathlib's `Set.unit K` of the finite primes `𝔭` whose place lies in
`S`: the `x ∈ K^×` with `v_𝔭(x) = 0` for every other prime `𝔭`.
Catalogue: nt-def-group-of-s-units. -/
theorem sUnits_eq_unit {S : Set (Place K)} (hS : archimedean K ⊆ S) :
    sUnits S = {v : HeightOneSpectrum (𝓞 K) | ofFinite (FinitePlace.mk v) ∈ S}.unit K := by
  ext x
  rw [mem_sUnits]
  change _ ↔ ∀ v : HeightOneSpectrum (𝓞 K), ofFinite (FinitePlace.mk v) ∉ S →
    v.valuation K (x : K) = 1
  have hval : ∀ v : HeightOneSpectrum (𝓞 K),
      (FinitePlace.mk v) (x : K) = 1 ↔ v.valuation K (x : K) = 1 := fun v => by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', NNReal.coe_eq_one,
      WithZeroMulInt.toNNReal_eq_one_iff _ _
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v).ne']
  constructor
  · intro h v hv
    rw [← hval, ← normalizedAbs_ofFinite]
    exact h _ hv
  · intro h p hp
    have hf : IsFinitePlace p.1 := p.2.resolve_left fun hi => hp (hS hi)
    rw [normalizedAbs_of_isFinitePlace hf]
    obtain ⟨v, hv⟩ := hf
    have hpv : ofFinite (FinitePlace.mk v) = p := Subtype.ext hv
    have hv' : (FinitePlace.mk v).1 = p.1 := hv
    rw [← hv']
    exact (hval v).2 (h v (hpv ▸ hp))

/-- `I_{S∞}` is trivial: `S∞` contains no finite prime.
Catalogue: nt-def-the-group-i-s-of-fractional-ideals-generated-by-finite-prime. -/
theorem sFractionalIdeals_archimedean : sFractionalIdeals (archimedean K) = ⊥ := by
  rw [sFractionalIdeals, Subgroup.closure_eq_bot_iff]
  rintro I ⟨v, ⟨p, hp, hpv⟩, -⟩
  have hi : IsInfinitePlace p.1 := hp
  rw [hpv] at hi
  exact (not_isInfinitePlace_of_isFinitePlace (FinitePlace.mk v).2 hi).elim

/-- A prime `𝔭` whose place lies in `S` belongs to `I_S`.
Catalogue: nt-def-the-group-i-s-of-fractional-ideals-generated-by-finite-prime. -/
theorem mem_sFractionalIdeals {S : Set (Place K)} (v : HeightOneSpectrum (𝓞 K))
    (hv : ofFinite (FinitePlace.mk v) ∈ S) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hI : (I : FractionalIdeal (𝓞 K)⁰ K) = v.asIdeal) : I ∈ sFractionalIdeals S :=
  Subgroup.subset_closure ⟨v, ⟨_, hv, rfl⟩, hI⟩

/-- A prime `𝔭` whose place is not in `S` does not belong to `I_S`.
Catalogue: nt-def-the-group-i-s-of-fractional-ideals-generated-by-finite-prime. -/
theorem not_mem_sFractionalIdeals {S : Set (Place K)} (v : HeightOneSpectrum (𝓞 K))
    (hv : ofFinite (FinitePlace.mk v) ∉ S) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hI : (I : FractionalIdeal (𝓞 K)⁰ K) = v.asIdeal) : I ∉ sFractionalIdeals S := by
  intro hmem
  have key : ∀ J ∈ sFractionalIdeals S,
      FractionalIdeal.count K v (J : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
    intro J hJ
    rw [sFractionalIdeals] at hJ
    induction hJ using Subgroup.closure_induction with
    | mem J hJ =>
      obtain ⟨w, ⟨p, hp, hpw⟩, hJw⟩ := hJ
      rw [hJw]
      refine FractionalIdeal.count_maximal_coprime K v ?_
      intro hwv
      apply hv
      have hp' : ofFinite (FinitePlace.mk w) = p := Subtype.ext hpw.symm
      rw [hwv] at hp'
      rw [hp']
      exact hp
    | one => rw [Units.val_one, FractionalIdeal.count_one]
    | mul a b _ _ ha hb =>
      rw [Units.val_mul, FractionalIdeal.count_mul K v a.ne_zero b.ne_zero, ha, hb, add_zero]
    | inv a _ ha => rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, ha, neg_zero]
  have h1 := key I hmem
  rw [hI, FractionalIdeal.count_self] at h1
  exact one_ne_zero h1

end NumberField.Place
