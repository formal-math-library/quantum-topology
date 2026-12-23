import Canon.Lemmas.SeibergWitten.TorsionSide.UnknotValue

/-!
# The series of a pair of pants times a circle

On a pair of pants times a circle, with first homology free on two boundary circles and the fibre,
a class is admissible off three lines, so the admissible classes are connected, the series is the
same for a class and its opposite and has finitely many terms.  If along the classes which are one
on the fibre it is a unit times `t - 1`, it is therefore a monomial times `h - 1`, for `h` the
fibre, and along every class which is not zero on the fibre it is a unit times `t ^ a - 1`, for
`a` the value on the fibre, whether or not the class extends over a filling.  If the centre of
the class is its value at a fixed element, the centres at the classes one on the fibre fix all.

* `SeibergWitten.TorsionSide.exists_eq_single_sub_single_of_mapSeries`: the algebra.
* `SeibergWitten.TorsionSide.Valuation.exists_valueAlong_eq_of_pants`: the value.
* `SeibergWitten.TorsionSide.Centring.exists_band_of_pants`: the value with its centre.
-/

open GroupRing AddMonoidAlgebra

namespace SeibergWitten.TorsionSide

universe u v w

/-- A coefficient of a signed translate of `t ^ a - 1`. -/
theorem coeff_single_mul_single_sub_one {G : Type*} [AddCommGroup G] [DecidableEq G] (b a n : G)
    (ε : ℤ) : (single b ε * (single a 1 - 1) : AddMonoidAlgebra ℤ G).coeff n =
      (if b + a = n then ε else 0) - if b = n then ε else 0 := by
  rw [mul_sub, single_mul_single, mul_one, mul_one, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]

/-- For `B` beyond the size of a set and `k` far beyond `B` the class `(-k, B, 1)` is injective. -/
theorem eq_zero_of_pantsLevel_eq_zero {N B k m n l : ℤ} (hB : N < B) (hk : (B + 1) * N + N < k)
    (hm : |m| ≤ N) (hn : |n| ≤ N) (hl : |l| ≤ N) {B' : ℤ} (hB' : B' = B ∨ B' = B + 1)
    (h : -(k * m) + B' * n + l = 0) : m = 0 ∧ n = 0 ∧ l = 0 := by
  have hN : 0 ≤ N := (abs_nonneg _).trans hm
  have hB0 : 0 ≤ B' ∧ B' ≤ B + 1 := by rcases hB' with rfl | rfl <;> omega
  have hbn : |B' * n| ≤ (B + 1) * N := by
    rw [abs_mul, abs_of_nonneg hB0.1]
    exact mul_le_mul hB0.2 hn (abs_nonneg n) (by omega)
  have hm0 : m = 0 := by
    by_contra hne
    have h1 : 1 ≤ |m| := Int.one_le_abs hne
    have h2 : |k * m| = |B' * n + l| := by rw [show k * m = B' * n + l by linarith]
    have hk0 : 0 < k := by nlinarith
    rw [abs_mul, abs_of_pos hk0] at h2
    have h3 : k ≤ k * |m| := le_mul_of_one_le_right hk0.le h1
    linarith [abs_add_le (B' * n) l]
  subst hm0
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : 1 ≤ |n| := Int.one_le_abs hne
    have h2 : |B' * n| = |l| := by rw [show B' * n = -l by linarith, abs_neg]
    rw [abs_mul, abs_of_nonneg hB0.1] at h2
    have hlt : N < B' := by rcases hB' with rfl | rfl <;> omega
    nlinarith
  subst hn0
  exact ⟨rfl, rfl, by linarith⟩

/-- **A finite series whose push-forwards along the classes `(a, b, 1)` are units times `t - 1`**
is a monomial times `h - 1`. -/
theorem exists_eq_single_sub_single_of_mapSeries {S : ℤ × ℤ × ℤ → ℤ}
    (hS : (Function.support S).Finite)
    (hpush : ∀ a b : ℤ, ∃ (s : ℤ) (ε : ℤˣ),
      mapSeries (fun x => a * x.1 + b * x.2.1 + x.2.2) S =
        ⇑(single s (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff) :
    ∃ (p : ℤ × ℤ × ℤ) (ε : ℤˣ), S =
      ⇑(single p (ε : ℤ) * (single (0, 0, 1) 1 - 1) : AddMonoidAlgebra ℤ (ℤ × ℤ × ℤ)).coeff := by
  classical
  -- a bound on the differences of the terms
  obtain ⟨N, hbd⟩ : ∃ N : ℤ, ∀ x y, S x ≠ 0 → S y ≠ 0 →
      |x.1 - y.1| ≤ N ∧ |x.2.1 - y.2.1| ≤ N ∧ |x.2.2 - y.2.2| ≤ N := by
    refine ⟨2 * ((hS.toFinset.sup fun x => max x.1.natAbs (max x.2.1.natAbs x.2.2.natAbs) : ℕ) :
      ℤ), fun x y hx hy => ?_⟩
    have h1 := Finset.le_sup (f := fun x : ℤ × ℤ × ℤ =>
      max x.1.natAbs (max x.2.1.natAbs x.2.2.natAbs)) (hS.mem_toFinset.2 hx)
    have h2 := Finset.le_sup (f := fun x : ℤ × ℤ × ℤ =>
      max x.1.natAbs (max x.2.1.natAbs x.2.2.natAbs)) (hS.mem_toFinset.2 hy)
    simp only [max_le_iff] at h1 h2
    refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> omega
  set B := N + 1
  set k := (B + 1) * N + N + 1
  let lev : ℤ → ℤ → (ℤ × ℤ × ℤ → ℤ) := fun k' b x => -k' * x.1 + b * x.2.1 + x.2.2
  have hinj : ∀ k', k ≤ k' → ∀ b, b = B ∨ b = B + 1 → ∀ x y, S x ≠ 0 → S y ≠ 0 →
      lev k' b x = lev k' b y → x = y := fun k' hk' b hb x y hx hy he => by
    obtain ⟨h1, h2, h3⟩ := hbd x y hx hy
    obtain ⟨e1, e2, e3⟩ := eq_zero_of_pantsLevel_eq_zero (B := B) (k := k') (lt_add_one N)
      (by omega) h1 h2 h3 hb (by simp only [lev] at he; linarith)
    exact Prod.ext (sub_eq_zero.1 e1) (Prod.ext (sub_eq_zero.1 e2) (sub_eq_zero.1 e3))
  -- along each of these classes there are exactly two terms, at adjacent levels
  have htwo : ∀ k', k ≤ k' → ∀ b, b = B ∨ b = B + 1 → ∃ (p q : ℤ × ℤ × ℤ) (ε : ℤˣ),
      S p = -(ε : ℤ) ∧ S q = ε ∧ lev k' b q = lev k' b p + 1 ∧
        ∀ x, S x ≠ 0 → x = p ∨ x = q := by
    intro k' hk' b hb
    obtain ⟨s, ε, hs⟩ := hpush (-k') b
    have hval : ∀ x, S x ≠ 0 → mapSeries (lev k' b) S (lev k' b x) = S x := fun x hx =>
      mapSeries_eq_apply fun y hy he => hinj k' hk' b hb y x hy hx he
    have hco : ∀ n, mapSeries (lev k' b) S n =
        (if s + 1 = n then (ε : ℤ) else 0) - if s = n then (ε : ℤ) else 0 := fun n => by
      rw [show mapSeries (lev k' b) S = _ from hs]
      exact coeff_single_mul_single_sub_one s 1 n ε
    have hex : ∀ n, mapSeries (lev k' b) S n ≠ 0 →
        ∃ x, S x = mapSeries (lev k' b) S n ∧ lev k' b x = n := fun n hn => by
      obtain ⟨x, hx, hxn⟩ := exists_of_mapSeries_ne_zero hn
      exact ⟨x, by rw [← hxn, hval x hx], hxn⟩
    have e0 : mapSeries (lev k' b) S s = -(ε : ℤ) := by
      rw [hco, if_neg (by omega), if_pos rfl, zero_sub]
    have e1 : mapSeries (lev k' b) S (s + 1) = ε := by
      rw [hco, if_pos rfl, if_neg (by omega), sub_zero]
    obtain ⟨p, hp, hps⟩ := hex s (by rw [e0, neg_ne_zero]; exact ε.ne_zero)
    obtain ⟨q, hq, hqs⟩ := hex (s + 1) (by rw [e1]; exact ε.ne_zero)
    refine ⟨p, q, ε, hp.trans e0, hq.trans e1, by rw [hps, hqs], fun x hx => ?_⟩
    have h := hval x hx
    rw [hco] at h
    by_cases h1 : s + 1 = lev k' b x
    · exact Or.inr (hinj k' hk' b hb x q hx (by rw [hq.trans e1]; exact ε.ne_zero)
        (by rw [hqs, h1]))
    · by_cases h0 : s = lev k' b x
      · exact Or.inl (hinj k' hk' b hb x p hx (by rw [hp.trans e0, neg_ne_zero]; exact ε.ne_zero)
          (by rw [hps, h0]))
      · rw [if_neg h1, if_neg h0, sub_zero] at h
        exact absurd h.symm hx
  obtain ⟨p, q, ε, hp, hq, hlev, hall⟩ := htwo k le_rfl B (Or.inl rfl)
  have hpne : S p ≠ 0 := by rw [hp, neg_ne_zero]; exact ε.ne_zero
  have hqne : S q ≠ 0 := by rw [hq]; exact ε.ne_zero
  have hne : p ≠ q := fun h => by rw [h] at hlev; omega
  -- the level of the difference is a unit for all these classes, so it is the fibre
  have hd : ∀ k', k ≤ k' → ∀ b, b = B ∨ b = B + 1 →
      lev k' b q - lev k' b p = 1 ∨ lev k' b q - lev k' b p = -1 := by
    intro k' hk' b hb
    obtain ⟨p', q', ε', hp', hq', hlev', hall'⟩ := htwo k' hk' b hb
    rcases hall' p hpne with rfl | rfl <;> rcases hall' q hqne with h | h
    · exact absurd h.symm hne
    · subst h
      left; omega
    · subst h
      right; omega
    · exact absurd h.symm hne
  have hb := hbd q p hqne hpne
  have h1 := hd (k + 1) (by omega) B (Or.inl rfl)
  have h2 := hd (k + 2) (by omega) B (Or.inl rfl)
  have h3 := hd k le_rfl (B + 1) (Or.inr rfl)
  simp only [lev] at h1 h2 h3 hlev
  ring_nf at h1 h2 h3 hlev
  have hm : q.1 = p.1 := by omega
  have hl := abs_le.1 hb.2.2
  have hn : q.2.1 = p.2.1 := by
    rw [hm] at h3 hlev
    by_contra hnn
    have : q.2.1 - p.2.1 = -2 := by omega
    nlinarith
  have hq3 : q.2.2 = p.2.2 + 1 := by
    rw [hm, hn] at hlev
    linarith
  have hqp : p + (0, 0, 1) = q := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hm, hn, hq3]
  refine ⟨p, ε, funext fun x => ?_⟩
  rw [coeff_single_mul_single_sub_one, hqp]
  by_cases h₁ : q = x
  · subst h₁
    rw [if_pos rfl, if_neg hne, sub_zero, hq]
  · by_cases h₀ : p = x
    · subst h₀
      rw [if_neg h₁, if_pos rfl, zero_sub, hp]
    · rw [if_neg h₁, if_neg h₀, sub_zero]
      by_contra hx
      exact (hall x hx).elim (fun e => h₀ e.symm) fun e => h₁ e.symm

attribute [local instance] TorusSystem.addCommGroupH

/-- **The value of a pair of pants times a circle**: with first homology free on two boundary
circles `x₁`, `x₂` and the fibre `h`, admissible classes off the three lines on which `h` and one of
`x₁`, `x₂`, `x₁ + x₂` vanish, and values a unit times `t - 1` along the classes one on the fibre,
the value along every class not zero on the fibre is a unit times `t ^ a - 1`, for `a` its value
there. -/
theorem Valuation.exists_valueAlong_eq_of_pants {𝒯 : TorusSystem.{u, v, w}} {J : Valuation 𝒯}
    {P : 𝒯.Piece} (e : 𝒯.H P ≃+ ℤ × ℤ × ℤ)
    (hadm : ∀ α : 𝒯.H P →+ ℤ,
      (α (e.symm (1, 0, 0)) ≠ 0 ∨ α (e.symm (0, 0, 1)) ≠ 0) →
      (α (e.symm (0, 1, 0)) ≠ 0 ∨ α (e.symm (0, 0, 1)) ≠ 0) →
      (α (e.symm (1, 1, 0)) ≠ 0 ∨ α (e.symm (0, 0, 1)) ≠ 0) → 𝒯.IsAdmissible P α)
    (hgen : ∀ ψ : 𝒯.H P →+ ℤ, ψ (e.symm (0, 0, 1)) = 1 → ∃ (b : ℤ) (ε : ℤˣ),
      J.valueAlong P ψ = ⇑(single b (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff) :
    ∃ (p : 𝒯.H P) (ε : ℤˣ), ∀ φ : 𝒯.H P →+ ℤ, φ (e.symm (0, 0, 1)) ≠ 0 →
      J.valueAlong P φ = ⇑(single (φ p) (ε : ℤ) * (single (φ (e.symm (0, 0, 1))) 1 - 1) :
        AddMonoidAlgebra ℤ ℤ).coeff := by
  classical
  let lin : ℤ → ℤ → ℤ → (𝒯.H P →+ ℤ) := fun a b c =>
    { toFun := fun x => a * (e x).1 + b * (e x).2.1 + c * (e x).2.2
      map_zero' := by simp
      map_add' := fun x y => by simp; ring }
  have hlin : ∀ a b c x, lin a b c (e.symm x) = a * x.1 + b * x.2.1 + c * x.2.2 := fun a b c x => by
    change a * (e (e.symm x)).1 + b * (e (e.symm x)).2.1 + c * (e (e.symm x)).2.2 = _
    rw [e.apply_symm_apply]
  have hfib : ∀ α : 𝒯.H P →+ ℤ, α (e.symm (0, 0, 1)) ≠ 0 → 𝒯.IsAdmissible P α := fun α hα =>
    hadm α (Or.inr hα) (Or.inr hα) (Or.inr hα)
  -- the admissible classes are connected
  have hpos : ∀ α : 𝒯.H P →+ ℤ, 0 < α (e.symm (0, 0, 1)) →
      J.series P α = J.series P (lin 0 0 1) := fun α hα => J.series_eq fun m n hmn => hfib _ <| by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, hlin, nsmul_eq_mul]
    rcases hmn with hm | hn
    · have : (0 : ℤ) < m := by omega
      nlinarith
    · have : (0 : ℤ) < n := by omega
      nlinarith
  have hneg : ∀ α : 𝒯.H P →+ ℤ, α (e.symm (0, 0, 1)) < 0 →
      J.series P α = J.series P (lin 0 0 (-1)) :=
    fun α hα => J.series_eq fun m n hmn => hfib _ <| by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, hlin, nsmul_eq_mul]
    rcases hmn with hm | hn
    · have : (0 : ℤ) < m := by omega
      nlinarith
    · have : (0 : ℤ) < n := by omega
      nlinarith
  have hturn : ∀ c : ℤ, c = 1 ∨ c = -1 → J.series P (lin 0 0 c) = J.series P (lin 1 1 0) :=
    fun c hc => J.series_eq fun m n hmn => by
      refine hadm _ ?_ ?_ ?_ <;>
      · simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, hlin, nsmul_eq_mul]
        rcases hc with rfl | rfl <;> omega
  set S := J.series P (lin 0 0 1) with hSdef
  have hall : ∀ α : 𝒯.H P →+ ℤ, α (e.symm (0, 0, 1)) ≠ 0 → J.series P α = S := fun α hα => by
    rcases hα.lt_or_gt with h | h
    · rw [hneg α h, hturn _ (Or.inr rfl), ← hturn _ (Or.inl rfl)]
    · exact hpos α h
  have hS : (Function.support S).Finite := by
    have h1 := J.isFiniteBelow (hfib (lin 0 0 1) (by simp [hlin])) 0
    have h2 := J.isFiniteBelow (hfib (lin 0 0 (-1)) (by simp [hlin])) 0
    rw [hall _ (by simp [hlin])] at h2
    refine (h1.union h2).subset fun x hx => ?_
    have h3 : lin 0 0 (-1) x = -(lin 0 0 1 x) := by simp [lin]
    rcases le_total (lin 0 0 1 x) 0 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, by linarith⟩
  -- read in the coordinates
  set S' : ℤ × ℤ × ℤ → ℤ := fun x => S (e.symm x) with hS'
  have hback : mapSeries e.symm S' = S := funext fun x => by
    conv_lhs => rw [← e.symm_apply_apply x]
    rw [mapSeries_eq_apply fun y _ hy => e.symm.injective hy, hS']
    simp
  have hfin : (Function.support S').Finite := hS.preimage e.symm.injective.injOn
  have hread : ∀ π : 𝒯.H P →+ ℤ, mapSeries π S = mapSeries (fun x => π (e.symm x)) S' := fun π => by
    rw [← hback, mapSeries_comp fun c => hfin.subset Set.inter_subset_left]
  obtain ⟨p, ε, hp⟩ := exists_eq_single_sub_single_of_mapSeries hfin fun a b => by
    obtain ⟨s, ε, h⟩ := hgen (lin a b 1) (by simp [hlin])
    refine ⟨s, ε, ?_⟩
    rw [← h, valueAlong, hall _ (by simp [hlin]), hread]
    congr 1
    funext x
    rw [hlin, one_mul]
  refine ⟨e.symm p, ε, fun φ hφ => ?_⟩
  rw [valueAlong, hall φ hφ, hread, hp, mapSeries_coeff,
    show (fun x => φ (e.symm x)) = ⇑(φ.comp e.symm.toAddMonoidHom) from rfl,
    ← mapDomainRingHom_apply, map_mul, map_sub, map_one]
  simp [mapDomainRingHom]

/-- **A centred band**: where the centre of a class is its value at a fixed element, the centre of
a pair of pants times a circle, twice the shift and the value on the fibre add up to zero along
every class not zero on the fibre as soon as they do along the classes one on the fibre. -/
theorem Centring.exists_band_of_pants {𝒯 : TorusSystem.{u, v, w}} {J : Valuation 𝒯}
    {Z : Centring 𝒯} {P : 𝒯.Piece} (e : 𝒯.H P ≃+ ℤ × ℤ × ℤ)
    (hadm : ∀ α : 𝒯.H P →+ ℤ,
      (α (e.symm (1, 0, 0)) ≠ 0 ∨ α (e.symm (0, 0, 1)) ≠ 0) →
      (α (e.symm (0, 1, 0)) ≠ 0 ∨ α (e.symm (0, 0, 1)) ≠ 0) →
      (α (e.symm (1, 1, 0)) ≠ 0 ∨ α (e.symm (0, 0, 1)) ≠ 0) → 𝒯.IsAdmissible P α)
    {m : 𝒯.H P} (hm : ∀ φ, Z.centre P φ = φ m)
    (hgen : ∀ ψ : 𝒯.H P →+ ℤ, ψ (e.symm (0, 0, 1)) = 1 → ∃ (b : ℤ) (ε : ℤˣ),
      J.valueAlong P ψ = ⇑(single b (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff ∧
        Z.centre P ψ + 2 * b = -1)
    (φ : 𝒯.H P →+ ℤ) (hφ : φ (e.symm (0, 0, 1)) ≠ 0) :
    ∃ (b : ℤ) (ε : ℤˣ), J.valueAlong P φ =
      ⇑(single b (ε : ℤ) * (single (φ (e.symm (0, 0, 1))) 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff ∧
        Z.centre P φ + (2 * b + φ (e.symm (0, 0, 1))) = 0 := by
  classical
  obtain ⟨p, ε, hp⟩ := Valuation.exists_valueAlong_eq_of_pants e hadm
    (fun ψ hψ => let ⟨b, η, hb, _⟩ := hgen ψ hψ; ⟨b, η, hb⟩)
  have hone : ∀ ψ : 𝒯.H P →+ ℤ, ψ (e.symm (0, 0, 1)) = 1 →
      ψ (m + 2 • p + e.symm (0, 0, 1)) = 0 := fun ψ hψ => by
    obtain ⟨b, η, hb, hc⟩ := hgen ψ hψ
    have h := congrFun ((hp ψ (by rw [hψ]; exact one_ne_zero)).symm.trans hb) (b + 1)
    rw [hψ, coeff_single_mul_single_sub_one, coeff_single_mul_single_sub_one, if_pos rfl,
      if_neg (by omega : ¬b = b + 1)] at h
    have h' := congrFun ((hp ψ (by rw [hψ]; exact one_ne_zero)).symm.trans hb) b
    rw [hψ, coeff_single_mul_single_sub_one, coeff_single_mul_single_sub_one, if_pos rfl,
      if_neg (by omega : ¬b + 1 = b)] at h'
    have hpb : ψ p = b := by
      have := η.ne_zero
      split_ifs at h h' <;> omega
    rw [hm] at hc
    simp only [map_add, map_nsmul, nsmul_eq_mul, hψ, hpb, Nat.cast_ofNat]
    omega
  set y := e (m + 2 • p + e.symm (0, 0, 1)) with hy
  let lin : ℤ → ℤ → (𝒯.H P →+ ℤ) := fun a b =>
    { toFun := fun x => a * (e x).1 + b * (e x).2.1 + (e x).2.2
      map_zero' := by simp
      map_add' := fun x y => by simp; ring }
  have hlin : ∀ a b x, lin a b x = a * (e x).1 + b * (e x).2.1 + (e x).2.2 := fun a b x => rfl
  have h00 := hone (lin 0 0) (by rw [hlin, e.apply_symm_apply]; rfl)
  have h10 := hone (lin 1 0) (by rw [hlin, e.apply_symm_apply]; rfl)
  have h01 := hone (lin 0 1) (by rw [hlin, e.apply_symm_apply]; rfl)
  rw [hlin, ← hy] at h00 h10 h01
  have hzero : m + 2 • p + e.symm (0, 0, 1) = 0 := e.injective <| by
    rw [map_zero, ← hy]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega
  refine ⟨φ p, ε, hp φ hφ, ?_⟩
  have h := congrArg φ hzero
  simp only [map_add, map_nsmul, nsmul_eq_mul, map_zero, Nat.cast_ofNat] at h
  rw [hm]
  linarith

end SeibergWitten.TorsionSide
