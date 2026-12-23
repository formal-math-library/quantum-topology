import Canon.Lemmas.QHolonomic.Orthant.AdaptedDual
import Canon.Lemmas.QHolonomic.Orthant.TheoremT
import Canon.Lemmas.QHolonomic.Orthant.ZeroSet

/-!
# Growth gives recursions along flats

Let `F` be a function on the lattice `ι → ℤ` with values in a field `K` of finite dimension over
a subfield `K₀`, let `v₀` be a unit of `K₀` of nonzero degree for a degree function on `K₀`, and
suppose the spaces of shifts of `F` grow at most like `(m + 1) ^ r`, `r` the number of
variables.  Then `F` has recursions along the directions of the flats of the lattice
(`QHolonomic.Orthant.HasRelationsAlongFlats`).

For a flat with direction space `W` through `P` and a lattice vector `u ≠ 0` of `W`, choose
integer vectors `γ k`, `ν k` with `ν k ⬝ γ l = D δ_(k l)` adapted to `W` and `u`
(`exists_adapted_dual`).  The functions on the lattice are a module over the polynomial ring in
variables `X_k`, with `X_k` acting as the multiplication by `v₀ ^ (ν k ⬝ (n - P))`, and the
shifts by the `γ k` are operators that multiply `X_k` by `v₀ ^ D`.  The elimination theorem
(`exists_polynomial_sum_smul_eq_zero`) gives a recursion in the shifts by the multiples of `u`
whose coefficients do not all vanish when `1` is put for the variables that are trivial on the
flat; the zeros of a nonzero coefficient lie on finitely many hyperplanes
(`exists_finset_forall_eval_eq_zero_imp`).

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open Finset Module

noncomputable section

namespace QHolonomic.Orthant

variable {K₀ : Type*} [Field K₀]

/-- A unit of nonzero degree, for a degree function that is additive on products, is not a root
of unity. -/
theorem zpow_ne_one_of_deg_ne_zero (deg : K₀ → ℤ)
    (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → deg (x * y) = deg x + deg y) (v₀ : K₀ˣ)
    (hv : deg (v₀ : K₀) ≠ 0) (n : ℤ) (hn : n ≠ 0) : v₀ ^ n ≠ 1 := by
  intro h
  have h1 := deg_zpow_eq deg hmul v₀ n
  rw [h, Units.val_one, deg_one_eq_zero deg hmul] at h1
  exact mul_ne_zero hn hv h1.symm

section Characters

variable {ι : Type*} [Fintype ι]

/-- The combination of characters with a single coefficient. -/
theorem charSum_single (v₀ : K₀ˣ) (a : ι → ℤ) (r : K₀) (n : ι → ℤ) :
    charSum v₀ (Finsupp.single a r) n = r * qchar v₀ a n := by
  rw [charSum, Finsupp.sum_single_index (zero_mul _)]

/-- The combination of characters is additive in the family of coefficients. -/
theorem charSum_sum {α : Type*} (v₀ : K₀ˣ) (S : Finset α) (g : α → (ι → ℤ) →₀ K₀)
    (n : ι → ℤ) : charSum v₀ (∑ x ∈ S, g x) n = ∑ x ∈ S, charSum v₀ (g x) n := by
  have h : ∀ c, charSum v₀ c n = Finsupp.linearCombination K₀ (fun a => qchar v₀ a n) c :=
    fun c => by
      rw [Finsupp.linearCombination_apply]
      rfl
  simp only [h, map_sum]

/-- A monomial in the characters with exponent vectors `ν l` is the character whose exponent
vector is the combination of the `ν l`. -/
theorem prod_qchar_pow {κ : Type*} [Fintype κ] (v₀ : K₀ˣ) (ν : κ → ι → ℤ) (α : κ →₀ ℕ)
    (x : ι → ℤ) :
    ∏ l, qchar v₀ (ν l) x ^ α l = qchar v₀ (fun i => ∑ l, (α l : ℤ) * ν l i) x := by
  have h : ∑ i, (∑ l, (α l : ℤ) * ν l i) * x i = ∑ l, (α l : ℤ) * ∑ i, ν l i * x i := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  rw [qchar, h]
  exact prod_val_zpow_pow v₀ (fun l => ∑ i, ν l i * x i) α

end Characters

section Polynomials

variable {κ : Type*} [DecidableEq κ]

/-- The value of a polynomial with one variable multiplied by `w` is its value at the point with
that coordinate multiplied by `w`. -/
theorem eval_scaleVar (w : K₀) (i : κ) (g : κ → K₀) (c : MvPolynomial κ K₀) :
    MvPolynomial.eval g (scaleVar w i c) =
      MvPolynomial.eval (fun j => if j = i then w * g j else g j) c := by
  have h : (MvPolynomial.eval g).comp (scaleVar w i).toRingHom =
      MvPolynomial.eval (fun j => if j = i then w * g j else g j) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun j => ?_
    · simp [scaleVar]
    · by_cases hj : j = i <;> simp [scaleVar, hj]
  exact RingHom.congr_fun h c

/-- At a point whose coordinates in `G` are `1`, the value of a polynomial is the value of its
specialisation at the other coordinates. -/
theorem eval_specializeOff (G : Finset κ) (g : κ → K₀) (hg : ∀ l ∈ G, g l = 1)
    (c : MvPolynomial κ K₀) :
    MvPolynomial.eval (fun l : {l // l ∉ G} => g l) (specializeOff G c) =
      MvPolynomial.eval g c := by
  have h : (MvPolynomial.eval fun l : {l // l ∉ G} => g l).comp
      (specializeOff (K₀ := K₀) G).toRingHom = MvPolynomial.eval g := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun j => ?_
    · simp [specializeOff]
    · by_cases hj : j ∈ G <;> simp [specializeOff, hj, hg]
  exact RingHom.congr_fun h c

end Polynomials

variable {K : Type*} [Field K] [Algebra K₀ K] {ι : Type*} [Fintype ι] [DecidableEq ι]

section Spans

/-- A finite family of lattice vectors lies in a box. -/
theorem exists_forall_mem_box {κ : Type*} [Fintype κ] (ν : κ → ι → ℤ) :
    ∃ B : ℕ, ∀ k, ν k ∈ box ι B := by
  refine ⟨∑ k, ∑ i, (ν k i).natAbs, fun k => mem_box.mpr fun i => ?_⟩
  have h1 : (ν k i).natAbs ≤ ∑ i, (ν k i).natAbs :=
    Finset.single_le_sum (f := fun i => (ν k i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h2 : ∑ i, (ν k i).natAbs ≤ ∑ k, ∑ i, (ν k i).natAbs :=
    Finset.single_le_sum (f := fun k => ∑ i, (ν k i).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_univ k)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h1.trans h2

/-- The multiplication by a character with exponent vector in the box of size `B` maps the span
over `K₀` of the shifts by the box of size `m` into that of the shifts by the box of size
`m + B`. -/
theorem map_mulLeft_qchar_baseSpan_le (v : Kˣ) {m B : ℕ} {a : ι → ℤ} (ha : a ∈ box ι B)
    (F : (ι → ℤ) → K) :
    (baseSpan K₀ v m F).map (LinearMap.mulLeft K₀ (qchar v a)) ≤ baseSpan K₀ v (m + B) F := by
  rw [baseSpan, Submodule.map_span_le]
  rintro _ ⟨⟨a', b⟩, hp, rfl⟩
  simp only [coe_product, Set.mem_prod, mem_coe] at hp
  have h : LinearMap.mulLeft K₀ (qchar v a) (shiftGen v F (a', b)) =
      shiftGen v F (a' + a, b) := by
    funext n
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, shiftGen, qchar_add_left]
    ring
  rw [h]
  exact shiftGen_mem_baseSpan v F (add_mem_box hp.1 ha) (box_mono (Nat.le_add_right m B) hp.2)

/-- The shift by a lattice vector of the box of size `B` maps the span over `K₀` of the shifts
by the box of size `m` into that of the shifts by the box of size `m + B`. -/
theorem map_funLeft_add_baseSpan_le {v : Kˣ} {v₀ : K₀ˣ} (hv₀ : (v : K) = algebraMap K₀ K v₀)
    {m B : ℕ} {b : ι → ℤ} (hb : b ∈ box ι B) (F : (ι → ℤ) → K) :
    (baseSpan K₀ v m F).map (LinearMap.funLeft K₀ K (· + b)) ≤ baseSpan K₀ v (m + B) F := by
  rw [baseSpan, Submodule.map_span_le]
  rintro _ ⟨⟨a', b'⟩, hp, rfl⟩
  simp only [coe_product, Set.mem_prod, mem_coe] at hp
  have h : LinearMap.funLeft K₀ K (· + b) (shiftGen v F (a', b')) =
      qchar v₀ a' b • shiftGen v F (a', b' + b) := by
    funext n
    simp only [LinearMap.funLeft_apply, shiftGen, qchar_add_right, Pi.smul_apply,
      Algebra.smul_def, ← qchar_eq_algebraMap hv₀]
    rw [add_assoc, add_comm b b']
    ring
  rw [h]
  exact Submodule.smul_mem _ _ (shiftGen_mem_baseSpan v F (box_mono (Nat.le_add_right m B) hp.1)
    (add_mem_box hp.2 hb))

omit [Fintype ι] [DecidableEq ι] in
/-- The powers of the shift by a lattice vector are the shifts by its multiples. -/
theorem funLeft_add_pow_apply (γ : ι → ℤ) (k : ℕ) (f : (ι → ℤ) → K) (n : ι → ℤ) :
    ((LinearMap.funLeft K₀ K (· + γ)) ^ k) f n = f (n + k • γ) := by
  induction k generalizing f with
  | zero => rw [pow_zero, Module.End.one_apply, zero_smul, add_zero]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, LinearMap.funLeft_apply, succ_nsmul, add_assoc]

end Spans

section Evaluation

variable {κ : Type*}

/-- The values of the polynomials in the variables `X_l` at the characters
`n ↦ v₀ ^ (ν l ⬝ (n - P))`, as functions on the lattice with values in `K`. -/
def charEval (K : Type*) [Field K] [Algebra K₀ K] (v₀ : K₀ˣ) (ν : κ → ι → ℤ) (P : ι → ℤ) :
    MvPolynomial κ K₀ →+* ((ι → ℤ) → K) :=
  RingHom.pi fun n => (algebraMap K₀ K).comp (MvPolynomial.eval fun l => qchar v₀ (ν l) (n - P))

omit [DecidableEq ι] in
/-- The value of a polynomial at the characters, at a lattice point. -/
theorem charEval_apply (v₀ : K₀ˣ) (ν : κ → ι → ℤ) (P : ι → ℤ) (c : MvPolynomial κ K₀)
    (n : ι → ℤ) :
    charEval K v₀ ν P c n =
      algebraMap K₀ K (MvPolynomial.eval (fun l => qchar v₀ (ν l) (n - P)) c) :=
  rfl

omit [DecidableEq ι] in
/-- The shift by `γ i`, for vectors with `ν k ⬝ γ l = D δ_(k l)`, of the value of a polynomial
at the characters is the value of the polynomial with the variable `X_i` multiplied by
`v₀ ^ D`. -/
theorem charEval_add [DecidableEq κ] (v₀ : K₀ˣ) (ν γ : κ → ι → ℤ) (P : ι → ℤ) (D : ℕ)
    (hdual : ∀ k l, ∑ i, ν k i * γ l i = if k = l then (D : ℤ) else 0) (i : κ)
    (c : MvPolynomial κ K₀) (n : ι → ℤ) :
    charEval K v₀ ν P c (n + γ i) =
      charEval K v₀ ν P (scaleVar ((v₀ ^ D : K₀ˣ) : K₀) i c) n := by
  rw [charEval_apply, charEval_apply, eval_scaleVar]
  congr 3
  funext j
  have h1 : n + γ i - P = n - P + γ i := by abel
  have h2 : qchar v₀ (ν j) (γ i) = if j = i then ((v₀ ^ D : K₀ˣ) : K₀) else 1 := by
    rw [qchar, hdual j i]
    split_ifs
    · rw [zpow_natCast]
    · rw [zpow_zero, Units.val_one]
  rw [h1, qchar_add_right, h2]
  split_ifs
  · rw [mul_comm]
  · rw [mul_one]

variable [Fintype κ]

/-- The family of coefficients of the combination of characters
`n ↦ v₀ ^ (s ⬝ n) q (v₀ ^ (ν l ⬝ (n - P)) : l)`, for a polynomial `q` in the variables `X_l`. -/
def charCoeff (v₀ : K₀ˣ) (ν : κ → ι → ℤ) (P s : ι → ℤ) (q : MvPolynomial κ K₀) :
    (ι → ℤ) →₀ K₀ :=
  ∑ α ∈ q.support, Finsupp.single ((fun i => ∑ l, (α l : ℤ) * ν l i) + s)
    (q.coeff α * qchar v₀ (fun i => ∑ l, (α l : ℤ) * ν l i) (-P))

omit [DecidableEq ι] in
/-- The combination of characters with the coefficients `charCoeff v₀ ν P s q`. -/
theorem charSum_charCoeff (v₀ : K₀ˣ) (ν : κ → ι → ℤ) (P s : ι → ℤ) (q : MvPolynomial κ K₀)
    (n : ι → ℤ) :
    charSum v₀ (charCoeff v₀ ν P s q) n =
      qchar v₀ s n * MvPolynomial.eval (fun l => qchar v₀ (ν l) (n - P)) q := by
  rw [charCoeff, charSum_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [charSum_single, prod_qchar_pow, qchar_add_left, sub_eq_add_neg, qchar_add_right]
  ring

omit [DecidableEq ι] in
/-- The exponent vectors of `charCoeff v₀ ν P s q` are non-negative when `s` dominates the
exponent vectors of the characters of the monomials of `q`. -/
theorem nonneg_of_mem_support_charCoeff (v₀ : K₀ˣ) (ν : κ → ι → ℤ) (P : ι → ℤ) {s : ι → ℤ}
    {q : MvPolynomial κ K₀} (hs : ∀ α ∈ q.support, ∀ i, |∑ l, (α l : ℤ) * ν l i| ≤ s i)
    {a : ι → ℤ} (ha : a ∈ (charCoeff v₀ ν P s q).support) : 0 ≤ a := by
  classical
  have h1 := Finsupp.support_finsetSum ha
  rw [Finset.mem_biUnion] at h1
  obtain ⟨α, hα, hα'⟩ := h1
  have h2 := Finset.mem_singleton.mp (Finsupp.support_single_subset hα')
  subst h2
  intro i
  have h3 := hs α hα i
  have h4 := neg_abs_le (∑ l, (α l : ℤ) * ν l i)
  simp only [Pi.zero_apply, Pi.add_apply]
  linarith

end Evaluation

/-- **Growth gives recursions along flats.**  Let `K` have finite dimension over `K₀`, let the
unit `v` of `K` be the image of a unit `v₀` of `K₀` of nonzero degree, for a degree function on
`K₀` that is additive on products and does not increase under sums, and let the spaces of shifts
of `F` grow at most like `(m + 1) ^ r`, with `r` the number of variables.  Then `F` has
recursions along the directions of the flats of the lattice. -/
theorem hasRelationsAlongFlats_of_hasGrowth [Module.Finite K₀ K] {v : Kˣ} {v₀ : K₀ˣ}
    (hv₀ : (v : K) = algebraMap K₀ K v₀) (deg : K₀ → ℤ)
    (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → deg (x * y) = deg x + deg y)
    (hadd : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → deg (x + y) ≤ max (deg x) (deg y))
    (hv : deg (v₀ : K₀) ≠ 0) {F : (ι → ℤ) → K} (hF : HasGrowth v (Fintype.card ι) F) :
    HasRelationsAlongFlats v₀ F := by
  classical
  intro W P u hu hu0
  obtain ⟨κ, _, _, G, k₀, γ, ν, D, hcard, hk₀, hD, hγu, hdual, hγW, hW⟩ :=
    exists_adapted_dual W u hu hu0
  obtain ⟨B₁, hB₁⟩ := exists_forall_mem_box ν
  obtain ⟨B₂, hB₂⟩ := exists_forall_mem_box γ
  have hνB : ∀ k, ν k ∈ box ι (B₁ + B₂ + 1) := fun k => box_mono (by omega) (hB₁ k)
  have hγB : ∀ k, γ k ∈ box ι (B₁ + B₂ + 1) := fun k => box_mono (by omega) (hB₂ k)
  obtain ⟨C₀, hC₀⟩ := hF
  -- the module structure: `X_l` acts as the multiplication by `v₀ ^ (ν l ⬝ (n - P))`
  let _ : Module (MvPolynomial κ K₀) ((ι → ℤ) → K) := Module.compHom _ (charEval K v₀ ν P)
  have hsmul : ∀ (c : MvPolynomial κ K₀) (f : (ι → ℤ) → K) (n : ι → ℤ),
      (c • f) n = charEval K v₀ ν P c n * f n := fun _ _ _ => rfl
  have htower : IsScalarTower K₀ (MvPolynomial κ K₀) ((ι → ℤ) → K) := ⟨fun a c f => by
    funext n
    rw [hsmul, Pi.smul_apply, hsmul, charEval_apply, charEval_apply, MvPolynomial.smul_eval,
      map_mul, Algebra.smul_def, mul_assoc]⟩
  -- the elimination theorem for the shifts by the `γ k`
  obtain ⟨p, hp, hp'⟩ := exists_polynomial_sum_smul_eq_zero (N := (ι → ℤ) → K) (v₀ ^ D)
    (fun n hn => by
      rw [← zpow_natCast, ← zpow_mul]
      exact zpow_ne_one_of_deg_ne_zero deg hmul v₀ hv _
        (mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') hn))
    (fun k => LinearMap.funLeft K₀ K (· + γ k))
    (fun k => LinearMap.funLeft_injective_of_surjective K₀ K _ fun n => ⟨n - γ k, by simp⟩)
    (fun i j x => by
      funext n
      rw [LinearMap.funLeft_apply, LinearMap.funLeft_apply, LinearMap.funLeft_apply,
        LinearMap.funLeft_apply, add_right_comm])
    (fun i c x => by
      funext n
      rw [LinearMap.funLeft_apply, hsmul, hsmul, LinearMap.funLeft_apply,
        charEval_add v₀ ν γ P D hdual])
    (fun m => baseSpan K₀ v ((B₁ + B₂ + 1) * m) F)
    (fun m m' h => baseSpan_mono v (Nat.mul_le_mul_left _ h) F)
    (fun m => finiteDimensional_baseSpan v _ F)
    (fun i m x hx => by
      have h1 : (MvPolynomial.X i : MvPolynomial κ K₀) • x =
          qchar v₀ (ν i) (-P) • LinearMap.mulLeft K₀ (qchar v (ν i)) x := by
        funext n
        rw [hsmul, charEval_apply, MvPolynomial.eval_X, Pi.smul_apply, LinearMap.mulLeft_apply,
          Pi.mul_apply, Algebra.smul_def, ← qchar_eq_algebraMap hv₀, ← qchar_eq_algebraMap hv₀,
          sub_eq_add_neg, qchar_add_right]
        ring
      rw [h1, Nat.mul_succ]
      exact Submodule.smul_mem _ _
        (map_mulLeft_qchar_baseSpan_le v (hνB i) F (Submodule.mem_map_of_mem hx)))
    (fun i m x hx => by
      rw [Nat.mul_succ]
      exact map_funLeft_add_baseSpan_le hv₀ (hγB i) F (Submodule.mem_map_of_mem hx))
    (finrank K₀ K * C₀ * (B₁ + B₂ + 1) ^ Fintype.card ι)
    (fun m => by
      calc finrank K₀ (baseSpan K₀ v ((B₁ + B₂ + 1) * m) F)
          ≤ finrank K₀ K * finrank K (shiftSpan v ((B₁ + B₂ + 1) * m) F) :=
            finrank_baseSpan_le v _ F
        _ ≤ finrank K₀ K * (C₀ * ((B₁ + B₂ + 1) * m + 1) ^ Fintype.card ι) :=
            Nat.mul_le_mul_left _ (hC₀ _)
        _ ≤ finrank K₀ K * (C₀ * ((B₁ + B₂ + 1) * (m + 1)) ^ Fintype.card ι) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
              rw [Nat.mul_succ]
              omega) _))
        _ = finrank K₀ K * C₀ * (B₁ + B₂ + 1) ^ Fintype.card ι * (m + 1) ^ Fintype.card κ := by
            rw [hcard, mul_pow]
            ring)
    G k₀ hk₀ F 0
    (by
      have h1 : shiftGen v F (0, 0) = F := by
        funext n
        rw [shiftGen, qchar_zero_left, one_mul, add_zero]
      have h2 := shiftGen_mem_baseSpan (K₀ := K₀) v F (zero_mem_box ((B₁ + B₂ + 1) * 0))
        (zero_mem_box ((B₁ + B₂ + 1) * 0))
      rwa [h1] at h2)
  -- the recursion, with polynomial coefficients
  have hrel : ∀ n : ι → ℤ, ∑ k ∈ Finset.range (p.natDegree + 1),
      charEval K v₀ ν P (p.coeff k) n * F (n + k • u) = 0 := by
    intro n
    have h0 := Polynomial.sum_over_range p
      (f := fun k c => c • ((LinearMap.funLeft K₀ K fun x => x + γ k₀) ^ k) F)
      fun k => zero_smul _ _
    rw [h0] at hp
    have h1 : (∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k • ((LinearMap.funLeft K₀ K fun x => x + γ k₀) ^ k) F) n = 0 := congrFun hp n
    rw [Finset.sum_apply] at h1
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h1
    rw [hsmul, funLeft_add_pow_apply, hγu]
  -- the characters: a common shift `s` of the exponent vectors makes them non-negative
  obtain ⟨s, hs⟩ : ∃ s : ι → ℤ, ∀ k, ∀ α ∈ (p.coeff k).support, ∀ i,
      |∑ l, (α l : ℤ) * ν l i| ≤ s i := by
    refine ⟨fun i => ∑ k ∈ Finset.range (p.natDegree + 1), ∑ α ∈ (p.coeff k).support,
      |∑ l, (α l : ℤ) * ν l i|, fun k α hα i => ?_⟩
    have hk : k ∈ Finset.range (p.natDegree + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      refine Polynomial.le_natDegree_of_ne_zero fun h0 => ?_
      rw [h0, MvPolynomial.support_zero] at hα
      exact Finset.notMem_empty _ hα
    have h1 : |∑ l, (α l : ℤ) * ν l i| ≤ ∑ α ∈ (p.coeff k).support, |∑ l, (α l : ℤ) * ν l i| :=
      Finset.single_le_sum (f := fun α : κ →₀ ℕ => |∑ l, (α l : ℤ) * ν l i|)
        (fun _ _ => abs_nonneg _) hα
    have h2 : ∑ α ∈ (p.coeff k).support, |∑ l, (α l : ℤ) * ν l i| ≤
        ∑ k ∈ Finset.range (p.natDegree + 1), ∑ α ∈ (p.coeff k).support,
          |∑ l, (α l : ℤ) * ν l i| :=
      Finset.single_le_sum (f := fun k => ∑ α ∈ (p.coeff k).support, |∑ l, (α l : ℤ) * ν l i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hk
    exact h1.trans h2
  -- the points of the flat: there the variables of `G` take the value `1`
  have hflat : ∀ n ∈ latticeFlat W P, ∀ q : MvPolynomial κ K₀,
      MvPolynomial.eval (fun l => qchar v₀ (ν l) (n - P)) q =
        MvPolynomial.eval (fun l : {l // l ∉ G} => qchar v₀ (ν l) (n - P))
          (specializeOff G q) := by
    intro n hn q
    refine (eval_specializeOff G _ (fun l hl => ?_) q).symm
    have h1 := (hW (n - P)).mp hn l hl
    rw [qchar, h1, zpow_zero, Units.val_one]
  -- the leading coefficient of the specialised recursion and its zeros
  have hlead : (p.map (specializeOff (K₀ := K₀) G).toRingHom).coeff
      (p.map (specializeOff (K₀ := K₀) G).toRingHom).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hp'
  have hcoeff : ∀ k, specializeOff G (p.coeff k) =
      (p.map (specializeOff (K₀ := K₀) G).toRingHom).coeff k := fun k =>
    (Polynomial.coeff_map _ _).symm
  obtain ⟨Z, hZ, hZ'⟩ := exists_finset_forall_eval_eq_zero_imp deg hmul hadd v₀ hv _ hlead
  refine ⟨(p.map (specializeOff (K₀ := K₀) G).toRingHom).natDegree, p.natDegree,
    fun k => charCoeff v₀ ν P s (p.coeff k),
    Z.image fun z => (fun i => ∑ l : {l // l ∉ G}, z.1 l * ν l i,
      z.2 + ∑ i, (∑ l : {l // l ∉ G}, z.1 l * ν l i) * P i), ?_, ?_,
    Polynomial.natDegree_map_le, ?_, ?_, ?_⟩
  · exact fun k a ha => nonneg_of_mem_support_charCoeff v₀ ν P (hs k) ha
  · intro n
    have h1 := hrel n
    have h2 : ∑ k ∈ Finset.range (p.natDegree + 1),
        algebraMap K₀ K (charSum v₀ (charCoeff v₀ ν P s (p.coeff k)) n) * F (n + k • u) =
          algebraMap K₀ K (qchar v₀ s n) * ∑ k ∈ Finset.range (p.natDegree + 1),
            charEval K v₀ ν P (p.coeff k) n * F (n + k • u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [charSum_charCoeff, map_mul, charEval_apply, mul_assoc]
    rw [h2, h1, mul_zero]
  · intro n hn k hk
    rw [charSum_charCoeff, hflat n hn, hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk,
      map_zero, mul_zero]
  · intro z hz
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨α, -, α', -, hne, hz1⟩ := hZ z' hz'
    obtain ⟨l₁, hl₁⟩ := DFunLike.ne_iff.mp hne
    refine ⟨fun i => (γ l₁ i : ℚ), hγW l₁ l₁.2, ?_⟩
    have h1 : ∑ i, (∑ l : {l // l ∉ G}, z'.1 l * ν l i) * γ l₁ i = z'.1 l₁ * D := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      have h2 : ∀ l : {l // l ∉ G}, ∑ i, z'.1 l * ν l i * γ l₁ i =
          z'.1 l * if l = l₁ then (D : ℤ) else 0 := by
        intro l
        simp only [mul_assoc]
        rw [← Finset.mul_sum, hdual]
        congr 1
        exact if_congr Subtype.ext_iff.symm rfl rfl
      rw [Finset.sum_congr rfl fun l _ => h2 l]
      simp
    have h3 : (∑ i, ((∑ l : {l // l ∉ G}, z'.1 l * ν l i : ℤ) : ℚ) * (γ l₁ i : ℚ)) =
        ((z'.1 l₁ * D : ℤ) : ℚ) := by
      rw [← h1]
      push_cast
      rfl
    rw [h3, hz1]
    have h4 : (α l₁ : ℤ) - (α' l₁ : ℤ) ≠ 0 := by
      intro h
      exact hl₁ (by omega)
    exact_mod_cast mul_ne_zero h4 (Nat.cast_ne_zero.mpr hD.ne')
  · intro n hn h0
    rw [charSum_charCoeff, hflat n hn, hcoeff] at h0
    obtain ⟨z', hz', hz2⟩ := hZ' (fun l => ∑ i, ν l i * (n - P) i)
      ((mul_eq_zero.mp h0).resolve_left (qchar_ne_zero v₀ s n))
    refine ⟨_, Finset.mem_image_of_mem _ hz', ?_⟩
    have key : ∑ l : {l // l ∉ G}, z'.1 l * ∑ i, ν l i * (n - P) i =
        ∑ i, (∑ l : {l // l ∉ G}, z'.1 l * ν l i) * n i -
          ∑ i, (∑ l : {l // l ∉ G}, z'.1 l * ν l i) * P i := by
      simp only [Finset.mul_sum, Finset.sum_mul, Pi.sub_apply]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [← hz2, key]
    ring

end QHolonomic.Orthant

end
