import Canon.Lemmas.QuiverSeries.RationalForm.Framing
import Canon.Lemmas.QuiverSeries.RationalForm.Closure
import Canon.Lemmas.QuiverSeries.RibbonSkein.WebClosure

/-!
# Coordinates of plats in the basis of negative webs

A state of three cables is given by the place of the downward cable and, for every colour `j`,
coefficients `c j i` of the negative webs. The file defines what the crossings do to coordinates
and the closure, and proves that the closure of a word is a sequence in quiver form: the
normalised coordinates `c j i * (q²; q²)_i * (q²; q²)_(j - i) / (q²; q²)_j ^ 2` stay a family in
quiver form.
-/

open Finset QuiverSeries

namespace QuiverSeries.RibbonSkein

variable {K : Type*} [Field K]

/-- What the crossing of the two upward cables does to the indices of the webs. -/
def swapCoord (q : K) (c : ℕ → ℕ → K) (j h : ℕ) : K := q ^ (2 * (h * (j - h))) * c j (j - h)

/-- The rewriting of positive webs in negative ones, on coordinates. -/
noncomputable def expandCoord (q : K) (c : ℕ → ℕ → K) (j h : ℕ) : K :=
  ∑ u ∈ range (j - h + 1), crossCoeff q (h + u) (h + u) u * c j (h + u)

variable (q a : K)

/-- The positive crossing of the upward cables, on coordinates. -/
noncomputable def mulPosCoord (c : ℕ → ℕ → K) : ℕ → ℕ → K := expandCoord q (swapCoord q c)

/-- The negative crossing of the upward cables, on coordinates. -/
noncomputable def mulNegCoord (c : ℕ → ℕ → K) : ℕ → ℕ → K := swapCoord q⁻¹ (expandCoord q⁻¹ c)

/-- The positive double crossing with the downward cable, on coordinates. -/
noncomputable def turnPosCoord (c : ℕ → ℕ → K) (j i : ℕ) : K :=
  (twistFactor q a i / twistFactor q a j) ^ 2 * expandCoord q⁻¹ c j i

/-- The negative double crossing with the downward cable, on coordinates. -/
noncomputable def turnNegCoord (c : ℕ → ℕ → K) : ℕ → ℕ → K :=
  expandCoord q fun j i => (twistFactor q a j / twistFactor q a i) ^ 2 * c j i

/-- A crossing of the first two (`s = false`) or the last two (`s = true`) of three cables, on
the place of the downward cable and the coordinates. -/
noncomputable def coordStep (s sgn : Bool) :
    Fin 3 × (ℕ → ℕ → K) → Fin 3 × (ℕ → ℕ → K)
  | (2, c) => match s, sgn with
    | false, true => (2, mulPosCoord q c)
    | false, false => (2, mulNegCoord q c)
    | true, true => (1, c)
    | true, false => (1, turnNegCoord q a c)
  | (1, c) => match s, sgn with
    | false, true => (0, c)
    | false, false => (0, mulPosCoord q (turnNegCoord q a (mulNegCoord q c)))
    | true, true => (2, turnPosCoord q a c)
    | true, false => (2, c)
  | (0, c) => match s, sgn with
    | false, true => (1, mulPosCoord q (turnPosCoord q a (mulNegCoord q c)))
    | false, false => (1, c)
    | true, true => (0, mulPosCoord q c)
    | true, false => (0, mulNegCoord q c)

/-- The coordinates of two cups. -/
def cupsCoord (j i : ℕ) : K := if i = 0 then twistFactor q a j else 0

/-- The state of a word on four strands with a passive first strand, the last letter first. -/
noncomputable def wordCoord (W : List (Fin 3 × Bool)) : Fin 3 × (ℕ → ℕ → K) :=
  W.foldr (fun l s => coordStep q a (decide (l.1 ≠ 1)) l.2 s) (1, cupsCoord q a)

/-- The value of the closure of coordinates. -/
def closeCoord (c : ℕ → ℕ → K) (j : ℕ) : K :=
  ∑ i ∈ range (j + 1), c j i * (symTrace q a i (j - i) / (twistFactor q a j * twistFactor q a i))

/-- The normalised coordinates. -/
noncomputable def coordFamily (c : ℕ → ℕ → K) (g : Fin 2 → ℕ) : K :=
  c (g 0 + g 1) (g 0) * (qPochhammerSelf (q ^ 2) (g 0) * qPochhammerSelf (q ^ 2) (g 1) /
    qPochhammerSelf (q ^ 2) (g 0 + g 1) ^ 2)

variable {q a}
variable (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
include hq hq0 ha

omit hq0 ha in
/-- The square of `q` is no root of unity. -/
theorem sq_pow_ne_one_of (n : ℕ) (hn : 0 < n) : (q ^ 2) ^ n ≠ 1 := by
  rw [← pow_mul]; exact hq _ (by omega)

omit hq hq0 ha in
/-- The product of the first factors in the coefficient of a crossing. -/
theorem prod_one_sub_zpow (i u : ℕ) (hu : u ≤ i) :
    (∏ l ∈ range u, (1 - q ^ (2 * ((i : ℤ) - l)))) * qPochhammerSelf (q ^ 2) (i - u) =
      qPochhammerSelf (q ^ 2) i := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h : qPochhammerSelf (q ^ 2) (i - u) =
        qPochhammerSelf (q ^ 2) (i - (u + 1)) * (1 - q ^ (2 * ((i : ℤ) - u))) := by
      conv_lhs => rw [show i - u = i - (u + 1) + 1 by omega, qPochhammerSelf_succ']
      congr 2
      rw [show (2 : ℤ) * ((i : ℤ) - u) = ((2 * (i - (u + 1) + 1) : ℕ) : ℤ) by omega, zpow_natCast,
        pow_mul]
    rw [Finset.prod_range_succ, ← ih (by omega), h]
    ring

omit ha in
/-- The coefficient of a crossing of two equal cables, from the coefficient of a Pochhammer
symbol. -/
theorem crossCoeff_self_eq {i u : ℕ} (hu : u ≤ i) :
    crossCoeff q i i u = q ^ ((u : ℤ) * u - 2 * ((i : ℤ) * u)) *
      (qPochhammerSelf (q ^ 2) i / qPochhammerSelf (q ^ 2) (i - u)) *
        pochCoeff (q ^ 2) i u := by
  have hne := qPochhammerSelf_ne_zero (sq_pow_ne_one_of hq)
  have he : ∀ u : ℕ, 2 * u.choose 2 + u = u * u := fun u => by
    induction u with
    | zero => rfl
    | succ u ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith
  rw [crossCoeff, if_pos hu, pochCoeff, if_pos hu, ← prod_one_sub_zpow i u hu,
    show 2 * (u : ℤ) * u - u - i * u - i * u =
      (u : ℤ) * u - 2 * ((i : ℤ) * u) + ((2 * u.choose 2 : ℕ) : ℤ) by
      have := congrArg (Nat.cast : ℕ → ℤ) (he u)
      push_cast at this ⊢
      linarith [mul_comm (i : ℤ) u],
    zpow_add₀ hq0, zpow_natCast, pow_mul]
  have := hne (i - u); have := hne u
  field_simp

omit hq ha in
/-- Inverting the parameter of `(q²; q²)_n`. -/
theorem qPochhammerSelf_inv_sq (n : ℕ) :
    qPochhammerSelf (q⁻¹ ^ 2) n =
      (-1) ^ n * (q⁻¹) ^ (n * (n + 1)) * qPochhammerSelf (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammerSelf_succ', qPochhammerSelf_succ', ih,
      show (1 : K) - (q⁻¹ ^ 2) ^ (n + 1) = -(q⁻¹ ^ 2) ^ (n + 1) * (1 - (q ^ 2) ^ (n + 1)) by
        rw [mul_sub, mul_one, neg_mul, ← mul_pow, ← mul_pow, inv_mul_cancel₀ hq0, one_pow,
          one_pow]
        ring,
      ← pow_mul, show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring, pow_add]
    ring

omit ha in
/-- The coefficient with the inverse parameter. -/
theorem crossCoeff_inv_self {i u : ℕ} (hu : u ≤ i) :
    crossCoeff q⁻¹ i i u = (-1) ^ u * q ^ ((u : ℤ) - u * u) * crossCoeff q i i u := by
  have hp' : ∀ n, 0 < n → q⁻¹ ^ n ≠ 1 := fun n hn h => hq n hn (by
    rwa [inv_pow, inv_eq_one] at h)
  have hne := qPochhammerSelf_ne_zero (sq_pow_ne_one_of hq)
  have hi := prod_one_sub_zpow (q := q) i u hu
  have hi' := prod_one_sub_zpow (q := q⁻¹) i u hu
  simp only [crossCoeff, if_pos hu]
  rw [(eq_div_iff (hne _)).2 hi, (eq_div_iff (qPochhammerSelf_ne_zero
    (sq_pow_ne_one_of hp') _)).2 hi']
  simp only [qPochhammerSelf_inv_sq hq0]
  obtain ⟨k, rfl⟩ : ∃ k, i = u + k := ⟨i - u, by omega⟩
  rw [Nat.add_sub_cancel_left]
  set e : ℕ → ℤ := fun n => -((n : ℤ) * (n + 1))
  have hs : ∀ n : ℕ, (-1 : K) ^ n * q⁻¹ ^ (n * (n + 1)) = (-1) ^ n * q ^ e n := fun n => by
    simp only [e, zpow_neg, inv_pow, ← zpow_natCast q]
    push_cast
    rfl
  set s : ℕ → K := fun n => (-1) ^ n * q ^ e n
  have hsq : s (u + k) * s (u + k) / (s u * s k * s k) =
      (-1) ^ u * q ^ (e (u + k) + e (u + k) - e u - e k - e k) := by
    have h1 : ((-1 : K) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    simp only [s, zpow_sub₀ hq0, zpow_add₀ hq0, pow_add]
    field_simp
  set A := qPochhammerSelf (q ^ 2) (u + k)
  set B := qPochhammerSelf (q ^ 2) u
  set D := qPochhammerSelf (q ^ 2) k
  set E := (2 : ℤ) * u * u - u - (u + k : ℕ) * u - (u + k : ℕ) * u
  simp only [hs]
  calc (-1) ^ u * q⁻¹ ^ E * (s (u + k) * A / (s k * D)) * (s (u + k) * A / (s u * B * (s k * D)))
      = (-1) ^ u * q⁻¹ ^ E * (s (u + k) * s (u + k) / (s u * s k * s k)) *
          (A / D * (A / (B * D))) := by ring
    _ = _ := by
      rw [hsq]
      have hexp : q⁻¹ ^ E * q ^ (e (u + k) + e (u + k) - e u - e k - e k) =
          q ^ ((u : ℤ) - u * u) * q ^ E := by
        rw [inv_zpow', ← zpow_add₀ hq0, ← zpow_add₀ hq0]
        congr 1
        simp only [e, E]
        push_cast
        ring
      linear_combination ((-1 : K) ^ u * (-1) ^ u * (A / D * (A / (B * D)))) * hexp

omit hq hq0 ha in
/-- A family with the two classes exchanged. -/
theorem isQuiverFamily_swap {F : (Fin 2 → ℕ) → K} (hF : IsQuiverFamily q a F) :
    IsQuiverFamily q a fun g : Fin 2 → ℕ => F ![g 1, g 0] := by
  obtain ⟨m, w, μ, hμ, h⟩ := hF
  refine ⟨m, fun i => Fin.rev (w i), μ, hμ, fun g => ?_⟩
  simp only [h]
  refine Finset.sum_congr (Finset.ext fun d => ?_) fun _ _ => rfl
  have key : ∀ t, classSum (fun i => Fin.rev (w i)) d t = classSum w d (Fin.rev t) := fun t =>
    Finset.sum_congr (Finset.filter_congr fun i _ => Fin.rev_eq_iff) fun _ _ => rfl
  simp only [mem_classFiber, funext_iff, Fin.forall_fin_two, key, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact ⟨fun e => ⟨e.2, e.1⟩, fun e => ⟨e.2, e.1⟩⟩

omit hq in
/-- Exchanging the classes keeps quiver form. -/
theorem isQuiverFamily_swapCoord {c : ℕ → ℕ → K} (hc : IsQuiverFamily q a (coordFamily q c))
    (ε : ℤ) : IsQuiverFamily q a (coordFamily q (swapCoord (q ^ ε) c)) := by
  have hμ : IsQuadMonomial q a fun g : Fin 2 → ℕ => q ^ (ε * (2 * ((g 0 : ℤ) * g 1))) := by
    refine .mk .zero .zero (E := fun g => 2 * ((ε * (g 0 : ℤ)) * (g 1 : ℤ)))
      (IsQuadExp.twoMul ((IsLinForm.coord 0).const_mul ε) (IsLinForm.coord 1)) fun g => ?_
    simp only [zpow_zero, one_mul]
    congr 1
    ring
  convert (isQuiverFamily_swap hc).monomial_mul hq0 ha hμ using 1
  funext g
  simp only [coordFamily, swapCoord, Nat.add_sub_cancel_left, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_comm (g 1) (g 0), mul_comm (qPochhammerSelf (q ^ 2) (g 1))]
  rw [← zpow_natCast (q ^ ε), ← zpow_mul]
  push_cast
  ring

/-- The change of basis, with a further monomial, keeps quiver form. -/
theorem isQuiverFamily_expand {c c' : ℕ → ℕ → K} (hc : IsQuiverFamily q a (coordFamily q c))
    {ν : (Option (Fin 2) → ℕ) → K} (hν : IsQuadMonomial q a ν)
    (h : ∀ j h, h ≤ j → c' j h = ∑ u ∈ range (j - h + 1),
      ν (fun o => o.elim u ![h, j - h - u]) * crossCoeff q (h + u) (h + u) u * c j (h + u)) :
    IsQuiverFamily q a (coordFamily q c') := by
  have hne := qPochhammerSelf_ne_zero (sq_pow_ne_one_of hq)
  have hμ : IsQuadMonomial q a fun g : Option (Fin 2) → ℕ =>
      ν g * q ^ (-((g none : ℤ) * g none) - 2 * ((g (some 0) : ℤ) * g none)) := by
    refine hν.mul hq0 ha (.mk (q := q) (a := a) .zero .zero
      ((IsQuadExp.sq (IsLinForm.coord none)).neg.sub
        (IsQuadExp.twoMul (IsLinForm.coord (some 0)) (IsLinForm.coord none))) fun g => ?_)
    simp
  convert ((((hc.split hq hq0 ha 0).monomial_mul hq0 ha hμ).mul_qPochhammer hq hq0 ha none
    (IsLinForm.coord (some 1)) 0 0 2).push (mergeInto (1 : Fin 2))) using 1
  funext g
  rw [sum_classFiber_mergeInto]
  simp only [coordFamily]
  rw [h _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := mem_range.1 hu
  have hm : moveOut (1 : Fin 2) g u = fun o => o.elim u ![g 0, g 1 - u] := funext fun o => by
    rcases o with _ | s
    · rfl
    · fin_cases s <;> simp [moveOut]
  have h0 : classSum (mergeInto 0) (moveOut 1 g u) (0 : Fin 2) = g 0 + u := by
    simp [classSum_mergeInto, moveOut]
  have h1 : classSum (mergeInto 0) (moveOut 1 g u) (1 : Fin 2) = g 1 - u := by
    simp [classSum_mergeInto, moveOut]
  rw [h0, h1, hm]
  simp only [Option.elim_none, Option.elim_some, Matrix.cons_val_zero, Matrix.cons_val_one,
    show g 0 + u + (g 1 - u) = g 0 + g 1 by omega, zpow_zero, one_mul]
  have hP : qPochhammerSelf (q ^ 2) (g 1) = qPochhammerSelf (q ^ 2) (g 1 - u) *
      Ring.qPochhammer (q ^ ((2 : ℤ) + 2 * ((g 1 - u : ℕ) : ℤ))) (q ^ 2) u := by
    conv_lhs => rw [show g 1 = g 1 - u + u by omega, qPochhammerSelf_add]
    rw [show (2 : ℤ) + 2 * ((g 1 - u : ℕ) : ℤ) = ((2 * (g 1 - u + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_mul]
  have hexp : (-((u : ℤ) * u) - 2 * ((g 0 : ℤ) * u)) =
      (u : ℤ) * u - 2 * (((g 0 + u : ℕ) : ℤ) * u) := by push_cast; ring
  rw [crossCoeff_self_eq hq hq0 (Nat.le_add_left u _), Nat.add_sub_cancel, hexp, hP,
    show u + g 0 = g 0 + u by omega]
  have := hne (g 0); have := hne (g 0 + g 1); have := hne (g 1 - u)
  field_simp

/-- The change from positive to negative webs keeps quiver form. -/
theorem isQuiverFamily_expandCoord {c : ℕ → ℕ → K} (hc : IsQuiverFamily q a (coordFamily q c)) :
    IsQuiverFamily q a (coordFamily q (expandCoord q c)) :=
  isQuiverFamily_expand hq hq0 ha hc .one fun j h _ => by simp [expandCoord]

/-- The change from negative to positive webs keeps quiver form. -/
theorem isQuiverFamily_expandCoord_inv {c : ℕ → ℕ → K}
    (hc : IsQuiverFamily q a (coordFamily q c)) :
    IsQuiverFamily q a (coordFamily q (expandCoord q⁻¹ c)) := by
  refine isQuiverFamily_expand hq hq0 ha hc (ν := fun g : Option (Fin 2) → ℕ =>
      (-1) ^ (g none : ℤ) * q ^ ((g none : ℤ) - g none * g none))
    (.mk (IsLinForm.coord none) .zero
      ((IsQuadExp.lin (IsLinForm.coord none)).sub (IsQuadExp.sq (IsLinForm.coord none)))
      fun g => by simp) fun j h _ => ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [crossCoeff_inv_self hq hq0 (Nat.le_add_left u h)]
  simp

omit ha hq hq0 in
/-- Twist factors are monomials. -/
theorem twistFactor_eq_zpow (n : ℕ) :
    twistFactor q a n = a ^ (n : ℤ) * q ^ ((n : ℤ) * n - n) := by
  rw [twistFactor, zpow_natCast,
    show (n : ℤ) * n - n = ((n * (n - 1) : ℕ) : ℤ) by
      rcases n with _ | n <;> simp; ring, zpow_natCast]

omit hq in
/-- A squared ratio of twist factors keeps quiver form. -/
theorem isQuiverFamily_twistRatio {c : ℕ → ℕ → K} (hc : IsQuiverFamily q a (coordFamily q c))
    (ε : ℤ) : IsQuiverFamily q a (coordFamily q fun j i =>
      ((twistFactor q a j / twistFactor q a i) ^ 2) ^ ε * c j i) := by
  have hk : IsLinForm fun g : Fin 2 → ℕ => (g 1 : ℤ) := IsLinForm.coord 1
  have hεk : IsLinForm fun g : Fin 2 → ℕ => ε * (g 1 : ℤ) := hk.const_mul ε
  have hμ : IsQuadMonomial q a fun g : Fin 2 → ℕ =>
      ((twistFactor q a (g 0 + g 1) / twistFactor q a (g 0)) ^ 2) ^ ε := by
    refine .mk .zero (hεk.const_mul 2) (((IsQuadExp.twoMul hεk hk).add
      (IsQuadExp.twoMul (hεk.const_mul 2) (IsLinForm.coord 0))).sub
        (IsQuadExp.lin (hεk.const_mul 2))) fun g => ?_
    have hr : twistFactor q a (g 0 + g 1) / twistFactor q a (g 0) = a ^ (g 1 : ℤ) *
        q ^ ((g 1 : ℤ) * g 1 + 2 * (g 1 : ℤ) * g 0 - g 1) := by
      rw [twistFactor_eq_zpow, twistFactor_eq_zpow,
        div_eq_iff (mul_ne_zero (zpow_ne_zero _ ha) (zpow_ne_zero _ hq0)), mul_mul_mul_comm,
        ← zpow_add₀ ha, ← zpow_add₀ hq0]
      push_cast
      ring_nf
    rw [hr, zpow_zero, one_mul, mul_pow, ← zpow_natCast (a ^ (g 1 : ℤ)),
      ← zpow_natCast (q ^ _), ← zpow_mul, ← zpow_mul, mul_zpow, ← zpow_mul, ← zpow_mul]
    push_cast
    ring_nf
  convert hc.monomial_mul hq0 ha hμ using 1
  funext g
  simp only [coordFamily]
  ring

/-- The coordinates of the cups are in quiver form. -/
theorem isQuiverFamily_cupsCoord : IsQuiverFamily q a (coordFamily q (cupsCoord q a)) := by
  have hn : IsLinForm fun g : Fin 2 → ℕ => (g 0 : ℤ) + g 1 :=
    (IsLinForm.coord 0).add (IsLinForm.coord 1)
  have hμ : IsQuadMonomial q a fun g : Fin 2 → ℕ => twistFactor q a (g 0 + g 1) :=
    .mk .zero hn ((IsQuadExp.sq hn).sub (.lin hn)) fun g => by
      rw [twistFactor_eq_zpow]; push_cast; simp
  convert (isQuiverFamily_trivial (q := q) (a := a)).monomial_mul hq0 ha hμ using 1
  funext g
  simp only [coordFamily, cupsCoord, tangleFamily]
  have := qPochhammerSelf_ne_zero (sq_pow_ne_one_of hq) (g 1)
  by_cases h : g 0 = 0
  · simp only [h, zero_add, qPochhammerSelf_zero', if_true]
    field_simp
  · simp [h]

/-- A crossing keeps quiver form. -/
theorem isQuiverFamily_coordStep (s sgn : Bool) {p : Fin 3 × (ℕ → ℕ → K)}
    (hc : IsQuiverFamily q a (coordFamily q p.2)) :
    IsQuiverFamily q a (coordFamily q (coordStep q a s sgn p).2) := by
  have hpos : ∀ {c}, IsQuiverFamily q a (coordFamily q c) →
      IsQuiverFamily q a (coordFamily q (mulPosCoord q c)) := fun {c} h => by
    have := isQuiverFamily_expandCoord hq hq0 ha (isQuiverFamily_swapCoord hq0 ha h 1)
    rwa [zpow_one] at this
  have hneg : ∀ {c}, IsQuiverFamily q a (coordFamily q c) →
      IsQuiverFamily q a (coordFamily q (mulNegCoord q c)) := fun {c} h => by
    have := isQuiverFamily_swapCoord hq0 ha (isQuiverFamily_expandCoord_inv hq hq0 ha h) (-1)
    rwa [zpow_neg_one] at this
  have htp : ∀ {c}, IsQuiverFamily q a (coordFamily q c) →
      IsQuiverFamily q a (coordFamily q (turnPosCoord q a c)) := fun {c} h => by
    convert isQuiverFamily_twistRatio hq0 ha (isQuiverFamily_expandCoord_inv hq hq0 ha h) (-1)
      using 4 with j i
    rw [turnPosCoord, zpow_neg_one, ← inv_pow, inv_div]
  have htn : ∀ {c}, IsQuiverFamily q a (coordFamily q c) →
      IsQuiverFamily q a (coordFamily q (turnNegCoord q a c)) := fun {c} h => by
    have := isQuiverFamily_expandCoord hq hq0 ha (isQuiverFamily_twistRatio hq0 ha h 1)
    simp only [zpow_one] at this
    exact this
  obtain ⟨p, c⟩ := p
  fin_cases p <;> cases s <;> cases sgn <;>
    simp only [coordStep] <;>
    first
      | exact hc
      | exact hpos hc
      | exact hneg hc
      | exact htp hc
      | exact htn hc
      | exact hpos (htp (hneg hc))
      | exact hpos (htn (hneg hc))

/-- The coordinates of a word are in quiver form. -/
theorem isQuiverFamily_wordCoord (W : List (Fin 3 × Bool)) :
    IsQuiverFamily q a (coordFamily q (wordCoord q a W).2) := by
  induction W with
  | nil => exact isQuiverFamily_cupsCoord hq hq0 ha
  | cons l W ih => exact isQuiverFamily_coordStep hq hq0 ha _ _ ih

omit ha in
/-- The closure factor as a Pochhammer symbol. -/
theorem symTrace_mul_qPochhammerSelf (i k : ℕ) (ha : a ≠ 0) :
    symTrace q a i k * qPochhammerSelf (q ^ 2) (i + k) =
      (q * a⁻¹) ^ k * Ring.qPochhammer (a ^ 2 * q ^ (2 * i)) (q ^ 2) k *
        qPochhammerSelf (q ^ 2) i := by
  induction k with
  | zero => simp [symTrace, Ring.qPochhammer]
  | succ k ih =>
    have hstep : stepTrace q a (i + k) * (1 - (q ^ 2) ^ (i + k + 1)) =
        q * a⁻¹ * (1 - a ^ 2 * q ^ (2 * i) * (q ^ 2) ^ k) := by
      have hd : q ^ (i + k + 1) - (q ^ (i + k + 1))⁻¹ ≠ 0 := fun hd => by
        have hx := sub_eq_zero.1 hd
        field_simp at hx
        exact hq (2 * (i + k + 1)) (by omega) (by rw [pow_mul]; linear_combination hx)
      rw [stepTrace, div_mul_eq_mul_div, div_eq_iff hd]
      have : q ^ (i + k) ≠ 0 := pow_ne_zero _ hq0
      simp only [pow_succ, pow_add, mul_comm 2 i, pow_mul]
      field_simp
      ring
    rw [symTrace, Finset.prod_range_succ, ← symTrace, ← Nat.add_assoc, qPochhammerSelf_succ',
      show Ring.qPochhammer (a ^ 2 * q ^ (2 * i)) (q ^ 2) (k + 1) =
        Ring.qPochhammer (a ^ 2 * q ^ (2 * i)) (q ^ 2) k * (1 - a ^ 2 * q ^ (2 * i) * (q ^ 2) ^ k)
        from Finset.prod_range_succ _ _]
    calc symTrace q a i k * stepTrace q a (i + k) *
          (qPochhammerSelf (q ^ 2) (i + k) * (1 - (q ^ 2) ^ (i + k + 1)))
        = (symTrace q a i k * qPochhammerSelf (q ^ 2) (i + k)) *
            (stepTrace q a (i + k) * (1 - (q ^ 2) ^ (i + k + 1))) := by ring
      _ = _ := by rw [ih, hstep]; ring

/-- **The closure of coordinates in quiver form is a sequence in quiver form.** -/
theorem isQuiverSeq_closeCoord {c : ℕ → ℕ → K} (hc : IsQuiverFamily q a (coordFamily q c)) :
    IsQuiverSeq q a (closeCoord q a c) := by
  have hne := qPochhammerSelf_ne_zero (sq_pow_ne_one_of hq)
  have hi : IsLinForm fun g : Fin 2 → ℕ => (g 0 : ℤ) := IsLinForm.coord 0
  have hk : IsLinForm fun g : Fin 2 → ℕ => (g 1 : ℤ) := IsLinForm.coord 1
  have hμ : IsQuadMonomial q a fun g : Fin 2 → ℕ =>
      (q * a⁻¹) ^ (g 1) / (twistFactor q a (g 0 + g 1) * twistFactor q a (g 0)) := by
    refine .mk .zero (((hk.neg).sub (hi.add hk)).sub hi)
      ((((IsQuadExp.lin hk).sub (IsQuadExp.sq (hi.add hk))).add (IsQuadExp.lin (hi.add hk))).sub
        ((IsQuadExp.sq hi).sub (IsQuadExp.lin hi))) fun g => ?_
    simp only [zpow_zero, one_mul, twistFactor_eq_zpow, zpow_sub₀ ha, zpow_sub₀ hq0,
      zpow_add₀ hq0, zpow_add₀ ha, zpow_neg, zpow_natCast, mul_pow, inv_pow, Nat.cast_add]
    field_simp
  have h := (((hc.monomial_mul hq0 ha hμ).mul_qPochhammer hq hq0 ha 1 hi 0 2 0).mul_qPochhammer
    hq hq0 ha 0 hk 0 0 2).collapse
  convert h using 1
  funext j
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by have := mem_range.1 hi; omega⟩
  simp only [coordFamily, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel_left,
    zpow_zero, one_mul]
  have hP : qPochhammerSelf (q ^ 2) (i + k) = qPochhammerSelf (q ^ 2) k *
      Ring.qPochhammer (q ^ ((2 : ℤ) + 2 * (k : ℤ))) (q ^ 2) i := by
    rw [add_comm i k, qPochhammerSelf_add,
      show (2 : ℤ) + 2 * (k : ℤ) = ((2 * (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_mul]
  have hT := symTrace_mul_qPochhammerSelf hq hq0 i k ha
  rw [show (0 : ℤ) + 2 * (i : ℤ) = ((2 * i : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [show symTrace q a i k = (q * a⁻¹) ^ k * Ring.qPochhammer (a ^ 2 * q ^ (2 * i)) (q ^ 2) k *
      qPochhammerSelf (q ^ 2) i / qPochhammerSelf (q ^ 2) (i + k) from
    (eq_div_iff (hne _)).2 hT]
  have h1 := hne i; have h2 := hne k; have h3 := hne (i + k)
  rw [hP] at h3 ⊢
  have h4 := right_ne_zero_of_mul h3
  simp only [zpow_ofNat]
  field_simp

/-- **The value of a plat word is a sequence in quiver form.** -/
theorem isQuiverSeq_wordCoord (W : List (Fin 3 × Bool)) :
    IsQuiverSeq q a (closeCoord q a (wordCoord q a W).2) :=
  isQuiverSeq_closeCoord hq hq0 ha (isQuiverFamily_wordCoord hq hq0 ha W)

end QuiverSeries.RibbonSkein
