/-
The Turaev–Viro invariants of the 3-sphere at all odd levels and their growth rates.
-/
import Canon.Lemmas.TuraevViro.FoldedTetrahedron.SixJ
import Canon.Lemmas.TuraevViro.FoldedTetrahedron.Sphere
import Canon.Lemmas.TuraevViro.OddLevels
import Canon.TuraevViro.GrowthRate
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The 3-sphere at every odd level

On the folded tetrahedron the state sum is a triple sum, which the orthogonality of the symbols
reduces to `∑ [c + 1]² = η_r⁻²` over the even colours `c`.  So `TV_r(S³) = η_r² / 2` for every odd
`r ≥ 3`, which is of the order of `r⁻³`, and both growth rates of the sphere are `0`.

## Main results

* `TuraevViro.FoldedTetrahedron.invariantOdd_eq`: `TV_r(S³) = η_r² / 2`.
* `TuraevViro.FoldedTetrahedron.growthRates_eq_zero`: both rates of the sphere are `0`.
-/

open Filter QuantumGroup Finset
open scoped Real Topology ENNReal

noncomputable section

namespace TuraevViro.FoldedTetrahedron

/-- The colouring by the colours `2s` of `{0, 1}`, `2t` of `{2, 3}` and `c` of the other class. -/
def colouring (p : ℕ × ℕ × ℕ) : triangulation.Edge → ℕ :=
  fun e => ![2 * p.2.1, 2 * p.2.2, p.1] (edgeEquiv e)

/-- The triples `(c, s, t)` of the admissible colourings with even colours, `r = 2n + 1`. -/
def colourTriples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range n).biUnion fun d =>
    {2 * d} ×ˢ (range (min (2 * d) (2 * n - 1 - 2 * d) + 1) ×ˢ
      range (min (2 * d) (2 * n - 1 - 2 * d) + 1))

/-- Admissibility of `(2s, c, c)`. -/
theorem admissible_fold_iff (r s c : ℕ) :
    Admissible r (2 * s) c c ↔ s ≤ c ∧ c + s + 2 ≤ r := by
  unfold Admissible
  constructor
  · intro h
    omega
  · intro h
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ⟨s + c, by ring⟩, by omega⟩

/-- The admissible colourings with even colours are those of the triples. -/
theorem mem_colourings_iff {n : ℕ} (f : triangulation.Edge → ℕ) :
    (f ∈ triangulation.admissibleColourings (2 * n + 1) ∧ ∀ e, Even (f e)) ↔
      ∃ p ∈ colourTriples n, colouring p = f := by
  classical
  have hedge : ∀ e, e = edgeEquiv.symm (edgeEquiv e) := fun e => (edgeEquiv.symm_apply_apply e).symm
  have hsides : ∀ (g : triangulation.Edge → ℕ) (i : Fin 4),
      (({(triangulation.sideColours g ((), i)).1, (triangulation.sideColours g ((), i)).2.1,
        (triangulation.sideColours g ((), i)).2.2} : Multiset ℕ) =
      {g (edgeEquiv.symm (if i ≤ 1 then 1 else 0)), g (edgeEquiv.symm 2), g (edgeEquiv.symm 2)})
          := by
    intro g i
    have hc : ∀ (a b : Fin 4) (h : a ≠ b), triangulation.colour g () a b h =
        g (edgeEquiv.symm (edgeLabel ((), TetEdge.mk' a b h))) := by
      intro a b h
      rw [GluedTetrahedra.colour_eq]
      congr 1
      exact (edgeEquiv.symm_apply_apply _).symm
    have key : ∀ i : Fin 4,
        ({edgeLabel ((), TetEdge.mk' (i.succAbove 0) (i.succAbove 1) (succAbove_ne i (by decide))),
          edgeLabel ((), TetEdge.mk' (i.succAbove 0) (i.succAbove 2) (succAbove_ne i (by decide))),
          edgeLabel ((), TetEdge.mk' (i.succAbove 1) (i.succAbove 2) (succAbove_ne i (by
              decide)))} :
            Multiset (Fin 3)) = {(if i ≤ 1 then 1 else 0), 2, 2} := by decide
    have hmap := congrArg (Multiset.map fun l => g (edgeEquiv.symm l)) (key i)
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hmap ⊢
    simp only [GluedTetrahedra.sideColours, hc]
    exact hmap
  simp only [GluedTetrahedra.admissibleColourings, mem_filter, Fintype.mem_piFinset, mem_range]
  constructor
  · rintro ⟨⟨-, hadm⟩, heven⟩
    obtain ⟨s, hs⟩ := heven (edgeEquiv.symm 0)
    obtain ⟨t, ht⟩ := heven (edgeEquiv.symm 1)
    obtain ⟨d, hd⟩ := heven (edgeEquiv.symm 2)
    have h3 := hadm ((), 3)
    have h0 := hadm ((), 0)
    rw [admissible_congr (hsides f 3)] at h3
    rw [admissible_congr (hsides f 0)] at h0
    simp only [show ¬ (3 : Fin 4) ≤ 1 by decide, show (0 : Fin 4) ≤ 1 by decide, if_true,
      if_false, hs, ht, hd, ← two_mul] at h0 h3
    rw [admissible_fold_iff] at h0 h3
    refine ⟨(2 * d, s, t), ?_, ?_⟩
    · simp only [colourTriples, mem_biUnion, mem_product, mem_singleton, mem_range]
      exact ⟨d, by omega, rfl, by omega, by omega⟩
    · funext e
      rw [hedge e]
      generalize edgeEquiv e = i
      fin_cases i <;> simp [colouring, hs, ht, hd, ← two_mul]
  · rintro ⟨⟨c, s, t⟩, hp, rfl⟩
    simp only [colourTriples, mem_biUnion, mem_product, mem_singleton, mem_range] at hp
    obtain ⟨d, hd, rfl, hs, ht⟩ := hp
    refine ⟨⟨fun e => ?_, ?_⟩, fun e => ?_⟩
    · simp only [colouring]
      generalize edgeEquiv e = i
      fin_cases i <;> simp <;> omega
    · rintro ⟨⟨⟩, i⟩
      rw [admissible_congr (hsides _ i)]
      simp only [colouring, Equiv.apply_symm_apply]
      split_ifs
      · exact (admissible_fold_iff _ t (2 * d)).2 (by omega)
      · exact (admissible_fold_iff _ s (2 * d)).2 (by omega)
    · simp only [colouring]
      generalize edgeEquiv e = i
      fin_cases i <;> simp

/-- The colouring determines the triple. -/
theorem colouring_injective : Function.Injective colouring := by
  intro p q h
  have h0 := congrFun h (edgeEquiv.symm 0)
  have h1 := congrFun h (edgeEquiv.symm 1)
  have h2 := congrFun h (edgeEquiv.symm 2)
  simp [colouring] at h0 h1 h2
  exact Prod.ext h2 (Prod.ext h0 h1)

/-- A sum over the naturals below `2n` by parity. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ x ∈ range (2 * n), f x = ∑ d ∈ range n, (f (2 * d) + f (2 * d + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- `ζ_r² ∑ [c + 1]² = r` over the even colours `c ≤ r - 3`. -/
theorem zeta_sq_mul_sum_sq {r n : ℕ} (hn : r = 2 * n + 1) (hr3 : 3 ≤ r) :
    (turaevViroZeta r : ℂ) ^ 2 *
      ∑ d ∈ range n, balancedInt (turaevViroRoot r) (((2 * d : ℕ) : ℤ) + 1) ^ 2 = r := by
  set q : ℂ := (turaevViroRoot r : ℂ) with hq
  have hp : IsPrimitiveRoot q r := (isPrimitiveRoot_turaevViroRoot (by omega)).map_of_injective
    (f := Units.coeHom ℂ) Units.val_injective
  have hqn : q ^ r = 1 := hp.pow_eq_one
  have hterm : ∀ d ∈ range n, (turaevViroZeta r : ℂ) ^ 2 *
      balancedInt (turaevViroRoot r) (((2 * d : ℕ) : ℤ) + 1) ^ 2 =
        2 - (q ^ 2) ^ (2 * d + 1) - (q ^ 2) ^ (2 * (n - d - 1) + 2) := by
    intro d hd
    rw [mem_range] at hd
    have h := sub_zpow_turaevViroRoot_eq_I_mul r ((2 * d + 1 : ℕ) : ℤ)
    rw [← hq, zpow_natCast, zpow_neg, zpow_natCast] at h
    push_cast at h ⊢
    have hinv : (q ^ (2 * d + 1))⁻¹ = q ^ (2 * (n - d - 1) + 2) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_add, show 2 * d + 1 + (2 * (n - d - 1) + 2) = r by omega, hqn]
    rw [hinv] at h
    have hmul : q ^ (2 * d + 1) * q ^ (2 * (n - d - 1) + 2) = 1 := by
      rw [← pow_add, show 2 * d + 1 + (2 * (n - d - 1) + 2) = r by omega, hqn]
    rw [← pow_mul, ← pow_mul, pow_mul', pow_mul']
    linear_combination (q ^ (2 * d + 1) - q ^ (2 * (n - d - 1) + 2) +
        Complex.I * (turaevViroZeta r * balancedInt (turaevViroRoot r) (2 * (d : ℤ) + 1))) * h +
      (2 : ℂ) * hmul + ((turaevViroZeta r : ℂ) *
        balancedInt (turaevViroRoot r) (2 * (d : ℤ) + 1)) ^ 2 * Complex.I_sq
  have hgeom : ∑ x ∈ range r, (q ^ 2) ^ x = 0 :=
    (hp.pow_of_coprime 2 (Nat.coprime_two_left.2 ⟨n, hn⟩)).geom_sum_eq_zero (by omega)
  rw [hn, sum_range_succ', sum_range_two_mul, sum_add_distrib] at hgeom
  rw [mul_sum, sum_congr rfl hterm, sum_sub_distrib, sum_sub_distrib,
    show ∑ d ∈ range n, (q ^ 2) ^ (2 * (n - d - 1) + 2) =
      ∑ d ∈ range n, (q ^ 2) ^ (2 * d + 1 + 1) by
        rw [← sum_range_reflect]
        refine sum_congr rfl fun d hd => ?_
        rw [mem_range] at hd
        congr 1
        omega, sum_const, card_range, nsmul_eq_mul, hn]
  push_cast
  simp only [pow_zero] at hgeom
  linear_combination -hgeom

/-- The state sum of the folded tetrahedron at an odd level is `η_r⁻²`. -/
theorem stateSum_eq {n : ℕ} (hn : 1 ≤ n) :
    (turaevViroZeta (2 * n + 1) : ℂ) ^ 2 *
      (∑ c ∈ (triangulation.admissibleColourings (2 * n + 1)).filter fun c => ∀ e, Even (c e),
        (∏ e : triangulation.Edge, (-1 : ℂ) ^ c e *
            QuantumGroup.qInt (turaevViroRoot (2 * n + 1)) (c e + 1)) *
          ∏ t : triangulation.Tet, turaevViroSixJSymbol (2 * n + 1)
            (triangulation.colour c t 0 1 (by decide)) (triangulation.colour c t 0 2 (by decide))
            (triangulation.colour c t 1 2 (by decide)) (triangulation.colour c t 2 3 (by decide))
            (triangulation.colour c t 1 3 (by decide))
            (triangulation.colour c t 0 3 (by decide))) = ((2 * n + 1 : ℕ) : ℂ) := by
  have hset : (triangulation.admissibleColourings (2 * n + 1)).filter (fun c => ∀ e, Even (c e)) =
      (colourTriples n).image colouring := by
    classical
    ext f
    rw [mem_filter, mem_image]
    exact mem_colourings_iff f
  rw [← zeta_sq_mul_sum_sq rfl (by omega), hset, sum_image colouring_injective.injOn,
    colourTriples, sum_biUnion]
  · congr 1
    refine sum_congr rfl fun d hd => ?_
    rw [mem_range] at hd
    rw [sum_product, sum_singleton, sum_product]
    have hr : Odd (2 * n + 1) := odd_two_mul_add_one n
    set m := min (2 * d) (2 * n - 1 - 2 * d) with hm
    have hm' : m = min (2 * d) (2 * n + 1 - 2 - 2 * d) := by omega
    set b : ℤ → ℂ := balancedInt (turaevViroRoot (2 * n + 1)) with hb
    calc _ = ∑ s ∈ range (m + 1), b (2 * (s : ℤ) + 1) * b (((2 * d : ℕ) : ℤ) + 1) *
          ∑ t ∈ range (m + 1), b (2 * (t : ℤ) + 1) *
            turaevViroSixJSymbol (2 * n + 1) (2 * s) (2 * d) (2 * d) (2 * t) (2 * d) (2 * d) := by
          refine sum_congr rfl fun s _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun t _ => ?_
          have htet : ∀ g : triangulation.Tet → ℂ, ∏ x : triangulation.Tet, g x = g () :=
            fun g => Fintype.prod_unique (ι := Unit) g
          rw [htet, ← Equiv.prod_comp edgeEquiv.symm, Fin.prod_univ_three]
          have hcol : ∀ i, colouring (2 * d, s, t) (edgeEquiv.symm i) = ![2 * s, 2 * t, 2 * d] i :=
            fun i => by simp [colouring]
          simp only [hcol, hb, balancedInt_eq_qInt]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [show triangulation.colour (colouring (2 * d, s, t)) () 0 1 (by decide) = 2 * s from
              rfl,
            show triangulation.colour (colouring (2 * d, s, t)) () 0 2 (by decide) = 2 * d from rfl,
            show triangulation.colour (colouring (2 * d, s, t)) () 1 2 (by decide) = 2 * d from rfl,
            show triangulation.colour (colouring (2 * d, s, t)) () 2 3 (by decide) = 2 * t from rfl,
            show triangulation.colour (colouring (2 * d, s, t)) () 1 3 (by decide) = 2 * d from rfl,
            show triangulation.colour (colouring (2 * d, s, t)) () 0 3 (by decide) = 2 * d from rfl]
          simp only [pow_mul, neg_one_sq, one_pow, one_mul]
          push_cast
          ring
      _ = _ := by
          rw [sum_eq_single 0 (fun s hs h0 => by
              rw [mem_range] at hs
              rw [hb, hm', sum_balancedInt_mul_sixJ hr (by omega) (by omega) ⟨d, two_mul d⟩ (by
                  omega),
                if_neg h0, mul_zero]) (by simp)]
          rw [hb, hm', sum_balancedInt_mul_sixJ hr (by omega) (by omega) ⟨d, two_mul d⟩ (by omega),
            if_pos rfl, Nat.cast_zero, mul_zero, zero_add, balancedInt_one, one_mul, sq]
  · intro d _ d' _ hdd
    simp only [Function.onFun, disjoint_left, mem_product, mem_singleton]
    intro p hp hp'
    exact hdd (by omega)

/-- **The 3-sphere.** `TV_r(S³) = η_r² / 2` for every odd `r ≥ 3`, `η_r = 2 sin(2π/r) / √r`. -/
theorem invariantOdd_eq {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) :
    triangulation.invariantOdd r =
      ((2 * Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ) ^ 2 / 2 := by
  obtain ⟨n, rfl⟩ := hr
  have hcomp : triangulation.numClosedComponents = 1 := by
    have := Manifold.connectedSpace_sphere 3
    exact natCard_components_avoiding_empty (Set.eq_empty_iff_forall_notMem.2
      fun x ⟨t, p, a, ha, _⟩ => ha.elim)
  have hsum := stateSum_eq (n := n) (by omega)
  have hr0 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsq : ((Real.sqrt ((2 * n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 = ((2 * n + 1 : ℕ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hs0 : ((Real.sqrt ((2 * n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  rw [GluedTetrahedra.invariantOdd, finrank_singularHomology_two_sphere, hcomp, card_vertex]
  rw [show ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = -1 by norm_num, zpow_neg_one]
  rw [show (2 * Real.sin (2 * π / ((2 * n + 1 : ℕ) : ℝ))) = turaevViroZeta (2 * n + 1) from rfl,
    Complex.ofReal_div]
  rw [← hsq] at hsum
  have hz := turaevViroZeta_ne_zero (r := 2 * n + 1) (by omega)
  rw [eq_div_of_mul_eq (pow_ne_zero 2 hz) ((mul_comm _ _).trans hsum),
    show (2 * 2 : ℕ) = 4 from rfl, div_pow, div_pow]
  field_simp

/-- **The growth rates of the 3-sphere are `0`.** -/
theorem growthRates_eq_zero :
    triangulation.upperGrowthRate = 0 ∧ triangulation.lowerGrowthRate = 0 := by
  have := OddLevels.neBot
  set l : Filter ℕ := atTop ⊓ 𝓟 {r : ℕ | Odd r}
  set η : ℕ → ℝ := fun r => 2 * Real.sin (2 * π / r) / Real.sqrt r with hη
  have hev : ∀ᶠ r in l, 4 ≤ r ∧ Odd r := OddLevels.eventually_iff.2 ⟨4, fun r h h' => ⟨h, h'⟩⟩
  have hbound : ∀ r : ℕ, 4 ≤ r → (4 / (r : ℝ) ^ 2) ≤ η r ∧ η r ≤ 2 := by
    intro r hr
    have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
    have h1 : 0 ≤ 2 * π / r := by positivity
    have h2 : 2 * π / r ≤ π / 2 := by
      rw [div_le_div_iff₀ (by linarith) two_pos]
      nlinarith [Real.pi_pos]
    have h3 := Real.mul_le_sin h1 h2
    rw [show 2 / π * (2 * π / (r : ℝ)) = 4 / r by field_simp; ring] at h3
    have h4 : Real.sqrt r ≤ r := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have h5 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.2 (by linarith)
    constructor
    · calc 4 / (r : ℝ) ^ 2 ≤ 2 * (4 / r) / r := by
            rw [mul_div_assoc', div_div, ← sq]
            gcongr
            norm_num
        _ ≤ _ := by
            have : 0 < Real.sqrt r := by linarith
            show _ ≤ 2 * Real.sin (2 * π / r) / Real.sqrt r
            gcongr
            exact mul_nonneg two_pos.le ((by positivity : (0:ℝ) ≤ 4 / r).trans h3)
    · rw [hη, div_le_iff₀ (by linarith)]
      nlinarith [Real.sin_le_one (2 * π / r)]
  have hlog : Tendsto (fun r : ℕ => 2 * π / r * Real.log (η r ^ 2 / 2)) l (𝓝 0) := by
    have hup : Tendsto (fun r : ℕ => 2 * π / r * Real.log 2) l (𝓝 0) := by
      simpa using ((tendsto_const_div_atTop_nhds_zero_nat (2 * π)).mul_const
        (Real.log 2)).mono_left (inf_le_left : l ≤ atTop)
    have hlow : Tendsto (fun r : ℕ => 2 * π / r * Real.log 8 - 8 * π * (Real.log r / r)) l (𝓝 0)
        := by
      have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
      simpa using (((tendsto_const_div_atTop_nhds_zero_nat (2 * π)).mul_const (Real.log 8)).sub
        (h.const_mul (8 * π))).mono_left (inf_le_left : l ≤ atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [hev] with r hr
      obtain ⟨hl, -⟩ := hbound r hr.1
      have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      have h8 : 8 / (r : ℝ) ^ 4 ≤ η r ^ 2 / 2 := by
        have := pow_le_pow_left₀ (by positivity) hl 2
        rw [show (4 / (r : ℝ) ^ 2) ^ 2 = 2 * (8 / (r : ℝ) ^ 4) by field_simp; ring] at this
        linarith
      calc 2 * π / r * Real.log 8 - 8 * π * (Real.log r / r)
          = 2 * π / r * Real.log (8 / (r : ℝ) ^ 4) := by
            rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]
            push_cast
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h8) (by positivity)
    · filter_upwards [hev] with r hr
      obtain ⟨hl, hu⟩ := hbound r hr.1
      have hpos : 0 < η r := lt_of_lt_of_le
        (by have : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
            positivity) hl
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by nlinarith))
        (by positivity)
  have ht : Tendsto (levelRate triangulation.invariantOdd) l (𝓝 ((0 : ℝ) : EReal)) := by
    refine (EReal.tendsto_coe.2 hlog).congr' (hev.mono fun r hr => ?_)
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hpos : 0 < η r ^ 2 / 2 := by
      have : 0 < η r := lt_of_lt_of_le (by positivity) (hbound r hr.1).1
      positivity
    have he : ‖triangulation.invariantOdd r‖ₑ = ENNReal.ofReal (η r ^ 2 / 2) := by
      rw [invariantOdd_eq hr.2 (by omega), ← ofReal_norm]
      congr 1
      rw [norm_div, norm_pow, Complex.norm_real, RCLike.norm_ofNat, Real.norm_eq_abs, sq_abs]
    rw [levelRate, he, ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul]
  exact ⟨ht.limsup_eq, ht.liminf_eq⟩

end TuraevViro.FoldedTetrahedron
