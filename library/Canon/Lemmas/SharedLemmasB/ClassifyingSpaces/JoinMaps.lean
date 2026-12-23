/-
Equivariant maps to Milnor's join from countable families of partial maps to the group.
-/
import Canon.Lemmas.Topology.NumerableBundle
import Canon.Lemmas.Topology.PrincipalBundleOfSlice
import Canon.Topology.UniversalPrincipalBundle

/-!
# Equivariant maps to Milnor's join

An action of a topological group `G` on a space `E` with countably many invariant functions `tₙ`,
not all zero at any point, and equivariant maps `rₙ` to `G` where `tₙ` does not vanish has an
equivariant map to Milnor's infinite join of `G`.  The orbit map of a contractible space with such
a map is a universal principal bundle.

## Main results

* `SharedLemmasB.exists_joinMap`: the equivariant map.
* `SharedLemmasB.isUniversalPrincipalBundle_of_joinMap`: the universal bundle.
-/

universe u v

open Set Function Topology MulAction

noncomputable section

namespace SharedLemmasB

variable {G : Type u} [Group G] [TopologicalSpace G] {E : Type v} [TopologicalSpace E]
  [MulAction G E]

/-- A countable cover by invariant open sets with equivariant maps to the group gives an
equivariant map to the infinite join. -/
theorem exists_joinMap (t : ℕ → E → ℝ) (r : ℕ → E → G) (ht : ∀ n, Continuous (t n))
    (h0 : ∀ n x, 0 ≤ t n x) (htg : ∀ n (g : G) x, t n (g • x) = t n x)
    (hr : ∀ n, ContinuousOn (r n) {x | t n x ≠ 0})
    (hrg : ∀ n (g : G) x, t n x ≠ 0 → r n (g • x) = g * r n x) (hpos : ∀ x, ∃ n, t n x ≠ 0) :
    ∃ f : C(E, MilnorJoin.Point G), ∀ (g : G) x, f (g • x) = g • f x := by
  classical
  let s : ℕ → E → ℝ := fun n x => min 1 (t n x)
  have hs : ∀ n, Continuous (s n) := fun n => continuous_const.min (ht n)
  have hs0 : ∀ n x, 0 ≤ s n x := fun n x => le_min zero_le_one (h0 n x)
  let q : ℕ → E → ℝ := fun n x => max 0 (s n x - n * ∑ i ∈ Finset.range n, s i x)
  have hq : ∀ n, Continuous (q n) := fun n => continuous_const.max ((hs n).sub
    (continuous_const.mul (continuous_finsetSum _ fun i _ => hs i)))
  have hq0 : ∀ n x, 0 ≤ q n x := fun n x => le_max_left _ _
  have hqt : ∀ n x, q n x ≠ 0 → t n x ≠ 0 := fun n x h hn => h (max_eq_left (by
    have : 0 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, s i x :=
      mul_nonneg n.cast_nonneg (Finset.sum_nonneg fun i _ => hs0 i x)
    simp only [s, hn] at this ⊢
    simpa using this))
  have hqpos : ∀ x, ∃ n, 0 < q n x := fun x => by
    refine ⟨Nat.find (hpos x), lt_max_of_lt_right ?_⟩
    rw [Finset.sum_eq_zero fun i hi => ?_, mul_zero, sub_zero]
    · exact lt_min one_pos ((h0 _ x).lt_of_ne' (Nat.find_spec (hpos x)))
    · simp only [s, not_not.1 (Nat.find_min (hpos x) (Finset.mem_range.1 hi))]
      exact min_eq_right zero_le_one
  have hlf : LocallyFinite fun n => support (q n) := fun x => by
    obtain ⟨k, hk⟩ := hpos x
    have hk' : 0 < s k x := lt_min one_pos ((h0 k x).lt_of_ne' hk)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / s k x)
    refine ⟨{y | s k x / 2 < s k y}, (isOpen_lt continuous_const (hs k)).mem_nhds
      (half_lt_self hk'), (finite_Iio (max N (k + 1))).subset ?_⟩
    rintro n ⟨y, hy, hy'⟩
    by_contra hn
    have hn : max N (k + 1) ≤ n := not_lt.1 hn
    refine hy (max_eq_left ?_)
    have h1 : s k y ≤ ∑ i ∈ Finset.range n, s i y :=
      Finset.single_le_sum (f := fun i => s i y) (fun i _ => hs0 i y)
        (Finset.mem_range.2 ((le_max_right N (k + 1)).trans hn))
    have h2 : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N (k + 1)).trans hn
    have h3 : s k x / 2 < s k y := hy'
    have h4 : 1 ≤ (n : ℝ) * s k y := by
      rw [div_lt_iff₀ hk'] at hN
      nlinarith
    have h5 : s n y ≤ 1 := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_left h1 n.cast_nonneg]
  have hfin : ∀ x, (support fun n => q n x).Finite := fun x => hlf.point_finite x
  have hS : ∀ x, 0 < ∑ᶠ n, q n x := fun x =>
    finsum_pos (fun n => hq0 n x) (hqpos x) (hfin x)
  have hSc : Continuous fun x => ∑ᶠ n, q n x := continuous_finsum hq hlf
  let f : E → MilnorJoin.Point G := fun x => MilnorJoin.Point.mk (fun n => q n x / ∑ᶠ n, q n x)
    (fun n => if q n x = 0 then 1 else r n x) (fun n => div_nonneg (hq0 n x) (hS x).le)
    ((hfin x).subset fun n hn h => hn (by simp [h]))
    (by simp_rw [div_eq_mul_inv]; rw [← finsum_mul, mul_inv_cancel₀ (hS x).ne'])
    fun n hn => if_pos ((div_eq_zero_iff.1 hn).resolve_right (hS x).ne')
  have hw : ∀ n x, (f x).weight n ≠ 0 → q n x ≠ 0 := fun n x h h' => h (by
    show q n x / _ = 0
    rw [h', zero_div])
  refine ⟨⟨f, MilnorJoin.continuous_iff.2 fun n => ⟨(hq n).div hSc fun x => (hS x).ne', ?_⟩⟩,
    fun g x => ?_⟩
  · exact ((hr n).mono fun x hx => hqt n x (hw n x hx)).congr fun x hx => if_neg (hw n x hx)
  · have hqg : ∀ n, q n (g • x) = q n x := fun n => by simp only [q, s, htg]
    ext n
    · show q n (g • x) / ∑ᶠ n, q n (g • x) = q n x / ∑ᶠ n, q n x
      simp only [hqg]
    · show (f (g • x)).coord n = (g • f x).coord n
      by_cases h : (f x).weight n = 0
      · rw [MilnorJoin.smul_coord, if_pos h]
        refine if_pos ?_
        rw [hqg]
        exact (div_eq_zero_iff.1 h).resolve_right (hS x).ne'
      · rw [MilnorJoin.smul_coord_of_ne h]
        show (if q n (g • x) = 0 then 1 else r n (g • x)) = g * if q n x = 0 then 1 else r n x
        rw [hqg, if_neg (hw n x h), if_neg (hw n x h), hrg n g x (hqt n x (hw n x h))]

/-- The orbit map of a contractible space with an equivariant map to the infinite join is a
universal principal bundle. -/
theorem isUniversalPrincipalBundle_of_joinMap [IsTopologicalGroup G] [ContinuousSMul G E]
    [ContractibleSpace E] (f : C(E, MilnorJoin.Point G)) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    IsUniversalPrincipalBundle G (Quotient.mk (orbitRel G E)) := by
  let t : ℕ → Quotient (orbitRel G E) → ℝ := fun i =>
    Quotient.lift (fun x => (f x).weight i) (by rintro x y ⟨g, rfl⟩; simp [hf])
  have ht : ∀ i, Continuous (t i) := fun i =>
    ((MilnorJoin.continuous_weight i).comp f.continuous).quotient_lift _
  obtain ⟨ρ, hρ⟩ := CountablePartition.exists_partitionOfUnity_isSubordinate (t := t) ht
    (fun i b => Quotient.inductionOn b fun x => (f x).weight_nonneg i)
    (fun b => Quotient.inductionOn b fun x => (f x).finite_support)
    (fun b => Quotient.inductionOn b fun x => (f x).sum_weight)
  have hc : ∀ (i : ℕ) (g : G), ∀ x ∈ {x | (f x).weight i ≠ 0},
      (f (g • x)).coord i = g * (f x).coord i := fun i g x hx => by
    rw [hf, MilnorJoin.smul_coord_of_ne hx]
  let e : ULift.{v} ℕ → Bundle.Trivialization G (Quotient.mk (orbitRel G E)) := fun i =>
    (IsPrincipalBundle.trivializationOfEquivariant (U := {x | (f x).weight i.down ≠ 0})
      ((MilnorJoin.isOpen_weight_ne_zero i.down).preimage f.continuous)
      (fun g x hx => by simpa [hf] using hx)
      ((MilnorJoin.continuousOn_coord i.down).comp f.continuous.continuousOn fun x hx => hx)
      (hc i.down)).transFiberHomeomorph (Homeomorph.inv G)
  refine ⟨⟨ULift ℕ, ρ.compEquiv Equiv.ulift, e, fun i => ⟨(hρ i.down).trans ?_, fun x hx g => ?_⟩⟩,
    fun g x h => MilnorJoin.eq_one_of_smul_eq (x := f x) (by rw [← hf, h]), fun x y => ?_,
    isQuotientMap_quotient_mk', inferInstance⟩
  · intro b
    induction b using Quotient.inductionOn with
    | _ x => exact fun hb => ⟨x, hb, rfl⟩
  · have hx' : (f x).weight i.down ≠ 0 := hx
    refine ⟨show (f (g • x)).weight i.down ≠ 0 by simpa [hf] using hx', ?_⟩
    change (Quotient.mk _ (g • x), ((f (g • x)).coord i.down)⁻¹) =
      (Quotient.mk _ x, ((f x).coord i.down)⁻¹ * g⁻¹)
    rw [hc _ g x hx', mul_inv_rev]
    exact Prod.ext (Quotient.sound (orbitRel_apply.2 ⟨g, rfl⟩)) rfl
  · rw [Quotient.eq, orbitRel_apply]
    exact ⟨fun ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩, fun ⟨g, h⟩ => ⟨g⁻¹, by
      rw [← h]; exact inv_smul_smul g x⟩⟩

end SharedLemmasB
