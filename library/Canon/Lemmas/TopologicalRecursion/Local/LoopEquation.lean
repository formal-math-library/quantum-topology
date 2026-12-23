/-
The topological recursion at one ramification point is the local loop equation.
-/
import Canon.Lemmas.TopologicalRecursion.Local.LoopSum
import Canon.Lemmas.TopologicalRecursion.LoopEquation

/-!
# The topological recursion at one ramification point

Let a curve have the single ramification point `a`, with a square root frame in which the Taylor
coefficients of `dy` are those of the series `R`, and suppose that the differentials of the
functionals moved by `R` have the expansions of the moved modes.  If the numbers `F` solve the
loop equations of `R` then the invariants of the curve at test functions are their sums against
the moved functionals.  This is the theorem of Eynard on invariants of spectral curves with one
ramification point.

## Main results

* `TopologicalRecursion.Local.IsLocalFrame.testInvariant_eq_candidate`: the theorem.
-/

noncomputable section

namespace TopologicalRecursion.Local

open Filter
open scoped Topology

variable {dx dy σ : ℂ → ℂ} {a κ lam : ℂ} {ρ τ : ℂ → ℂ} {r : ℕ → ℂ} {F : ℕ → Multiset ℕ → ℂ}

theorem exists_pow_mul_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) {P : ι → ℂ → ℂ} {M : ℕ}
    (h : ∀ i ∈ s, ∃ q, AnalyticAt ℂ q 0 ∧ ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ^ M * P i ζ = q ζ) :
    ∃ q, AnalyticAt ℂ q 0 ∧ ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ^ M * (∑ i ∈ s, c i * P i ζ) = q ζ := by
  choose! q hq hqe using h
  refine ⟨fun ζ => ∑ i ∈ s, c i * q i ζ,
    Finset.analyticAt_fun_sum _ fun i hi => analyticAt_const.fun_mul (hq i hi), ?_⟩
  filter_upwards [(eventually_all_finset s).2 hqe] with ζ hζ
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [← hζ i hi]; ring

/-- The pole of a field. -/
theorem exists_pow_mul_field (r : ℕ → ℂ) (F : ℕ → Multiset ℕ → ℂ) (N Λ m : ℕ) {n : ℕ}
    (K : Fin n → ℕ) (J : Finset (Fin n)) :
    ∃ q, AnalyticAt ℂ q 0 ∧
      ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ^ (2 * N) * field r F N Λ m K J ζ = q ζ := by
  obtain ⟨q₁, h₁, e₁⟩ := exists_pow_mul_sum (M := 2 * N) (Finset.range N)
    (fun b => F m (b ::ₘ labels K J)) (P := fun b => modePoly r Λ b) fun b hb =>
      analyticAt_pow_mul_modePoly r Λ (by have := Finset.mem_range.1 hb; omega)
  obtain ⟨q₂, h₂, e₂⟩ := exists_pow_mul_sum (M := 2 * N) J (fun i => (-1 : ℂ) ^ K i)
    (P := fun i => modePoly r Λ (-1 - K i)) fun i _ =>
      analyticAt_pow_mul_modePoly r Λ (by omega)
  refine ⟨fun ζ => q₁ ζ + (if m = 0 ∧ J.card = 1 then 1 else 0) * q₂ ζ,
    h₁.fun_add (analyticAt_const.fun_mul h₂), ?_⟩
  filter_upwards [e₁, e₂] with ζ a b
  rw [← a, ← b, field]
  split_ifs <;> ring

namespace IsLocalFrame

theorem isExpanded_pull_movedTest (hm : HasModes r τ) {b L Λ : ℕ} (hL : L + 2 * b + 2 ≤ 2 * Λ) :
    IsExpanded L (pull τ fun p => movedTest r τ b (pointTest p)) (modePoly r Λ b) :=
  ⟨hm.even b L Λ hL, hm.odd b⟩

variable (hF : IsLocalFrame dx dy σ a ρ τ κ)
include hF

theorem eventually_pull_coord (u : ℂ → ℂ) :
    ∀ᶠ z in 𝓝 a, pull τ u (ρ z) * deriv ρ z = u z := by
  filter_upwards [hF.inv_coord, hF.tendsto_coord.eventually hF.eventually_deriv_mul] with z h1 h2
  rw [h1] at h2
  rw [pull, h1, mul_assoc, mul_comm (deriv τ (ρ z)), h2, mul_one]

/-- The differential of a moved functional is meromorphic at the ramification point. -/
theorem meromorphicAt_movedTest (hm : HasModes r τ) (b : ℕ) :
    MeromorphicAt (fun z => movedTest r τ b (pointTest z)) a := by
  obtain ⟨o, ho, hoe⟩ := hm.odd b
  obtain ⟨h, hh, hhe⟩ := hm.even b 0 (b + 1) (by omega)
  set f : ℂ → ℂ := fun ζ => modePoly r (b + 1) b ζ + h ζ + o ζ / 2 with hf
  have hfm : MeromorphicAt f 0 :=
    ((MeromorphicAt.fun_sum fun m _ => (MeromorphicAt.const _ 0).fun_mul
      ((MeromorphicAt.id 0).fun_zpow _)).fun_add hh.meromorphicAt).fun_add
        (ho.fun_div analyticAt_const two_ne_zero).meromorphicAt
  have hcomp : MeromorphicAt (fun z => f (ρ z) * deriv ρ z) a :=
    (MeromorphicAt.comp_analyticAt (g := ρ) (f := f) (by rwa [hF.coord_self])
      hF.analyticAt_coord).fun_mul hF.analyticAt_coord.deriv.meromorphicAt
  refine hcomp.congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hF.eventually_pull_coord fun z => movedTest r τ b (pointTest z)),
    hF.tendsto_coord_ne.eventually hoe, hF.tendsto_coord_ne.eventually hhe] with z h1 h2 h3
  rw [← h1]
  congr 1
  simp only [evenPart, pow_zero, one_mul] at h3
  simp only [hf]
  rw [← h2, ← h3]
  ring

/-- The differential of a test function is expanded. -/
theorem isExpanded_pull_deriv (hr : IsUnitarySeries r) {e : ℂ → ℂ} (he : AnalyticAt ℂ e a)
    {L Λ : ℕ} (hL : L ≤ 2 * Λ) :
    IsExpanded L (pull τ (deriv e)) fun ζ => ∑ d ∈ Finset.range Λ,
      (-1) ^ d * movedTest r τ d e * modePoly r Λ (-1 - d) ζ := by
  refine ⟨hF.isApprox_evenPart_pull_deriv hr he hL,
    fun ζ => pull τ (deriv e) ζ - pull τ (deriv e) (-ζ), ?_, Eventually.of_forall fun ζ => rfl⟩
  have hp : AnalyticAt ℂ (pull τ (deriv e)) 0 :=
    (AnalyticAt.fun_comp (by rw [hF.inv_zero]; exact he.deriv) hF.analyticAt_inv).fun_mul
      hF.analyticAt_inv.deriv
  exact hp.fun_sub (AnalyticAt.fun_comp (by rwa [neg_zero]) analyticAt_id.neg)

/-- The bidifferential at conjugate points has the constant term `r 1`. -/
theorem vanishesAt_bidifferential (hm : HasModes r τ) (hr0 : r 0 = 1) :
    VanishesAt (fun ζ => deriv τ ζ * deriv τ (-ζ) / (τ ζ - τ (-ζ)) ^ 2 -
      (1 / (4 * ζ ^ 2) + r 1)) 0 := by
  obtain ⟨A, hW, hg⟩ := hF.vanishesAt_diagonal
  suffices hA : A = r 1 by rwa [← hA]
  obtain ⟨h, hh, hhe⟩ := hm.even 0 1 2 (by norm_num)
  set g0 : ℂ → ℂ := fun ζ => deriv τ 0 * deriv τ ζ / (τ ζ - a) ^ 2 with hg0
  have hu : pull τ (fun p => movedTest r τ 0 (pointTest p)) =ᶠ[𝓝[≠] 0] g0 := by
    filter_upwards [hF.tendsto_inv_ne self_mem_nhdsWithin] with ζ (hζ : τ ζ ≠ a)
    have hd : taylorCoeff 0 1 (pointTest (τ ζ) ∘ τ) = ((τ ζ - a) ^ 2)⁻¹ * deriv τ 0 := by
      have h1 : AnalyticAt ℂ (pointTest (τ ζ)) (τ 0) := by
        rw [hF.inv_zero]
        exact analyticAt_pointTest hζ
      rw [taylorCoeff, iteratedDeriv_one, deriv_comp 0 h1.differentiableAt
        hF.analyticAt_inv.differentiableAt, deriv_pointTest, hF.inv_zero]
      simp
    simp [pull, movedTest, modeTest, modeNum, hr0, hg0, hd]
    ring
  have hneg : VanishesAt (fun ζ => g0 (-ζ) - (1 / ζ ^ 2 + A)) 0 := by
    obtain ⟨t, ht, ht0, hte⟩ := hg
    refine ⟨fun ζ => t (-ζ), AnalyticAt.fun_comp (by rwa [neg_zero]) analyticAt_id.neg,
      by simpa using ht0, ?_⟩
    filter_upwards [tendsto_neg_nhdsNE.eventually hte] with ζ hζ
    simpa [hg0] using hζ
  have hrest : VanishesAt (fun ζ => ζ ^ 1 * h ζ) 0 :=
    ⟨_, (analyticAt_id.pow 1).fun_mul hh, by simp, EventuallyEq.rfl⟩
  refine (sub_eq_zero.1 (eq_zero_of_vanishesAt_const (a := (0 : ℂ))
    (((((hg.add hneg).const_mul (1 / 2)).add (hrest.const_mul (-1)))).congr ?_))).symm
  filter_upwards [hhe, hu, tendsto_neg_nhdsNE.eventually hu] with ζ h1 h2 h3
  simp only [evenPart, h2, h3] at h1
  simp only [modePoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hr0] at h1
  norm_num [modeNum, zpow_neg, zpow_ofNat] at h1
  field_simp at h1 ⊢
  linear_combination h1

/-- **A pointed invariant is a field.** -/
theorem isExpanded_pointed (hr : IsUnitarySeries r) (hm : HasModes r τ)
    (hS : IsLoopSolution r F) {Ω : ℕ → (m : ℕ) → (Fin m → ℂ → ℂ) → ℂ} {m c : ℕ}
    {E : Fin c → ℂ → ℂ} (hE : ∀ i, AnalyticAt ℂ (E i) a)
    (hval : ¬(m = 0 ∧ c = 1) → ∀ z, z ≠ a →
      Ω m (c + 1) (Fin.cons (pointTest z) E) = candidate r τ lam F m (Fin.cons (pointTest z) E))
    {N Λ : ℕ} (hN : 3 * m + c + 1 ≤ N) (hΛ : 2 * N < Λ) :
    IsExpanded (2 * N + 1) (pull τ fun z => pointed Ω m z E) fun ζ =>
      lam ^ (2 * m + c - 1) * ∑ K ∈ Fintype.piFinset fun _ : Fin c => Finset.range Λ,
        (∏ i, movedTest r τ (K i) (E i)) * field r F N Λ m K Finset.univ ζ := by
  classical
  by_cases hc : m = 0 ∧ c = 1
  · obtain ⟨rfl, rfl⟩ := hc
    have h := hF.isExpanded_pull_deriv hr (hE 0) (L := 2 * N + 1) (Λ := Λ) (by omega)
    have hev : (fun ζ => lam ^ (2 * 0 + 1 - 1) * ∑ K ∈ Fintype.piFinset fun _ : Fin 1 =>
          Finset.range Λ, (∏ i, movedTest r τ (K i) (E i)) * field r F N Λ 0 K Finset.univ ζ) =
        fun ζ => ∑ d ∈ Finset.range Λ,
          (-1) ^ d * movedTest r τ d (E 0) * modePoly r Λ (-1 - d) ζ := by
      funext ζ
      rw [show 2 * 0 + 1 - 1 = 0 from rfl, pow_zero, one_mul]
      refine Finset.sum_bij' (fun K _ => K 0) (fun d _ => fun _ => d) ?_ ?_ ?_ ?_ ?_
      · exact fun K hK => Fintype.mem_piFinset.1 hK 0
      · exact fun d hd => Fintype.mem_piFinset.2 fun _ => hd
      · exact fun K _ => funext fun i => by rw [Fin.fin_one_eq_zero i]
      · exact fun d _ => rfl
      · intro K _
        have hF0 : ∀ b : ℕ, F 0 (b ::ₘ labels K Finset.univ) = 0 := fun b =>
          hS.unstable _ (by simp [labels])
        rw [field, Finset.sum_eq_zero fun b _ => by rw [hF0, zero_mul]]
        simp
        ring
    rw [hev]
    exact h.congr (Eventually.of_forall fun ζ => by simp [pull, pointed])
  · set S : ℕ → ℂ := fun b => lam ^ (2 * m + c - 1) *
      ∑ K ∈ Fintype.piFinset fun _ : Fin c => Finset.range Λ,
        (∏ i, movedTest r τ (K i) (E i)) * F m (b ::ₘ labels K Finset.univ) with hSdef
    have h := IsExpanded.sum (Finset.range N) fun b hb =>
      (isExpanded_pull_movedTest hm (b := b) (L := 2 * N + 1) (Λ := Λ)
        (by have := Finset.mem_range.1 hb; omega)).const_mul (S b)
    have hev : (fun ζ => lam ^ (2 * m + c - 1) * ∑ K ∈ Fintype.piFinset fun _ : Fin c =>
          Finset.range Λ, (∏ i, movedTest r τ (K i) (E i)) * field r F N Λ m K Finset.univ ζ) =
        fun ζ => ∑ b ∈ Finset.range N, S b * modePoly r Λ b ζ := by
      funext ζ
      simp only [field, Finset.card_univ, Fintype.card_fin, if_neg hc, add_zero, hSdef,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun K _ => by ring
    rw [hev]
    refine h.congr ?_
    filter_upwards [hF.tendsto_inv_ne self_mem_nhdsWithin] with ζ (hζ : τ ζ ≠ a)
    simp only [pull, pointed, if_neg hc]
    rw [hval hc _ hζ, hS.candidate_cons lam (N := N) (Λ := Λ) _ _ hN (by omega), Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by simp only [hSdef]; ring

/-- **The term of lower genus.** -/
theorem vanishesAt_lowerGenus (hm : HasModes r τ) (hr0 : r 0 = 1) (hS : IsLoopSolution r F)
    {Ω : ℕ → (m : ℕ) → (Fin m → ℂ → ℂ) → ℂ} {g n : ℕ} {E : Fin n → ℂ → ℂ}
    (hval : ¬(g = 0 ∧ n = 0) → ∀ z w, z ≠ a → w ≠ a →
      Ω g (n + 2) (Fin.cons (pointTest z) (Fin.cons (pointTest w) E)) =
        candidate r τ lam F g (Fin.cons (pointTest z) (Fin.cons (pointTest w) E)))
    {N Λ : ℕ} (hN : 3 * g + n + 2 ≤ N) (hΛ : 2 * N < Λ) :
    VanishesAt (fun ζ =>
      deriv τ ζ * deriv τ (-ζ) * pointed Ω g (τ ζ) (Fin.cons (pointTest (τ (-ζ))) E) -
      lam ^ (2 * g + n) * ∑ K ∈ Fintype.piFinset fun _ : Fin n => Finset.range Λ,
        (∏ i, movedTest r τ (K i) (E i)) *
          ((∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, F g (a ::ₘ b ::ₘ labels K Finset.univ) *
              (modePoly r Λ a ζ * modePoly r Λ b ζ)) +
            if g = 0 ∧ n = 0 then 1 / (4 * ζ ^ 2) + r 1 else 0)) 0 := by
  classical
  by_cases hc : g = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := hc
    refine (hF.vanishesAt_bidifferential hm hr0).congr ?_
    refine Eventually.of_forall fun ζ => ?_
    have hF0 : ∀ (K : Fin 0 → ℕ) (a b : ℕ), F 0 (a ::ₘ b ::ₘ labels K Finset.univ) = 0 :=
      fun K a b => hS.unstable _ (by simp [labels])
    simp only [hF0, zero_mul, Finset.sum_const_zero, zero_add]
    simp [pointed, deriv_pointTest, sub_sq_comm (τ ζ), div_eq_mul_inv]
  · set S : ℕ × ℕ → ℂ := fun p => lam ^ (2 * g + n) *
      ∑ K ∈ Fintype.piFinset fun _ : Fin n => Finset.range Λ,
        (∏ i, movedTest r τ (K i) (E i)) * F g (p.1 ::ₘ p.2 ::ₘ labels K Finset.univ) with hSdef
    have h := IsExpanded.vanishesAt_sum_mul (Finset.range N ×ˢ Finset.range N) S Prod.swap
      (fun p hp => Finset.mem_product.2 (Finset.mem_product.1 hp).symm) (fun p _ => Prod.swap_swap p)
      (fun p _ => by simp only [hSdef, Prod.fst_swap, Prod.snd_swap, Multiset.cons_swap p.1])
      (F := fun p => pull τ fun z => movedTest r τ p.1 (pointTest z))
      (G := fun p => modePoly r Λ p.1) (L := 2 * N + 1) (M := 2 * N)
      (fun p hp => isExpanded_pull_movedTest hm
        (by have := Finset.mem_range.1 (Finset.mem_product.1 hp).1; omega))
      (Nat.lt_succ_self _) (fun p hp => analyticAt_pow_mul_modePoly r Λ
        (by have := Finset.mem_range.1 (Finset.mem_product.1 hp).1; omega))
    refine h.congr ?_
    filter_upwards [hF.tendsto_inv_ne self_mem_nhdsWithin,
      (hF.tendsto_inv_ne.comp tendsto_neg_nhdsNE) self_mem_nhdsWithin]
      with ζ (hζ : τ ζ ≠ a) (hζ' : τ (-ζ) ≠ a)
    rw [pointed, if_neg (by omega), hval hc _ _ hζ hζ', candidate,
      hS.sum_piFinset_eq g (fun i d => movedTest r τ d ((Fin.cons (pointTest (τ ζ))
          (Fin.cons (pointTest (τ (-ζ))) E) : Fin (n + 1 + 1) → ℂ → ℂ) i))
        (box := Fin.cons (Finset.range N) (Fin.cons (Finset.range N) fun _ => Finset.range Λ)) ?_,
      show 2 * g + (n + 1 + 1) - 2 = 2 * g + n by omega, sum_piFinset_cons]
    swap
    · intro i
      refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i <;>
        simp only [Fin.cons_zero, Fin.cons_succ] <;> exact Finset.range_mono (by omega)
    simp only [sum_piFinset_cons, labels_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      if_neg hc, add_zero, Finset.sum_product, Prod.swap, pull, hSdef, Finset.mul_sum,
      Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun K _ => by ring
    · rw [Finset.sum_comm]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun K _ => by
        rw [Multiset.cons_swap b a]
        ring

/-- **The splittings.** -/
theorem vanishesAt_splittings (hr : IsUnitarySeries r) (hm : HasModes r τ)
    (hS : IsLoopSolution r F) {Ω : ℕ → (m : ℕ) → (Fin m → ℂ → ℂ) → ℂ} {g n : ℕ}
    {E : Fin n → ℂ → ℂ} (hE : ∀ i, AnalyticAt ℂ (E i) a)
    (hval : ∀ m c, 2 ≤ 2 * m + c → 2 * m + c < 2 * g + n → ∀ E' : Fin (c + 1) → ℂ → ℂ,
      (∀ i, AnalyticAt ℂ (E' i) a) → Ω m (c + 1) E' = candidate r τ lam F m E')
    {N Λ : ℕ} (hN : 3 * g + n + 1 ≤ N) (hΛ : 2 * N < Λ) :
    VanishesAt (fun ζ =>
      (deriv τ ζ * deriv τ (-ζ) * ∑ m ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
        if (m = 0 ∧ J = ∅) ∨ (m = g ∧ J = Finset.univ) then 0
        else pointed Ω m (τ ζ) (E ∘ J.orderEmbOfFin rfl) *
          pointed Ω (g - m) (τ (-ζ)) (E ∘ Jᶜ.orderEmbOfFin rfl)) -
      lam ^ (2 * g + n - 2) * ∑ K ∈ Fintype.piFinset fun _ : Fin n => Finset.range Λ,
        (∏ i, movedTest r τ (K i) (E i)) * ∑ m ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
          field r F N Λ m K J ζ * field r F N Λ (g - m) K Jᶜ ζ) 0 := by
  classical
  set box : Finset (ℕ × Finset (Fin n)) := Finset.range (g + 1) ×ˢ Finset.univ with hbox
  set p : ℕ × Finset (Fin n) → Prop :=
    fun q => (q.1 = 0 ∧ q.2 = ∅) ∨ (q.1 = g ∧ q.2 = Finset.univ) with hp
  set s := box.filter fun q => ¬p q with hs
  set G : ℕ × Finset (Fin n) → ℂ → ℂ := fun q ζ => lam ^ (2 * q.1 + q.2.card - 1) *
    ∑ K ∈ Fintype.piFinset fun _ : Fin q.2.card => Finset.range Λ,
      (∏ i, movedTest r τ (K i) (E (q.2.orderEmbOfFin rfl i))) *
        field r F N Λ q.1 K Finset.univ ζ with hG
  have hmem : ∀ q ∈ s, q.1 ≤ g ∧ 1 ≤ 2 * q.1 + q.2.card ∧
      2 * q.1 + q.2.card < 2 * g + n ∧ q.2.card ≤ n := by
    intro q hq
    simp only [hs, hp, Finset.mem_filter, hbox, Finset.mem_product, Finset.mem_range, not_or,
      not_and] at hq
    have a1 : q.1 = 0 → q.2.card ≠ 0 := fun h hJ => hq.2.1 h (Finset.card_eq_zero.1 hJ)
    have a2 : q.1 = g → q.2.card ≠ n := fun h hJ =>
      hq.2.2 h (Finset.eq_univ_of_card q.2 (by simpa using hJ))
    have a3 : q.2.card ≤ n := by simpa using Finset.card_le_univ q.2
    have := hq.1.1
    omega
  have h := IsExpanded.vanishesAt_sum_mul s (fun _ => (1 : ℂ)) (fun q => (g - q.1, q.2ᶜ))
    (fun q hq => ?_) (fun q hq => ?_) (fun _ _ => rfl)
    (F := fun q => pull τ fun z => pointed Ω q.1 z (E ∘ q.2.orderEmbOfFin rfl))
    (G := G) (L := 2 * N + 1) (M := 2 * N) (fun q hq => ?_) (Nat.lt_succ_self _) (fun q hq => ?_)
  rotate_left
  · simp only [hs, hp, Finset.mem_filter, hbox, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, and_true] at hq ⊢
    refine ⟨by omega, fun h' => hq.2 ?_⟩
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by omega, compl_eq_bot.1 h2⟩
    · exact Or.inl ⟨by omega, compl_eq_top.1 h2⟩
  · have := (hmem q hq).1
    exact Prod.ext (Nat.sub_sub_self this) (compl_compl _)
  · obtain ⟨h1, h2, h3, h4⟩ := hmem q hq
    refine hF.isExpanded_pointed hr hm hS (fun i => hE _) (fun hne z hz => ?_) (by omega) hΛ
    exact hval _ _ (by omega) h3 _ (Fin.cases (analyticAt_pointTest hz) fun i => hE _)
  · obtain ⟨u, hu, hue⟩ := exists_pow_mul_sum (M := 2 * N)
      (Fintype.piFinset fun _ : Fin q.2.card => Finset.range Λ)
      (fun K => lam ^ (2 * q.1 + q.2.card - 1) *
        ∏ i, movedTest r τ (K i) (E (q.2.orderEmbOfFin rfl i)))
      (P := fun K => field r F N Λ q.1 K Finset.univ)
      fun K _ => exists_pow_mul_field r F N Λ q.1 K Finset.univ
    refine ⟨u, hu, ?_⟩
    filter_upwards [hue] with ζ hζ
    rw [← hζ, hG]
    simp only [Finset.mul_sum, mul_assoc]
  refine h.congr (Eventually.of_forall fun ζ => ?_)
  simp only [one_mul]
  congr 1
  · rw [Finset.mul_sum, hs, hbox, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [hp, ite_not, pull]
    split_ifs <;> ring
  · have hz : ∀ q ∈ box, p q → ∀ K : Fin n → ℕ,
        field r F N Λ q.1 K q.2 ζ * field r F N Λ (g - q.1) K q.2ᶜ ζ = 0 := by
      intro q _ hq K
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hS.field_zero_empty, zero_mul]
      · rw [h1, h2, Nat.sub_self, Finset.compl_univ, hS.field_zero_empty, mul_zero]
    have hprod : ∀ K : Fin n → ℕ, ∑ m ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
        field r F N Λ m K J ζ * field r F N Λ (g - m) K Jᶜ ζ =
          ∑ q ∈ box, field r F N Λ q.1 K q.2 ζ * field r F N Λ (g - q.1) K q.2ᶜ ζ := fun K =>
      (Finset.sum_product' _ _ _).symm
    simp only [hprod, Finset.mul_sum]
    rw [hs, Finset.sum_filter]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    by_cases hq' : p q
    swap
    · rw [if_pos hq']
      have hm' : q.1 ≤ g ∧ _ := hmem q (Finset.mem_filter.2 ⟨hq, hq'⟩)
      have hsum : q.2.card + q.2ᶜ.card = n := by simp
      have h1 : 1 ≤ 2 * (g - q.1) + q.2ᶜ.card := by
        have := hm'.2.2.1
        have := hm'.1
        omega
      simp only [hG]
      rw [mul_mul_mul_comm, ← pow_add,
        sum_piFinset_mul q.2 (Finset.range Λ) (fun i d => movedTest r τ d (E i))
          (fun K => field r F N Λ q.1 K Finset.univ ζ)
          (fun K => field r F N Λ (g - q.1) K Finset.univ ζ), Finset.mul_sum,
        show 2 * q.1 + q.2.card - 1 + (2 * (g - q.1) + q.2ᶜ.card - 1) = 2 * g + n - 2 by
          have := hm'.1; have := hm'.2.1; omega]
      exact Finset.sum_congr rfl fun K _ => by rw [field_comp, field_comp]
    · rw [if_neg (not_not.2 hq')]
      exact (Finset.sum_eq_zero fun K _ => by rw [hz q hq hq', mul_zero, mul_zero]).symm

/-- **The quadratic loop equation** of the candidate, in the frame. -/
theorem vanishesAt_quadratic (hr : IsUnitarySeries r) (hm : HasModes r τ) (hr0 : r 0 = 1)
    (hy : ∀ J : ℕ, lam * κ * taylorCoeff 0 (2 * J) (pull τ dy) = r J * modeNum (-1 - J))
    (hS : IsLoopSolution r F) {Ω : ℕ → (m : ℕ) → (Fin m → ℂ → ℂ) → ℂ} {g n : ℕ}
    (hl : 2 ≤ 2 * g + n) {E : Fin n → ℂ → ℂ} (hE : ∀ i, AnalyticAt ℂ (E i) a)
    (hval : ∀ m c, 2 ≤ 2 * m + c → 2 * m + c < 2 * g + n → ∀ E' : Fin (c + 1) → ℂ → ℂ,
      (∀ i, AnalyticAt ℂ (E' i) a) → Ω m (c + 1) E' = candidate r τ lam F m E')
    {N Λ : ℕ} (hN : 3 * g + n + 2 ≤ N) (hΛ : 2 * N < Λ) :
    VanishesAt (fun ζ => lam *
      (deriv τ ζ * deriv τ (-ζ) * testBracket Ω g E (τ ζ) (τ (-ζ)) -
        κ * (valueDiff dy (τ ζ) (τ (-ζ)) * ζ) *
          pull τ (fun z => ∑ b ∈ Finset.range N, (lam ^ (2 * g + n - 1) *
            ∑ K ∈ Fintype.piFinset fun _ : Fin n => Finset.range Λ,
              (∏ i, movedTest r τ (K i) (E i)) * F g (b ::ₘ labels K Finset.univ)) *
            movedTest r τ b (pointTest z)) ζ)) 0 := by
  classical
  set S : ℕ → ℂ := fun b => lam ^ (2 * g + n - 1) *
    ∑ K ∈ Fintype.piFinset fun _ : Fin n => Finset.range Λ,
      (∏ i, movedTest r τ (K i) (E i)) * F g (b ::ₘ labels K Finset.univ) with hSdef
  -- the dilaton
  set W : ℂ → ℂ := pull τ fun z => ∑ b ∈ Finset.range N, S b * movedTest r τ b (pointTest z) with hW
  set D : ℂ → ℂ := fun ζ => lam * κ * (valueDiff dy (τ ζ) (τ (-ζ)) * ζ) with hD
  set GW : ℂ → ℂ := fun ζ => ∑ b ∈ Finset.range N, S b * modePoly r Λ b ζ with hGW
  have hWx : IsExpanded (2 * N + 1) W GW :=
    (IsExpanded.sum (Finset.range N) fun b hb =>
      (isExpanded_pull_movedTest hm (b := b) (L := 2 * N + 1) (Λ := Λ)
        (by have := Finset.mem_range.1 hb; omega)).const_mul (S b)).congr
      (Eventually.of_forall fun ζ => by
        simp only [hW, pull, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring)
  have hP2 : ∃ q, AnalyticAt ℂ q 0 ∧
      ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ^ (2 * N) * (-2 * modePoly r Λ (-2) ζ) = q ζ := by
    obtain ⟨q, hq, hqe⟩ := analyticAt_pow_mul_modePoly r Λ (i := -2) (M := 2 * N) (by omega)
    exact ⟨fun ζ => -2 * q ζ, analyticAt_const.fun_mul hq,
      hqe.mono fun ζ hζ => by simp only [← hζ]; ring⟩
  have hev := (hF.isApprox_valueDiff hy (L := 2 * N + 1) (N := Λ) (by omega)).vanishesAt_mul_sub
    hWx.1 (M := 2 * N) (Nat.lt_succ_self _) hP2
    (exists_pow_mul_sum (Finset.range N) S (P := fun b => modePoly r Λ b) fun b hb =>
      analyticAt_pow_mul_modePoly r Λ (by have := Finset.mem_range.1 hb; omega))
  have hodd : VanishesAt (fun ζ => D ζ * ((W ζ - W (-ζ)) / 2)) 0 := by
    obtain ⟨G, hG, -, hGe⟩ := exists_valueDiff_eq_sub hF.analyticAt_dy
    obtain ⟨o, ho, hoe⟩ := hWx.2
    have hneg : Tendsto (fun ζ : ℂ => -ζ) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℂ))
    have hGτ : AnalyticAt ℂ (G ∘ τ) 0 := hF.analyticAt_comp_inv hG
    refine ⟨fun ζ => lam * κ * (((G ∘ τ) ζ - (G ∘ τ) (-ζ)) * ζ) * (o ζ / 2),
      ((analyticAt_const.fun_mul ((hGτ.fun_sub (AnalyticAt.fun_comp (g := G ∘ τ)
        (f := fun x : ℂ => -x) (by rwa [neg_zero]) analyticAt_id.neg)).fun_mul
          analyticAt_id))).fun_mul
          (ho.fun_div analyticAt_const two_ne_zero), by simp, ?_⟩
    filter_upwards [hoe, mem_nhdsWithin_of_mem_nhds
      ((hF.tendsto_inv.prodMk_nhds (hF.tendsto_inv.comp hneg)).eventually hGe)] with ζ h1 h2
    simp only [Function.comp_apply] at h2 ⊢
    simp only [hD]
    rw [h1, h2]
  -- the splittings and the lower genus
  have hsplit := (hF.vanishesAt_splittings hr hm hS hE hval (N := N) (Λ := Λ) (by omega)
    hΛ).const_mul lam
  have hlow : VanishesAt (fun ζ =>
      (if g = 0 then 0 else lam * (deriv τ ζ * deriv τ (-ζ) *
        pointed Ω (g - 1) (τ ζ) (Fin.cons (pointTest (τ (-ζ))) E))) -
      lam ^ (2 * g + n - 1) * ∑ K ∈ Fintype.piFinset fun _ : Fin n => Finset.range Λ,
        (∏ i, movedTest r τ (K i) (E i)) *
          ((if g = 0 then 0 else ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
            F (g - 1) (a ::ₘ b ::ₘ labels K Finset.univ) *
              (modePoly r Λ a ζ * modePoly r Λ b ζ)) +
            if g = 1 ∧ n = 0 then 1 / (4 * ζ ^ 2) + r 1 else 0)) 0 := by
    rcases g with _ | g
    · exact vanishesAt_zero.congr (Eventually.of_forall fun ζ => by simp)
    · refine ((hF.vanishesAt_lowerGenus hm hr0 hS (Ω := Ω) (g := g) (E := E) (lam := lam)
        (fun hne z w hz hw => hval g (n + 1) (by omega) (by omega) _
          (Fin.cases (analyticAt_pointTest hz) (Fin.cases (analyticAt_pointTest hw) hE)))
        (N := N) (Λ := Λ) (by omega) hΛ).const_mul lam).congr (Eventually.of_forall fun ζ => ?_)
      rw [show 2 * (g + 1) + n - 1 = 2 * g + n + 1 by omega, pow_succ]
      simp only [Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero g),
        show (g + 1 = 1 ∧ n = 0) ↔ (g = 0 ∧ n = 0) from ⟨fun h => ⟨by omega, h.2⟩,
          fun h => ⟨by omega, h.2⟩⟩]
      ring
  have hloop := ((VanishesAt.sum (Fintype.piFinset fun _ : Fin n => Finset.range Λ) fun K _ =>
    (hS.vanishesAt_fields g K hN hΛ).const_mul (∏ i, movedTest r τ (K i) (E i)))).const_mul
      (lam ^ (2 * g + n - 1))
  refine ((((hsplit.add hlow).add hloop).add ((hev.add hodd).const_mul (-1)))).congr
    (Eventually.of_forall fun ζ => ?_)
  have hpow : lam ^ (2 * g + n - 1) = lam * lam ^ (2 * g + n - 2) := by
    rw [← pow_succ', show 2 * g + n - 1 = 2 * g + n - 2 + 1 by omega]
  have hGWe : lam ^ (2 * g + n - 1) * (∑ K ∈ Fintype.piFinset fun _ : Fin n => Finset.range Λ,
      (∏ i, movedTest r τ (K i) (E i)) * (2 * modePoly r Λ (-2) ζ * ∑ b ∈ Finset.range N,
        F g (b ::ₘ labels K Finset.univ) * modePoly r Λ b ζ)) =
      2 * modePoly r Λ (-2) ζ * GW ζ := by
    simp only [hGW, hSdef, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun K _ => by ring
  change _ = lam * (_ - κ * (_ * ζ) * W ζ)
  simp only [evenPart, hD, mul_add, Finset.sum_add_distrib]
  rw [hGWe, testBracket, hpow]
  split_ifs <;> ring

end IsLocalFrame

/-- **Eynard's theorem at one ramification point**: the invariants at test functions are the
sums of a solution of the loop equations against the moved functionals. -/
theorem IsLocalFrame.testInvariant_eq_candidate {σ : ℂ → ℂ → ℂ}
    (hF : IsLocalFrame dx dy (σ a) a ρ τ κ) (hr : IsUnitarySeries r) (hr0 : r 0 = 1)
    (hy : ∀ J : ℕ, lam * κ * taylorCoeff 0 (2 * J) (pull τ dy) = r J * modeNum (-1 - J))
    (hm : HasModes r τ) (hS : IsLoopSolution r F) {g n : ℕ} (h : 2 ≤ 2 * g + n)
    (E : Fin (n + 1) → ℂ → ℂ) (hE : ∀ i, AnalyticAt ℂ (E i) a) :
    testInvariant dx dy {a} σ g (n + 1) E = candidate r τ lam F g E := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, 2 * g + n = L := ⟨_, rfl⟩
  induction L using Nat.strong_induction_on generalizing g n E with
  | _ L ih =>
  subst hL
  have hlam : lam ≠ 0 := by
    intro h0
    have := hy 0
    simp [h0, hr0, modeNum] at this
  set N := 3 * g + n + 2 with hN
  set Λ := 2 * N + 1 with hΛ
  set S : ℕ → ℂ := fun b => lam ^ (2 * g + n - 1) *
    ∑ K ∈ Fintype.piFinset fun _ : Fin n => Finset.range Λ,
      (∏ i, movedTest r τ (K i) (Fin.tail E i)) * F g (b ::ₘ labels K Finset.univ) with hSdef
  set w : ℂ → ℂ := fun z => ∑ b ∈ Finset.range N, S b * movedTest r τ b (pointTest z) with hw
  have hq := hF.vanishesAt_quadratic hr hm hr0 hy hS (Ω := testInvariant dx dy {a} σ) h
    (E := Fin.tail E) (fun i => hE _)
    (fun m c h1 h2 E' hE' => ih _ h2 h1 E' hE' rfl) (N := N) (Λ := Λ) le_rfl (Nat.lt_succ_self _)
  have hwm : MeromorphicAt w a :=
    MeromorphicAt.fun_sum fun b _ =>
      (MeromorphicAt.const _ a).fun_mul (hF.meromorphicAt_movedTest hm b)
  -- the linear loop equation
  obtain ⟨o, ho, hoe⟩ := (IsExpanded.sum (Finset.range N) fun b (hb : b ∈ Finset.range N) =>
    (IsLocalFrame.isExpanded_pull_movedTest hm (b := b) (L := 0) (Λ := N + 1)
      (by have := Finset.mem_range.1 hb; omega)).const_mul (S b)).2
  have hlin : ∀ᶠ z in 𝓝[≠] a, w z + w (σ a z) * deriv (σ a) z = o (ρ z) * deriv ρ z := by
    filter_upwards [hF.tendsto_coord_ne.eventually hoe,
      mem_nhdsWithin_of_mem_nhds hF.inv_coord,
      mem_nhdsWithin_of_mem_nhds (hF.eventually_pull_coord w),
      mem_nhdsWithin_of_mem_nhds (hF.tendsto_coord.eventually hF.eventually_deck_inv),
      mem_nhdsWithin_of_mem_nhds (hF.tendsto_coord.eventually hF.eventually_deriv_deck),
      mem_nhdsWithin_of_mem_nhds (hF.tendsto_coord.eventually hF.eventually_deriv_mul)]
      with z h1 h2 h3 h4 h5 h6
    rw [h2] at h4 h5 h6
    rw [← h1, ← h3]
    simp only [pull, hw] at h1 ⊢
    rw [h4, Finset.sum_mul, Finset.sum_mul]
    simp only [sub_mul, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    linear_combination
      S b * movedTest r τ b (pointTest (τ (-ρ z))) * deriv ρ z * h5 -
      S b * movedTest r τ b (pointTest (τ (-ρ z))) * deriv (σ a) z * h6
  -- the quadratic loop equation
  obtain ⟨s, hs, hs0, hse⟩ := hq
  have hquad : ∀ᶠ z in 𝓝[≠] a,
      testBracket (testInvariant dx dy {a} σ) g (Fin.tail E) z (σ a z) * deriv (σ a) z =
        -1 * (valueDiff dy z (σ a z) * dx z * w z) + -(s (ρ z) / lam) * deriv ρ z ^ 2 := by
    filter_upwards [hF.tendsto_coord_ne.eventually hse,
      mem_nhdsWithin_of_mem_nhds hF.inv_coord, mem_nhdsWithin_of_mem_nhds hF.dx_eq,
      mem_nhdsWithin_of_mem_nhds (hF.tendsto_coord.eventually hF.eventually_deck_inv),
      mem_nhdsWithin_of_mem_nhds (hF.tendsto_coord.eventually hF.eventually_deriv_deck),
      mem_nhdsWithin_of_mem_nhds (hF.tendsto_coord.eventually hF.eventually_deriv_mul)]
      with z h1 h2 h3 h4 h5 h6
    rw [h2] at h4 h5 h6
    simp only [pull, h2, ← h4] at h1
    rw [h3, ← h1, hw]
    simp only [hSdef]
    field_simp
    linear_combination
      (testBracket (testInvariant dx dy {a} σ) g (Fin.tail E) z (σ a z)) *
        (deriv ρ z ^ 2 * deriv τ (ρ z) * h5 -
          deriv (σ a) z * (deriv ρ z * deriv τ (ρ z) + 1) * h6) -
      κ * valueDiff dy z (σ a z) * ρ z * deriv ρ z * w z * h6
  have hneg : AnalyticAt ℂ (fun z => o (ρ z) * deriv ρ z) a :=
    (AnalyticAt.fun_comp (by rwa [hF.coord_self]) hF.analyticAt_coord).fun_mul
      hF.analyticAt_coord.deriv
  have hres := hF.deck.residue_kernel_mul hF.deck.2.2.2.2.1 hF.deck.2.2.2.2.2.1
    hF.deck.2.2.2.2.2.2 hF.analyticAt_dy hF.dy_ne (hE 0) hwm hneg hlin
    (t := fun z => -(s (ρ z) / lam) * deriv ρ z ^ 2)
    ((((AnalyticAt.fun_comp (by rwa [hF.coord_self]) hF.analyticAt_coord).fun_div analyticAt_const
      hlam).fun_neg).fun_mul (hF.analyticAt_coord.deriv.fun_pow 2))
    (by simp [hF.coord_self, hs0]) (c := -1) hquad
  rw [testInvariant_eq_sum_residue h, Finset.sum_singleton]
  refine hres.trans ?_
  rw [neg_neg, one_mul, ← Fin.cons_self_tail E,
    hS.candidate_cons lam (N := N) (Λ := Λ) _ _ (by omega) (by omega)]
  simp only [Fin.cons_zero, hw, Finset.mul_sum]
  have hmer : ∀ b, MeromorphicAt
      (fun z => E 0 z * (S b * movedTest r τ b (pointTest z))) a := fun b =>
    (hE 0).meromorphicAt.fun_mul
      ((MeromorphicAt.const _ a).fun_mul (hF.meromorphicAt_movedTest hm b))
  rw [residue_sum _ fun b _ => hmer b]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mul_left_comm (E 0 _) (S b)]
  rw [residue_const_mul ((hE 0).meromorphicAt.fun_mul (hF.meromorphicAt_movedTest hm b)),
    hF.residue_mul_movedTest hm b (hE 0) (hF.meromorphicAt_movedTest hm b)]
  simp only [hSdef, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun K _ => by ring

end TopologicalRecursion.Local
