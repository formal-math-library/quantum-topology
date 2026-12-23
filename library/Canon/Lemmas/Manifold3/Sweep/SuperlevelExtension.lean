import Canon.Lemmas.Manifold3.Sweep.CircleLift
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Lifts on superlevel sets

Let `f` be a continuous function on a compact space.  Circle-valued maps which lift on a
superlevel set lift on a lower one when the values between are taken only at points above which
the function has one piece nearby.  A point above which it has at most two pieces nearby costs at
most one dimension among the integer combinations of given maps that lift.

## Main results

* `Manifold3.Sweep.exists_lift_superlevel_of_regular`: lifts descend through a regular interval.
* `Manifold3.Sweep.exists_lifts_superlevel`: `k` exceptional points cost at most `k` dimensions.
-/

open Set Filter
open scoped Topology Real

namespace Manifold3.Sweep

variable {X : Type*} [TopologicalSpace X]

/-- Near `x` the points above the level of `x` lie in one preconnected set above that level. -/
def HasOnePiece (f : X → ℝ) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ N P : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧ IsPreconnected P ∧
    P ⊆ U ∩ {y | f x < f y} ∧ N ∩ {y | f x < f y} ⊆ P

/-- Near `x` the points above the level of `x` lie in two preconnected sets above that level. -/
def HasTwoPieces (f : X → ℝ) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ N P Q : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧ IsPreconnected P ∧ IsPreconnected Q ∧
    P ⊆ U ∩ {y | f x < f y} ∧ Q ⊆ U ∩ {y | f x < f y} ∧ N ∩ {y | f x < f y} ⊆ P ∪ Q

/-- The product of the powers `c j ^ n j`. -/
noncomputable def combination {m : ℕ} (c : Fin m → X → Circle) (n : Fin m → ℤ) : X → Circle :=
  fun x => ∏ j, c j x ^ n j

/-- Combinations of continuous maps are continuous. -/
theorem continuous_combination {m : ℕ} {c : Fin m → X → Circle} (hc : ∀ j, Continuous (c j))
    (n : Fin m → ℤ) : Continuous (combination c n) :=
  continuous_finsetProd _ fun j _ => (hc j).zpow _

omit [TopologicalSpace X] in
/-- The combinations are linear in the exponents. -/
theorem combination_add {m : ℕ} (c : Fin m → X → Circle) (a b : ℤ) (n n' : Fin m → ℤ) :
    combination c (a • n + b • n') = combination c n ^ a * combination c n' ^ b := by
  funext x
  simp only [combination, Pi.mul_apply, Pi.pow_apply, ← Finset.prod_zpow, ← Finset.prod_mul_distrib,
    ← zpow_mul, ← zpow_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.prod_congr rfl fun j _ => by ring_nf

variable [CompactSpace X] [T2Space X] {f : X → ℝ} {c : X → Circle}

/-- A lift above a level which near each point of the level agrees with a local lift extends
below the level. -/
theorem exists_lift_below (hf : Continuous f) (hc : Continuous c) {T : ℝ} {L : X → ℝ}
    (hL : ContinuousOn L {y | T < f y}) (hLe : ∀ y, T < f y → Circle.exp (L y) = c y)
    (hloc : ∀ x, f x = T → ∃ (N : Set X) (φ : X → ℝ), IsOpen N ∧ x ∈ N ∧ ContinuousOn φ N ∧
      (∀ y ∈ N, Circle.exp (φ y) = c y) ∧ EqOn φ L (N ∩ {y | T < f y}))
    (hlev : ∀ x, f x = T → ∀ᶠ y in 𝓝 x, f y = T → y ∈ closure {z | T < f z} ∨ y = x) :
    ∃ (T' : ℝ) (g : X → ℝ), T' < T ∧ ContinuousOn g {y | T' < f y} ∧
      (∀ y, T' < f y → Circle.exp (g y) = c y) ∧ EqOn g L {y | T < f y} := by
  classical
  choose! N φ hN hxN hφ hφe hφL using hloc
  let Lb : X → ℝ := fun y => if T < f y then L y else φ y y
  have hS : IsClosed {y | T ≤ f y} := isClosed_le continuous_const hf
  have hcont : ContinuousOn Lb {y | T ≤ f y} := by
    intro x hx
    rcases (show T ≤ f x from hx).lt_or_eq with hlt | heq
    · have ho : IsOpen {y | T < f y} := isOpen_lt continuous_const hf
      exact ((hL.continuousAt (ho.mem_nhds hlt)).congr
        (eventually_of_mem (ho.mem_nhds hlt) fun y hy => (if_pos hy).symm)).continuousWithinAt
    · have hat := (hφ x heq.symm).continuousAt ((hN x heq.symm).mem_nhds (hxN x heq.symm))
      refine hat.continuousWithinAt.congr_of_eventuallyEq ?_ (if_neg heq.not_lt)
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        ((hlev x heq.symm).and ((hN x heq.symm).mem_nhds (hxN x heq.symm))),
        self_mem_nhdsWithin] with y hy (hy' : T ≤ f y)
      rcases hy'.lt_or_eq with hlt | heq'
      · exact (if_pos hlt).trans (hφL x heq.symm ⟨hy.2, hlt⟩).symm
      · refine (if_neg heq'.not_lt).trans ?_
        rcases hy.1 heq'.symm with hcl | rfl
        · have : (𝓝[{z | T < f z}] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
          have h1 := ((hφ y heq'.symm).continuousAt
            ((hN y heq'.symm).mem_nhds (hxN y heq'.symm))).continuousWithinAt
              (s := {z | T < f z})
          have h2 := ((hφ x heq.symm).continuousAt
            ((hN x heq.symm).mem_nhds hy.2)).continuousWithinAt (s := {z | T < f z})
          refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds ((hN y heq'.symm).mem_nhds (hxN y heq'.symm)),
            nhdsWithin_le_nhds ((hN x heq.symm).mem_nhds hy.2)] with z hz hzy hzx
          exact (hφL y heq'.symm ⟨hzy, hz⟩).trans (hφL x heq.symm ⟨hzx, hz⟩).symm
        · rfl
  obtain ⟨W, g, hW, hSW, hg, hge, hgL⟩ := exists_lift_nhds hc hS hcont fun y hy => by
    rcases (show T ≤ f y from hy).lt_or_eq with hlt | heq
    · simp only [Lb, if_pos hlt]
      exact hLe y hlt
    · simp only [Lb, if_neg heq.not_lt]
      exact hφe y heq.symm y (hxN y heq.symm)
  have hgL' : EqOn g L {y | T < f y} := fun y hy =>
    (hgL (le_of_lt (show T < f y from hy))).trans (if_pos hy)
  rcases (Wᶜ).eq_empty_or_nonempty with hemp | hne
  · have hall : ∀ y, y ∈ W := fun y => compl_empty_iff.1 hemp ▸ mem_univ y
    exact ⟨T - 1, g, by linarith, hg.mono fun y _ => hall y, fun y _ => hge y (hall y), hgL'⟩
  · obtain ⟨y₀, hy₀, hmax⟩ := hW.isClosed_compl.isCompact.exists_isMaxOn hne hf.continuousOn
    have hlt : f y₀ < T := not_le.1 fun h => hy₀ (hSW h)
    have hsub : {y | f y₀ < f y} ⊆ W := fun y hy => by
      by_contra hy'
      exact not_lt.2 (hmax hy') (show f y₀ < f y from hy)
    exact ⟨f y₀, g, hlt, hg.mono hsub, fun y hy => hge y (hsub hy), hgL'⟩

/-- A lift above the level of a point with one piece above agrees near it with a local lift. -/
theorem HasOnePiece.exists_agree {x : X} (hx : HasOnePiece f x) (hc : Continuous c) {L : X → ℝ}
    (hL : ContinuousOn L {y | f x < f y}) (hLe : ∀ y, f x < f y → Circle.exp (L y) = c y) :
    ∃ (N : Set X) (φ : X → ℝ), IsOpen N ∧ x ∈ N ∧ ContinuousOn φ N ∧
      (∀ y ∈ N, Circle.exp (φ y) = c y) ∧ EqOn φ L (N ∩ {y | f x < f y}) := by
  obtain ⟨U, φ, hU, hxU, hφ, hφe⟩ := exists_local_lift hc x
  obtain ⟨N, P, hN, hxN, hNU, hP, hPU, hNP⟩ := hx U (hU.mem_nhds hxU)
  obtain ⟨n, hn⟩ := exists_eq_add_of_isPreconnected hP (hL.mono fun y hy => (hPU hy).2)
    (hφ.mono fun y hy => (hPU hy).1)
    fun y hy => (hLe y (hPU hy).2).trans (hφe y (hPU hy).1).symm
  refine ⟨N, fun y => φ y + n * (2 * π), hN, hxN,
    (hφ.mono hNU).add continuousOn_const, fun y hy => ?_, fun y hy => (hn y (hNP hy)).symm⟩
  rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hφe y (hNU hy)]

/-- Lifts descend through an interval of levels at whose points there is one piece above. -/
theorem exists_lift_superlevel_of_regular (hf : Continuous f) (hc : Continuous c) {a b : ℝ}
    (hab : a ≤ b)
    (hreg : ∀ x, a < f x → f x ≤ b → HasOnePiece f x ∧ x ∈ closure {y | f x < f y})
    {L : X → ℝ} (hL : ContinuousOn L {y | b < f y})
    (hLe : ∀ y, b < f y → Circle.exp (L y) = c y) :
    ∃ g : X → ℝ, ContinuousOn g {y | a < f y} ∧ (∀ y, a < f y → Circle.exp (g y) = c y) ∧
      EqOn g L {y | b < f y} := by
  classical
  let Ext : ℝ → (X → ℝ) → Prop := fun T g => ContinuousOn g {y | T < f y} ∧
    (∀ y, T < f y → Circle.exp (g y) = c y) ∧ EqOn g L {y | b < f y}
  have huniq : ∀ {T g g'}, a ≤ T → T ≤ b → Ext T g → Ext T g' → EqOn g g' {y | T < f y} := by
    intro T g g' haT hTb hg hg' y hy
    by_contra hne
    let A := {z | T < f z ∧ g z ≠ g' z}
    obtain ⟨x, hx, hmax⟩ := isClosed_closure.isCompact.exists_isMaxOn
      (⟨y, subset_closure ⟨hy, hne⟩⟩ : (closure A).Nonempty) hf.continuousOn
    have hTx : T < f x := lt_of_lt_of_le hy (hmax (subset_closure ⟨hy, hne⟩))
    have ho : IsOpen {z | T < f z} := isOpen_lt continuous_const hf
    obtain ⟨O, hOx, hO, hOdiff⟩ : ∃ O ∈ 𝓝 x, O ⊆ {z | T < f z} ∧
        ∀ z ∈ O, g z - g' z = g x - g' x := by
      have hd := ((hg.1.continuousAt (ho.mem_nhds hTx)).sub
        (hg'.1.continuousAt (ho.mem_nhds hTx))).eventually
          (Metric.ball_mem_nhds (g x - g' x) (by positivity : (0 : ℝ) < 2 * π))
      refine ⟨_, inter_mem hd (ho.mem_nhds hTx), inter_subset_right, fun z hz => ?_⟩
      obtain ⟨p, hp⟩ := Circle.exp_eq_exp.1 ((hg.2.1 z hz.2).trans (hg'.2.1 z hz.2).symm)
      obtain ⟨q, hq⟩ := Circle.exp_eq_exp.1 ((hg.2.1 x hTx).trans (hg'.2.1 x hTx).symm)
      have hlt : |g z - g' z - (g x - g' x)| < 2 * π := hz.1
      rw [hp, hq] at hlt ⊢
      simp only [add_sub_cancel_left] at hlt ⊢
      rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hlt
      have h1 : |((p - q : ℤ) : ℝ)| < 1 := by
        push_cast
        nlinarith [abs_nonneg ((p : ℝ) - q), Real.pi_pos]
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
      rw [sub_eq_zero.1 h1]
    have hne' : g x ≠ g' x := by
      obtain ⟨z, hz, hzA⟩ := mem_closure_iff_nhds.1 hx O hOx
      exact fun h => hzA.2 (sub_eq_zero.1 ((hOdiff z hz).trans (sub_eq_zero.2 h)))
    by_cases hb : b < f x
    · exact hne' ((hg.2.2 hb).trans (hg'.2.2 hb).symm)
    · obtain ⟨z, hz, hzx⟩ := mem_closure_iff_nhds.1
        (hreg x (lt_of_le_of_lt haT hTx) (not_lt.1 hb)).2 O hOx
      refine not_lt.2 (hmax (subset_closure ?_)) (show f x < f z from hzx)
      exact ⟨hO hz, fun h => hne' (sub_eq_zero.1
        ((hOdiff z hz).symm.trans (sub_eq_zero.2 h)))⟩
  let S := {T | a ≤ T ∧ T ≤ b ∧ ∃ g, Ext T g}
  have hbS : b ∈ S := ⟨hab, le_rfl, L, hL, hLe, fun _ _ => rfl⟩
  have hbdd : BddBelow S := ⟨a, fun T hT => hT.1⟩
  set T₀ := sInf S with hT₀
  have hT₀a : a ≤ T₀ := le_csInf ⟨b, hbS⟩ fun T hT => hT.1
  have hT₀b : T₀ ≤ b := csInf_le hbdd hbS
  have hex : ∀ y, T₀ < f y → ∃ T, T ∈ S ∧ T < f y := fun y hy =>
    exists_lt_of_csInf_lt ⟨b, hbS⟩ hy
  choose! T hTS hTy using hex
  choose! G hG using fun T (hT : T ∈ S) => hT.2.2
  have hmono : ∀ {T T'}, T ≤ T' → ∀ {g}, Ext T g → Ext T' g := fun hTT' g hg =>
    ⟨hg.1.mono fun y hy => lt_of_le_of_lt hTT' hy,
      fun y hy => hg.2.1 y (lt_of_le_of_lt hTT' hy), hg.2.2⟩
  let g₀ : X → ℝ := fun y => G (T y) y
  have hloc : ∀ {S₀}, S₀ ∈ S → ∀ y, T₀ < f y → S₀ < f y → g₀ y = G S₀ y := by
    intro S₀ hS₀ y hy hy'
    rcases le_total (T y) S₀ with h | h
    · exact huniq hS₀.1 hS₀.2.1 (hmono h (hG _ (hTS y hy))) (hG _ hS₀) hy'
    · exact (huniq (hTS y hy).1 (hTS y hy).2.1 (hG _ (hTS y hy)) (hmono h (hG _ hS₀)) (hTy y hy))
  have hg₀ : Ext T₀ g₀ := by
    refine ⟨fun y hy => ?_, fun y hy => (hG _ (hTS y hy)).2.1 y (hTy y hy), fun y hy => ?_⟩
    · have hnhd : {z | T y < f z} ∈ 𝓝 y := (isOpen_lt continuous_const hf).mem_nhds (hTy y hy)
      refine (((hG _ (hTS y hy)).1.continuousAt hnhd).congr ?_).continuousWithinAt
      filter_upwards [hnhd] with z hz
      exact (hloc (hTS y hy) z (lt_of_le_of_lt (csInf_le hbdd (hTS y hy)) hz) hz).symm
    · have hy0 : T₀ < f y := lt_of_le_of_lt hT₀b hy
      exact (hG _ (hTS y hy0)).2.2 hy
  rcases hT₀a.lt_or_eq with hlt | heq
  · exfalso
    obtain ⟨T', g, hT', hg, hge, hgL⟩ := exists_lift_below hf hc hg₀.1 hg₀.2.1
      (fun x hx => by
        obtain ⟨h1, -⟩ := hreg x (hx ▸ hlt) (hx ▸ hT₀b)
        have h := h1.exists_agree hc (L := g₀) (hx ▸ hg₀.1) (hx ▸ hg₀.2.1)
        rwa [hx] at h)
      (fun x _ => Eventually.of_forall fun y hy => Or.inl (by
        have := (hreg y (hy ▸ hlt) (hy ▸ hT₀b)).2
        rwa [hy] at this))
    have hmem : max T' a ∈ S := ⟨le_max_right _ _, max_le (hT'.le.trans hT₀b) hab, g,
      hg.mono fun y (hy : max T' a < f y) =>
        show T' < f y from lt_of_le_of_lt (le_max_left _ _) hy,
      fun y hy => hge y (lt_of_le_of_lt (le_max_left _ _) hy),
      fun y hy => (hgL (lt_of_le_of_lt hT₀b hy)).trans (hg₀.2.2 hy)⟩
    exact not_lt.2 (csInf_le hbdd hmem) (max_lt hT' hlt)
  · exact ⟨g₀, heq ▸ hg₀⟩

variable {m : ℕ} {e : Fin m → X → Circle}

/-- The lifts of `d` independent combinations on a set, and linear families of local lifts near
given points agreeing with them. -/
def HasLifts (e : Fin m → X → Circle) (d : ℕ) (f : X → ℝ) (T : ℝ) (C : Set X) : Prop :=
  ∃ (n : Fin d → Fin m → ℤ) (L : Fin d → X → ℝ), LinearIndependent ℤ n ∧
    (∀ i, ContinuousOn (L i) {y | T < f y} ∧
      ∀ y, T < f y → Circle.exp (L i y) = combination e (n i) y) ∧
    ∀ x ∈ C, ∀ i, ∃ (N : Set X) (φ : X → ℝ), IsOpen N ∧ x ∈ N ∧ ContinuousOn φ N ∧
      (∀ y ∈ N, Circle.exp (φ y) = combination e (n i) y) ∧ EqOn φ (L i) (N ∩ {y | T < f y})

omit [CompactSpace X] [T2Space X] in
/-- Fewer combinations still have lifts. -/
theorem HasLifts.of_le {d d' : ℕ} (h : d' ≤ d) {T : ℝ} {C : Set X} (hl : HasLifts e d f T C) :
    HasLifts e d' f T C :=
  let ⟨n, L, hn, hL, hC⟩ := hl
  ⟨fun i => n (Fin.castLE h i), fun i => L (Fin.castLE h i),
    hn.comp _ (Fin.castLE_injective h), fun _ => hL _, fun x hx _ => hC x hx _⟩

/-- A point with two pieces above its level costs one dimension. -/
theorem HasLifts.insert (he : ∀ j, Continuous (e j)) {d : ℕ} {C : Set X} {x : X}
    (hx : HasTwoPieces f x) (hl : HasLifts e (d + 1) f (f x) C) :
    HasLifts e d f (f x) (insert x C) := by
  classical
  obtain ⟨n, L, hn, hL, hC⟩ := hl
  choose Uj φj hUj hxUj hφj hφje using fun j => exists_local_lift (he j) x
  obtain ⟨N, P, Q, hN, hxN, hNU, hP, hQ, hPU, hQU, hNPQ⟩ :=
    hx (⋂ j, Uj j) ((isOpen_iInter_of_finite hUj).mem_nhds (mem_iInter.2 hxUj))
  let Φ : (Fin m → ℤ) → X → ℝ := fun v y => ∑ j, (v j : ℝ) * φj j y
  have hΦc : ∀ v, ContinuousOn (Φ v) (⋂ j, Uj j) := fun v => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul ((hφj j).mono (iInter_subset _ j))
  have hΦe : ∀ v, ∀ y ∈ ⋂ j, Uj j, Circle.exp (Φ v y) = combination e v y := fun v y hy => by
    simp only [Φ, combination, ← hφje _ y (mem_iInter.1 hy _), ← Circle.exp_intCast_mul]
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]
  have hdiff : ∀ {R : Set X}, IsPreconnected R → R ⊆ (⋂ j, Uj j) ∩ {y | f x < f y} → ∀ i,
      ∃ p : ℤ, ∀ y ∈ R, L i y = Φ (n i) y + p * (2 * π) := fun hR hRU i =>
    exists_eq_add_of_isPreconnected hR ((hL i).1.mono fun y hy => (hRU hy).2)
      ((hΦc _).mono fun y hy => (hRU hy).1)
      fun y hy => ((hL i).2 y (hRU hy).2).trans (hΦe _ y (hRU hy).1).symm
  choose p hp using hdiff hP hPU
  choose q hq using hdiff hQ hQU
  obtain ⟨n', L', α, β, k, k', hn', hdef, hzero⟩ : ∃ (n' : Fin d → Fin m → ℤ) (L' : Fin d → X → ℝ)
      (α β : Fin d → ℤ) (k k' : Fin d → Fin (d + 1)), LinearIndependent ℤ n' ∧
      (∀ i, n' i = α i • n (k i) + β i • n (k' i) ∧
        L' i = fun y => α i * L (k i) y + β i * L (k' i) y) ∧
      ∀ i, α i * (p (k i) - q (k i)) + β i * (p (k' i) - q (k' i)) = 0 := by
    by_cases h0 : ∀ i, p i = q i
    · refine ⟨fun i => n i.castSucc, fun i => L i.castSucc, fun _ => 1, fun _ => 0,
        Fin.castSucc, Fin.castSucc, hn.comp _ (Fin.castSucc_injective d), fun i => ⟨by simp, ?_⟩,
        fun i => by simp [h0]⟩
      funext y
      simp
    · obtain ⟨i₀, hi₀⟩ := not_forall.1 h0
      refine ⟨fun i => (p i₀ - q i₀) • n (i₀.succAbove i) +
          (-(p (i₀.succAbove i) - q (i₀.succAbove i))) • n i₀, _, fun _ => p i₀ - q i₀,
        fun i => -(p (i₀.succAbove i) - q (i₀.succAbove i)), i₀.succAbove, fun _ => i₀, ?_,
        fun i => ⟨rfl, rfl⟩, fun i => by ring⟩
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hzero := Fintype.linearIndependent_iff.1 hn
        (fun j => (Fin.insertNth i₀ (∑ l, g l * -(p (i₀.succAbove l) - q (i₀.succAbove l)))
          (fun l => g l * (p i₀ - q i₀)) : Fin (d + 1) → ℤ) j) ?_ (i₀.succAbove i)
      · rw [Fin.insertNth_apply_succAbove] at hzero
        exact (mul_eq_zero.1 hzero).resolve_right (sub_ne_zero.2 hi₀)
      · rw [Fin.sum_univ_succAbove _ i₀]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul] at hg
        rw [add_comm]
        exact hg
  refine ⟨n', L', hn', fun i => ?_, fun y hy i => ?_⟩
  · obtain ⟨h1, h2⟩ := hdef i
    rw [h1, h2]
    refine ⟨(continuousOn_const.mul (hL _).1).add (continuousOn_const.mul (hL _).1),
      fun y hy => ?_⟩
    rw [Circle.exp_add, Circle.exp_intCast_mul, Circle.exp_intCast_mul, (hL _).2 y hy, (hL _).2 y hy,
      combination_add]
    rfl
  · obtain ⟨h1, h2⟩ := hdef i
    rw [h1, h2]
    rcases mem_insert_iff.1 hy with rfl | hy
    · refine ⟨N, fun z => α i * (Φ (n (k i)) z + p (k i) * (2 * π)) +
        β i * (Φ (n (k' i)) z + p (k' i) * (2 * π)), hN, hxN,
        (((hΦc _).mono hNU |>.add continuousOn_const).const_mul _).add
          (((hΦc _).mono hNU |>.add continuousOn_const).const_mul _), fun z hz => ?_, fun z hz => ?_⟩
      · simp only [combination_add, Circle.exp_add, Circle.exp_intCast_mul, Circle.exp_two_pi, one_zpow,
          mul_one, hΦe _ z (hNU hz), Pi.mul_apply, Pi.pow_apply]
      · rcases hNPQ hz with h | h
        · simp only [hp _ z h]
        · simp only [hq _ z h]
          have := congrArg (fun v : ℤ => (v : ℝ)) (hzero i)
          push_cast at this
          linear_combination (2 * π) * this
    · obtain ⟨N₁, φ₁, hN₁, hy₁, hφ₁, he₁, hL₁⟩ := hC y hy (k i)
      obtain ⟨N₂, φ₂, hN₂, hy₂, hφ₂, he₂, hL₂⟩ := hC y hy (k' i)
      refine ⟨N₁ ∩ N₂, fun z => α i * φ₁ z + β i * φ₂ z, hN₁.inter hN₂, ⟨hy₁, hy₂⟩,
        ((hφ₁.mono inter_subset_left).const_mul _).add
          ((hφ₂.mono inter_subset_right).const_mul _), fun z hz => ?_, fun z hz => ?_⟩
      · simp only [combination_add, Circle.exp_add, Circle.exp_intCast_mul, he₁ z hz.1, he₂ z hz.2,
          Pi.mul_apply, Pi.pow_apply]
      · simp only [hL₁ ⟨hz.1.1, hz.2⟩, hL₂ ⟨hz.1.2, hz.2⟩]

/-- Outside a finite set of points with two pieces above, let all points of the levels in `(a, b]`
have one piece above.  Then of `d + k` independent combinations with lifts above `b`, with `k`
exceptional points in between, `d` independent ones have lifts above `a`. -/
theorem exists_lifts_superlevel (hf : Continuous f) (he : ∀ j, Continuous (e j)) (C : Finset X)
    {a : ℝ} (htwo : ∀ x ∈ C, HasTwoPieces f x) :
    ∀ {b : ℝ}, a ≤ b →
      (∀ x, x ∉ C → a < f x → f x ≤ b → HasOnePiece f x ∧ x ∈ closure {y | f x < f y}) →
      ∀ {d k : ℕ}, (C.filter fun x => a < f x ∧ f x ≤ b).card ≤ k →
      HasLifts e (d + k) f b ∅ → HasLifts e d f a ∅ := by
  classical
  generalize hK : (C.filter fun x => a < f x).card = K
  induction K using Nat.strong_induction_on generalizing C with
  | _ K ih => ?_
  intro b hab hone d k hk hl
  set C' := C.filter fun x => a < f x ∧ f x ≤ b with hC'
  rcases C'.eq_empty_or_nonempty with hemp | hne
  · obtain ⟨n, L, hn, hL, -⟩ := HasLifts.of_le (Nat.le_add_right d k) hl
    have hno : ∀ x, a < f x → f x ≤ b → x ∉ C := fun x h1 h2 hx =>
      Finset.notMem_empty x (hemp ▸ Finset.mem_filter.2 ⟨hx, h1, h2⟩)
    choose g hg hge _ using fun i => exists_lift_superlevel_of_regular hf
      (continuous_combination he (n i)) hab (fun x h1 h2 => hone x (hno x h1 h2) h1 h2)
      (hL i).1 (hL i).2
    exact ⟨n, g, hn, fun i => ⟨hg i, hge i⟩, fun x hx => hx.elim⟩
  obtain ⟨x₀, hx₀, hmax⟩ := C'.exists_max_image f hne
  obtain ⟨hx₀C, hax₀, hx₀b⟩ := Finset.mem_filter.1 hx₀
  set T := f x₀ with hT
  have habove : ∀ x, T < f x → f x ≤ b → x ∉ C := fun x h1 h2 hx =>
    not_lt.2 (hmax x (Finset.mem_filter.2 ⟨hx, hax₀.trans h1, h2⟩)) h1
  set S := C.filter fun x => f x = T with hS
  have hSC' : S ⊆ C' := fun x hx =>
    have h := Finset.mem_filter.1 hx
    Finset.mem_filter.2 ⟨h.1, h.2 ▸ hax₀, h.2 ▸ hx₀b⟩
  have hSk : S.card ≤ k := (Finset.card_le_card hSC').trans hk
  have hbT : HasLifts e (d + k) f T ∅ := by
    obtain ⟨n, L, hn, hL, -⟩ := hl
    choose g hg hge _ using fun i => exists_lift_superlevel_of_regular hf
      (continuous_combination he (n i)) hx₀b
      (fun x h1 h2 => hone x (habove x h1 h2) (hax₀.trans h1) h2) (hL i).1 (hL i).2
    exact ⟨n, g, hn, fun i => ⟨hg i, hge i⟩, fun x hx => hx.elim⟩
  have hins : ∀ S' ⊆ S, HasLifts e (d + k - S'.card) f T (S' : Set X) := by
    intro S'
    induction S' using Finset.induction_on with
    | empty => exact fun _ => by simpa using hbT
    | insert x S' hx ih' =>
      intro hsub
      rw [Finset.coe_insert]
      obtain ⟨hxC, hxT⟩ := Finset.mem_filter.1 (hsub (Finset.mem_insert_self x S'))
      have hle : (insert x S').card ≤ d + k :=
        ((Finset.card_le_card hsub).trans hSk).trans (Nat.le_add_left k d)
      rw [Finset.card_insert_of_notMem hx] at hle ⊢
      have h := ih' fun z hz => hsub (Finset.mem_insert_of_mem hz)
      rw [show d + k - S'.card = d + k - (S'.card + 1) + 1 by omega, ← hxT] at h
      rw [← hxT]
      exact HasLifts.insert he (htwo x hxC) h
  obtain ⟨n, L, hn, hL, hagree⟩ := hins S subset_rfl
  have hbelow : ∀ i, ∃ (T' : ℝ) (g : X → ℝ), T' < T ∧ ContinuousOn g {y | T' < f y} ∧
      (∀ y, T' < f y → Circle.exp (g y) = combination e (n i) y) ∧ EqOn g (L i) {y | T < f y} := by
    intro i
    refine exists_lift_below hf (continuous_combination he (n i)) (hL i).1 (hL i).2
      (fun x hx => ?_) (fun x hx => ?_)
    · by_cases hxC : x ∈ C
      · exact hagree x (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hxC, hx⟩)) i
      · have h := (hone x hxC (hx ▸ hax₀) (hx ▸ hx₀b)).1.exists_agree
          (continuous_combination he (n i)) (L := L i) (hx ▸ (hL i).1) (hx ▸ (hL i).2)
        rwa [hx] at h
    · have hcl : ∀ y, y ∉ C → f y = T → y ∈ closure {z | T < f z} := fun y hy hyT => by
        have h := (hone y hy (hyT ▸ hax₀) (hyT ▸ hx₀b)).2
        rwa [hyT] at h
      filter_upwards [((C.erase x).finite_toSet.isClosed.isOpen_compl).mem_nhds
        (show x ∉ ((C.erase x : Finset X) : Set X) by simp)] with y hy hyT
      by_cases hyx : y = x
      · exact Or.inr hyx
      · exact Or.inl (hcl y (fun h => hy (by simp [hyx, h])) hyT)
  choose T₁ g hT₁ hg hge _ using hbelow
  obtain ⟨T', hT'T, haT', hT'i⟩ : ∃ T', T' < T ∧ a ≤ T' ∧ ∀ i, T₁ i ≤ T' := by
    rcases isEmpty_or_nonempty (Fin (d + k - S.card)) with h | h
    · exact ⟨a, hax₀, le_rfl, fun i => (h.false i).elim⟩
    · exact ⟨max a (Finset.univ.sup' Finset.univ_nonempty T₁),
        max_lt hax₀ ((Finset.sup'_lt_iff _).2 fun i _ => hT₁ i), le_max_left _ _,
        fun i => le_trans (Finset.le_sup' T₁ (Finset.mem_univ i)) (le_max_right _ _)⟩
  have hfewer : HasLifts e (d + (k - S.card)) f T' ∅ := by
    rw [← Nat.add_sub_assoc hSk]
    exact ⟨n, g, hn, fun i => ⟨(hg i).mono fun y hy => lt_of_le_of_lt (hT'i i) hy,
      fun y hy => hge i y (lt_of_le_of_lt (hT'i i) hy)⟩, fun x hx => hx.elim⟩
  have hx₀S : x₀ ∈ S := Finset.mem_filter.2 ⟨hx₀C, rfl⟩
  refine ih ((C.filter fun x => f x ≤ T').filter fun x => a < f x).card ?_
    (C.filter fun x => f x ≤ T') (fun x hx => htwo x (Finset.mem_filter.1 hx).1) rfl haT'
    (fun x hx h1 h2 => hone x (fun h => hx (Finset.mem_filter.2 ⟨h, h2⟩)) h1
      (h2.trans (hT'T.le.trans hx₀b))) ?_ hfewer
  · rw [← hK]
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1.1, hx.2⟩
    · have := h (Finset.mem_filter.2 ⟨hx₀C, hax₀⟩)
      simp only [Finset.mem_filter] at this
      exact not_le.2 hT'T this.1.2
  · have hsub : ((C.filter fun x => f x ≤ T').filter fun x => a < f x ∧ f x ≤ T') ⊆ C' \ S :=
      fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_sdiff, C', S] at hx ⊢
        exact ⟨⟨hx.1.1, hx.2.1, hx.2.2.trans (hT'T.le.trans hx₀b)⟩,
          fun h => absurd h.2 (ne_of_lt (lt_of_le_of_lt hx.2.2 hT'T))⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_sdiff_of_subset hSC']
    omega

end Manifold3.Sweep
