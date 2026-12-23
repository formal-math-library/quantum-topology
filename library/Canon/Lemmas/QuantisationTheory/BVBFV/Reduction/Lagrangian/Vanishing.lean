/-
Repeated contractions of the Feynman series vanish at each order.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Exponential

/-!
# Vanishing of long contractions and limits

At each order the Feynman series carries boundedly many residual variables, and each contraction
takes two of them away, so products of many contractions vanish at each order.  A sequence of
series which stabilises coefficient by coefficient has a limit, which inherits linear properties.

## Main definitions

* `QuantisationTheory.BVBFV.EventuallyAgree`: eventual agreement on lists of bounded weight.
* `QuantisationTheory.BVBFV.VanishesBeyond`: the bound on residual variables.

## Main results

* `QuantisationTheory.BVBFV.eventuallyAgree_secondOrder_contractionSum`: the vanishing.
* `QuantisationTheory.BVBFV.exists_vanishesBeyond_feynmanState`: the bound for the Feynman series.
* `QuantisationTheory.BVBFV.exists_stable_limit`: limits of stable sequences.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Limits

variable {G : GradedSpace.{0}} {w : G.Point → ℕ}

/-- Two sequences eventually agree up to each order, uniformly on lists of bounded weight. -/
def EventuallyAgree (w : G.Point → ℕ) (a b : ℕ → List G.Point → StateRing) : Prop :=
  ∀ K C : ℕ, ∀ᶠ N in Filter.atTop, ∀ l : List G.Point,
    (l.map w).sum ≤ C → AgreeUpTo K (a N l) (b N l)

/-- Eventual agreement on lists of bounded weight gives it on each list. -/
theorem EventuallyAgree.apply {a b : ℕ → List G.Point → StateRing} (h : EventuallyAgree w a b)
    (l : List G.Point) (K : ℕ) : ∀ᶠ N in Filter.atTop,
      PowerSeries.coeff K (a N l) = PowerSeries.coeff K (b N l) :=
  (h K (l.map w).sum).mono fun _ hN => hN l le_rfl K le_rfl

/-- Eventual agreement is kept by a factor. -/
theorem EventuallyAgree.mul {a b : ℕ → List G.Point → StateRing} (h : EventuallyAgree w a b)
    (E : List G.Point → StateRing) :
    EventuallyAgree w (fun N => BVBFV.mul E (a N)) fun N => BVBFV.mul E (b N) := fun K C =>
  (h K C).mono fun _ hN _ hl => AgreeUpTo.list_sum _ fun s hs =>
    ((hN s.2.1 ((Nat.le_add_left _ _).trans ((sum_map_of_mem_splits _ hs).le.trans hl))).mul_left
      (E s.1)).mul_left s.2.2

/-- Eventual agreement is kept by restrictions that add no weight. -/
theorem EventuallyAgree.comap {G' : GradedSpace.{0}} {w' : G'.Point → ℕ} (L : GradedMap G' G 0)
    (hL : ∀ x, ∀ y ∈ L.apply x, w y ≤ w' x)
    {a b : ℕ → List G.Point → StateRing} (h : EventuallyAgree w a b) :
    EventuallyAgree w' (fun N => BVBFV.comap L (a N)) fun N => BVBFV.comap L (b N) := fun K C =>
  (h K C).mono fun _ hN _ hl => AgreeUpTo.list_sum _ fun k hk =>
    hN k ((sum_map_le_of_mem_choices L hL hk).trans hl)

/-- Eventual agreement is kept by multiples. -/
theorem EventuallyAgree.smul {a b : ℕ → List G.Point → StateRing} (h : EventuallyAgree w a b)
    (t : ℕ → StateRing) : EventuallyAgree w (fun N => t N • a N) fun N => t N • b N := fun K C =>
  (h K C).mono fun N hN l hl => (hN l hl).mul_left (t N)

/-- **A sequence that stabilises on lists of bounded weight has a limit**, which is formal and
homogeneous if the terms are and keeps a bound on the vertices. -/
theorem exists_stable_limit (a : ℕ → List G.Point → StateRing)
    (h : EventuallyAgree w (fun N => a (N + 1)) a) :
    ∃ b : List G.Point → StateRing,
      EventuallyAgree w (fun _ => b) a ∧
      ((∀ N, a N ∈ formalFunctionals G StateRing) → b ∈ formalFunctionals G StateRing) ∧
      (∀ d : ℤ, (∀ N, HasDegree d (a N)) → HasDegree d b) ∧
      ∀ (v : G.Point → ℕ) (c : ℤ), (∀ N, HasWeightBound v c (a N)) → HasWeightBound v c b := by
  have hstab : ∀ K C : ℕ, ∃ N₀, ∀ N ≥ N₀, ∀ l : List G.Point, (l.map w).sum ≤ C →
      AgreeUpTo K (a N₀ l) (a N l) := fun K C => by
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h K C)
    refine ⟨N₀, fun N hN l hl j hj => ?_⟩
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ N hN ih => rw [hN₀ N hN l hl j hj]; exact ih
  choose N₀ hN₀ using hstab
  let b : List G.Point → StateRing := fun l =>
    PowerSeries.mk fun K => PowerSeries.coeff K (a (N₀ K (l.map w).sum) l)
  have hb : EventuallyAgree w (fun _ => b) a := fun K C => Filter.eventually_atTop.2
    ⟨N₀ K C, fun N hN l hl j hj => by
      obtain ⟨M, hM₁, hM₂⟩ : ∃ M, N₀ j (l.map w).sum ≤ M ∧ N₀ K C ≤ M :=
        ⟨_, le_max_left _ _, le_max_right _ _⟩
      rw [PowerSeries.coeff_mk, hN₀ j _ M hM₁ l le_rfl j le_rfl, ← hN₀ K C M hM₂ l hl j hj]
      exact hN₀ K C N hN l hl j hj⟩
  have he := hb.apply
  refine ⟨b, hb,
    fun hN => ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post y z => ?_⟩,
    fun d hd l hl => PowerSeries.ext fun K => ?_, fun v c hv l K e hne => ?_⟩
  · refine PowerSeries.ext fun K => ?_
    obtain ⟨N, h₁, h₂, h₃⟩ := ((he (pre ++ ⟨i, v + v'⟩ :: post) K).and
      ((he (pre ++ ⟨i, v⟩ :: post) K).and (he (pre ++ ⟨i, v'⟩ :: post) K))).exists
    rw [map_add, h₁, h₂, h₃, ← map_add, (hN N).1]
  · refine PowerSeries.ext fun K => ?_
    obtain ⟨N, h₁, h₂⟩ := ((he (pre ++ ⟨i, c • v⟩ :: post) K).and
      (he (pre ++ ⟨i, v⟩ :: post) K)).exists
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul, h₁, h₂,
      ← PowerSeries.coeff_C_mul, ← PowerSeries.algebraMap_apply, ← Algebra.smul_def, (hN N).2.1]
  · refine PowerSeries.ext fun K => ?_
    obtain ⟨N, h₁, h₂⟩ := ((he (pre ++ y :: z :: post) K).and
      (he (pre ++ z :: y :: post) K)).exists
    rw [h₁, (hN N).2.2, koszulSign, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul, map_zsmul, h₂]
  · obtain ⟨N, hN⟩ := (he l K).exists
    rw [hN, hd N l hl]
  · obtain ⟨N, hN⟩ := (he l K).exists
    exact hv N l K e (by rw [← hN]; exact hne)

end Limits

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}
  {c c₀ c₁ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}
  {X Y : List (W.gaugeData.variables ι).Point → StateRing}
  {K C m : ℕ}

/-- Up to the order `K` the functional vanishes at lists of weight at most `C` behind at least `m`
residual coordinates. -/
def VanishesBeyond (K C m : ℕ) (X : List (W.gaugeData.variables ι).Point → StateRing) : Prop :=
  ∀ res k : List (W.gaugeData.variables ι).Point, (∀ x ∈ res, CompositeIndex.block? x.1 = none) →
    (k.map variableWeight).sum ≤ C → m ≤ res.length → AgreeUpTo K (X (res ++ k)) 0

omit [Fintype ι] in
theorem VanishesBeyond.add (hX : VanishesBeyond K C m X) (hY : VanishesBeyond K C m Y) :
    VanishesBeyond K C m (X + Y) := fun res k hres hk hlen j hj => by
  rw [Pi.add_apply, map_add, hX res k hres hk hlen j hj, hY res k hres hk hlen j hj, map_zero,
    add_zero]

omit [Fintype ι] in
theorem VanishesBeyond.smul (hX : VanishesBeyond K C m X) (a : StateRing) :
    VanishesBeyond K C m (a • X) := fun res k hres hk hlen => by
  rw [Pi.smul_apply, smul_eq_mul, ← mul_zero a]
  exact AgreeUpTo.mul_left (hX res k hres hk hlen) a

/-- A second derivative takes two residual coordinates away. -/
theorem VanishesBeyond.secondOrder (hX : VanishesBeyond K C m X)
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) :
    VanishesBeyond K C (m - 2) (secondOrder c X) := fun res k hres hk hlen j hj => by
  rw [QuantisationTheory.BVBFV.secondOrder, map_sum, map_zero]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun z _ => ?_
  have h := hX (coordinatePoint W y :: coordinatePoint W z :: res) k
    (List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, hres⟩⟩) hk
    (by simp only [List.length_cons]; omega) j hj
  rw [List.cons_append, List.cons_append, map_zero] at h
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul, h, mul_zero]

/-- So does a contraction. -/
theorem VanishesBeyond.scaledContraction (hX : VanishesBeyond K C m X)
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) :
    VanishesBeyond K C (m - 2) (scaledContraction c X) :=
  (hX.secondOrder c).smul _

/-- An iterated contraction takes twice as many away as it has steps. -/
theorem VanishesBeyond.iterate (hX : VanishesBeyond K C m X)
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) :
    ∀ j, VanishesBeyond K C (m - 2 * j) ((BVBFV.scaledContraction c)^[j] X)
  | 0 => by simpa using hX
  | j + 1 => by
    rw [Function.iterate_succ_apply', show m - 2 * (j + 1) = m - 2 * j - 2 by omega]
    exact (hX.iterate c j).scaledContraction c

/-- The sum of products of `j` contractions takes `2 j` away. -/
theorem VanishesBeyond.contractionSum (hX : VanishesBeyond K C m X)
    (c₁ c₀ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) :
    ∀ j, VanishesBeyond K C (m - 2 * j) (BVBFV.contractionSum c₁ c₀ j X)
  | 0 => by simpa [contractionSum_zero] using hX
  | j + 1 => by
    rw [contractionSum_succ]
    refine VanishesBeyond.add ?_ (hX.iterate c₀ (j + 1))
    rw [show m - 2 * (j + 1) = m - 2 * j - 2 by omega]
    exact (hX.contractionSum c₁ c₀ j).scaledContraction c₁

omit [Fintype ι] in
/-- A functional that vanishes beyond no coordinate vanishes. -/
theorem VanishesBeyond.eq_zero (hX : VanishesBeyond K C 0 X)
    {k : List (W.gaugeData.variables ι).Point} (hk : (k.map variableWeight).sum ≤ C) :
    AgreeUpTo K (X k) 0 :=
  hX [] k (by simp) hk le_rfl

omit [Fintype ι] in
/-- **At each order and weight the Feynman series vanishes beyond some number of residual
coordinates.** -/
theorem exists_vanishesBeyond_feynmanState (V : Interaction n P.M ι) (K C : ℕ) :
    ∃ m, VanishesBeyond K C m
      (feynmanState V W.gaugeData P.orientation P.boundaryOrientation) := by
  choose B hB using fun j => (hasLeafBound_feynmanState V W).1 j C
  refine ⟨(∑ j ∈ Finset.range (K + 1), B j) + 1, fun res k hres hk hlen j hj => ?_⟩
  rw [map_zero]
  refine hB j res k hres hk ?_
  have := Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (show j < K + 1 by omega))
  omega

/-- **Second derivatives of many contractions vanish at each order** for a functional that, at
each order and weight, vanishes beyond some number of residual coordinates. -/
theorem eventuallyAgree_secondOrder_contractionSum
    (hX : ∀ K C, ∃ m, VanishesBeyond K C m X)
    (b c₁ c₀ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (M : Bool → W'.Res → W.Res → ℝ) :
    EventuallyAgree variableWeight (fun j => BVBFV.secondOrder b (BVBFV.contractionSum c₁ c₀ j X))
        (fun _ => 0) ∧
      EventuallyAgree variableWeight (fun j => BVBFV.secondOrder b (complementLaplacian W W' M
        (BVBFV.contractionSum c₁ c₀ j X))) fun _ => 0 := by
  have h : ∀ K C : ℕ, ∀ᶠ j in Filter.atTop, VanishesBeyond K C 0
      (BVBFV.contractionSum c₁ c₀ j X) := fun K C => by
    obtain ⟨m, hm⟩ := hX K C
    refine Filter.eventually_atTop.2 ⟨m, fun j hj => ?_⟩
    have h := hm.contractionSum c₁ c₀ j
    rwa [show m - 2 * j = 0 by omega] at h
  exact ⟨fun K C => (h K C).mono fun j hj l hl => (hj.secondOrder b).eq_zero hl,
    fun K C => (h K C).mono fun j hj l hl => (((hj.secondOrder _).smul _).secondOrder b).eq_zero hl⟩

end QuantisationTheory.BVBFV
