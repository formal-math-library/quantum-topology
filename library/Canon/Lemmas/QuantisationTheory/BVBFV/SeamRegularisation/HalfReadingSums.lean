/-
Sums of readings of less than half the orders.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.HalfReading

/-!
# Sums of readings of less than half the orders

Sharp orders along the strata pass to sums, to multiples, to larger orders and to pull-backs by
linear maps of the parameters.  So forms read near a point with less than half the orders through
the same foot and heights add: the sum is read by both coordinates together.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSharp.comap`: linear changes of parameters.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsHalfReading.add`: sums of readings.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsHalfReading.const_smul`: multiples.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsHalfReading.congr`: forms equal nearby.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

section Order

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- Growth passes to larger orders. -/
theorem HasOrder.mono_order {U : Set X} :
    ∀ {r : ℕ} {k k' : ι → ℝ} {G : X × (ι → ℝ) → W}, (∀ i, k i ≤ k' i) → HasOrder U r k G →
      HasOrder U r k' G
  | 0, k, k', G, hk, h => hasOrder_zero.2 fun x hx b => by
    obtain ⟨C, hC⟩ := hasOrder_zero.1 h x hx b
    set B := max b 1
    refine ⟨max C 0 * ∏ i, B ^ (k' i - k i), hC.mono fun u hu t ht => ?_⟩
    refine (hu t ht).trans ((mul_le_mul (le_max_left C 0) ?_ ?_ (le_max_right C 0)).trans
      (mul_assoc _ _ _).ge)
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (ht i).1.le _) fun i _ => ?_
      rw [show -k i = (k' i - k i) + -k' i by ring, Real.rpow_add (ht i).1]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (ht i).1.le
        ((ht i).2.trans (le_max_left b 1)) (sub_nonneg.2 (hk i))) (Real.rpow_nonneg (ht i).1.le _)
    · exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (ht i).1.le _
  | r + 1, k, k', G, hk, h => by
    obtain ⟨h0, h1, h2⟩ := hasOrder_succ.1 h
    exact hasOrder_succ.2 ⟨h0.mono_order hk, fun v => (h1 v).mono_order hk,
      fun j => (h2 j).mono_order fun i => add_le_add (hk i) le_rfl⟩

/-- Growth passes along linear maps of the parameters. -/
theorem HasOrder.comp_parameterMap {U : Set X} {U' : Set Y} (π : X →L[ℝ] Y) (hU : IsOpen U)
    (hU' : IsOpen U') (hπ : MapsTo π U U') :
    ∀ {r : ℕ} {k : ι → ℝ} {G : Y × (ι → ℝ) → W},
      ContDiffOn ℝ ∞ G (U' ×ˢ univ.pi fun _ => Ioi 0) → HasOrder U' r k G →
        HasOrder U r k (G ∘ π.prodMap (ContinuousLinearMap.id ℝ (ι → ℝ)))
  | 0, k, G, _, h => hasOrder_zero.2 fun x hx b => by
    obtain ⟨C, hC⟩ := hasOrder_zero.1 h (π x) (hπ hx) b
    exact ⟨C, ((π.continuous.tendsto x).eventually hC).mono fun u hu t ht => hu t ht⟩
  | r + 1, k, G, hG, h => by
    have hO : IsOpen (U' ×ˢ univ.pi fun _ : ι => Ioi (0 : ℝ)) :=
      hU'.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
    have hd : ∀ v, ContDiffOn ℝ ∞ (fun z => fderiv ℝ G z v)
        (U' ×ˢ univ.pi fun _ => Ioi 0) := fun v =>
      (hG.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
    set L := π.prodMap (ContinuousLinearMap.id ℝ (ι → ℝ))
    have he : ∀ v, EqOn ((fun z => fderiv ℝ G z (L v)) ∘ L) (fun z => fderiv ℝ (G ∘ L) z v)
        (U ×ˢ univ.pi fun _ => Ioi 0) := fun v z hz => by
      simp only [comp_apply]
      rw [fderiv_comp z ((hG.contDiffAt (hO.mem_nhds (show L z ∈ _ from
        ⟨hπ hz.1, hz.2⟩))).differentiableAt (by simp)) L.differentiableAt, L.fderiv]
      rfl
    obtain ⟨h0, h1, h2⟩ := hasOrder_succ.1 h
    refine hasOrder_succ.2 ⟨HasOrder.comp_parameterMap π hU hU' hπ hG h0,
      fun v => (HasOrder.comp_parameterMap π hU hU' hπ (hd _) (h1 (π v))).congr hU fun z hz => ?_,
      fun j => (HasOrder.comp_parameterMap π hU hU' hπ (hd _) (h2 j)).congr hU fun z hz => ?_⟩
    · refine Eq.trans ?_ (he (v, 0) hz)
      simp [L]
    · refine Eq.trans ?_ (he (0, Pi.single j 1) hz)
      simp [L]

end Order

section Sharp

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} {κ κ' : Type*}
  {b : Basis κ ℝ X} {b' : Basis κ' ℝ Y} {U : Set X} {U' : Set Y} {δ δ' : ℝ}
  {F G : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}

/-- Parts are additive. -/
theorem strataPart_add (S : Finset ι) (c : S → Bool) (z : X × (S → ℝ)) :
    strataPart S c (F + G) z = strataPart S c F z + strataPart S c G z := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [strataPart, stratumSum, linearPullback, Finset.sum_add_distrib, mul_add]

/-- Parts are homogeneous. -/
theorem strataPart_const_smul (a : ℝ) (S : Finset ι) (c : S → Bool) (z : X × (S → ℝ)) :
    strataPart S c (a • F) z = a • strataPart S c F z := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [strataPart, stratumSum, linearPullback, Finset.mul_sum, mul_left_comm]

/-- Sharp orders pass to larger orders. -/
theorem IsSharp.mono (h : IsSharp b U δ F) (hδ : δ ≤ δ') : IsSharp b U δ' F :=
  ⟨h.isOpen, h.smooth, fun S c w r =>
    (h.order S c w r).mono_order fun i => by simp only [sharpOrder]; linarith⟩

/-- **Sharp orders pass to sums.** -/
theorem IsSharp.add (hF : IsSharp b U δ F) (hG : IsSharp b U δ G) :
    IsSharp b U δ (F + G) := by
  refine ⟨hF.isOpen, fun S c => ?_, fun S c w r => ?_⟩
  · exact ((hF.smooth S c).add (hG.smooth S c)).congr fun z _ =>
      ContinuousAlternatingMap.ext fun v => by simp [linearPullback]
  · have hv : ∀ {H : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}, IsSharp b U δ H →
        ContDiffOn ℝ ∞ (fun z => strataPart S c H z fun s => heightVector b (w s))
          (U ×ˢ univ.pi fun _ => Ioi 0) := fun hH =>
      (ContinuousAlternatingMap.apply ℝ (X × (S → ℝ)) ℝ
        fun s => heightVector b (w s)).contDiff.comp_contDiffOn (hH.contDiffOn_strataPart S c)
    refine (HasOrder.add hF.isOpen (hv hF) (hv hG) (hF.order S c w r) (hG.order S c w r)).congr
      hF.isOpen fun z _ => ?_
    simp [strataPart_add]

/-- Sharp orders pass to multiples. -/
theorem IsSharp.const_smul (hF : IsSharp b U δ F) (a : ℝ) : IsSharp b U δ (a • F) := by
  refine ⟨hF.isOpen, fun S c => ?_, fun S c w r => ?_⟩
  · exact ((hF.smooth S c).const_smul a).congr fun z _ =>
      ContinuousAlternatingMap.ext fun v => by simp [linearPullback]
  · refine ((hF.order S c w r).const_smul hF.isOpen a
      ((ContinuousAlternatingMap.apply ℝ (X × (S → ℝ)) ℝ
        fun s => heightVector b (w s)).contDiff.comp_contDiffOn
          (hF.contDiffOn_strataPart S c))).congr hF.isOpen fun z _ => ?_
    simp [strataPart_const_smul]

/-- Parts of a pull-back by a map of the parameters. -/
theorem strataPart_linearPullback_prodMap (π : X →L[ℝ] Y)
    (H : Y × (ι → ℝ) → (Y × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) (S : Finset ι) (c : S → Bool)
    (z : X × (S → ℝ)) :
    strataPart S c (linearPullback (π.prodMap (ContinuousLinearMap.id ℝ (ι → ℝ))) H) z =
      linearPullback (π.prodMap (ContinuousLinearMap.id ℝ (S → ℝ))) (strataPart S c H) z := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [strataPart, stratumSum, linearPullback, keepHeights_apply, signedHeights_apply,
    Function.comp_def]

/-- **Sharp orders pass along linear maps of the parameters.** -/
theorem IsSharp.comap [Fintype κ'] {H : Y × (ι → ℝ) → (Y × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}
    (π : X →L[ℝ] Y) (h : IsSharp b' U' δ H) (hU : IsOpen U) (hπ : MapsTo π U U') :
    IsSharp b U δ (linearPullback (π.prodMap (ContinuousLinearMap.id ℝ (ι → ℝ))) H) := by
  classical
  refine ⟨hU, fun S c => ?_, fun S c w r => ?_⟩
  · refine (contDiffOn_linearPullback (π.prodMap (ContinuousLinearMap.id ℝ (S → ℝ)))
      (h.smooth S c) fun z hz => ⟨hπ hz.1, hz.2⟩).congr fun z _ => ?_
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp [linearPullback, signedHeights_apply, Function.comp_def]
  let co : Fin p → κ' ⊕ S → ℝ := fun s => match w s with
    | Sum.inl a => Sum.elim (fun a' => b'.repr (π (b a)) a') fun _ => 0
    | Sum.inr j => Sum.elim (fun _ => 0) fun j' => if j' = j then 1 else 0
  have hco : ∀ s, π.prodMap (ContinuousLinearMap.id ℝ (S → ℝ)) (heightVector b (w s)) =
      ∑ a, co s a • heightVector b' a := fun s => by
    rcases hs : w s with a | j <;> simp only [co, hs, heightVector, Fintype.sum_sum_type]
    · refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum, b'.sum_repr]
    · refine Prod.ext ?_ ?_ <;> simp [ite_smul]
  set s₀ := (Finset.univ : Finset (Fin p → κ' ⊕ S)).filter fun a => ∏ s, co s (a s) ≠ 0
  set L := π.prodMap (ContinuousLinearMap.id ℝ (S → ℝ))
  have hsame : ∀ a ∈ s₀, sharpOrder δ w = sharpOrder δ a := fun a ha => by
    have hne := Finset.prod_ne_zero_iff.1 (Finset.mem_filter.1 ha).2
    have : ∀ s, normalOrder (κ := κ) (w s) = normalOrder (κ := κ') (a s) := fun s => by
      have h0 := hne s (Finset.mem_univ s)
      rcases hs : w s with i | j <;> rcases has : a s with i' | j' <;>
        simp only [co, hs, has, Sum.elim_inl, Sum.elim_inr, ne_eq, not_true_eq_false] at h0
      · simp [normalOrder]
      · by_cases hj : j' = j
        · simp [normalOrder, hj]
        · simp [hj] at h0
    funext j
    simp only [sharpOrder, normalCount, Finset.sum_apply, this]
  have hv : ∀ a : Fin p → κ' ⊕ S, ContDiffOn ℝ ∞
      (fun z => strataPart S c H z fun s => heightVector b' (a s))
      (U' ×ˢ univ.pi fun _ => Ioi 0) := fun a =>
    (ContinuousAlternatingMap.apply ℝ (Y × (S → ℝ)) ℝ
      fun s => heightVector b' (a s)).contDiff.comp_contDiffOn (h.contDiffOn_strataPart S c)
  refine (HasOrder.sum_smul hU s₀ (fun a => ∏ s, co s (a s))
    (G := fun a => (fun z => strataPart S c H z fun s => heightVector b' (a s)) ∘ L)
    (fun a _ => (hv a).comp L.contDiff.contDiffOn fun z hz => ⟨hπ hz.1, hz.2⟩) fun a ha => ?_).congr
      hU fun z _ => ?_
  · rw [hsame a ha]
    exact (h.order S c a r).comp_parameterMap π hU h.isOpen hπ (hv a)
  · rw [strataPart_linearPullback_prodMap]
    refine Eq.symm ?_
    show (strataPart S c H (L z)) (L ∘ fun s => heightVector b (w s)) = _
    rw [show (L ∘ fun s => heightVector b (w s)) = fun s => ∑ a, co s a • heightVector b' a from
      funext hco, ← ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
      ContinuousMultilinearMap.map_sum]
    simp only [ContinuousMultilinearMap.map_smul_univ,
      ContinuousAlternatingMap.coe_toContinuousMultilinearMap, s₀]
    exact (Finset.sum_filter_of_ne fun a _ hne => left_ne_zero_of_smul hne).symm

end Sharp

section Readings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {Y : Type*} {foot : N → Y} {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
  {R₁ R₂ : (y : N) → TangentSpace I y [⋀^Fin p]→L[ℝ] ℝ}
  {R₁' R₂' : (y : N) → TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ} {x₀ : N} {h : ι → N → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- Heights off the strata and small form an open set. -/
theorem isOpen_offStrata [Finite ι] {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    (δ : ℝ) : IsOpen (U ×ˢ univ.pi fun _ : ι => {a : ℝ | a ≠ 0 ∧ |a| < δ}) :=
  hU.prod (isOpen_set_pi finite_univ fun _ _ =>
    isOpen_ne.inter (isOpen_lt continuous_abs continuous_const))

omit [DecidableEq ι] in
/-- A reading through more coordinates. -/
theorem pullback_linearPullback_prodMap {m m' q : ℕ}
    (π : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m'))
    (G : EuclideanSpace ℝ (Fin m') × (ι → ℝ) →
      (EuclideanSpace ℝ (Fin m') × (ι → ℝ)) [⋀^Fin q]→L[ℝ] ℝ)
    {φ : N → EuclideanSpace ℝ (Fin m)} {φ' : N → EuclideanSpace ℝ (Fin m')}
    (hπ : ∀ y, π (φ y) = φ' y) {y : N}
    (hφ : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (ι → ℝ))
      (fun y => (φ y, fun i => h i y)) y) :
    Manifold.pullback I 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (ι → ℝ)) (fun y => (φ y, fun i => h i y))
        (linearPullback (π.prodMap (ContinuousLinearMap.id ℝ (ι → ℝ))) G) y =
      Manifold.pullback I 𝓘(ℝ, EuclideanSpace ℝ (Fin m') × (ι → ℝ))
        (fun y => (φ' y, fun i => h i y)) G y := by
  set L := π.prodMap (ContinuousLinearMap.id ℝ (ι → ℝ))
  have hfun : (fun y => (φ' y, fun i => h i y)) = L ∘ fun y => (φ y, fun i => h i y) :=
    funext fun y => by simp [L, hπ]
  rw [hfun]
  refine ContinuousAlternatingMap.ext fun v => ?_
  show G (L (φ y, fun i => h i y)) (fun i => L (mfderiv I
      𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (ι → ℝ)) (fun y => (φ y, fun i => h i y)) y (v i))) =
    G (L (φ y, fun i => h i y)) (fun i => mfderiv I
      𝓘(ℝ, EuclideanSpace ℝ (Fin m') × (ι → ℝ)) (L ∘ fun y => (φ y, fun i => h i y)) y (v i))
  rw [mfderiv_comp y (L.hasMFDerivAt.mdifferentiableAt) hφ, L.mfderiv_eq]
  rfl

/-- **Readings add.** -/
theorem IsHalfReading.add (hh : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (h i))
    (h₁ : IsHalfReading I foot R₁ R₁' x₀ h) (h₂ : IsHalfReading I foot R₂ R₂' x₀ h) :
    IsHalfReading I foot (R₁ + R₂) (R₁' + R₂') x₀ h := by
  obtain ⟨m₁, φ₁, Ω₁, U₁, δ₁, θ₁, F₁, F₁', ⟨hΩ₁, hx₁, hδ₁, hs₁⟩, ⟨hφ₁, hm₁, hf₁⟩,
    ⟨hθ₁, hF₁, hF₁'⟩, ⟨hoff₁, hd₁⟩, hr₁, hr₁'⟩ := h₁
  obtain ⟨m₂, φ₂, Ω₂, U₂, δ₂, θ₂, F₂, F₂', ⟨hΩ₂, hx₂, hδ₂, hs₂⟩, ⟨hφ₂, hm₂, hf₂⟩,
    ⟨hθ₂, hF₂, hF₂'⟩, ⟨hoff₂, hd₂⟩, hr₂, hr₂'⟩ := h₂
  set e : EuclideanSpace ℝ (Fin (m₁ + m₂)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  set π₁ := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m₁))
    (EuclideanSpace ℝ (Fin m₂))).comp e.toContinuousLinearMap with hπ₁def
  set π₂ := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m₁))
    (EuclideanSpace ℝ (Fin m₂))).comp e.toContinuousLinearMap with hπ₂def
  set P₁ := π₁.prodMap (ContinuousLinearMap.id ℝ (ι → ℝ))
  set P₂ := π₂.prodMap (ContinuousLinearMap.id ℝ (ι → ℝ))
  set φ : N → EuclideanSpace ℝ (Fin (m₁ + m₂)) := fun y => e.symm (φ₁ y, φ₂ y)
  have hπ₁ : ∀ y, π₁ (φ y) = φ₁ y := fun y => by simp [hπ₁def, φ]
  have hπ₂ : ∀ y, π₂ (φ y) = φ₂ y := fun y => by simp [hπ₂def, φ]
  set U : Set (EuclideanSpace ℝ (Fin (m₁ + m₂))) := π₁ ⁻¹' U₁ ∩ π₂ ⁻¹' U₂
  have hU : IsOpen U :=
    (hF₁.isOpen.preimage π₁.continuous).inter (hF₂.isOpen.preimage π₂.continuous)
  have hφ : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (m₁ + m₂))) ∞ φ (Ω₁ ∩ Ω₂) :=
    e.symm.contDiff.contMDiff.comp_contMDiffOn
      ((hφ₁.mono inter_subset_left).prodMk_space (hφ₂.mono inter_subset_right))
  have hδl : ∀ z ∈ U ×ˢ univ.pi fun _ : ι => {a : ℝ | a ≠ 0 ∧ |a| < min δ₁ δ₂},
      P₁ z ∈ U₁ ×ˢ univ.pi fun _ : ι => {a : ℝ | a ≠ 0 ∧ |a| < δ₁} := fun z hz =>
    ⟨hz.1.1, fun i _ => ⟨(hz.2 i (mem_univ _)).1,
      (hz.2 i (mem_univ _)).2.trans_le (min_le_left _ _)⟩⟩
  have hδr : ∀ z ∈ U ×ˢ univ.pi fun _ : ι => {a : ℝ | a ≠ 0 ∧ |a| < min δ₁ δ₂},
      P₂ z ∈ U₂ ×ˢ univ.pi fun _ : ι => {a : ℝ | a ≠ 0 ∧ |a| < δ₂} := fun z hz =>
    ⟨hz.1.2, fun i _ => ⟨(hz.2 i (mem_univ _)).1,
      (hz.2 i (mem_univ _)).2.trans_le (min_le_right _ _)⟩⟩
  have hread : ∀ y ∈ Ω₁ ∩ Ω₂, MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m₁ + m₂)) × (ι → ℝ)) (fun y => (φ y, fun i => h i y)) y :=
    fun y hy => MDifferentiableAt.prodMk_space
      ((hφ.contMDiffAt ((hΩ₁.inter hΩ₂).mem_nhds hy)).mdifferentiableAt (by simp))
      (((contMDiff_pi_space.2 hh) y).mdifferentiableAt (by simp))
  refine ⟨m₁ + m₂, φ, Ω₁ ∩ Ω₂, U, min δ₁ δ₂, max θ₁ θ₂,
    linearPullback P₁ F₁ + linearPullback P₂ F₂, linearPullback P₁ F₁' + linearPullback P₂ F₂',
    ⟨hΩ₁.inter hΩ₂, ⟨hx₁, hx₂⟩, lt_min hδ₁ hδ₂,
      fun y hy i => lt_min (hs₁ y hy.1 i) (hs₂ y hy.2 i)⟩,
    ⟨hφ, fun y hy => ⟨show π₁ (φ y) ∈ U₁ from hπ₁ y ▸ hm₁ hy.1,
        show π₂ (φ y) ∈ U₂ from hπ₂ y ▸ hm₂ hy.2⟩,
      fun y hy y' hy' he => by simp only [φ, hf₁ y hy.1 y' hy'.1 he, hf₂ y hy.2 y' hy'.2 he]⟩,
    ⟨max_lt hθ₁ hθ₂, ?_, ?_⟩, ⟨?_, fun z hz => ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
  · exact ((hF₁.mono (le_max_left _ _)).comap π₁ hU fun z hz => hz.1).add
      ((hF₂.mono (le_max_right _ _)).comap π₂ hU fun z hz => hz.2)
  · exact ((hF₁'.mono (le_max_left _ _)).comap π₁ hU fun z hz => hz.1).add
      ((hF₂'.mono (le_max_right _ _)).comap π₂ hU fun z hz => hz.2)
  · exact (contDiffOn_linearPullback P₁ hoff₁ hδl).add (contDiffOn_linearPullback P₂ hoff₂ hδr)
  · have hO := (isOpen_offStrata (ι := ι) hU (min δ₁ δ₂)).mem_nhds hz
    rw [extDeriv_add (((contDiffOn_linearPullback P₁ hoff₁ hδl).contDiffAt hO).differentiableAt
        (by simp))
      (((contDiffOn_linearPullback P₂ hoff₂ hδr).contDiffAt hO).differentiableAt (by simp)),
      extDeriv_linearPullback P₁ ((hoff₁.contDiffAt ((isOpen_offStrata hF₁.isOpen δ₁).mem_nhds
        (hδl z hz))).differentiableAt (by simp)),
      extDeriv_linearPullback P₂ ((hoff₂.contDiffAt ((isOpen_offStrata hF₂.isOpen δ₂).mem_nhds
        (hδr z hz))).differentiableAt (by simp))]
    simp only [Pi.add_apply, linearPullback, hd₁ _ (hδl z hz), hd₂ _ (hδr z hz)]
  · rw [Pi.add_apply, hr₁ y hy.1, hr₂ y hy.2,
      ← pullback_linearPullback_prodMap π₁ F₁ hπ₁ (hread y hy),
      ← pullback_linearPullback_prodMap π₂ F₂ hπ₂ (hread y hy)]
    rfl
  · rw [Pi.add_apply, hr₁' y hy.1, hr₂' y hy.2,
      ← pullback_linearPullback_prodMap π₁ F₁' hπ₁ (hread y hy),
      ← pullback_linearPullback_prodMap π₂ F₂' hπ₂ (hread y hy)]
    rfl

/-- **Readings pass to multiples.** -/
theorem IsHalfReading.const_smul (c : ℝ) (h₁ : IsHalfReading I foot R₁ R₁' x₀ h) :
    IsHalfReading I foot (c • R₁) (c • R₁') x₀ h := by
  obtain ⟨m, φ, Ω, U, δ, θ, F, F', hΩ, hφ, ⟨hθ, hF, hF'⟩, ⟨hoff, hd⟩, hr, hr'⟩ := h₁
  refine ⟨m, φ, Ω, U, δ, θ, c • F, c • F', hΩ, hφ, ⟨hθ, hF.const_smul c, hF'.const_smul c⟩,
    ⟨hoff.const_smul c, fun z hz => ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
  · rw [extDeriv_smul, Pi.smul_apply, hd z hz]
  · rw [Pi.smul_apply, hr y hy]
    rfl
  · rw [Pi.smul_apply, hr' y hy]
    rfl

/-- **Forms equal nearby have the same readings.** -/
theorem IsHalfReading.congr (h₁ : IsHalfReading I foot R₁ R₁' x₀ h)
    (hR : ∀ᶠ y in 𝓝 x₀, R₂ y = R₁ y) (hR' : ∀ᶠ y in 𝓝 x₀, R₂' y = R₁' y) :
    IsHalfReading I foot R₂ R₂' x₀ h := by
  obtain ⟨m, φ, Ω, U, δ, θ, F, F', ⟨hΩ, hx, hδ, hs⟩, ⟨hφ, hm, hf⟩, hθ, hd, hr, hr'⟩ := h₁
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hR.and hR')
  exact ⟨m, φ, Ω ∩ O, U, δ, θ, F, F', ⟨hΩ.inter hOo, ⟨hx, hxO⟩, hδ, fun y hy => hs y hy.1⟩,
    ⟨hφ.mono inter_subset_left, hm.mono_left inter_subset_left,
      fun y hy y' hy' => hf y hy.1 y' hy'.1⟩,
    hθ, hd, fun y hy => (hO y hy.2).1.trans (hr y hy.1),
    fun y hy => (hO y hy.2).2.trans (hr' y hy.1)⟩

end Readings

end QuantisationTheory.BVBFV.SeamRegularisation

end
