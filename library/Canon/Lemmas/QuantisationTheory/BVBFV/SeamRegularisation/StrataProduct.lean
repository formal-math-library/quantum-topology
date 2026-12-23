/-
Products of forms regular along the strata of separate heights.
-/
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.HalfReadingSums

/-!
# Products along the strata of two heights

Let two forms be regular along the strata of one height each.  Read with a common parameter and
two heights, one for each, their product has as parts the products of their parts, and a height
occurs among the vectors at least as often as among those of its factor.  So the product is regular
along the strata of both heights, and orders below a multiple of the numbers of normal vectors stay
below it.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.HasPartOrders`: orders of the parts below a multiple
  of the numbers of normal vectors.
* `QuantisationTheory.BVBFV.SeamRegularisation.heightWedge`: the product in two heights.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.HasOrder.mul`: the growth of a product.
* `QuantisationTheory.BVBFV.SeamRegularisation.strataPart_heightWedge`: the parts of the product.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsStrataRegular.heightWedge`: it is regular.
* `QuantisationTheory.BVBFV.SeamRegularisation.HasPartOrders.heightWedge`: the orders.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold Module
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

section Order

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {U : Set X}
  {U' : Set Y}

/-- **The growth of a product** is the sum of the orders. -/
theorem HasOrder.mul (hU : IsOpen U) :
    ∀ {r : ℕ} {k l : ι → ℝ} {f g : X × (ι → ℝ) → ℝ},
      ContDiffOn ℝ ∞ f (U ×ˢ univ.pi fun _ => Ioi 0) →
        ContDiffOn ℝ ∞ g (U ×ˢ univ.pi fun _ => Ioi 0) →
          HasOrder U r k f → HasOrder U r l g → HasOrder U r (k + l) fun z => f z * g z
  | 0, k, l, f, g, _, _, hf, hg => hasOrder_zero.2 fun x hx b => by
    obtain ⟨C, hC⟩ := hasOrder_zero.1 hf x hx b
    obtain ⟨C', hC'⟩ := hasOrder_zero.1 hg x hx b
    refine ⟨C * C', (hC.and hC').mono fun u hu t ht => ?_⟩
    rw [norm_mul]
    refine (mul_le_mul (hu.1 t ht) (hu.2 t ht) (norm_nonneg _)
      ((norm_nonneg _).trans (hu.1 t ht))).trans_eq ?_
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    rw [← Real.rpow_add (ht i).1, Pi.add_apply]
    ring_nf
  | r + 1, k, l, f, g, hfs, hgs, hf, hg => by
    have hO : IsOpen (U ×ˢ univ.pi fun _ : ι => Ioi (0 : ℝ)) :=
      hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
    have hd : ∀ {a : X × (ι → ℝ) → ℝ}, ContDiffOn ℝ ∞ a (U ×ˢ univ.pi fun _ => Ioi 0) →
        ∀ v, ContDiffOn ℝ ∞ (fun z => fderiv ℝ a z v) (U ×ˢ univ.pi fun _ => Ioi 0) :=
      fun ha v => (ha.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
    have he : ∀ v, EqOn (fun z => fderiv ℝ f z v * g z + f z * fderiv ℝ g z v)
        (fun z => fderiv ℝ (fun z => f z * g z) z v) (U ×ˢ univ.pi fun _ => Ioi 0) :=
      fun v z hz => by
        simp only [fderiv_fun_mul ((hfs.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
          ((hgs.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)), add_apply, smul_apply,
          smul_eq_mul]
        ring
    have hsum : ∀ v (m : ι → ℝ), HasOrder U r (k + m) (fun z => fderiv ℝ f z v) →
        HasOrder U r (l + m) (fun z => fderiv ℝ g z v) →
          HasOrder U r (k + l + m) fun z => fderiv ℝ (fun z => f z * g z) z v := fun v m h1 h2 => by
      refine (HasOrder.add hU ((hd hfs v).mul hgs) (hfs.mul (hd hgs v)) ?_ ?_).congr hU (he v)
      · rw [show k + l + m = (k + m) + l from add_right_comm k l m]
        exact HasOrder.mul hU (hd hfs v) hgs h1 hg.of_succ
      · rw [add_assoc]
        exact HasOrder.mul hU hfs (hd hgs v) hf.of_succ h2
    refine hasOrder_succ.2 ⟨HasOrder.mul hU hfs hgs hf.zero hg.zero, fun v => ?_, fun j =>
      hsum _ (Pi.single j 1) ((hasOrder_succ.1 hf).2.2 j) ((hasOrder_succ.1 hg).2.2 j)⟩
    simpa only [add_zero] using hsum (v, 0) 0
      (by simpa only [add_zero] using (hasOrder_succ.1 hf).2.1 v)
      (by simpa only [add_zero] using (hasOrder_succ.1 hg).2.1 v)

/-- A parameter by a linear map and some of the heights. -/
def restrictMap (π : X →L[ℝ] Y) (σ : ι' → ι) : X × (ι → ℝ) →L[ℝ] Y × (ι' → ℝ) :=
  π.prodMap (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (σ j))

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
@[simp] theorem restrictMap_apply (π : X →L[ℝ] Y) (σ : ι' → ι) (z : X × (ι → ℝ)) :
    restrictMap π σ z = (π z.1, fun j => z.2 (σ j)) :=
  rfl

/-- Growth passes to more parameters and more heights, of order zero in the new ones. -/
theorem HasOrder.comp_restrictMap (π : X →L[ℝ] Y) {σ : ι' → ι} (hσ : Injective σ)
    (hU : IsOpen U) (hU' : IsOpen U') (hπ : MapsTo π U U') :
    ∀ {r : ℕ} {k : ι' → ℝ} {G : Y × (ι' → ℝ) → W},
      ContDiffOn ℝ ∞ G (U' ×ˢ univ.pi fun _ => Ioi 0) → HasOrder U' r k G →
        HasOrder U r (∑ j, Pi.single (σ j) (k j)) (G ∘ restrictMap π σ)
  | 0, k, G, _, h => hasOrder_zero.2 fun x hx b => by
    obtain ⟨C, hC⟩ := hasOrder_zero.1 h (π x) (hπ hx) b
    refine ⟨C, ((π.continuous.tendsto x).eventually hC).mono fun u hu t ht => ?_⟩
    refine (hu (fun j => t (σ j)) fun j => ht _).trans_eq (congrArg _ ?_)
    refine Fintype.prod_of_injective σ hσ _ (fun i =>
      t i ^ (-(∑ j, (Pi.single (σ j) (k j) : ι → ℝ)) i))
      (fun i hi => ?_) fun j => ?_
    · simp only [Finset.sum_apply]
      rw [Finset.sum_eq_zero fun j _ => Pi.single_eq_of_ne (fun e => hi ⟨j, e.symm⟩) _, neg_zero,
        Real.rpow_zero]
    · simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single j (fun l _ hl => Pi.single_eq_of_ne (hσ.ne hl).symm _) (by simp),
        Pi.single_eq_same]
  | r + 1, k, G, hG, h => by
    have hO : IsOpen (U' ×ˢ univ.pi fun _ : ι' => Ioi (0 : ℝ)) :=
      hU'.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
    have hd : ∀ v, ContDiffOn ℝ ∞ (fun z => fderiv ℝ G z v)
        (U' ×ˢ univ.pi fun _ => Ioi 0) := fun v =>
      (hG.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
    set L := restrictMap π σ
    have he : ∀ v, EqOn ((fun z => fderiv ℝ G z (L v)) ∘ L) (fun z => fderiv ℝ (G ∘ L) z v)
        (U ×ˢ univ.pi fun _ => Ioi 0) := fun v z hz => by
      simp only [comp_apply]
      rw [fderiv_comp z ((hG.contDiffAt (hO.mem_nhds (show L z ∈ _ from
        ⟨hπ hz.1, fun j _ => hz.2 (σ j) (mem_univ _)⟩))).differentiableAt (by simp))
          L.differentiableAt, L.fderiv]
      rfl
    obtain ⟨h0, h1, h2⟩ := hasOrder_succ.1 h
    refine hasOrder_succ.2 ⟨HasOrder.comp_restrictMap π hσ hU hU' hπ hG h0,
      fun v => (HasOrder.comp_restrictMap π hσ hU hU' hπ (hd _) (h1 (π v))).congr hU
        fun z hz => ?_, fun i => ?_⟩
    · refine Eq.trans ?_ (he (v, 0) hz)
      simp [L, Pi.zero_def]
    by_cases hi : ∃ j, σ j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [show (∑ l, (Pi.single (σ l) (k l) : ι → ℝ)) + Pi.single (σ j) 1 =
          ∑ l, (Pi.single (σ l) ((k + Pi.single j 1 : ι' → ℝ) l) : ι → ℝ) by
        simp only [Pi.add_apply, Pi.single_add, Finset.sum_add_distrib]
        refine congrArg _ ?_
        rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp), Pi.single_eq_same]]
      refine (HasOrder.comp_restrictMap π hσ hU hU' hπ (hd _) (h2 j)).congr hU fun z hz => ?_
      refine Eq.trans ?_ (he (0, Pi.single (σ j) 1) hz)
      simp only [comp_apply, L, restrictMap_apply, map_zero]
      refine congrArg (fderiv ℝ G _) (Prod.ext rfl (funext fun l => ?_))
      by_cases hl : l = j <;> simp [hl, hσ.eq_iff]
    · refine HasOrder.congr hU hasOrder_const_zero fun z hz => ?_
      refine Eq.trans ?_ (he (0, Pi.single i 1) hz)
      simp only [comp_apply, L, restrictMap_apply, map_zero]
      rw [show (fun j => Pi.single (M := fun _ => ℝ) i 1 (σ j)) = 0 from
        funext fun j => Pi.single_eq_of_ne (fun e => hi ⟨j, e⟩) _, Prod.mk_zero_zero, map_zero]

/-- Growth below a bound passes to finite combinations. -/
theorem exists_order_sum {τ : Type*} (hU : IsOpen U) (β : ι → ℝ) (a : τ → ℝ) {r : ℕ}
    {G : τ → X × (ι → ℝ) → W} (s : Finset τ)
    (hG : ∀ i ∈ s, ContDiffOn ℝ ∞ (G i) (U ×ˢ univ.pi fun _ => Ioi 0))
    (h : ∀ i ∈ s, ∃ k, (∀ j, k j < β j) ∧ HasOrder U r k (G i)) :
    ∃ k, (∀ j, k j < β j) ∧ HasOrder U r k fun z => ∑ i ∈ s, a i • G i z := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨fun j => β j - 1, fun j => sub_one_lt _, by simpa using hasOrder_const_zero⟩
  | insert i s hi ih =>
    obtain ⟨k₁, hk₁, h₁⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨k₂, hk₂, h₂⟩ := ih (fun j hj => hG j (Finset.mem_insert_of_mem hj)) fun j hj =>
      h j (Finset.mem_insert_of_mem hj)
    refine ⟨fun j => max (k₁ j) (k₂ j), fun j => max_lt (hk₁ j) (hk₂ j), ?_⟩
    simp only [Finset.sum_insert hi]
    exact HasOrder.add hU ((hG i (Finset.mem_insert_self i s)).const_smul (a i))
      (ContDiffOn.sum fun j hj => (hG j (Finset.mem_insert_of_mem hj)).const_smul (a j))
      (((h₁.mono_order fun j => le_max_left _ _).const_smul hU (a i)
        (hG i (Finset.mem_insert_self i s))))
      (h₂.mono_order fun j => le_max_right _ _)

end Order

section Parts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p q m : ℕ} {κ κ' : Type*} {b : Basis κ ℝ X}
  {U : Set X} {θ : ℝ} {r : ℕ}

/-- Orders of the parts below `θ` times the numbers of normal vectors, with `r` derivatives. -/
def HasPartOrders (b : Basis κ ℝ X) (U : Set X) (θ : ℝ) (r : ℕ)
    (F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) : Prop :=
  ∀ (S : Finset ι) (c : S → Bool) (w : Fin p → κ ⊕ S), ∃ k : S → ℝ,
    (∀ i, k i < θ * normalCount w i) ∧
      HasOrder U r k fun z => strataPart S c F z fun s => heightVector b (w s)

variable {F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}

/-- Regularity along the strata gives orders below the numbers of normal vectors. -/
theorem IsStrataRegular.hasPartOrders (h : IsStrataRegular b U F) (r : ℕ) :
    HasPartOrders b U 1 r F := fun S c w => by
  simpa only [one_mul] using h.order S c w r

/-- Parts are linear. -/
theorem strataPart_sum_smul {τ : Type*} (s : Finset τ) (a : τ → ℝ)
    (G : τ → X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) (S : Finset ι) (c : S → Bool)
    (z : X × (S → ℝ)) :
    strataPart S c (fun y => ∑ i ∈ s, a i • G i y) z = ∑ i ∈ s, a i • strataPart S c (G i) z := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [strataPart, stratumSum, linearPullback, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun T _ => by ring

variable {τ : Type*} {s : Finset τ} {a : τ → ℝ}
  {G : τ → X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}

/-- Orders of the parts pass to finite combinations. -/
theorem HasPartOrders.sum_smul (hU : IsOpen U)
    (hG : ∀ i ∈ s, IsStrataRegular b U (G i)) (h : ∀ i ∈ s, HasPartOrders b U θ r (G i)) :
    HasPartOrders b U θ r fun y => ∑ i ∈ s, a i • G i y := fun S c w => by
  obtain ⟨k, hk, hord⟩ := exists_order_sum hU (fun j => θ * normalCount w j) a
    (G := fun i z => strataPart S c (G i) z fun l => heightVector b (w l)) s
    (fun i hi => (ContinuousAlternatingMap.apply ℝ (X × (S → ℝ)) ℝ
      fun l => heightVector b (w l)).contDiff.comp_contDiffOn ((hG i hi).contDiffOn S c))
    fun i hi => h i hi S c w
  exact ⟨k, hk, hord.congr hU fun z _ => by simp [strataPart_sum_smul]⟩

/-- **Regularity along the strata passes to finite combinations.** -/
theorem IsStrataRegular.sum_smul (hU : IsOpen U) (hG : ∀ i ∈ s, IsStrataRegular b U (G i)) :
    IsStrataRegular b U fun y => ∑ i ∈ s, a i • G i y where
  isOpen := hU
  contDiffOn S c := (ContDiffOn.sum fun i hi => ((hG i hi).contDiffOn S c).const_smul (a i)).congr
    fun z _ => strataPart_sum_smul s a G S c z
  order S c w r := by
    simpa only [one_mul] using
      HasPartOrders.sum_smul (a := a) hU hG (fun i hi => (hG i hi).hasPartOrders r) S c w

/-- A vector of a point or a height. -/
def pointVector : Y ⊕ ι → Y × (ι → ℝ) :=
  Sum.elim (fun y => (y, 0)) fun i => (0, Pi.single i 1)

/-- **The orders at all tuples of vectors of points and heights.** -/
theorem HasPartOrders.exists_order_apply [Fintype κ] (h : HasPartOrders b U θ r F)
    (hF : IsStrataRegular b U F) (S : Finset ι) (c : S → Bool) (v : Fin p → X ⊕ S) :
    ∃ k : S → ℝ, (∀ i, k i < θ * normalCount v i) ∧
      HasOrder U r k fun z => strataPart S c F z fun s => pointVector (v s) := by
  classical
  let co : Fin p → κ ⊕ S → ℝ := fun s => match v s with
    | Sum.inl y => Sum.elim (fun a => b.repr y a) fun _ => 0
    | Sum.inr j => Sum.elim (fun _ => 0) fun j' => if j' = j then 1 else 0
  have hco : ∀ s, pointVector (v s) = ∑ a, co s a • heightVector b a := fun s => by
    rcases hs : v s with y | j <;> simp only [co, hs, pointVector, heightVector,
      Fintype.sum_sum_type]
    · refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum, b.sum_repr]
    · refine Prod.ext ?_ ?_ <;> simp [ite_smul]
  set s₀ := (Finset.univ : Finset (Fin p → κ ⊕ S)).filter fun a => ∏ s, co s (a s) ≠ 0
  have hsame : ∀ a ∈ s₀, normalCount v = normalCount a := fun a ha => by
    have hne := Finset.prod_ne_zero_iff.1 (Finset.mem_filter.1 ha).2
    refine Finset.sum_congr rfl fun s _ => ?_
    have h0 := hne s (Finset.mem_univ s)
    rcases hs : v s with y | j <;> rcases has : a s with i' | j' <;>
      simp only [co, hs, has, Sum.elim_inl, Sum.elim_inr, ne_eq, not_true_eq_false] at h0
    · simp [normalOrder]
    · by_cases hj : j' = j
      · simp [normalOrder, hj]
      · simp [hj] at h0
  obtain ⟨k, hk, hord⟩ := exists_order_sum hF.isOpen (fun i => θ * normalCount v i)
    (fun a : Fin p → κ ⊕ S => ∏ s, co s (a s))
    (G := fun a z => strataPart S c F z fun s => heightVector b (a s)) s₀
    (fun a _ => (ContinuousAlternatingMap.apply ℝ (X × (S → ℝ)) ℝ
      fun s => heightVector b (a s)).contDiff.comp_contDiffOn (hF.contDiffOn S c))
    fun a ha => by
      obtain ⟨k, hk, h'⟩ := h S c a
      exact ⟨k, fun i => (hk i).trans_eq (by rw [hsame a ha]), h'⟩
  refine ⟨k, hk, hord.congr hF.isOpen fun z _ => ?_⟩
  simp only [funext hco]
  refine Eq.symm ?_
  rw [← ContinuousAlternatingMap.coe_toContinuousMultilinearMap, ContinuousMultilinearMap.map_sum]
  simp only [ContinuousMultilinearMap.map_smul_univ,
    ContinuousAlternatingMap.coe_toContinuousMultilinearMap, s₀]
  exact (Finset.sum_filter_of_ne fun a _ hne => left_ne_zero_of_smul hne).symm

omit [Fintype ι] in
/-- Fewer slots have fewer normal vectors. -/
theorem normalCount_comp_le (w : Fin m → κ ⊕ ι) {e : Fin p → Fin m} (he : Injective e) (i : ι) :
    normalCount (w ∘ e) i ≤ normalCount w i := by
  classical
  have hn : ∀ o : κ ⊕ ι, 0 ≤ normalOrder o i := fun o => by
    rcases o with a | a
    · simp [normalOrder]
    · simp only [normalOrder, Sum.elim_inr, Pi.single_apply]
      split <;> norm_num
  simp only [normalCount, Finset.sum_apply, comp_apply]
  rw [← Finset.sum_image (f := fun s => normalOrder (w s) i) fun x _ y _ hxy => he hxy]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => hn _

end Parts

section Product

variable {Y₁ Y₂ : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂]
  [NormedSpace ℝ Y₂] {p q m : ℕ} {U : Set X} {U₁ : Set Y₁} {U₂ : Set Y₂} {κ κ₁ κ₂ : Type*}
  {b : Basis κ ℝ X} {b₁ : Basis κ₁ ℝ Y₁} {b₂ : Basis κ₂ ℝ Y₂} {θ : ℝ} {r : ℕ}
  (h : p + q = m) (π₁ : X →L[ℝ] Y₁) (π₂ : X →L[ℝ] Y₂)
  (F₁ : Y₁ × (Unit → ℝ) → (Y₁ × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ)
  (F₂ : Y₂ × (Unit → ℝ) → (Y₂ × (Unit → ℝ)) [⋀^Fin q]→L[ℝ] ℝ)

/-- **The product in two heights** of two forms of one height each. -/
def heightWedge (z : X × (Fin 2 → ℝ)) : (X × (Fin 2 → ℝ)) [⋀^Fin m]→L[ℝ] ℝ :=
  h ▸ wedgeAt (linearPullback (restrictMap π₁ fun _ : Unit => (0 : Fin 2)) F₁ z)
    (linearPullback (restrictMap π₂ fun _ : Unit => (1 : Fin 2)) F₂ z)

/-- The one height, when `j` is in the set. -/
def heightsAt (j : Fin 2) (S : Finset (Fin 2)) : Finset Unit :=
  Finset.univ.filter fun _ => j ∈ S

@[simp] theorem mem_heightsAt {j : Fin 2} {S : Finset (Fin 2)} {u : Unit} :
    u ∈ heightsAt j S ↔ j ∈ S := by
  rw [heightsAt, Finset.mem_filter, and_iff_right (Finset.mem_univ u)]

/-- Its place in the set. -/
def heightIndex (j : Fin 2) (S : Finset (Fin 2)) (u : heightsAt j S) : S :=
  ⟨j, (Finset.mem_filter.1 u.2).2⟩

/-- The part of a factor, read in the parameter and the heights of the set. -/
def factorPart (π : X →L[ℝ] Y) (j : Fin 2) (S : Finset (Fin 2)) (c : S → Bool)
    (F : Y × (Unit → ℝ) → (Y × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) :
    X × (S → ℝ) → (X × (S → ℝ)) [⋀^Fin p]→L[ℝ] ℝ :=
  linearPullback (restrictMap π (heightIndex j S))
    (strataPart (heightsAt j S) (c ∘ heightIndex j S) F)

theorem injective_heightIndex (j : Fin 2) (S : Finset (Fin 2)) : Injective (heightIndex j S) :=
  fun u v _ => Subsingleton.elim u v

/-- An alternating sum of products over the two heights is the product of the sums. -/
theorem sum_powerset_heightsAt {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : A →L[ℝ] B →L[ℝ] C) (f : Finset Unit → A) (g : Finset Unit → B) (S : Finset (Fin 2)) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S \ T).card • L (f (heightsAt 0 T)) (g (heightsAt 1 T)) =
      L (∑ T ∈ (heightsAt 0 S).powerset, (-1 : ℝ) ^ (heightsAt 0 S \ T).card • f T)
        (∑ T ∈ (heightsAt 1 S).powerset, (-1 : ℝ) ^ (heightsAt 1 S \ T).card • g T) := by
  have e0 : heightsAt 0 ∅ = ∅ ∧ heightsAt 1 ∅ = ∅ ∧ heightsAt 0 {0} = {()} ∧
      heightsAt 1 {0} = ∅ ∧ heightsAt 0 {1} = ∅ ∧ heightsAt 1 {1} = {()} ∧
      heightsAt 0 {0, 1} = {()} ∧ heightsAt 1 {0, 1} = {()} := by decide
  obtain ⟨a, a', b0, b', c', c0, d, d'⟩ := e0
  have hU : ({()} : Finset Unit).powerset = {∅, {()}} := rfl
  obtain rfl | rfl | rfl | rfl : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by revert S; decide
  · simp [a, a']
  · rw [show ({0} : Finset (Fin 2)).powerset = {∅, {0}} from rfl]
    simp [a, a', b0, b', hU]
  · rw [show ({1} : Finset (Fin 2)).powerset = {∅, {1}} from rfl]
    simp [a, a', c', c0, hU]
  · rw [show ({0, 1} : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show (({0, 1} : Finset (Fin 2)) \ ∅).card = 2 from rfl,
      show (({0, 1} : Finset (Fin 2)) \ {0}).card = 1 from rfl,
      show (({0, 1} : Finset (Fin 2)) \ {1}).card = 1 from rfl]
    simp [a, a', b0, b', c', c0, d, d', hU]
    abel

/-- Keeping heights commutes with reading one of them. -/
theorem restrictMap_comp_keepHeights (π : X →L[ℝ] Y) (j : Fin 2) (S T : Finset (Fin 2))
    (c : S → Bool) :
    ((restrictMap π fun _ : Unit => j).comp (keepHeights T)).comp (signedHeights S c) =
      ((keepHeights (heightsAt j T)).comp
        (signedHeights (heightsAt j S) (c ∘ heightIndex j S))).comp
          (restrictMap π (heightIndex j S)) := by
  refine ContinuousLinearMap.ext fun z => ?_
  simp only [ContinuousLinearMap.comp_apply, restrictMap_apply, keepHeights_apply,
    signedHeights_apply]
  refine Prod.ext rfl (funext fun u => ?_)
  by_cases hT : j ∈ T
  · by_cases hS : j ∈ S
    · have e : ∀ q : heightsAt j S, heightIndex j S q = ⟨j, hS⟩ := fun _ => rfl
      by_cases hc : c ⟨j, hS⟩ <;> simp [hT, hS, hc, e]
    · simp [hT, hS]
  · simp [hT]

/-- A part of a factor as an alternating sum. -/
theorem factorPart_eq_sum (π : X →L[ℝ] Y) (j : Fin 2)
    (F : Y × (Unit → ℝ) → (Y × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) (S : Finset (Fin 2))
    (c : S → Bool) (z : X × (S → ℝ)) :
    factorPart π j S c F z = ∑ T ∈ (heightsAt j S).powerset,
      (-1 : ℝ) ^ (heightsAt j S \ T).card • linearPullback (restrictMap π (heightIndex j S))
        (linearPullback (signedHeights (heightsAt j S) (c ∘ heightIndex j S))
          (linearPullback (keepHeights T) F)) z :=
  ContinuousAlternatingMap.ext fun v => by
    simp [factorPart, strataPart, stratumSum, linearPullback]

/-- **The parts of the product** are the products of the parts. -/
theorem strataPart_heightWedge (S : Finset (Fin 2)) (c : S → Bool) (z : X × (S → ℝ)) :
    strataPart S c (heightWedge h π₁ π₂ F₁ F₂) z =
      h ▸ wedgeAt (factorPart π₁ 0 S c F₁ z) (factorPart π₂ 1 S c F₂ z) := by
  subst h
  obtain ⟨L, hL⟩ := WedgeAlgebra.exists_continuousBilinear_wedgeAt (E := X × (S → ℝ)) (A := ℝ)
    (p := p) (q := q)
  rw [factorPart_eq_sum π₁, factorPart_eq_sum π₂, ← hL, ← sum_powerset_heightsAt L
    (fun T => linearPullback (restrictMap π₁ (heightIndex 0 S))
      (linearPullback (signedHeights (heightsAt 0 S) (c ∘ heightIndex 0 S))
        (linearPullback (keepHeights T) F₁)) z)
    (fun T => linearPullback (restrictMap π₂ (heightIndex 1 S))
      (linearPullback (signedHeights (heightsAt 1 S) (c ∘ heightIndex 1 S))
        (linearPullback (keepHeights T) F₂)) z)]
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [hL, linearPullback_comp, ← restrictMap_comp_keepHeights]
  simp only [strataPart, stratumSum, linearPullback, heightWedge,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply]
  refine Finset.sum_congr rfl fun T _ => congrArg _ ?_
  simp [WedgeAlgebra.wedgeAt_apply, WedgeAlgebra.altSum, Function.comp_def]

/-- A part of a factor is smooth. -/
theorem contDiffOn_factorPart {π : X →L[ℝ] Y} {U' : Set Y} {κ' : Type*} {b' : Basis κ' ℝ Y}
    {F : Y × (Unit → ℝ) → (Y × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ} (hπ : MapsTo π U U')
    (hF : IsStrataRegular b' U' F) (j : Fin 2) (S : Finset (Fin 2)) (c : S → Bool) :
    ContDiffOn ℝ ∞ (factorPart π j S c F) (U ×ˢ univ.pi fun _ => Ioi 0) :=
  contDiffOn_linearPullback _ (hF.contDiffOn _ _) fun _ hz =>
    ⟨hπ hz.1, fun u _ => hz.2 (heightIndex j S u) (mem_univ _)⟩

/-- A coefficient of a part of a factor, at some of the coordinate vectors. -/
theorem exists_order_factorPart [Fintype κ₁] {π : X →L[ℝ] Y₁}
    {F : Y₁ × (Unit → ℝ) → (Y₁ × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ} (hθ : 0 ≤ θ) (hU : IsOpen U)
    (hπ : MapsTo π U U₁) (hF : IsStrataRegular b₁ U₁ F) (hk : HasPartOrders b₁ U₁ θ r F)
    (j : Fin 2) (S : Finset (Fin 2)) (c : S → Bool) (w : Fin m → κ ⊕ S) {e : Fin p → Fin m}
    (he : Injective e) :
    ∃ k : S → ℝ, (∀ i : S, ((i : Fin 2) = j → k i < θ * normalCount w i) ∧
        ((i : Fin 2) ≠ j → k i = 0)) ∧
      HasOrder U r k fun z => factorPart π j S c F z fun l => heightVector b (w (e l)) := by
  classical
  have hu : ∀ i : S, (i : Fin 2) = j → () ∈ heightsAt j S := fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hi ▸ i.2⟩
  let v : Fin p → Y₁ ⊕ heightsAt j S := fun l => match w (e l) with
    | Sum.inl a => Sum.inl (π (b a))
    | Sum.inr i => if hi : (i : Fin 2) = j then Sum.inr ⟨(), hu i hi⟩
        else Sum.inl 0
  have hv : ∀ l, restrictMap π (heightIndex j S) (heightVector b (w (e l))) =
      pointVector (v l) := fun l => by
    rcases hw : w (e l) with a | i <;> simp only [v, hw]
    · simp [heightVector, pointVector, Pi.zero_def]
    · by_cases hi : (i : Fin 2) = j
      · rw [dif_pos hi]
        refine Prod.ext (by simp [heightVector, pointVector]) (funext fun u => ?_)
        simp [heightVector, pointVector, Pi.single_apply, Subtype.ext_iff, heightIndex, hi]
      · rw [dif_neg hi]
        refine Prod.ext (by simp [heightVector, pointVector]) (funext fun u => ?_)
        simp [heightVector, pointVector, Subtype.ext_iff, heightIndex, Ne.symm hi]
  have hcount : ∀ u, normalCount v u = normalCount (w ∘ e) (heightIndex j S u) := fun u => by
    simp only [normalCount, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases hw : w (e l) with a | i <;> simp only [v, hw, comp_apply]
    · simp [normalOrder]
    · by_cases hi : (i : Fin 2) = j
      · simp [normalOrder, hi, Pi.single_apply, Subtype.ext_iff, heightIndex]
      · simp [normalOrder, hi, Subtype.ext_iff, heightIndex, Ne.symm hi]
  obtain ⟨k, hlt, hord⟩ :=
    hk.exists_order_apply hF (heightsAt j S) (c ∘ heightIndex j S) v
  refine ⟨∑ u, Pi.single (heightIndex j S u) (k u), fun i => ⟨fun hi => ?_, fun hi => ?_⟩, ?_⟩
  · have hi' : heightIndex j S ⟨(), hu i hi⟩ = i := Subtype.ext hi.symm
    rw [Finset.sum_apply, Finset.sum_eq_single (⟨(), hu i hi⟩ :
      heightsAt j S) (fun u _ hne => absurd (Subsingleton.elim _ _) hne)
      (fun hn => absurd (Finset.mem_univ _) hn), hi',
      Pi.single_eq_same]
    refine (hlt _).trans_le (mul_le_mul_of_nonneg_left ?_ hθ)
    rw [hcount, hi']
    exact normalCount_comp_le w he i
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun u _ => Pi.single_eq_of_ne
      (fun e' => hi (congrArg Subtype.val e')) _
  · refine (hord.comp_restrictMap π (injective_heightIndex j S) hU hF.isOpen hπ
      ((ContinuousAlternatingMap.apply ℝ (Y₁ × (heightsAt j S → ℝ)) ℝ
        fun l => pointVector (v l)).contDiff.comp_contDiffOn (hF.contDiffOn _ _))).congr hU
        fun z _ => ?_
    simp only [factorPart, linearPullback, comp_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [show (restrictMap π (heightIndex j S) ∘ fun l => heightVector b (w (e l))) =
      fun l => pointVector (v l) from funext hv]
    rfl

variable {π₁ π₂ F₁ F₂} (hπ₁ : MapsTo π₁ U U₁) (hπ₂ : MapsTo π₂ U U₂)
  (hF₁ : IsStrataRegular b₁ U₁ F₁) (hF₂ : IsStrataRegular b₂ U₂ F₂)

include hπ₁ hπ₂ hF₁ hF₂ in
/-- **Products keep orders of the parts.** -/
theorem HasPartOrders.heightWedge [Fintype κ₁] [Fintype κ₂] (hθ : 0 ≤ θ) (hU : IsOpen U)
    (h₁ : HasPartOrders b₁ U₁ θ r F₁) (h₂ : HasPartOrders b₂ U₂ θ r F₂) :
    HasPartOrders b U θ r (heightWedge h π₁ π₂ F₁ F₂) := fun S c w => by
  classical
  subst h
  choose k₁ hk₁ hord₁ using fun σ : Equiv.Perm (Fin (p + q)) =>
    exists_order_factorPart (b := b) hθ hU hπ₁ hF₁ h₁ 0 S c w
      (e := fun l => σ (Fin.castAdd q l)) (σ.injective.comp (Fin.castAdd_injective p q))
  choose k₂ hk₂ hord₂ using fun σ : Equiv.Perm (Fin (p + q)) =>
    exists_order_factorPart (b := b) hθ hU hπ₂ hF₂ h₂ 1 S c w
      (e := fun l => σ (Fin.natAdd p l)) (σ.injective.comp (Fin.natAdd_injective q p))
  set f₁ : Equiv.Perm (Fin (p + q)) → X × (S → ℝ) → ℝ := fun σ z =>
    factorPart π₁ 0 S c F₁ z fun l => heightVector b (w (σ (Fin.castAdd q l)))
  set f₂ : Equiv.Perm (Fin (p + q)) → X × (S → ℝ) → ℝ := fun σ z =>
    factorPart π₂ 1 S c F₂ z fun l => heightVector b (w (σ (Fin.natAdd p l)))
  have hs₁ : ∀ σ, ContDiffOn ℝ ∞ (f₁ σ) (U ×ˢ univ.pi fun _ => Ioi 0) := fun σ =>
    (ContinuousAlternatingMap.apply ℝ (X × (S → ℝ)) ℝ
      fun l => heightVector b (w (σ (Fin.castAdd q l)))).contDiff.comp_contDiffOn
      (contDiffOn_factorPart hπ₁ hF₁ 0 S c)
  have hs₂ : ∀ σ, ContDiffOn ℝ ∞ (f₂ σ) (U ×ˢ univ.pi fun _ => Ioi 0) := fun σ =>
    (ContinuousAlternatingMap.apply ℝ (X × (S → ℝ)) ℝ
      fun l => heightVector b (w (σ (Fin.natAdd p l)))).contDiff.comp_contDiffOn
      (contDiffOn_factorPart hπ₂ hF₂ 1 S c)
  obtain ⟨k, hk, hord⟩ := exists_order_sum hU (fun i => θ * normalCount w i)
    (fun σ : Equiv.Perm (Fin (p + q)) =>
      ((p.factorial : ℝ) * q.factorial)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℝ))
    (G := fun σ z => f₁ σ z * f₂ σ z) Finset.univ (fun σ _ => (hs₁ σ).mul (hs₂ σ)) fun σ _ =>
      ⟨k₁ σ + k₂ σ, fun i => by
        rcases Fin.exists_fin_two.1 ⟨(i : Fin 2), rfl⟩ with hi | hi
        · rw [Pi.add_apply, (hk₂ σ i).2 (by rw [hi]; decide), add_zero]
          exact (hk₁ σ i).1 hi
        · rw [Pi.add_apply, (hk₁ σ i).2 (by rw [hi]; decide), zero_add]
          exact (hk₂ σ i).1 hi,
        HasOrder.mul hU (hs₁ σ) (hs₂ σ) (hord₁ σ) (hord₂ σ)⟩
  refine ⟨k, hk, hord.congr hU fun z _ => ?_⟩
  simp only [strataPart_heightWedge, WedgeAlgebra.wedgeAt_apply, WedgeAlgebra.altSum, smul_eq_mul,
    Finset.mul_sum, f₁, f₂, comp_def, mul_assoc]

include hπ₁ hπ₂ hF₁ hF₂ in
/-- **Products are regular along the strata of both heights.** -/
theorem IsStrataRegular.heightWedge [Fintype κ₁] [Fintype κ₂] (hU : IsOpen U) :
    IsStrataRegular b U (SeamRegularisation.heightWedge h π₁ π₂ F₁ F₂) where
  isOpen := hU
  contDiffOn S c := by
    subst h
    obtain ⟨L, hL⟩ := WedgeAlgebra.exists_continuousBilinear_wedgeAt (E := X × (S → ℝ)) (A := ℝ)
      (p := p) (q := q)
    exact ((L.contDiff.comp_contDiffOn (contDiffOn_factorPart hπ₁ hF₁ 0 S c)).clm_apply
      (contDiffOn_factorPart hπ₂ hF₂ 1 S c)).congr fun z _ =>
        (strataPart_heightWedge rfl π₁ π₂ F₁ F₂ S c z).trans (hL _ _).symm
  order S c w r := by
    simpa only [one_mul] using HasPartOrders.heightWedge (b := b) h hπ₁ hπ₂ hF₁ hF₂ zero_le_one hU
      (hF₁.hasPartOrders r) (hF₂.hasPartOrders r) S c w

end Product

end QuantisationTheory.BVBFV.SeamRegularisation

end
