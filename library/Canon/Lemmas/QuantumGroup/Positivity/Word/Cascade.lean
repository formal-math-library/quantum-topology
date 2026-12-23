/-
The tower of a weight with a cascade of exchanges in every vertex.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Word.Antisymmetrise
import Canon.Lemmas.QuantumGroup.Positivity.Word.Operator

/-!
# The tower of a weight

After the cascade of exchanges in every vertex the weighted sum of a function of the first and
the current coordinates is, up to a sign that does not depend on the function, the sum over all
coordinates and all families of permutations of the levels, with signs, divided by the weights of
the coordinates in their blocks.  A polynomial in the classes of the nodes acts on these sums as
a polynomial in the first and the current coordinates.

## Main definitions and results

* `QuantumGroup.PositivityRoute.cascadeExchanges`, `QuantumGroup.PositivityRoute.Stage.tower`
* `QuantumGroup.PositivityRoute.total_tower`, `QuantumGroup.PositivityRoute.exists_kernel_total`
-/

open Finset HodgeRiemann

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [DecidableEq I] {ν : I → ℕ} {N : ℕ}

/-- The exchanges of a round in a vertex, the one at the lowest levels first. -/
def roundExchanges (i : I) : ∀ m, m < ν i → List (Exchange ν)
  | 0, _ => []
  | m + 1, h => roundExchanges i m (Nat.lt_of_succ_lt h) ++
      [⟨i, ⟨m, Nat.lt_of_succ_lt h⟩, ⟨m + 1, h⟩, rfl⟩]

/-- The exchanges of the rounds on the first `m` levels of a vertex, the longest round first. -/
def levelExchanges (i : I) : ∀ m, m ≤ ν i → List (Exchange ν)
  | 0, _ => []
  | m + 1, h => roundExchanges i m h ++ levelExchanges i m (Nat.le_of_succ_le h)

variable (ν) in
/-- The cascades of all vertices. -/
noncomputable def cascadeExchanges : List (Exchange ν) :=
  (univ : Finset I).toList.flatMap fun i => levelExchanges i (ν i) le_rfl

variable (ν N) in
/-- The stage after the cascades of all vertices. -/
@[reducible] noncomputable def Stage.tower : Stage ν N :=
  (Stage.base ν N).pushList (cascadeExchanges ν)

theorem Stage.isGood_tower : (Stage.tower ν N).IsGood :=
  Stage.isGood_base.pushList _

/-- The coordinates `z` with those at the levels of `i` replaced by `y`. -/
def replaceAt (z : Var ν → Fin N) (i : I) (y : Fin (ν i) → Fin N) : Var ν → Fin N :=
  fun v => if h : v.1 = i then y (Fin.cast (congrArg ν h) v.2) else z v

omit [Fintype I] in
theorem replaceAt_self (z : Var ν → Fin N) (i : I) (y : Fin (ν i) → Fin N) (r : Fin (ν i)) :
    replaceAt z i y ⟨i, r⟩ = y r := by
  simp [replaceAt]

omit [Fintype I] in
theorem exchange_replaceAt (z : Var ν → Fin N) (i : I) (y : Fin (ν i) → Fin N)
    (a b : Fin (ν i)) :
    exchange (replaceAt z i y) i a b = replaceAt z i (y ∘ Equiv.swap a b) := by
  rw [exchange_eq_comp]
  funext ⟨j, s⟩
  rcases eq_or_ne j i with rfl | hj
  · simp [replaceAt, Equiv.sigmaCongrRight, -Equiv.sigmaCongrRight_apply]
  · simp [replaceAt, hj]

omit [Fintype I] in
theorem replaceAt_comp (z : Var ν → Fin N) (i : I) (σ : Equiv.Perm (Fin (ν i))) :
    replaceAt z i ((fun r => z ⟨i, r⟩) ∘ σ) = z ∘ levelPerm ν (Pi.mulSingle i σ) := by
  funext ⟨j, s⟩
  rcases eq_or_ne j i with rfl | hj <;> simp_all [replaceAt, levelPerm]

variable {K : Type*} [Field K] (u : I × Fin N → K)

omit [Fintype I] in
theorem stepList_roundExchanges (z : Var ν → Fin N) (i : I) :
    ∀ (m : ℕ) (hm : m < ν i) (G : (Var ν → Fin N) → K) (y : Fin (ν i) → Fin N),
      stepList u (roundExchanges i m hm) G (replaceAt z i y) =
        Cascade.roundOp (fun x => -u (i, x)) m hm (fun y' => G (replaceAt z i y')) y := by
  intro m
  induction m with
  | zero => exact fun _ _ _ => rfl
  | succ m ih =>
    intro hm G y
    rw [roundExchanges, stepList_append, ih]
    simp only [Cascade.roundOp, stepList]
    congr 1
    funext y'
    simp only [stepAt, Cascade.step, exchange_replaceAt, replaceAt_self]
    ring

omit [Fintype I] in
theorem stepList_levelExchanges (z : Var ν → Fin N) (i : I) :
    ∀ (m : ℕ) (hm : m ≤ ν i) (G : (Var ν → Fin N) → K) (y : Fin (ν i) → Fin N),
      stepList u (levelExchanges i m hm) G (replaceAt z i y) =
        Cascade.cascade (fun x => -u (i, x)) m hm (fun y' => G (replaceAt z i y')) y := by
  intro m
  induction m with
  | zero => exact fun _ _ _ => rfl
  | succ m ih =>
    intro hm G y
    rw [levelExchanges, stepList_append, stepList_roundExchanges]
    simp only [Cascade.cascade]
    congr 1
    funext y'
    exact ih _ G y'

omit [Fintype I] in
/-- The cascade of one vertex antisymmetrises its levels. -/
theorem stepList_vertex (hu : Function.Injective u) (G : (Var ν → Fin N) → K)
    {z : Var ν → Fin N} (hz : IsDistinct z) (i : I) :
    stepList u (levelExchanges i (ν i) le_rfl) G z =
      (∑ σ : Equiv.Perm (Fin (ν i)), ((Equiv.Perm.sign σ : ℤ) : K) *
        G (z ∘ levelPerm ν (Pi.mulSingle i σ))) /
          Cascade.delta (fun x => -u (i, x)) (ν i) fun r => z ⟨i, r⟩ := by
  have hinj : Function.Injective ((fun x => -u (i, x)) ∘ fun r => z ⟨i, r⟩) := fun r s h =>
    hz i (Prod.ext_iff.1 (hu (neg_injective h))).2
  conv_lhs => rw [show z = replaceAt z i fun r => z ⟨i, r⟩ by
    simpa using (replaceAt_comp z i 1).symm]
  rw [stepList_levelExchanges, Cascade.cascade_apply _ _ _ _ _ hinj,
    show Cascade.perms (ν i) (ν i) = univ from
      eq_univ_of_forall fun σ => Cascade.mem_perms.2 fun r hr => absurd r.2 (not_lt.2 hr)]
  simp only [replaceAt_comp]

omit [Fintype I] [DecidableEq I] in
theorem levelPerm_mul (σ τ : ∀ i, Equiv.Perm (Fin (ν i))) :
    ⇑(levelPerm ν (σ * τ)) = levelPerm ν σ ∘ levelPerm ν τ := rfl

omit [DecidableEq I] in
theorem levelSign_mul (σ τ : ∀ i, Equiv.Perm (Fin (ν i))) :
    levelSign (σ * τ) = levelSign σ * levelSign τ := by
  simp [levelSign, prod_mul_distrib]

theorem levelSign_mulSingle (i : I) (σ : Equiv.Perm (Fin (ν i))) :
    levelSign (Pi.mulSingle i σ) = Equiv.Perm.sign σ := by
  rw [levelSign, Fintype.prod_eq_single i fun j hj => by simp [hj]]
  simp

/-- The cascades of the vertices in a list antisymmetrise their levels. -/
theorem stepList_flatMap (hu : Function.Injective u) :
    ∀ L : List I, L.Nodup → ∀ (G : (Var ν → Fin N) → K) {z : Var ν → Fin N}, IsDistinct z →
      stepList u (L.flatMap fun i => levelExchanges i (ν i) le_rfl) G z =
        (∑ σ ∈ Fintype.piFinset (fun i => if i ∈ L then univ else {1}),
          ((levelSign σ : ℤ) : K) * G (z ∘ levelPerm ν σ)) /
        (L.map fun i => Cascade.delta (fun x => -u (i, x)) (ν i) fun r => z ⟨i, r⟩).prod := by
  intro L
  induction L with
  | nil =>
    intro _ G z _
    have h : Fintype.piFinset (fun i : I => if i ∈ ([] : List I) then univ else {1}) =
        ({1} : Finset (∀ i, Equiv.Perm (Fin (ν i)))) := by
      ext σ; simp [funext_iff]
    rw [h]
    simp [stepList, levelSign, levelPerm]
  | cons i L ih =>
    intro hL G z hz
    obtain ⟨hiL, hL⟩ := List.nodup_cons.1 hL
    rw [List.flatMap_cons, stepList_append, stepList_vertex u hu _ hz, List.map_cons,
      List.prod_cons]
    have hd : ∀ τ : Equiv.Perm (Fin (ν i)),
        (L.map fun j => Cascade.delta (fun x => -u (j, x)) (ν j)
          fun r => (z ∘ levelPerm ν (Pi.mulSingle i τ)) ⟨j, r⟩).prod =
        (L.map fun j => Cascade.delta (fun x => -u (j, x)) (ν j) fun r => z ⟨j, r⟩).prod :=
      fun τ => congrArg List.prod <| List.map_congr_left fun j hj => by
        have : j ≠ i := fun h => hiL (h ▸ hj)
        simp [levelPerm, this]
    simp only [ih hL G (hz.comp _), hd, ← mul_div_assoc, ← sum_div, div_div, mul_sum]
    rw [← sum_product', mul_comm (Cascade.delta _ _ _) (List.prod _)]
    congr 1
    refine sum_bij' (fun p _ => Pi.mulSingle i p.1 * p.2)
      (fun σ _ => (σ i, Pi.mulSingle i (σ i)⁻¹ * σ)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨τ, σ⟩ hp
      simp only [mem_product, mem_univ, true_and, Fintype.mem_piFinset] at hp
      refine Fintype.mem_piFinset.2 fun j => ?_
      have := hp j
      rcases eq_or_ne j i with rfl | hj <;> simp_all
    · intro σ hσ
      simp only [Fintype.mem_piFinset] at hσ
      simp only [mem_product, mem_univ, true_and, Fintype.mem_piFinset]
      intro j
      have := hσ j
      rcases eq_or_ne j i with rfl | hj <;> simp_all
    · rintro ⟨τ, σ⟩ hp
      simp only [mem_product, mem_univ, true_and, Fintype.mem_piFinset] at hp
      have : σ i = 1 := by simpa [hiL] using hp i
      refine Prod.ext (by simp [this]) ?_
      funext j
      rcases eq_or_ne j i with rfl | hj <;> simp_all
    · intro σ _
      funext j
      rcases eq_or_ne j i with rfl | hj <;> simp_all
    · rintro ⟨τ, σ⟩ _
      rw [levelSign_mul, levelSign_mulSingle, levelPerm_mul, Function.comp_assoc, Units.val_mul,
        Int.cast_mul, mul_assoc]

/-- The sign of the cascades. -/
def cascadeSign (ν : I → ℕ) : ℤˣ := ∏ v : Var ν, (-1) ^ #(Ioi v.2)

omit [DecidableEq I] in
theorem prod_delta_eq (z : Var ν → Fin N) :
    ∏ i, Cascade.delta (fun x => -u (i, x)) (ν i) (fun r => z ⟨i, r⟩) =
      ((cascadeSign ν : ℤ) : K) * Stage.levelDelta u z := by
  simp only [Cascade.delta, Stage.levelDelta, cascadeSign, Fintype.prod_sigma, Units.coe_prod,
    Int.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun r _ => ?_
  simp only [Fin.is_lt, if_true, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one, ← prod_neg]
  exact prod_congr rfl fun s _ => by ring

omit [DecidableEq I] in
theorem cascadeSign_inv : ((cascadeSign ν : ℤ) : K)⁻¹ = ((cascadeSign ν : ℤ) : K) := by
  rcases Int.units_eq_one_or (cascadeSign ν) with h | h <;> simp [h]

/-- The cascades antisymmetrise all levels. -/
theorem stepList_cascadeExchanges (hu : Function.Injective u) (G : (Var ν → Fin N) → K)
    {z : Var ν → Fin N} (hz : IsDistinct z) :
    stepList u (cascadeExchanges ν) G z = ((cascadeSign ν : ℤ) : K) *
      (∑ σ, ((levelSign σ : ℤ) : K) * G (z ∘ levelPerm ν σ)) / Stage.levelDelta u z := by
  rw [cascadeExchanges, stepList_flatMap u hu _ (nodup_toList _) G hz, prod_map_toList,
    prod_delta_eq, show (Fintype.piFinset fun i => if i ∈ (univ : Finset I).toList then
      (univ : Finset (Equiv.Perm (Fin (ν i)))) else {1}) = univ from
      eq_univ_of_forall fun σ => Fintype.mem_piFinset.2 fun i => by simp,
    div_mul_eq_div_div, div_eq_mul_inv _ ((cascadeSign ν : ℤ) : K), cascadeSign_inv,
    mul_comm]

/-- At coordinates that repeat in a vertex the antisymmetrisation vanishes. -/
theorem sum_levelSign_eq_zero {β : Var ν → Fin N} (hβ : ¬IsDistinct β)
    (F : (Var ν → Fin N) → K) :
    ∑ σ, ((levelSign σ : ℤ) : K) * F (β ∘ levelPerm ν σ) = 0 := by
  obtain ⟨i, r, s, he, hne⟩ : ∃ i r s, β ⟨i, r⟩ = β ⟨i, s⟩ ∧ r ≠ s := by
    simpa [IsDistinct, Function.Injective] using hβ
  let τ : ∀ i, Equiv.Perm (Fin (ν i)) := Pi.mulSingle i (Equiv.swap r s)
  have hτ : β ∘ levelPerm ν τ = β := by
    rw [← exchange_eq_comp]
    funext v
    simp only [exchange, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2 <;> simp_all
  have hττ : τ * τ = 1 := by rw [← Pi.mulSingle_mul, Equiv.swap_mul_self, Pi.mulSingle_one]
  refine sum_involution (fun σ _ => τ * σ) (fun σ _ => ?_) (fun σ _ _ => ?_)
    (fun σ _ => mem_univ _) fun σ _ => by rw [← mul_assoc, hττ, one_mul]
  · rw [levelPerm_mul, ← Function.comp_assoc, hτ, levelSign_mul, levelSign_mulSingle,
      Equiv.Perm.sign_swap hne]
    simp
  · intro h
    have := congrFun h i
    simp [τ, hne] at this

open Classical in
/-- The weighted sum of a function of the first and the current coordinates over the tower. -/
theorem total_tower (hu : Function.Injective u)
    (F : (Var ν → Fin N) → (Var ν → Fin N) → K) :
    (Stage.tower ν N).total u
        (fun p => F ((Stage.tower ν N).start p) ((Stage.tower ν N).pos p)) =
      ((cascadeSign ν : ℤ) : K) * ∑ β, (∑ σ, ((levelSign σ : ℤ) : K) *
        F β (β ∘ levelPerm ν σ)) / Stage.blockWeight u β := by
  rw [Stage.isGood_base.total_pushList, Stage.total_base u hu, mul_sum,
    ← sum_filter_add_sum_filter_not (univ : Finset (Var ν → Fin N))
      (fun β : Var ν → Fin N => ∀ i, Function.Injective fun r => β ⟨i, r⟩),
    sum_eq_zero (s := univ.filter fun β : Var ν → Fin N => ¬∀ _, _) fun β hβ => by
      rw [sum_levelSign_eq_zero (mem_filter.1 hβ).2, zero_div, mul_zero], add_zero]
  refine sum_congr rfl fun β hβ => ?_
  have hz : (fun v : Var ν => (Stage.basePick ν N β (nodeIndex ν v)).2) = β := by
    funext v; simp [Stage.basePick]
  simp only [hz]
  rw [stepList_cascadeExchanges u hu _ (mem_filter.1 hβ).2,
    div_mul_cancel₀ _ (Stage.levelDelta_ne_zero hu (mem_filter.1 hβ).2), mul_div_assoc]

variable [Algebra ℝ K]

/-- Over the tower a polynomial in the classes of the nodes is a polynomial in the first and the
current coordinates. -/
theorem exists_kernel_total (hu : Function.Injective u)
    (g : MvPolynomial (Fin (Stage.tower ν N).numNodes) ℝ) :
    ∃ π : MvPolynomial (Var ν ⊕ Var ν) ℝ, ∀ F : (Var ν → Fin N) → (Var ν → Fin N) → K,
      (Stage.tower ν N).total u (fun p =>
          MvPolynomial.aeval ((Stage.tower ν N).nodeValue u p) g *
            F ((Stage.tower ν N).start p) ((Stage.tower ν N).pos p)) =
        (Stage.tower ν N).total u fun p =>
          evalPair u ((Stage.tower ν N).start p) ((Stage.tower ν N).pos p) π *
            F ((Stage.tower ν N).start p) ((Stage.tower ν N).pos p) := by
  classical
  obtain ⟨P, hP, hPd⟩ := Stage.exists_isFlagOperator_total hu (cascadeExchanges ν) g
  obtain ⟨π, hπ⟩ := hP.exists_kernel hu
  refine ⟨MvPolynomial.C ((cascadeSign ν : ℤ) : ℝ) * π, fun F => ?_⟩
  rw [hPd, total_tower u hu fun x y =>
    evalPair u x y (MvPolynomial.C ((cascadeSign ν : ℤ) : ℝ) * π) * F x y,
    Stage.total_base u hu, mul_sum,
    ← sum_filter_add_sum_filter_not (univ : Finset (Var ν → Fin N))
      (fun β : Var ν → Fin N => ∀ i, Function.Injective fun r => β ⟨i, r⟩),
    sum_eq_zero (s := univ.filter fun β : Var ν → Fin N => ¬∀ _, _) fun β hβ => by
      rw [sum_levelSign_eq_zero (mem_filter.1 hβ).2
        fun y => evalPair u β y _ * F β y, zero_div, mul_zero], add_zero]
  refine sum_congr rfl fun β hβ => ?_
  have hz : (fun v : Var ν => (Stage.basePick ν N β (nodeIndex ν v)).2) = β := by
    funext v; simp [Stage.basePick]
  simp only [hz]
  rw [hπ _ _ (mem_filter.1 hβ).2,
    div_mul_cancel₀ _ (Stage.levelDelta_ne_zero hu (mem_filter.1 hβ).2), mul_div_assoc']
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_mul, evalPair, MvPolynomial.aeval_C, map_intCast]
  rcases Int.units_eq_one_or (cascadeSign ν) with h | h <;> simp [h, mul_assoc]

end QuantumGroup.PositivityRoute
