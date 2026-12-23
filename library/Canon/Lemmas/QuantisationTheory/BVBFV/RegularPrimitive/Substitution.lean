/-
Operators with kernels applied to one field of a regular functional.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.Placed
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.PlacedKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.Slots

/-!
# Operators with kernels in a slot of a regular functional

An operator on the fields with a kernel on pairs puts the field at a new point and the kernel
between this point and the old one, which has no field left and is integrated out.  So a regular
functional stays regular, the sign of the parameters in front being that of moving the operator
past them.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.isLogSum_substituteKernel`
* `QuantisationTheory.BVBFV.RegularPrimitive.isLogSum_fieldProjection`
* `QuantisationTheory.BVBFV.RegularPrimitive.isLogSum_fieldHomotopy`
-/

open Module Function Manifold
open FieldTheoryResults.BVBFV
open scoped Manifold ContDiff
open _root_.BVBFV (HomForm PowerVector compositeDegree sideForms wedgeForm wedgeForm_apply
  wedgeValue degreeSum configurationIntegral wedgeValue_cons_congr wedgeValue_swap wedgeValue_smul
  wedgeValue_wedgeAt_cons wedgeValue_map_comp wedgeValue_of_degreeSum_ne
  configurationIntegral_mul_left configurationIntegral_congr)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

attribute [local instance] emptyChartedSpace emptyIsManifold

/-- The sum over a list of the first numbers. -/
theorem sum_map_take_finRange {k : ℕ} (i : Fin k) (f : Fin k → ℕ) :
    (((List.finRange k).take i).map f).sum = ∑ b ∈ Finset.univ.filter (fun b => b < i), f b := by
  rw [← List.sum_toFinset f ((List.nodup_finRange k).sublist (List.take_sublist _ _))]
  refine Finset.sum_congr (Finset.ext fun b => ?_) fun _ _ => rfl
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_take_iff_getElem, List.getElem_finRange]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact Fin.lt_def.2 (by simp at hj ⊢; omega)
  · exact fun h => ⟨b, by simp; omega, rfl⟩

/-- The parities of moving an operator of degree `δ` in the field `i`. -/
theorem sum_slot_parity {k : ℕ} (i : Fin k) (u q : Fin k → ZMod 2) (A δ : ZMod 2) :
    ∑ a, (u a + if a = i then δ else 0) * (A + ∑ b ∈ Finset.univ.filter (fun b => b < a),
        (q b + if b = i then δ else 0)) =
      ∑ a, u a * (A + δ + ∑ b ∈ Finset.univ.filter (fun b => b < a), q b) +
        δ * (∑ b ∈ Finset.univ.filter (fun b => b < i), u b) + δ * u i +
        δ * (A + ∑ b ∈ Finset.univ.filter (fun b => b < i), q b) := by
  have h : ∀ a, ∑ b ∈ Finset.univ.filter (fun b => b < a), (if b = i then δ else 0) =
      if i < a then δ else 0 := fun a => by simp [Finset.sum_ite_eq', Finset.mem_filter]
  simp only [Finset.sum_add_distrib, h]
  set P : Fin k → ZMod 2 := fun a => ∑ b ∈ Finset.univ.filter (fun b => b < a), q b
  have h2 : δ * (∑ b ∈ Finset.univ.filter (fun b => b < i), u b) + δ * u i +
      δ * (A + P i) =
      ∑ a, ((if a < i then δ * u a else 0) + (if a = i then δ * u a else 0) +
        if a = i then δ * (A + P a) else 0) := by
    simp [Finset.sum_add_distrib, Finset.sum_filter, Finset.mul_sum, P, mul_ite]
  rw [add_assoc, add_assoc, ← add_assoc (δ * ∑ _ ∈ _, _), h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h0 : (2 : ZMod 2) = 0 := rfl
  rcases lt_trichotomy a i with hl | rfl | hl
  · simp only [hl, hl.ne, hl.not_gt, if_true, if_false, P]
    linear_combination -(u a * δ) * h0
  · simp only [lt_irrefl, if_true, if_false, P]
    linear_combination -(u a * δ) * h0
  · simp only [hl, hl.ne', hl.not_gt, if_true, if_false, P]
    ring

/-- **The signs of the parameters** before and after putting an operator in the field `i`. -/
theorem negOnePow_slotSign {k n m d κ δ : ℕ} (i : Fin k) (D : Fin k → ℤ) (q q' : Fin k → ℕ)
    (hδ : (δ : ZMod 2) = (κ : ZMod 2) + n) (hr : q' i + n = q i + κ)
    (hq' : ∀ a, a ≠ i → q' a = q a) (hd : d + q' i ≤ m * n) :
    ((δ : ℤ) * ∑ b ∈ Finset.univ.filter (fun b => b < i), (D b - (q b : ℤ))).negOnePow *
      ((∑ a, (D a - (q' a : ℤ)) *
          ((m * n + d + ∑ b ∈ Finset.univ.filter (fun b => b < a), q' b : ℕ) : ℤ)).negOnePow *
        ((((∑ b ∈ Finset.univ.filter (fun b => b < i), q b) * q' i : ℕ) : ℤ).negOnePow *
          ((δ : ℤ) * (D i - (q i : ℤ)) + ((n * q i : ℕ) : ℤ)).negOnePow)) =
      (((δ + n) * (m * n + d) + n * δ : ℕ) : ℤ).negOnePow *
        ((∑ a, (D a - (q a : ℤ)) * (((m + 1) * n + (d + κ) +
            ∑ b ∈ Finset.univ.filter (fun b => b < a), q b : ℕ) : ℤ)).negOnePow *
          ((((∑ b ∈ Finset.univ.filter (fun b => b < i), q b) * q i : ℕ) : ℤ).negOnePow *
            (((m * n - (d + q' i)) * n : ℕ) : ℤ).negOnePow)) := by
  simp only [← Int.negOnePow_add]
  refine negOnePow_eq_of_cast ?_
  have hq : ∀ a, (q' a : ZMod 2) = (q a : ZMod 2) + if a = i then (δ : ZMod 2) else 0 := by
    intro a
    by_cases ha : a = i
    · subst ha
      rw [if_pos rfl, hδ]
      have h := congrArg (fun j : ℕ => (j : ZMod 2)) hr
      push_cast at h
      linear_combination h - (n : ZMod 2) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)
    · rw [if_neg ha, add_zero, hq' a ha]
  have hu : ∀ a, ((D a : ℤ) : ZMod 2) - (q' a : ZMod 2) =
      ((D a : ZMod 2) + (q a : ZMod 2)) + if a = i then (δ : ZMod 2) else 0 := fun a => by
    rw [hq, CharTwo.sub_eq_add, add_assoc]
  have hsum := sum_slot_parity i (fun a => (D a : ZMod 2) + (q a : ZMod 2))
    (fun a => (q a : ZMod 2)) ((m : ZMod 2) * n + d) δ
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_sub hd, Nat.cast_one, Int.cast_add,
    Int.cast_mul, Int.cast_sum, Int.cast_sub, Int.cast_natCast, Int.cast_one, hu]
  simp only [hq, if_true, CharTwo.sub_eq_add]
  rw [hsum]
  have hPE : ∑ a, ((D a : ZMod 2) + (q a : ZMod 2)) * (((m : ZMod 2) + 1) * n + (d + κ) +
      ∑ b ∈ Finset.univ.filter (fun b => b < a), (q b : ZMod 2)) =
      ∑ a, ((D a : ZMod 2) + (q a : ZMod 2)) * ((m : ZMod 2) * n + d + δ +
        ∑ b ∈ Finset.univ.filter (fun b => b < a), (q b : ZMod 2)) :=
    Finset.sum_congr rfl fun a _ => by rw [hδ]; ring
  rw [hPE]
  have h0 : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  set U := ∑ b ∈ Finset.univ.filter (fun b => b < i), ((D b : ZMod 2) + (q b : ZMod 2))
  set S := ∑ b ∈ Finset.univ.filter (fun b => b < i), (q b : ZMod 2)
  linear_combination ((δ : ZMod 2) * U + (δ : ZMod 2) * ((D i : ZMod 2) + (q i : ZMod 2)) -
    (δ : ZMod 2) * n + (δ : ZMod 2) * S - (m : ZMod 2) * (n : ZMod 2) ^ 2 - (n : ZMod 2) * d) * h0

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- A pair of numbers of points is injective. -/
theorem injective_pair {m : ℕ} (p : Fin m) : Injective ![p.castSucc, Fin.last m] := by
  have := (Fin.castSucc_lt_last p).ne
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

/-- The numbers other than `i`, in their order. -/
theorem finRange_eq_take_cons_drop {k : ℕ} (i : Fin k) :
    List.finRange k = (List.finRange k).take i ++ i :: (List.finRange k).drop (i + 1) ∧
      ∀ a ∈ (List.finRange k).take i ++ (List.finRange k).drop (i + 1), a ≠ i := by
  have h : List.finRange k = (List.finRange k).take i ++ i :: (List.finRange k).drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i (List.finRange k)]
    rw [List.drop_eq_getElem_cons (by simp), List.getElem_finRange]
    simp
  have hnd := List.nodup_finRange k
  rw [h, List.nodup_middle, List.nodup_cons] at hnd
  exact ⟨h, fun a ha e => hnd.1 (e ▸ ha)⟩

omit [IsManifold (𝓡 n) ∞ N] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- **One of many factors moved in front of the others**, behind a first factor. -/
theorem wedgeValue_ofFn_front {k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : Fin k → HomForm V) (i : Fin k) (e : HomForm V) {M : ℕ} (u : Fin M → V) :
    wedgeValue (e :: List.ofFn F) u =
      (-1) ^ ((∑ b ∈ Finset.univ.filter (fun b => b < i), (F b).1) * (F i).1) *
        wedgeValue (e :: F i ::
          ((List.finRange k).take i ++ (List.finRange k).drop (i + 1)).map F) u := by
  conv_lhs =>
    rw [List.ofFn_eq_map, (finRange_eq_take_cons_drop i).1, List.map_append, List.map_cons]
  rw [List.map_append]
  refine wedgeValue_cons_congr e ?_ (fun M v => ?_) u
  · simp only [degreeSum, _root_.BVBFV.degreeSum_append]
    omega
  · rw [wedgeValue_move_front, ← sum_map_take_finRange i fun b => (F b).1,
      ← _root_.BVBFV.degreeSum_map_mk (V := V) _ (fun b => (F b).1) fun b => (F b).2]

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N) {m d κ q : ℕ}
  {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}
  {K : (Fin 2 → N) → PowerVector n 2 [⋀^Fin κ]→L[ℝ] ℝ}
  {α : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin q]→L[ℝ] ℝ}

/-- A kernel and a field at a new point give zero if together they have degree below `n`. -/
theorem configurationIntegral_newPoint_eq_zero (hlow : q + κ < n) (p : Fin m)
    (L : List (Fin m × Σ e, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin e]→L[ℝ] ℝ)) :
    configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
      (wedgeValue (⟨d + κ, Manifold.wedgeAt (pointsPullback Fin.castSucc γ y)
          (pointsPullback ![p.castSucc, Fin.last m] K y)⟩ ::
        ⟨q, pointForm (Fin.last m) α y⟩ :: L.map fun f =>
          (⟨f.2.1, pointForm f.1.castSucc f.2.2 y⟩ : HomForm (PowerVector n (m + 1))))
        (fun s => (w s).2) : ℂ)) = 0 := by
  refine (configurationIntegral_congr (F' := fun _ _ _ => 0) fun _ y _ _ _ w => ?_).2.trans ?_
  swap
  · simp [configurationIntegral, _root_.BVBFV.configurationIntegrand]
  refine Complex.ofReal_eq_zero.2 ?_
  set others' := L.map fun f =>
    (⟨f.2.1, pointForm f.1.castSucc f.2.2 y⟩ : HomForm (PowerVector n (m + 1))) with hL'
  set R : PowerVector n (m + 1) →L[ℝ] PowerVector n m :=
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj a.castSucc
  by_cases hd : d + κ + (q + degreeSum others') = 0 * (n + 1) + (m + 1) * n
  swap
  · exact wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using hd) _
  set γ' : HomForm (PowerVector n (m + 1)) := ⟨d, pointsPullback Fin.castSucc γ y⟩ with hγ'
  have hrank : ∀ {M : ℕ} (u : Fin M → PowerVector n (m + 1)),
      wedgeValue (γ' :: others') u = 0 := by
    intro M u
    by_cases hM : degreeSum (γ' :: others') = M
    swap
    · exact wedgeValue_of_degreeSum_ne hM u
    have e : γ' :: others' = ((⟨d, γ (y ∘ Fin.castSucc)⟩ : HomForm (PowerVector n m)) ::
        L.map fun f => (⟨f.2.1, pointForm f.1 f.2.2 (y ∘ Fin.castSucc)⟩ :
          HomForm (PowerVector n m))).map (fun b : HomForm (PowerVector n m) => b.comp R) := by
      simp only [others', List.map_cons, List.map_map]
      rfl
    rw [e, wedgeValue_map_comp, ← wedgeForm_apply,
      eq_zero_of_finrank_lt (W := PowerVector n m) ?_ (wedgeForm M _)]
    · rfl
    · rw [← hM]
      simp only [finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, degreeSum, γ']
      rw [Nat.add_mul] at hd
      omega
  set a : HomForm (PowerVector n (m + 1)) :=
    ⟨κ, pointsPullback ![p.castSucc, Fin.last m] K y⟩ with ha
  set b : HomForm (PowerVector n (m + 1)) := ⟨q, pointForm (Fin.last m) α y⟩
  have h1 : ∀ {M : ℕ} (u : Fin M → PowerVector n (m + 1)),
      wedgeValue (b :: γ' :: others') u = 0 := fun u => by
    rw [wedgeValue_cons_congr b (l' := γ' :: others') (c := 0) rfl
      fun M v => by rw [hrank, zero_mul]]
    exact zero_mul _
  refine (wedgeValue_wedgeAt_cons γ' a _ _).trans ?_
  rw [wedgeValue_swap, wedgeValue_cons_congr a (l' := b :: γ' :: others') (c := 0)
    (by simp only [degreeSum]; omega) fun M u => by rw [wedgeValue_swap, h1, mul_zero, zero_mul]]
  simp

/-- **A kernel and a field at a new point, that point integrated out**, give the operator applied
to the field at the old point. -/
theorem configurationIntegral_newPoint (hn : 1 ≤ n) {r : ℕ} (hr : r + n = q + κ)
    (hγ : IsLogForm γ) (hK : IsLogForm K) (hα : IsSmoothForm (𝓡 n) α) (p : Fin m)
    (L : List (Fin m × Σ e, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin e]→L[ℝ] ℝ))
    (hL : ∀ f ∈ L, IsSmoothForm (𝓡 n) f.2.2) :
    configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
      (wedgeValue (⟨d + κ, Manifold.wedgeAt (pointsPullback Fin.castSucc γ y)
          (pointsPullback ![p.castSucc, Fin.last m] K y)⟩ ::
        ⟨q, pointForm (Fin.last m) α y⟩ :: L.map fun f =>
          (⟨f.2.1, pointForm f.1.castSucc f.2.2 y⟩ : HomForm (PowerVector n (m + 1))))
        (fun s => (w s).2) : ℂ)) =
      (((-1) ^ ((m * n - (d + r)) * n) : ℝ) : ℂ) *
        configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
          (wedgeValue (⟨d, γ y⟩ :: ⟨r, pointForm p (kernelValue oN K r α) y⟩ :: L.map fun f =>
            (⟨f.2.1, pointForm f.1 f.2.2 y⟩ : HomForm (PowerVector n m)))
            (fun s => (w s).2) : ℂ)) := by
  set η := kernelProduct K α r
  have hη : IsLogForm η := isLogForm_kernelProduct hK hα r
  set Γ : (Fin (m + 1) → N) → PowerVector n (m + 1) [⋀^Fin (d + r + n)]→L[ℝ] ℝ := fun z =>
    wedgeForm (d + r + n)
      [(⟨d, pointsPullback Fin.castSucc γ z⟩ : HomForm (PowerVector n (m + 1))),
        ⟨r + n, pointsPullback ![p.castSucc, Fin.last m] η z⟩]
  have hΓ : IsLogForm Γ := by
    refine isLogForm_wedgeForm [⟨d, pointsPullback Fin.castSucc γ⟩,
      ⟨r + n, pointsPullback ![p.castSucc, Fin.last m] η⟩] (fun f hf => ?_) _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    exacts [hγ.pointsPullback (Fin.castSucc_injective _), hη.pointsPullback (injective_pair _)]
  rw [← configurationIntegral_mul_left]
  refine Eq.trans ?_ ((configurationIntegral_forgetLastPoint oN hΓ L hL).trans
    (configurationIntegral_congr fun _ y _ _ _ w => ?_).2)
  · refine (configurationIntegral_congr fun _ y _ _ _ w => congrArg Complex.ofReal ?_).2
    refine (wedgeValue_wedgeAt_cons (⟨_, _⟩ : HomForm (PowerVector n (m + 1))) ⟨_, _⟩ _ _).trans ?_
    rw [wedgeValue_wedgeForm_cons _ _ (by simp [degreeSum]; omega)]
    refine (wedgeValue_cons_congr _ (c := 1) ?_ (fun M v => ?_) _).trans (one_mul _)
    · simp [degreeSum]
      omega
    · rw [one_mul, show pointsPullback ![p.castSucc, Fin.last m] η y = wedgeForm (r + n)
          [(⟨κ, pointsPullback ![p.castSucc, Fin.last m] K y⟩ :
            HomForm (PowerVector n (m + 1))), ⟨q, pointForm (Fin.last m) α y⟩]
          from ContinuousAlternatingMap.ext fun v => by
            rw [wedgeForm_apply]
            refine (wedgeForm_apply _ _).trans ?_
            exact (wedgeValue_map_comp _ (ContinuousLinearMap.pi fun i =>
              ContinuousLinearMap.proj (![p.castSucc, Fin.last m] i)) v).symm.trans rfl]
      exact ((wedgeValue_wedgeForm_cons [_, _] _ (by simp [degreeSum]; omega) v).trans rfl).symm
  · rw [← Complex.ofReal_mul]
    refine congrArg Complex.ofReal ((wedgeValue_smul [] _ _ _ _).trans (congrArg (_ * ·) ?_))
    rw [lastPointIntegral_placed oN hn γ hη, List.nil_append]
    exact (wedgeValue_wedgeAt_cons (⟨d, γ y⟩ : HomForm (PowerVector n m))
      ⟨r, pointForm p (kernelValue oN K r α) y⟩ _ _)

variable {ι : Type} {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- The place of the fields after putting the field `i` at a new point. -/
def movedPlace {k : ℕ} (t : CornerTerm n N k) (i a : Fin k) : Fin (t.points + 1) :=
  if a = i then Fin.last t.points else (t.place a).castSucc

/-- The form of a term times a kernel between the place of the field `i` and a new point. -/
def movedKernel {k κ : ℕ} (t : CornerTerm n N k) (i : Fin k)
    (K : (Fin 2 → N) → PowerVector n 2 [⋀^Fin κ]→L[ℝ] ℝ) (z : Fin (t.points + 1) → N) :
    PowerVector n (t.points + 1) [⋀^Fin (t.degree + κ)]→L[ℝ] ℝ :=
  Manifold.wedgeAt (pointsPullback Fin.castSucc t.kernel z)
    (pointsPullback ![(t.place i).castSucc, Fin.last _] K z)

/-- The fields other than the field `i`, with their places. -/
def otherFields {k : ℕ} (t : CornerTerm n N k) (i : Fin k) {c : Fin k → WordKind ι}
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    List (Fin t.points × Σ e, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin e]→L[ℝ] ℝ) :=
  ((List.finRange k).take i ++ (List.finRange k).drop (i + 1)).map fun a =>
    (t.place a, ⟨q a, (β a).1⟩)

/-- The integral with the field `i` moved to a new point, this field written first. -/
theorem configurationIntegral_movedField {k κ : ℕ} {c : Fin k → WordKind ι}
    (t : CornerTerm n N k) (i : Fin k)
    (K : (Fin 2 → N) → PowerVector n 2 [⋀^Fin κ]→L[ℝ] ℝ)
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
      (wedgeValue (⟨t.degree + κ, movedKernel t i K y⟩ :: List.ofFn fun a =>
        (⟨q a, pointForm (movedPlace t i a) (β a).1 y⟩ : HomForm (PowerVector n (t.points + 1))))
          (fun s => (w s).2) : ℂ)) =
      (((-1) ^ ((∑ b ∈ Finset.univ.filter (fun b => b < i), q b) * q i) : ℝ) : ℂ) *
      configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
        (wedgeValue (⟨t.degree + κ, movedKernel t i K y⟩ ::
          ⟨q i, pointForm (Fin.last _) (β i).1 y⟩ :: (otherFields t i q β).map fun f =>
            (⟨f.2.1, pointForm f.1.castSucc f.2.2 y⟩ :
              HomForm (PowerVector n (t.points + 1)))) (fun s => (w s).2) : ℂ)) := by
  rw [← configurationIntegral_mul_left]
  refine (configurationIntegral_congr fun _ y _ _ _ w => ?_).2
  rw [← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ((wedgeValue_ofFn_front _ i _ _).trans ?_)
  simp only [otherFields, List.map_map, Function.comp_def, movedPlace, if_true]
  refine congrArg (fun l => _ * wedgeValue (_ :: _ :: l) _) (List.map_congr_left fun a ha => ?_)
  rw [if_neg ((finRange_eq_take_cons_drop i).2 a ha)]

omit [T2Space N] [CompactSpace N] in
/-- The fields with another one at the number `i`, that one written first. -/
theorem wedgeValue_slot {k : ℕ} {c : Fin k → WordKind ι} (t : CornerTerm n N k) (i : Fin k)
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a)))
    (P : ∀ a, FieldValue n aPart (c a)) (hP' : ∀ a, a ≠ i → P a = ⟨q a, β a⟩)
    (y : Fin t.points → N) {M : ℕ} (u : Fin M → PowerVector n t.points) :
    wedgeValue (⟨t.degree, t.kernel y⟩ :: List.ofFn fun a =>
        (⟨(P a).1, pointForm (t.place a) (P a).2.1 y⟩ : HomForm (PowerVector n t.points))) u =
      (-1) ^ ((∑ b ∈ Finset.univ.filter (fun b => b < i), q b) * (P i).1) *
        wedgeValue ((⟨t.degree, t.kernel y⟩ : HomForm (PowerVector n t.points)) ::
          ⟨(P i).1, pointForm (t.place i) (P i).2.1 y⟩ :: (otherFields t i q β).map fun f =>
            (⟨f.2.1, pointForm f.1 f.2.2 y⟩ : HomForm (PowerVector n t.points))) u := by
  refine (wedgeValue_ofFn_front _ i _ u).trans ?_
  have hS : ∑ b ∈ Finset.univ.filter (fun b => b < i), (P b).1 =
      ∑ b ∈ Finset.univ.filter (fun b => b < i), q b :=
    Finset.sum_congr rfl fun b hb => by rw [hP' b (Finset.mem_filter.1 hb).2.ne]
  simp only [hS, otherFields, List.map_map, Function.comp_def]
  refine congrArg (fun l => _ * wedgeValue (_ :: _ :: l) _) (List.map_congr_left fun a ha => ?_)
  rw [hP' a ((finRange_eq_take_cons_drop i).2 a ha)]

/-- The old term with a multiple `z` of a form in the field `i`. -/
theorem configurationIntegral_slot {k r : ℕ} {c : Fin k → WordKind ι}
    (t : CornerTerm n N k) (i : Fin k) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a)))
    (P : ∀ a, FieldValue n aPart (c a)) (hP' : ∀ a, a ≠ i → P a = ⟨q a, β a⟩)
    (hr : (P i).1 = r) (z : ℝ) (φ : (x : N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ)
    (hφ : ∀ y v, (P i).2.1 y v = z * φ y (v ∘ Fin.cast hr.symm)) :
    configurationIntegral (emptyOrientation n) oN
        (t.integrand (fun a => (c a).inDegree (P a).1) fun a => (P a).2) =
      (((-1) ^ ((∑ b ∈ Finset.univ.filter (fun b => b < i), q b) * r) * z : ℝ) : ℂ) *
        configurationIntegral (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
          (wedgeValue (⟨t.degree, t.kernel y⟩ :: ⟨r, pointForm (t.place i) φ y⟩ ::
            (otherFields t i q β).map fun f =>
              (⟨f.2.1, pointForm f.1 f.2.2 y⟩ : HomForm (PowerVector n t.points)))
            (fun a => (w a).2) : ℂ) := by
  subst hr
  rw [← configurationIntegral_mul_left]
  refine (configurationIntegral_congr fun _ y _ _ _ w => ?_).2
  rw [← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ((wedgeValue_slot t i q β P hP' y _).trans ?_)
  rw [mul_assoc]
  refine congrArg (_ * ·) ?_
  rw [show pointForm (t.place i) (P i).2.1 y = z • pointForm (t.place i) φ y from
    ContinuousAlternatingMap.ext fun v => hφ _ _]
  exact wedgeValue_smul [(⟨t.degree, t.kernel y⟩ : HomForm (PowerVector n t.points))] _ _ _ _

/-- **One term with an operator in the field `i`** is the integral with the field at a new
point. -/
theorem value_substituteTerm (hn : 1 ≤ n) {k κ δ : ℕ}
    (hδ : (δ : ZMod 2) = (κ : ZMod 2) + n) {c : Fin k → WordKind ι}
    (t : CornerTerm n N k) (ht : IsLogForm t.kernel) (i : Fin k) (coeff : ℝ)
    {K : (Fin 2 → N) → PowerVector n 2 [⋀^Fin κ]→L[ℝ] ℝ} (hK : IsLogForm K)
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a)))
    (P : ∀ a, FieldValue n aPart (c a)) (hP' : ∀ a, a ≠ i → P a = ⟨q a, β a⟩)
    (hzero : q i + κ < n → (P i).2 = 0)
    (hdeg : n ≤ q i + κ → (P i).1 + n = q i + κ)
    (hval : n ≤ q i + κ → (P i).2.1 =
      (coeff * ((((δ : ℤ) * (compositeDegree n (c i).1 (c i).2.1.length - (q i : ℤ)) +
          ((n * q i : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ)) • kernelValue oN K (P i).1 (β i).1) :
    (((((δ : ℤ) * ∑ b ∈ Finset.univ.filter (fun b => b < i),
          (compositeDegree n (c b).1 (c b).2.1.length - (q b : ℤ))).negOnePow : ℤˣ) : ℤ) : ℂ) *
      t.value oN c (fun a => (P a).1) (fun a => (P a).2) =
      (t.weight * coeff * (((((δ + n) * (t.points * n + t.degree) + n * δ : ℕ) : ℤ).negOnePow :
          ℤˣ) : ℤ)) *
      ((((∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) *
          (((t.points + 1) * n + (t.degree + κ) +
            ∑ b ∈ Finset.univ.filter (fun b => b < a), q b : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) *
        configurationIntegral (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
          (wedgeValue (⟨t.degree + κ, movedKernel t i K y⟩ :: List.ofFn fun a =>
            (⟨q a, pointForm (movedPlace t i a) (β a).1 y⟩ :
              HomForm (PowerVector n (t.points + 1))))
              (fun s => (w s).2) : ℂ) := by
  have hLsmooth : ∀ f ∈ otherFields t i q β, IsSmoothForm (𝓡 n) f.2.2 := fun f hf => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
    exact (β a).2.1
  rw [CornerTerm.value, configurationIntegral_movedField]
  simp only [movedKernel]
  by_cases hlow : q i + κ < n
  · rw [configurationIntegral_newPoint_eq_zero oN hlow,
      configurationIntegral_slot t i q β P hP' rfl 0 (fun _ => 0) fun y v => by
        rw [hzero hlow]; exact (zero_mul _).symm]
    simp
  rw [not_lt] at hlow
  rw [configurationIntegral_newPoint oN hn (hdeg hlow) ht hK (β i).2.1 (t.place i) _ hLsmooth,
    configurationIntegral_slot t i q β P hP' rfl _ (kernelValue oN K (P i).1 (β i).1) fun y v => by
      rw [hval hlow]; rfl]
  by_cases hd : t.degree + (P i).1 ≤ t.points * n
  swap
  · have hJ : configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
        (wedgeValue (⟨t.degree, t.kernel y⟩ ::
          ⟨(P i).1, pointForm (t.place i) (kernelValue oN K (P i).1 (β i).1) y⟩ ::
            (otherFields t i q β).map fun f =>
              (⟨f.2.1, pointForm f.1 f.2.2 y⟩ : HomForm (PowerVector n t.points)))
          (fun a => (w a).2) : ℂ)) = 0 := by
      refine (configurationIntegral_congr (F' := fun _ _ _ => 0)
        fun _ y _ _ _ w => ?_).2.trans ?_
      · exact Complex.ofReal_eq_zero.2 (wedgeValue_of_degreeSum_ne
          (by simp only [degreeSum]; omega) _)
      · simp [configurationIntegral, _root_.BVBFV.configurationIntegrand]
    simp [hJ]
  have hs := congrArg (fun v : ℤˣ => ((v : ℤ) : ℂ)) (negOnePow_slotSign i
    (fun a => compositeDegree n (c a).1 (c a).2.1.length) q (fun a => (P a).1) hδ
    (hdeg hlow) (fun a ha => by rw [hP' a ha]) hd)
  simp only [Units.val_mul, Int.cast_mul, Int.coe_negOnePow_natCast, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at hs
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Int.coe_negOnePow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one,
    CornerTerm.parameterExponent] at hs ⊢
  generalize configurationIntegral (emptyOrientation n) oN _ = J
  linear_combination (t.weight * coeff * J) * hs

/-- **An operator with a kernel in one field of a regular functional gives one.** -/
theorem isLogSum_substituteKernel (hn : 1 ≤ n) {k κ δ : ℕ}
    (hδ : (δ : ZMod 2) = (κ : ZMod 2) + n) {c : Fin k → WordKind ι}
    {Φ : FieldFunction n N aPart c} (hΦ : IsLogSum oN c Φ) (i : Fin k) (coeff : ℝ)
    {K : (Fin 2 → N) → PowerVector n 2 [⋀^Fin κ]→L[ℝ] ℝ} (hK : IsLogForm K)
    (g : FieldValue n aPart (c i) → FieldValue n aPart (c i))
    (hzero : ∀ x, x.1 + κ < n → (g x).2 = 0)
    (hdeg : ∀ x, n ≤ x.1 + κ → (g x).1 + n = x.1 + κ)
    (hval : ∀ x, n ≤ x.1 + κ → (g x).2.1 =
      (coeff * ((((δ : ℤ) * (compositeDegree n (c i).1 (c i).2.1.length - (x.1 : ℤ)) +
          ((n * x.1 : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ)) • kernelValue oN K (g x).1 x.2.1) :
    IsLogSum oN c fun q β =>
      (((((δ : ℤ) * ∑ b ∈ Finset.univ.filter (fun b => b < i),
          (compositeDegree n (c b).1 (c b).2.1.length - (q b : ℤ))).negOnePow : ℤˣ) : ℤ) : ℂ) *
        substituteSlot Φ i g q β := by
  obtain ⟨ts, hts, hv⟩ := hΦ
  have key := isLogSum_listSum (oN := oN) (aPart := aPart) (c := c) ts.attach
    (fun t q β => (t.1.weight * coeff * (((((δ + n) * (t.1.points * n + t.1.degree) + n * δ : ℕ) : ℤ).negOnePow :
          ℤˣ) : ℤ)) *
      ((((∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) *
          (((t.1.points + 1) * n + (t.1.degree + κ) +
            ∑ b ∈ Finset.univ.filter (fun b => b < a), q b : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) *
        configurationIntegral (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
          (wedgeValue (⟨t.1.degree + κ, movedKernel t.1 i K y⟩ :: List.ofFn fun a =>
            (⟨q a, pointForm (movedPlace t.1 i a) (β a).1 y⟩ :
              HomForm (PowerVector n (t.1.points + 1))))
              (fun s => (w s).2) : ℂ))
    fun t _ => isLogSum_placed (movedPlace t.1 i)
      (((isLogForm_kernel (hts _ t.2).1 (hts _ t.2).2.1).pointsPullback
        (Fin.castSucc_injective _)).wedge (hK.pointsPullback (injective_pair _))) c _
  convert key using 1
  funext q β
  simp only [substituteSlot]
  rw [hv, ← List.sum_map_mul_left]
  conv_lhs => rw [← List.attach_map_subtype_val ts, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  exact value_substituteTerm hn hδ t.1 (isLogForm_kernel (hts _ t.2).1 (hts _ t.2).2.1) i coeff hK
    q β _ (fun a ha => Function.update_of_ne ha _ _)
    (fun h => by rw [Function.update_self]; exact hzero _ h)
    (fun h => by rw [Function.update_self]; exact hdeg _ h)
    fun h => by rw [Function.update_self]; exact hval _ h

/-- The operator of a linear combination of kernels. -/
theorem kernelValue_sum_smul {κ q : ℕ} {α : Type*} (A : Finset α) (z : α → ℝ)
    {Ks : α → (Fin 2 → N) → PowerVector n 2 [⋀^Fin κ]→L[ℝ] ℝ} (hKs : ∀ j, IsLogForm (Ks j))
    {φ : (x : N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ} (hφ : IsSmoothForm (𝓡 n) φ) (r : ℕ)
    (y : N) :
    kernelValue oN (fun x => ∑ j ∈ A, z j • Ks j x) r φ y =
      ∑ j ∈ A, z j • kernelValue oN (Ks j) r φ y := by
  have hsum : ∀ x, Injective x → kernelProduct (fun x => ∑ j ∈ A, z j • Ks j x) φ r x =
      ∑ j ∈ A, (z j • kernelProduct (Ks j) φ r) x := fun x _ => by
    classical
    induction A using Finset.induction with
    | empty =>
      ext v
      exact (wedgeForm_apply _ _).trans
        (_root_.BVBFV.wedgeValue_eq_zero_of_mem List.mem_cons_self _)
    | insert j A hj ih =>
      ext v
      simp only [Finset.sum_insert hj, ContinuousAlternatingMap.add_apply] at ih ⊢
      rw [← ih]
      simp only [kernelProduct, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        wedgeForm_apply]
      refine (_root_.BVBFV.wedgeValue_add [] _ _ _ v).trans ?_
      exact congrArg (· + _) (wedgeValue_smul [] _ _ _ v)
  obtain ⟨-, h⟩ := lastPointIntegral_eq_sum oN A (fun j => z j • kernelProduct (Ks j) φ r)
    (γ := kernelProduct (fun x => ∑ j ∈ A, z j • Ks j x) φ r) hsum
    (y := fun _ : Fin 1 => y) (injective_of_subsingleton _)
    fun j _ => integrableOn_lastPointDensity oN ((isLogForm_kernelProduct (hKs j) hφ r).smul _)
      (injective_of_subsingleton _)
  refine ContinuousAlternatingMap.ext fun v => ?_
  show (lastPointIntegral oN _ fun _ => y) (fun i _ => v i) = _
  refine (DFunLike.congr_fun h _).trans
    ((ContinuousAlternatingMap.sum_apply (M := PowerVector n 1) _ _).trans
      ((Finset.sum_congr rfl fun j _ => ?_).trans (ContinuousAlternatingMap.sum_apply _ _).symm))
  exact DFunLike.congr_fun (lastPointIntegral_smul oN (z j) (kernelProduct (Ks j) φ r) _) _

/-- **A kernel of the projection** of a homotopy, up to a sign that depends on the degree. -/
theorem exists_projectionKernel (hn : 1 ≤ n) {s : Set N} (S : SideHomotopy oN s) :
    ∃ K : (Fin 2 → N) → PowerVector n 2 [⋀^Fin n]→L[ℝ] ℝ, IsLogForm K ∧
      ∀ q (α : sideForms n N s q), kernelValue oN K q α.1 =
        ((-1 : ℝ) ^ (n * q)) • (S.projection q α).1 := by
  classical
  let Ks : (Σ a : Fin (n + 1), Fin (S.rank a)) → (Fin 2 → N) → PowerVector n 2 [⋀^Fin n]→L[ℝ] ℝ :=
    fun j z => wedgeForm n
      [(⟨(j.1 : ℕ), pointForm (0 : Fin 2) (S.left j.1 j.2).1 z⟩ : HomForm (PowerVector n 2)),
        ⟨n - j.1, pointForm (1 : Fin 2) (S.right j.1 j.2) z⟩]
  have hKs : ∀ j, IsLogForm (Ks j) := fun j => by
    refine isLogForm_wedgeForm [⟨_, pointForm (0 : Fin 2) (S.left j.1 j.2).1⟩,
      ⟨_, pointForm (1 : Fin 2) (S.right j.1 j.2)⟩] (fun f hf => ?_) n
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    exacts [isLogForm_pointForm _ (S.left j.1 j.2).2.1,
      isLogForm_pointForm _ (S.isSmoothForm_right _ _)]
  refine ⟨fun z => ∑ j, ((-1 : ℝ) ^ (n * j.1.1)) • Ks j z, ?_, fun q α => funext fun y => ?_⟩
  · have h := isLogForm_sum Finset.univ fun j _ => (hKs j).smul ((-1 : ℝ) ^ (n * j.1.1))
    convert h using 1
    funext z
    rw [Finset.sum_apply]
    rfl
  rcases le_or_gt q n with hq | hq
  swap
  · have h0 : ∀ θ : TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ, θ = 0 := fun θ =>
      eq_zero_of_finrank_lt (W := EuclideanSpace ℝ (Fin n))
        (by rw [finrank_euclideanSpace_fin]; exact hq) θ
    exact (h0 _).trans (h0 _).symm
  show _ = ((-1 : ℝ) ^ (n * q)) •
    (∑ j, formPairing oN (S.right q j) α.1 • S.left q j : sideForms n N s q).1 y
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    kernelValue_sum_smul Finset.univ _ hKs α.2.1, Fintype.sum_sigma,
    Finset.sum_eq_single (⟨q, Nat.lt_succ_of_le hq⟩ : Fin (n + 1)), Finset.smul_sum]
  · refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
    refine (kernelValue_pointForms oN (Nat.add_sub_cancel' hq) hn _ _ _ y).trans
      (congrArg (_ • ·) (ContinuousAlternatingMap.ext fun v => ?_))
    exact ((wedgeForm_apply (V := EuclideanSpace ℝ (Fin n)) _ v).trans
      (_root_.BVBFV.wedgeValue_singleton_apply _ _))
  · intro a _ ha
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [kernelValue_pointForms oN (Nat.add_sub_cancel' a.is_le) hn]
    refine smul_eq_zero_of_right _ (smul_eq_zero_of_right _ (dif_neg ?_))
    simp only [degreeSum, add_zero]
    exact fun e => ha (Fin.ext e)
  · exact fun hc => absurd (Finset.mem_univ _) hc

variable (H : ∀ inA : Bool, SideHomotopy oN (bif inA then aPart else aPartᶜ))

/-- **The projection in one field keeps regular functionals.** -/
theorem isLogSum_fieldProjection (hn : 1 ≤ n) {k : ℕ} {c : Fin k → WordKind ι}
    {Φ : FieldFunction n N aPart c} (hΦ : IsLogSum oN c Φ) (i : Fin k) :
    IsLogSum oN c (substituteSlot Φ i (fieldProjection H (c i))) := by
  obtain ⟨K, hK, hval⟩ := exists_projectionKernel hn (H (c i).1)
  have h := isLogSum_substituteKernel hn (δ := 0) (κ := n)
    (by rw [Nat.cast_zero, CharTwo.add_self_eq_zero]) hΦ i 1 hK (fieldProjection H (c i))
    (fun x hx => by omega) (fun x _ => rfl) fun x _ => ?_
  · simpa using h
  obtain ⟨q, α⟩ := x
  refine Eq.trans ?_ (congrArg (_ • ·) (hval q α)).symm
  refine Eq.trans (one_smul ℝ _).symm ((congrArg (· • _) ?_).trans (mul_smul _ _ _))
  simp [Int.natAbs_mul, ← mul_pow]

/-- **The homotopy in one field keeps regular functionals**, with the sign of moving it past the
parameters before it. -/
theorem isLogSum_fieldHomotopy (hn : 1 ≤ n) {k : ℕ} {c : Fin k → WordKind ι}
    {Φ : FieldFunction n N aPart c} (hΦ : IsLogSum oN c Φ) (i : Fin k) :
    IsLogSum oN c fun q β =>
      ((((∑ b ∈ Finset.univ.filter (fun b => b < i),
          (compositeDegree n (c b).1 (c b).2.1.length - (q b : ℤ))).negOnePow : ℤˣ) : ℤ) : ℂ) *
        substituteSlot Φ i (fieldHomotopy H (c i)) q β := by
  have h := isLogSum_substituteKernel hn (δ := 1) (κ := n - 1)
    (by rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']; omega) hΦ i
    ((H (c i).1).coeff * (-1) ^ (n - 1)) (H (c i).1).isLogForm_kernel (fieldHomotopy H (c i))
    ?_ ?_ ?_
  · simpa using h
  · rintro ⟨_ | q, α⟩ hq
    · rfl
    · exfalso; simp only at hq; omega
  · rintro ⟨_ | q, α⟩ hq <;> simp only [fieldHomotopy] at hq ⊢ <;> omega
  · rintro ⟨_ | q, α⟩ hq
    · exfalso; simp only at hq; omega
    show (((((compositeDegree n (c i).1 (c i).2.1.length - q).negOnePow : ℤˣ) : ℤ) : ℝ) •
      ((H (c i).1).coeff * (-1) ^ (n * q)) • kernelValue oN (H (c i).1).kernel q α.1) = _
    rw [smul_smul]
    refine congrArg (· • _) ?_
    show _ = _ * _
    rw [← Int.cast_negOnePow_natCast ℝ (n * q), ← Int.cast_negOnePow_natCast ℝ (n - 1),
      mul_left_comm, mul_assoc, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
      ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
    refine congrArg (fun v : ℤˣ => (H (c i).1).coeff * ((v : ℤ) : ℝ)) (negOnePow_eq_of_cast ?_)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    push_cast [Nat.add_sub_cancel]
    linear_combination -((m : ZMod 2)) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)

end QuantisationTheory.BVBFV.RegularPrimitive

end
