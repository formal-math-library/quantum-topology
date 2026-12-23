import Canon.Lemmas.WFoam.Eval.Symmetry
import Canon.Lemmas.WFoam.Unique.HeadInvariance
import Canon.Lemmas.WFoam.ShortArrowCentral

/-!
# The equations of the series of a crossing

The series `e^{±a}` of a crossing satisfies the Reidemeister equations in the algebras of arrow
diagrams on strands: overcrossings commute, the exponentials of the arrows of three strands
satisfy the Yang–Baxter equation by head invariance, inverse crossings cancel, and joining the
two strands of a crossing gives the exponential of a short arrow in both orders.

## Main results

* `WFoamB.ArrowAlgebra.commute_crossing_overs`, `yangBaxter_crossing`, `crossing_mul_crossing_not`.
* `WFoamB.ArrowAlgebra.rewordSeries_crossing_kink`.
-/

namespace WFoamB

open Diagram

namespace ArrowAlgebra

variable {K : Type*} [Field K] {n m k p q : ℕ}

/-- A product of joined series is the side by side union joined on the concatenated lists. -/
theorem rewordSeries_mul_rewordSeries {g : Fin n → List (Fin p)} {h : Fin n → List (Fin q)}
    (hg : IsRewiring g) (hh : IsRewiring h) {G : Fin n → List (Fin (p + q))} (hG : IsRewiring G)
    (hGgh : ∀ i, G i = (g i).map (Fin.castAdd q) ++ (h i).map (Fin.natAdd p)) (X : Series K p)
    (Y : Series K q) :
    rewordSeries K g hg X * rewordSeries K h hh Y = rewordSeries K G hG (tensorSeries X Y) := by
  rw [mul_eq_rewordSeries_tensorSeries, ← rewordSeries_tensorSeries hg hh,
    rewordSeries_rewordSeries]
  congr 2
  funext i
  simp only [hGgh, mergeRewire, sumRewire, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Fin.addCases_left, Fin.addCases_right]

theorem placeSeries_eq_rewordSeries (f : Fin k → Fin n) (hf : Function.Injective f)
    (X : Series K k) :
    placeSeries K f hf X = rewordSeries K (collect f) (isRewiring_collect f) X := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_rewordSeries, component_placeSeries, placeHom_apply]

/-- The product of two series drawn on some strands is their side by side union joined. -/
theorem rewordSeries_tensor_two (f₀ : Fin k → Fin n) (hf₀ : Function.Injective f₀)
    (f₁ : Fin m → Fin n) (hf₁ : Function.Injective f₁) {g : Fin n → List (Fin (k + m))}
    (hg : IsRewiring g) (h : ∀ i, g i = (collect f₀ i).map (Fin.castAdd m) ++
      (collect f₁ i).map (Fin.natAdd k)) (X : Series K k) (Y : Series K m) :
    rewordSeries K g hg (tensorSeries X Y) =
      placeSeries K f₀ hf₀ X * placeSeries K f₁ hf₁ Y := by
  rw [placeSeries_eq_rewordSeries, placeSeries_eq_rewordSeries,
    rewordSeries_mul_rewordSeries _ _ hg h]

/-- The product of three series drawn on some strands is their side by side union joined. -/
theorem rewordSeries_tensor_three (f₀ f₁ f₂ : Fin 2 → Fin n) (hf₀ : Function.Injective f₀)
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {g₀₁ : Fin n → List (Fin (2 + 2))} (hg₀₁ : IsRewiring g₀₁)
    (h₀₁ : ∀ i, g₀₁ i = (collect f₀ i).map (Fin.castAdd 2) ++ (collect f₁ i).map (Fin.natAdd 2))
    {g : Fin n → List (Fin (2 + 2 + 2))} (hg : IsRewiring g)
    (h : ∀ i, g i = (g₀₁ i).map (Fin.castAdd 2) ++ (collect f₂ i).map (Fin.natAdd (2 + 2)))
    (X Y Z : Series K 2) :
    rewordSeries K g hg (tensorSeries (tensorSeries X Y) Z) =
      placeSeries K f₀ hf₀ X * placeSeries K f₁ hf₁ Y * placeSeries K f₂ hf₂ Z := by
  rw [← rewordSeries_tensor_two f₀ hf₀ f₁ hf₁ hg₀₁ h₀₁, placeSeries_eq_rewordSeries f₂,
    rewordSeries_mul_rewordSeries _ _ hg h]

/-- The series `1` stays `1` under every switch. -/
theorem switchSeries_one (S : Fin n → Bool) :
    switchSeries K S (1 : Series K n) = 1 := by
  have he : ∀ X : Empty → Series K 2, ∀ Y : Empty → Series K 1, boxProd (K := K)
      (⟨fun z => IsEmpty.elim' inferInstance z, fun z => IsEmpty.elim' inferInstance z⟩ :
        BoxSlot Empty Empty ↪ Fin n) X Y = 1 := fun X Y => by
    simp [boxProd, Finset.univ_eq_empty]
  have h := switchSeries_boxProd (K := K)
    (⟨fun z => IsEmpty.elim' inferInstance z, fun z => IsEmpty.elim' inferInstance z⟩ :
      BoxSlot Empty Empty ↪ Fin n) S (fun z => z.elim) (fun z => z.elim)
  rwa [he, he] at h

variable (K) in
/-- An arrow between two of `n` strands as a series. -/
theorem component_placeSeries_arrowSeries [CharZero K] (f : Fin 2 → Fin n)
    (hf : Function.Injective f) (d : ℕ) :
    GradedCompletion.component (degreePart K n) d (placeSeries K f hf (arrowSeries K)) =
      if d = 1 then placeHom K f hf (of K (StrandDiagram.arrow 0 1)) else 0 := by
  rw [component_placeSeries, arrowSeries, GradedCompletion.component_ofHomogeneous]
  split_ifs
  · simp [homogeneous, show (StrandDiagram.arrow 0 1 : StrandDiagram 2).degree = 1 by decide]
  · exact map_zero _

/-- Series of degree one commute when their terms do. -/
theorem commute_of_component_eq_ite {x y : Series K n} {a b : ArrowAlgebra K n}
    (hx : ∀ d, GradedCompletion.component (degreePart K n) d x = if d = 1 then a else 0)
    (hy : ∀ d, GradedCompletion.component (degreePart K n) d y = if d = 1 then b else 0)
    (h : Commute a b) : Commute x y := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul]
  conv_rhs => rw [← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap, hx, hy]
  split_ifs <;> first | exact h.eq | simp

/-- Two arrows with their tails on one strand commute. -/
theorem commute_arrow_overs :
    Commute (placeHom K ![0, 1] (by decide) (of K (StrandDiagram.arrow 0 1)) :
        ArrowAlgebra K 3)
      (placeHom K ![0, 2] (by decide) (of K (StrandDiagram.arrow 0 1))) := by
  rw [placeHom_of, placeHom_of, show (StrandDiagram.arrow 0 1 : StrandDiagram 2).reword
    (collect ![(0 : Fin 3), 1]) = StrandDiagram.arrow 0 1 by decide,
    show (StrandDiagram.arrow 0 1 : StrandDiagram 2).reword
    (collect ![(0 : Fin 3), 2]) = StrandDiagram.arrow 0 2 by decide]
  change _ * _ = _ * _
  rw [← of_mul, ← of_mul]
  let D : StrandDiagram 3 := ⟨![[Sum.inl 1, Sum.inl 0], [Sum.inr 1], [Sum.inr 0]], by decide⟩
  refine (of_eq_of_rename' (D' := D) (fun i => 1 - i) (by decide)).trans
    (of_eq_of_perm_tails fun j => ?_)
  fin_cases j
  · exact Or.inr (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)

section Exp

variable [CharZero K]

/-- A crossing drawn on two strands is the exponential of the arrow drawn there. -/
theorem placeSeries_crossingSeries (f : Fin 2 → Fin n) (hf : Function.Injective f) (s : Bool) :
    placeSeries K f hf (crossingSeries K s) = GradedCompletion.exp
      (if s then placeSeries K f hf (arrowSeries K) else -placeSeries K f hf (arrowSeries K)) := by
  have h := GradedCompletion.map_exp (placeHom K f hf) (placeHom_mem_degreePart f hf)
    (if s then arrowSeries K else -arrowSeries K)
  refine h.trans ?_
  cases s
  · exact congrArg GradedCompletion.exp (map_neg (placeSeries K f hf) (arrowSeries K))
  · rfl

theorem component_zero_signed (f : Fin 2 → Fin n) (hf : Function.Injective f) (s : Bool) :
    GradedCompletion.component (degreePart K n) 0
      (if s then placeSeries K f hf (arrowSeries K) else -placeSeries K f hf (arrowSeries K)) =
      0 := by
  cases s
  · rw [if_neg (by decide), map_neg, component_placeSeries_arrowSeries, if_neg (by decide),
      neg_zero]
  · rw [if_pos rfl, component_placeSeries_arrowSeries, if_neg (by decide)]

/-- Overcrossings commute. -/
theorem commute_crossing_overs (s t : Bool) :
    Commute (placeSeries K ![0, 1] (by decide) (crossingSeries K s) : Series K 3)
      (placeSeries K ![0, 2] (by decide) (crossingSeries K t)) := by
  rw [placeSeries_crossingSeries, placeSeries_crossingSeries]
  refine GradedCompletion.commute_exp (component_zero_signed _ _ s) (component_zero_signed _ _ t) ?_
  have h := commute_of_component_eq_ite
    (component_placeSeries_arrowSeries K ![(0 : Fin 3), 1] (by decide))
    (component_placeSeries_arrowSeries K ![(0 : Fin 3), 2] (by decide)) commute_arrow_overs
  cases s <;> cases t <;> first | exact h | exact h.neg_left | exact h.neg_right |
    exact h.neg_left.neg_right

/-- The Yang–Baxter equation for crossings of one sign, strand `0` on top and strand `2` at the
bottom. -/
theorem yangBaxter_crossing (s : Bool) :
    (placeSeries K ![0, 1] (by decide) (crossingSeries K s) *
        placeSeries K ![0, 2] (by decide) (crossingSeries K s) *
          placeSeries K ![1, 2] (by decide) (crossingSeries K s) : Series K 3) =
      placeSeries K ![1, 2] (by decide) (crossingSeries K s) *
        placeSeries K ![0, 2] (by decide) (crossingSeries K s) *
          placeSeries K ![0, 1] (by decide) (crossingSeries K s) := by
  set x := placeSeries K ![(0 : Fin 3), 1] (by decide) (arrowSeries K) with hx
  set y := placeSeries K ![(0 : Fin 3), 2] (by decide) (arrowSeries K) with hy
  set z := placeSeries K ![(1 : Fin 3), 2] (by decide) (arrowSeries K) with hz
  have hhead : Commute (x + y) z := by
    have hsum := commute_sum_arrow_placeHom K ![(1 : Fin 3), 2] (by decide) (q := 0) (by decide)
      (of K (StrandDiagram.arrow 0 1))
    refine commute_of_component_eq_ite
      (a := ∑ j, of K (StrandDiagram.arrow 0 (![(1 : Fin 3), 2] j)))
      (b := placeHom K ![(1 : Fin 3), 2] (by decide) (of K (StrandDiagram.arrow 0 1)))
      (fun d => ?_) (component_placeSeries_arrowSeries K _ _) hsum
    rw [map_add, hx, hy, component_placeSeries_arrowSeries, component_placeSeries_arrowSeries,
      Fin.sum_univ_two, placeHom_of, placeHom_of,
      show (StrandDiagram.arrow 0 1 : StrandDiagram 2).reword (collect ![(0 : Fin 3), 1]) =
        StrandDiagram.arrow 0 1 by decide,
      show (StrandDiagram.arrow 0 1 : StrandDiagram 2).reword (collect ![(0 : Fin 3), 2]) =
        StrandDiagram.arrow 0 2 by decide]
    split_ifs <;> simp
  have hcomm : Commute (placeSeries K ![(0 : Fin 3), 1] (by decide) (crossingSeries K s) *
      placeSeries K ![(0 : Fin 3), 2] (by decide) (crossingSeries K s))
      (placeSeries K ![(1 : Fin 3), 2] (by decide) (crossingSeries K s)) := by
    rw [placeSeries_crossingSeries, placeSeries_crossingSeries, placeSeries_crossingSeries,
      ← GradedCompletion.exp_add (component_zero_signed _ _ s) (component_zero_signed _ _ s)]
    · refine GradedCompletion.commute_exp ?_ (component_zero_signed _ _ s) ?_
      · rw [map_add, component_zero_signed, component_zero_signed, add_zero]
      · cases s
        · simp only [Bool.false_eq_true, if_false, ← neg_add]
          exact hhead.neg_left.neg_right
        · exact hhead
    · have h := commute_of_component_eq_ite
        (component_placeSeries_arrowSeries K ![(0 : Fin 3), 1] (by decide))
        (component_placeSeries_arrowSeries K ![(0 : Fin 3), 2] (by decide)) commute_arrow_overs
      cases s
      · exact h.neg_left.neg_right
      · exact h
  exact hcomm.eq.trans ((congrArg _ (commute_crossing_overs s s).eq).trans (mul_assoc _ _ _).symm)

/-- Crossings of opposite signs cancel. -/
theorem crossing_mul_crossing_not (s : Bool) :
    crossingSeries K s * crossingSeries K (!s) = 1 := by
  have h0 : GradedCompletion.component (degreePart K 2) 0 (arrowSeries K) = 0 := by
    rw [arrowSeries, GradedCompletion.component_ofHomogeneous, if_neg (by decide)]
  cases s
  · simpa [crossingSeries] using
      GradedCompletion.exp_mul_exp_neg (x := -arrowSeries K) (by rw [map_neg, h0, neg_zero])
  · simpa [crossingSeries] using GradedCompletion.exp_mul_exp_neg h0

end Exp

/-! ### Kinks -/

/-- Joining the two strands of a power of an arrow, tails first, gives the power of the short
arrow. -/
theorem reword_kink_pow (d : ℕ)
    (hg : IsRewiring (fun _ => [0, 1] : Fin 1 → List (Fin 2))) :
    reword K _ hg (of K ((StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ d)) =
      of K (StrandDiagram.arrow 0 0 : StrandDiagram 1) ^ d := by
  induction d with
  | zero =>
    rw [pow_zero, pow_zero, show of K (1 : StrandDiagram 2) = 1 by
      rw [of, ← MonoidAlgebra.one_def, map_one], reword_one]
  | succ d ih =>
    set P : StrandDiagram 2 := (StrandDiagram.arrow 0 1) ^ d with hP
    have hval := pow_arrow_val d
    have hdeg : P.degree = d := by
      unfold StrandDiagram.degree
      rw [hP, pow_arrow_val]
      simp [ArrowWord.degree, ArrowWord.ends, List.finRange_succ]
      omega
    -- a short arrow above the tails, renumbered
    have hv' : ArrowWord.IsValid (![(List.range d).map (fun i => Sum.inl (i + 1)) ++ [Sum.inl 0],
        (List.range (d + 1)).map Sum.inr] : Fin 2 → List (ℕ ⊕ ℕ)) := by
      refine (ArrowWord.isValid_of_perm (d := d + 1) ?_).2
      refine List.Perm.trans ?_ (List.flatMap_append_perm (List.range (d + 1))
        (fun a => [Sum.inl a]) fun a => [Sum.inr a])
      simp only [ArrowWord.ends, List.finRange_succ, List.finRange_zero, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine List.Perm.append ?_ (List.Perm.of_eq (by simp [← List.map_eq_flatMap]))
      rw [List.range_succ_eq_map, ← List.map_eq_flatMap, List.map_cons, List.map_cons, List.map_map,
        Matrix.cons_val_zero, List.map_map]
      exact List.perm_append_singleton _ _
    have hnew : reword K _ hg (of K (P * StrandDiagram.arrow 0 0)) =
        reword K _ hg (of K ((StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ (d + 1))) := by
      rw [reword_of, reword_of]
      have hEv : ((StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ (d + 1)).1 =
          ![(List.range (d + 1)).map Sum.inl, (List.range (d + 1)).map Sum.inr] :=
        pow_arrow_val (d + 1)
      set D' : StrandDiagram 2 := ⟨_, hv'⟩
      have e1 : of K (D'.reword fun _ : Fin 1 => [0, 1]) =
          of K (((StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ (d + 1)).reword
            fun _ : Fin 1 => [0, 1]) := by
        rw [← reword_of _ hg, ← reword_of _ hg]
        congr 1
        refine of_eq_of_perm_tails fun j => ?_
        fin_cases j
        · refine Or.inr ⟨?_, ?_⟩
          · rw [hEv]
            change ((List.range d).map (fun i => Sum.inl (i + 1)) ++ [Sum.inl 0]).Perm
              ((List.range (d + 1)).map Sum.inl)
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            exact List.perm_append_singleton _ _
          · rw [hEv]
            intro z hz
            obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
            rfl
        · exact Or.inl (by rw [hEv]; rfl)
      rw [← e1]
      refine of_eq_of_rename' (fun i => if i = d then 0 else i + 1) ?_
      rw [StrandDiagram.reword_val hg]
      funext i
      unfold ArrowWord.rename
      rw [StrandDiagram.reword_val hg]
      have hst : (P * StrandDiagram.arrow 0 0).1 =
          ![(List.range d).map Sum.inl ++ [Sum.inl d, Sum.inr d], (List.range d).map Sum.inr] := by
        change (StrandDiagram.stack _ _).1 = _
        rw [StrandDiagram.stack_val, hdeg, hP, pow_arrow_val,
          show (StrandDiagram.arrow 0 0 : StrandDiagram 2).1 = ![[Sum.inl 0, Sum.inr 0], []]
            by decide]
        funext j
        fin_cases j <;> simp
      simp [hst, D', List.range_succ_eq_map, Function.comp_def]
      have he : ∀ c : ℕ → ℕ ⊕ ℕ, (List.range d).map (fun x => c (if x = d then 0 else x + 1)) =
          (List.range d).map fun x => c (x + 1) := fun c =>
        List.map_congr_left fun x hx => by simp [Nat.ne_of_lt (List.mem_range.1 hx)]
      rw [he Sum.inl, he Sum.inr]
    rw [← hnew, of_mul, ← (commute_of_arrow_self K 0 (of K P)).eq, ← of_mul, reword_of,
      pow_succ', ← ih, reword_of, ← of_mul]
    congr 1
    apply Subtype.ext
    rw [StrandDiagram.reword_val hg]
    change _ = (StrandDiagram.stack _ _).1
    rw [StrandDiagram.stack_val, StrandDiagram.reword_val hg]
    funext i
    rw [show (StrandDiagram.arrow 0 0 * P : StrandDiagram 2).1 = _ from
      StrandDiagram.stack_val _ _, show (StrandDiagram.arrow 0 0 : StrandDiagram 2).1 =
      ![[Sum.inl 0, Sum.inr 0], []] by decide, show (StrandDiagram.arrow 0 0 : StrandDiagram 1).1 =
      fun _ => [Sum.inl 0, Sum.inr 0] by decide]
    simp [hval, hP, show (StrandDiagram.arrow 0 0 : StrandDiagram 2).degree = 1 by decide,
      show (StrandDiagram.arrow 0 0 : StrandDiagram 1).degree = 1 by decide]

/-- The short arrow read backwards is the short arrow. -/
theorem of_reverseOn_arrow_self :
    of K ((StrandDiagram.arrow 0 0 : StrandDiagram 1).reverseOn fun _ => true) =
      of K (StrandDiagram.arrow 0 0) := by
  have h := (respects_of (K := K) (n := 1)).ri (StrandDiagram.arrow 0 0) 0 (by decide)
  simp only [sumTerms, StrandDiagram.riTerms, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Int.cast_one, one_smul, add_zero, Int.cast_neg, neg_smul, ← sub_eq_add_neg,
    sub_eq_zero] at h
  rw [show (StrandDiagram.arrow 0 0 : StrandDiagram 1).reverseOn (fun _ => true) =
      (StrandDiagram.arrow 0 0).reattach (Sum.inr 0) (Sum.inl 0) true by decide, h,
    show (StrandDiagram.arrow 0 0 : StrandDiagram 1).reattach (Sum.inr 0) (Sum.inl 0) false =
      StrandDiagram.arrow 0 0 by decide]

/-- Reversing the strand fixes the powers of the short arrow. -/
theorem switchStrands_arrow_self_pow (d : ℕ) :
    switchStrands K (fun _ => true) (of K (StrandDiagram.arrow 0 0 : StrandDiagram 1) ^ d) =
      of K (StrandDiagram.arrow 0 0) ^ d := by
  set A : StrandDiagram 1 := StrandDiagram.arrow 0 0 with hA
  set B : StrandDiagram 1 := A.reverseOn fun _ => true with hB
  have hpow : ∀ (E : StrandDiagram 1) (j : ℕ), of K (E ^ j) = of K E ^ j := by
    intro E j
    induction j with
    | zero => rw [pow_zero, pow_zero, of, ← MonoidAlgebra.one_def, map_one]
    | succ j ih => rw [pow_succ, pow_succ, of_mul, ih]
  have hval : ∀ (E : StrandDiagram 1) (u v : ℕ → ℕ ⊕ ℕ), E.1 = (fun _ => [u 0, v 0]) →
      (∀ i j, Sum.map (· + i) (· + i) (u j) = u (j + i) ∧
        Sum.map (· + i) (· + i) (v j) = v (j + i)) →
      ∀ j, (E ^ j).1 = (fun _ => (List.range j).flatMap fun i => [u i, v i]) ∧
        (E ^ j).degree = j := by
    intro E u v hE huv j
    induction j with
    | zero =>
      exact ⟨rfl, by
        unfold StrandDiagram.degree ArrowWord.degree ArrowWord.ends
        rw [pow_zero]
        rfl⟩
    | succ j ih =>
      have h1 : (E ^ (j + 1)).1 = fun _ => (List.range (j + 1)).flatMap fun i => [u i, v i] := by
        rw [pow_succ]
        change (StrandDiagram.stack _ _).1 = _
        rw [StrandDiagram.stack_val, ih.1, ih.2, hE]
        funext i
        simp [List.range_succ, List.flatMap_append, huv]
      refine ⟨h1, ?_⟩
      unfold StrandDiagram.degree
      rw [h1]
      simp [ArrowWord.degree, ArrowWord.ends, List.finRange_succ, List.length_flatMap]
  have hAv := hval A Sum.inl Sum.inr (by decide) (fun i j => ⟨rfl, rfl⟩)
  have hBv := hval B Sum.inr Sum.inl (by decide) (fun i j => ⟨rfl, rfl⟩)
  rw [← hpow, switchStrands_of]
  have he : StrandDiagram.endsOn (fun _ => true) (A ^ d) = 2 * d := by
    unfold StrandDiagram.endsOn
    rw [(hAv d).1]
    simp [List.finRange_succ, List.length_flatMap]
    omega
  rw [he, pow_mul, neg_one_sq, one_pow, one_smul]
  have hr : of K ((A ^ d).reverseOn fun _ => true) = of K (B ^ d) := by
    refine of_eq_of_rename' (fun i => d - 1 - i) ?_
    rw [StrandDiagram.reverseOn_val, (hAv d).1, (hBv d).1]
    funext i
    unfold ArrowWord.rename
    have hrev : (List.range d).reverse = (List.range d).map fun i => d - 1 - i :=
      List.ext_getElem (by simp) fun i h1 h2 => by simp
    simp only [if_true, List.flatMap_def, List.reverse_flatten, List.map_map, ← List.map_reverse,
      hrev, List.map_flatten]
    refine congrArg List.flatten (List.map_congr_left fun a ha => ?_)
    have := List.mem_range.1 ha
    simp
    omega
  rw [hr, hpow, hB, of_reverseOn_arrow_self]
  exact (hpow A d).symm

/-- The two ways of joining the strands of a crossing agree. -/
theorem rewordSeries_crossing_kink [CharZero K] (s : Bool)
    (hg : IsRewiring (fun _ => [0, 1] : Fin 1 → List (Fin 2)))
    (hg' : IsRewiring (fun _ => [1, 0] : Fin 1 → List (Fin 2))) :
    rewordSeries K _ hg (crossingSeries K s) = rewordSeries K _ hg' (crossingSeries K s) := by
  have key : switchSeries K (fun _ => true) (rewordSeries K _ hg (crossingSeries K s)) =
      rewordSeries K _ hg' (crossingSeries K s) := by
    rw [switchSeries_rewordSeries hg (T := fun _ => true) (fun _ _ _ => rfl),
      switchSeries_crossingSeries]
    simp only [bne_self_eq_false, Bool.bne_false]
    rfl
  rw [← key]
  refine GradedCompletion.ext fun d => ?_
  rw [component_switchSeries, component_rewordSeries, component_crossingSeries, map_smul, map_smul,
    reword_kink_pow, switchStrands_arrow_self_pow]

end ArrowAlgebra

end WFoamB
