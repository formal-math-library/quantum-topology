import Canon.Lemmas.WFoam.Eval.CrossingEquations
import Canon.Lemmas.WFoam.StrandMap.CableSwitch
import Canon.Lemmas.WFoam.StrandMap.CableTree

/-!
# The fourth Reidemeister equation in all positions

The equation R4 of a vertex series is stated for a positive vertex with merging edges, the
strand passing under a crossing of positive sign on the stem. The other signs follow by
inverting the crossings and by the sign by tails, a strand passing over follows by head
invariance, and the other directions of the edges by the orientation switch.

## Main definitions

* `WFoamB.ArrowAlgebra.crossOn`: a crossing seen from one of its two strands.
* `WFoamB.ArrowAlgebra.R4Local.before`, `after`: the joinings of the slots before and after the
  move.

## Main results

* `WFoamB.ArrowAlgebra.IsVertexSeries.r4_general`, `r4_local`.
-/

namespace WFoamB

namespace ArrowAlgebra

open GradedCompletion (component)

variable {K : Type*} [Field K] {n m k : ℕ}

/-- Series commute when all their components do. -/
theorem commute_of_forall_component {x y : Series K n}
    (h : ∀ i j, Commute (component (degreePart K n) i x) (component (degreePart K n) j y)) :
    Commute x y := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul]
  conv_rhs => rw [← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun r _ => (h r.1 r.2).eq

/-- The switch of three series side by side. -/
theorem switchSeries_tensor_three (b₀ b₁ b₂ b₃ b₄ b₅ : Bool) (X Y Z : Series K 2) :
    switchSeries (n := 2 + 2 + 2) K ![b₀, b₁, b₂, b₃, b₄, b₅]
        (tensorSeries (tensorSeries X Y) Z) =
      tensorSeries (tensorSeries (switchSeries K ![b₀, b₁] X) (switchSeries K ![b₂, b₃] Y))
        (switchSeries K ![b₄, b₅] Z) := by
  rw [switchSeries_tensorSeries (p := 2 + 2) (q := 2), switchSeries_tensorSeries (p := 2) (q := 2)]
  congr 4 <;> funext i <;> fin_cases i <;> rfl

variable [CharZero K]

variable (K) in
/-- A crossing of sign `s` seen from one of its strands, which is strand `0`: strand `1` passes
over it exactly when `up` holds. -/
noncomputable def crossOn (up s : Bool) : Series K 2 :=
  if up then placeSeries K ![1, 0] (by decide) (crossingSeries K s) else crossingSeries K s

theorem switchSeries_crossOn (up s : Bool) (S : Fin 2 → Bool) :
    switchSeries K S (crossOn K up s) = crossOn K up (s != (S 0 != S 1)) := by
  cases up
  · exact switchSeries_crossingSeries S s
  · rw [crossOn, crossOn, if_pos rfl, if_pos rfl, switchSeries_placeSeries,
      switchSeries_crossingSeries]
    congr 3
    cases h0 : S 0 <;> cases h1 : S 1 <;> simp [h0, h1]

/-- A crossing seen from one strand, drawn on two strands. -/
theorem placeSeries_crossOn (up s : Bool) (f : Fin 2 → Fin n) (hf : Function.Injective f) :
    placeSeries K f hf (crossOn K up s) =
      if up then placeSeries K (f ∘ (![1, 0] : Fin 2 → Fin 2)) (hf.comp (by decide))
        (crossingSeries K s)
      else placeSeries K f hf (crossingSeries K s) := by
  cases up
  · simp only [crossOn, Bool.false_eq_true, if_false]
  · rw [crossOn, if_pos rfl, if_pos rfl, placeSeries_placeSeries]

/-- The two crossings that a strand passing over two edges makes, as a cabling. -/
theorem cableSeries_crossingSeries_copies (s : Bool) :
    cableSeries K (![0, 1, 1] : Fin 3 → Fin 2) (crossingSeries K s) =
      placeSeries K ![0, 1] (by decide) (crossingSeries K s) *
        placeSeries K ![0, 2] (by decide) (crossingSeries K s) := by
  set f : Fin 3 → Fin 2 := ![0, 1, 1]
  have ha : cableSeries K f (arrowSeries K) = placeSeries K ![0, 1] (by decide) (arrowSeries K) +
      placeSeries K ![0, 2] (by decide) (arrowSeries K) := by
    refine GradedCompletion.ext fun d => ?_
    rw [map_add, component_placeSeries_arrowSeries, component_placeSeries_arrowSeries,
      component_cableSeries, arrowSeries, GradedCompletion.component_ofHomogeneous]
    split_ifs
    · rw [placeHom_of, placeHom_of,
        show (StrandDiagram.arrow 0 1 : StrandDiagram 2).reword (collect ![(0 : Fin 3), 1]) =
          StrandDiagram.arrow 0 1 by decide,
        show (StrandDiagram.arrow 0 1 : StrandDiagram 2).reword (collect ![(0 : Fin 3), 2]) =
          StrandDiagram.arrow 0 2 by decide]
      simp only [homogeneous, dif_pos (show (StrandDiagram.arrow 0 1 : StrandDiagram 2).degree = 1
        by decide), StrandWords.cable_arrow]
      simp [f, Finset.sum_filter, Fin.sum_univ_three]
    · simp
  have hc : Commute (placeSeries K ![(0 : Fin 3), 1] (by decide) (arrowSeries K))
      (placeSeries K ![(0 : Fin 3), 2] (by decide) (arrowSeries K)) :=
    commute_of_component_eq_ite (component_placeSeries_arrowSeries K ![(0 : Fin 3), 1] (by decide))
      (component_placeSeries_arrowSeries K ![(0 : Fin 3), 2] (by decide)) commute_arrow_overs
  refine (GradedCompletion.map_exp (cable K f) (fun d _ hx => cable_mem_degreePart f d hx)
    (if s then arrowSeries K else -arrowSeries K)).trans ?_
  rw [placeSeries_crossingSeries, placeSeries_crossingSeries,
    ← GradedCompletion.exp_add (component_zero_signed _ _ s) (component_zero_signed _ _ s)
      (by cases s <;> first | exact hc | exact hc.neg_left.neg_right)]
  congr 1
  change cableSeries K f _ = _
  cases s
  · simp only [Bool.false_eq_true, if_false, map_neg, ha]
    abel
  · simp only [if_true, ha]

variable {V : Series K 2}

/-- A strand passing over two edges passes over everything drawn on them. -/
theorem commute_cable_crossOn_true (s : Bool) (X : Series K 2) :
    Commute (placeSeries K ![(0 : Fin 3), 1] (by decide) X)
      (cableSeries K (![0, 0, 1] : Fin 3 → Fin 2) (crossOn K true s)) := by
  refine commute_of_forall_component fun i j => ?_
  rw [component_placeSeries, component_cableSeries, crossOn, if_pos rfl, component_placeSeries,
    component_crossingSeries, map_smul, map_smul]
  refine Commute.smul_right ?_ _
  have hp : ∀ l : ℕ, of K ((StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ l) =
      of K (StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ l := by
    intro l
    induction l with
    | zero => rw [pow_zero, pow_zero, of, ← MonoidAlgebra.one_def, map_one]
    | succ l ih => rw [pow_succ, pow_succ, of_mul, ih]
  rw [hp, map_pow, map_pow]
  refine Commute.pow_right ?_ _
  rw [placeHom_of, show (StrandDiagram.arrow 0 1 : StrandDiagram 2).reword
    (collect ![(1 : Fin 2), 0]) = StrandDiagram.arrow 1 0 by decide, StrandWords.cable_arrow]
  have h := commute_sum_arrow_placeHom K ![(0 : Fin 3), 1] (by decide) (q := 2) (by decide)
    (component (degreePart K 2) i X)
  simp only [Fin.sum_univ_two] at h
  convert h.symm using 1
  · rfl
  · simp [Finset.sum_filter, Fin.sum_univ_three]

theorem cableSeries_crossOn_true (s : Bool) :
    cableSeries K (![0, 0, 1] : Fin 3 → Fin 2) (crossOn K true s) =
      placeSeries K ![0, 2] (by decide) (crossOn K true s) *
        placeSeries K ![1, 2] (by decide) (crossOn K true s) := by
  rw [placeSeries_crossOn, placeSeries_crossOn, if_pos rfl, if_pos rfl, crossOn, if_pos rfl,
    cableSeries_placeSeries (h := ![(1 : Fin 2), 0]) (h' := ![(2 : Fin 3), 0, 1]) (by decide)
      (by decide) ![0, 0, 1] ![0, 1, 1] (by decide) (by decide),
    cableSeries_crossingSeries_copies, map_mul, placeSeries_placeSeries, placeSeries_placeSeries]
  congr 1

/-- **R4 for all signs**: a strand passing under or over the stem is moved across the vertex. It
meets the inner edge first when the stem passes under, or when the sign agrees with the type. -/
theorem IsVertexSeries.r4_general (hV : IsVertexSeries V) (t up s : Bool) :
    placeSeries K ![0, 1] (by decide) (if t then V else tailSignSeries K (fun _ => true) V) *
        cableSeries K ![0, 0, 1] (crossOn K up s) =
      (if (up || (s == t)) then
        placeSeries K ![1, 2] (by decide) (crossOn K up s) *
          placeSeries K ![0, 2] (by decide) (crossOn K up s)
      else
        placeSeries K ![0, 2] (by decide) (crossOn K up s) *
          placeSeries K ![1, 2] (by decide) (crossOn K up s)) *
        placeSeries K (![0, 1] : Fin 2 → Fin 3) (by decide)
          (if t then V else tailSignSeries K (fun _ => true) V) := by
  cases up
  · simp only [crossOn, Bool.false_or, Bool.false_eq_true, if_false]
    -- the type `true`
    have pos : ∀ s : Bool, placeSeries K ![0, 1] (by decide) V *
        cableSeries K ![0, 0, 1] (crossingSeries K s) =
        (if s then placeSeries K ![1, 2] (by decide) (crossingSeries K s) *
            placeSeries K ![0, 2] (by decide) (crossingSeries K s)
          else placeSeries K ![0, 2] (by decide) (crossingSeries K s) *
            placeSeries K ![1, 2] (by decide) (crossingSeries K s)) *
          placeSeries K (![0, 1] : Fin 2 → Fin 3) (by decide) V := by
      intro s
      cases s
      swap
      · exact hV.r4
      set v := placeSeries K (![0, 1] : Fin 2 → Fin 3) (by decide) V
      set B₁ := placeSeries K (![1, 2] : Fin 2 → Fin 3) (by decide) (crossingSeries K true)
      set B₂ := placeSeries K (![0, 2] : Fin 2 → Fin 3) (by decide) (crossingSeries K true)
      set B₁' := placeSeries K (![1, 2] : Fin 2 → Fin 3) (by decide) (crossingSeries K false)
      set B₂' := placeSeries K (![0, 2] : Fin 2 → Fin 3) (by decide) (crossingSeries K false)
      set A := cableSeries K (![0, 0, 1] : Fin 3 → Fin 2) (crossingSeries K true)
      set A' := cableSeries K (![0, 0, 1] : Fin 3 → Fin 2) (crossingSeries K false)
      have hA : A * A' = 1 := by
        simp only [A, A', ← map_mul]
        rw [show crossingSeries K true * crossingSeries K false = 1 from
          crossing_mul_crossing_not true, map_one]
      have hB₁ : B₁' * B₁ = 1 := by
        simp only [B₁, B₁', ← map_mul]
        rw [show crossingSeries K false * crossingSeries K true = 1 from
          crossing_mul_crossing_not false, map_one]
      have hB₂ : B₂' * B₂ = 1 := by
        simp only [B₂, B₂', ← map_mul]
        rw [show crossingSeries K false * crossingSeries K true = 1 from
          crossing_mul_crossing_not false, map_one]
      calc v * A' = B₂' * (B₁' * B₁) * B₂ * v * A' := by rw [hB₁, mul_one, hB₂, one_mul]
        _ = B₂' * B₁' * (v * A) * A' := by rw [show v * A = B₁ * B₂ * v from hV.r4]; noncomm_ring
        _ = B₂' * B₁' * v := by rw [mul_assoc, mul_assoc v, hA, mul_one]
    cases t
    · -- the type `false`, by the sign by tails
      have h := congrArg (tailSignSeries K (fun _ : Fin 3 => true)) (pos (!s))
      cases s <;>
        simp only [map_mul, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false,
          tailSignSeries_placeSeries, Function.comp_def, tailSignSeries_crossingSeries,
          ← cableSeries_tailSignSeries _ (fun _ : Fin 2 => true)] at h ⊢ <;>
        exact h
    · simpa only [beq_true, if_true] using pos s
  · have hc : Commute (placeSeries K ![(0 : Fin 3), 2] (by decide) (crossOn K true s))
        (placeSeries K ![(1 : Fin 3), 2] (by decide) (crossOn K true s)) := by
      have h := (commute_crossing_overs (K := K) s s).map
        (placeSeries K ![(2 : Fin 3), 0, 1] (by decide))
      rw [placeSeries_placeSeries, placeSeries_placeSeries] at h
      simp only [placeSeries_crossOn, if_true]
      convert h using 1 <;> exact placeSeries_congr _ (by decide) _
    simp only [Bool.true_or, if_true]
    rw [← hc.eq, ← cableSeries_crossOn_true]
    exact (commute_cable_crossOn_true s _).eq

/-! ### All directions -/

namespace R4Local

/-- The joining of the slots before the move: `0`, `1` of the vertex on the outer and inner edge,
`2`, `3` of the crossings with the outer and inner copy of the stem, `4` on the moved strand. -/
def before (a₁ a₂ : Bool) : Fin 3 → List (Fin (2 + 3)) :=
  reverseLists ![a₂, a₁, false] ![[0, 2], [1, 3], [4]]

/-- The joining of the slots after the move: `0`, `1` and `2`, `3` of the two crossings in the
order of the moved strand, which meets the inner edge first when `first` holds, then `4`, `5` of
the vertex. -/
def after (first a₁ a₂ : Bool) : Fin 3 → List (Fin (2 + 2 + 2)) :=
  reverseLists ![a₂, a₁, false]
    ![[if first then 2 else 0, 4], [if first then 0 else 2, 5], [1, 3]]

theorem isRewiring_before (a₁ a₂ : Bool) : IsRewiring (before a₁ a₂) :=
  IsRewiring.reverseLists (by unfold IsRewiring; decide) _

theorem isRewiring_after (first a₁ a₂ : Bool) : IsRewiring (after first a₁ a₂) := by
  refine IsRewiring.reverseLists ?_ _
  cases first <;> unfold IsRewiring <;> decide

end R4Local

/-- **R4 on the slots next to the vertex**, whose stem, inner and outer edge start there when
`a₀`, `a₁`, `a₂` hold. -/
theorem IsVertexSeries.r4_local (hV : IsVertexSeries V) (t up s a₀ a₁ a₂ first : Bool)
    (hfirst : first = (up || ((s == a₀) == t))) :
    rewordSeries K (R4Local.before a₁ a₂) (R4Local.isRewiring_before a₁ a₂)
        (switchSeries (n := 2 + 3) K ![false, false, a₂ == a₀, a₁ == a₀, false]
          (cableSeries K (Fin.addCases (fun i => Fin.castAdd 2 i)
              fun i => Fin.natAdd 2 ((![0, 0, 1] : Fin 3 → Fin 2) i))
            (tensorSeries (vertexSeries K V t a₁ a₂) (crossOn K up s)))) =
      rewordSeries K (R4Local.after first a₁ a₂) (R4Local.isRewiring_after first a₁ a₂)
        (tensorSeries (tensorSeries
            (crossOn K up (if (if first then a₀ != a₁ else a₀ != a₂) then s else !s))
            (crossOn K up (if (if first then a₀ != a₂ else a₀ != a₁) then s else !s)))
          (vertexSeries K V t a₁ a₂)) := by
  set Vt := if t then V else tailSignSeries K (fun _ => true) V
  have hb : IsRewiring (![[0, 2], [1, 3], [4]] : Fin 3 → List (Fin (2 + 3))) := by
    unfold IsRewiring; decide
  have ha : IsRewiring (![[if first then 2 else 0, 4], [if first then 0 else 2, 5], [1, 3]] :
      Fin 3 → List (Fin (2 + 2 + 2))) := by cases first <;> unfold IsRewiring <;> decide
  have h₁ : switchSeries (n := 2 + 3) K ![false, false, a₂ == a₀, a₁ == a₀, false]
      (cableSeries K (Fin.addCases (fun i => Fin.castAdd 2 i)
          fun i => Fin.natAdd 2 ((![0, 0, 1] : Fin 3 → Fin 2) i))
        (tensorSeries (vertexSeries K V t a₁ a₂) (crossOn K up s))) =
      switchSeries (n := 2 + 3) K ![a₂, a₁, a₂, a₁, false]
        (tensorSeries Vt (cableSeries K ![0, 0, 1] (crossOn K up (s == a₀)))) := by
    rw [cableSeries_tensorSeries (fun i => i), cableSeries_id]
    refine (switchSeries_tensorSeries (p := 2) (q := 3) _ _ _).trans
      (Eq.trans ?_ (switchSeries_tensorSeries (p := 2) (q := 3) _ _ _).symm)
    rw [show crossOn K up (s == a₀) = switchSeries K ![!a₀, false] (crossOn K up s) by
        rw [switchSeries_crossOn]; cases s <;> cases a₀ <;> rfl,
      cableSeries_switchSeries, switchSeries_switchSeries, vertexSeries, switchSeries_switchSeries]
    congr 2 <;> congr 1 <;> funext i <;> fin_cases i <;> cases a₀ <;> cases a₁ <;> cases a₂ <;> rfl
  have h₂ : tensorSeries (tensorSeries
        (crossOn K up (if (if first then a₀ != a₁ else a₀ != a₂) then s else !s))
        (crossOn K up (if (if first then a₀ != a₂ else a₀ != a₁) then s else !s)))
        (vertexSeries K V t a₁ a₂) =
      switchSeries (n := 2 + 2 + 2) K
        ![if first then a₁ else a₂, false, if first then a₂ else a₁, false, a₂, a₁]
        (tensorSeries (tensorSeries (crossOn K up (s == a₀)) (crossOn K up (s == a₀))) Vt) := by
    refine Eq.trans ?_ (switchSeries_tensor_three _ _ _ _ _ _ _ _ _).symm
    rw [switchSeries_crossOn, switchSeries_crossOn]
    refine congrArg₂ tensorSeries (congrArg₂ tensorSeries ?_ ?_) rfl <;>
      refine congrArg (crossOn K up) ?_ <;>
      cases first <;> cases s <;> cases a₀ <;> cases a₁ <;> cases a₂ <;> rfl
  rw [h₁, h₂]
  unfold R4Local.before R4Local.after
  refine (switchSeries_rewordSeries (S := ![a₂, a₁, false]) hb ?_ _).symm.trans
    (Eq.trans ?_ (switchSeries_rewordSeries (S := ![a₂, a₁, false]) ha ?_ _))
  · intro q i hi
    fin_cases q <;> simp at hi <;> rcases hi with rfl | rfl <;> rfl
  swap
  · intro q i hi
    fin_cases q <;> cases first <;> simp at hi <;> rcases hi with rfl | rfl <;> rfl
  congr 1
  refine (rewordSeries_tensor_two ![0, 1] (by decide) (fun i => i) (fun _ _ h => h) hb
    (by decide) _ _).trans ?_
  refine (congrArg (_ * ·) (placeSeries_id _ _)).trans ?_
  refine (hV.r4_general t up (s == a₀)).trans ?_
  rw [← hfirst]
  cases first
  · simp only [Bool.false_eq_true, if_false]
    exact (rewordSeries_tensor_three ![0, 2] ![1, 2] ![0, 1] (by decide) (by decide) (by decide)
      (g₀₁ := ![[0], [2], [1, 3]]) (by unfold IsRewiring; decide) (by decide) _ (by decide)
        _ _ _).symm
  · simp only [if_true]
    exact (rewordSeries_tensor_three ![1, 2] ![0, 2] ![0, 1] (by decide) (by decide) (by decide)
      (g₀₁ := ![[2], [0], [1, 3]]) (by unfold IsRewiring; decide) (by decide) _ (by decide)
        _ _ _).symm

end ArrowAlgebra

end WFoamB
