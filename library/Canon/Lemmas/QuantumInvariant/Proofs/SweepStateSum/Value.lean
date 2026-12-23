/-
The value of a sweep in a ribbon category of modules as a state sum.
-/
import Canon.Lemmas.QuantumInvariant.Proofs.SweepStateSum.Ends
import Canon.Lemmas.QuantumInvariant.Proofs.SweepStateSum.Sum

/-!
# The value of a sweep as a state sum

A picture of closed curves, each coloured by a module with a basis in a ribbon category of modules,
is swept from the bottom.  The value of the sliced word of the sweep is the sum over the families of
indices on the edges that change only at crossings.  A crossing, seen with both strands pointing up,
gives a coefficient of the braiding or of its inverse, and, if both strands go to the right, a
factor from the second duality.  An extremum gives a power of such a factor, by its turn.

## Main definitions

* `Canon.BeadCalculus.Sweep.Picture.strandWeight`: the factor of a crossing.

## Main results

* `Canon.BeadCalculus.Sweep.Steps.evalPath_eq_sum`: the value of a sweep.
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset

universe u v

namespace Canon.BeadCalculus.Sweep

open SlicedTangle

variable {n : ℕ} {N : Fin n → ℕ} {C : Type} {P : Picture N C}

/-- A strand keeps its direction at a crossing. -/
theorem Picture.up_predEv {a a' : Ev N} (h : P.lower a' = P.upper a) (hu : P.up a' = P.up a) :
    P.up (predEv (P.upper a)) = P.up (P.upper a) := by
  have e := Picture.below_upper h hu
  rw [Picture.below, Picture.above] at e
  cases hp : P.up (P.upper a) <;> rw [hp] at e
  · simp only [Bool.false_eq_true, if_false] at e
    rw [e.2, hu, ← e.1, hp]
  · simp only [if_true] at e
    rw [e.1, ← hu, ← e.2, hp]

/-- The passages of the crossings of a sweep: the strands keep their directions, and every passage
is given by its crossing and its height. -/
theorem Steps.passage [DecidableEq C] {w : List (Slice (Fin n) (NoCoupon (Fin n)))}
    {L : List (Ev N)} {B : Finset (Ev N)} {D : Finset C} (h : Steps P w L B D) :
    ∀ e ∈ B, ∀ c o, P.kind e = some (c, o) →
      c ∈ D ∧ P.up (predEv e) = P.up e ∧ ∀ e' ∈ B, P.kind e' = some (c, o) → e' = e := by
  induction h with
  | nil => simp
  | @cup w A R B D a b _ _ _ _ hk _ _ _ ih =>
    intro e he c o hc
    obtain rfl | he := mem_insert.1 he
    · simp [hk] at hc
    obtain ⟨h₁, h₂, h₃⟩ := ih e he c o hc
    refine ⟨h₁, h₂, fun e' he' hc' => ?_⟩
    obtain rfl | he' := mem_insert.1 he'
    exacts [by simp [hk] at hc', h₃ e' he' hc']
  | @cap w A R B D a b _ _ _ _ hk _ ih =>
    intro e he c o hc
    obtain rfl | he := mem_insert.1 he
    · simp [hk] at hc
    obtain ⟨h₁, h₂, h₃⟩ := ih e he c o hc
    refine ⟨h₁, h₂, fun e' he' hc' => ?_⟩
    obtain rfl | he' := mem_insert.1 he'
    exacts [by simp [hk] at hc', h₃ e' he' hc']
  | @cross w A R B D a b a' b' c _ _ _ _ hcD hka hkb ha hb hua hub _ _ ih =>
    have key {e : Ev N} {c' : C} {o : Bool} (he : e ∈ insert (P.upper a) (insert (P.upper b) B))
        (hc : P.kind e = some (c', o)) (hcc : c' = c) : e = if o = P.leftOver c then P.upper a
          else P.upper b := by
      subst hcc
      rw [mem_insert, mem_insert] at he
      obtain rfl | rfl | he := he
      · simp_all
      · simp_all
      · exact absurd (ih e he _ _ hc).1 hcD
    intro e he c' o hc
    by_cases hcc : c' = c
    · refine ⟨by simp [hcc], ?_, fun e' he' hc' => (key he' hc' hcc).trans (key he hc hcc).symm⟩
      rw [key he hc hcc]
      split_ifs
      exacts [Picture.up_predEv ha hua, Picture.up_predEv hb hub]
    · have hB {e : Ev N} (he : e ∈ insert (P.upper a) (insert (P.upper b) B))
          (hc : P.kind e = some (c', o)) : e ∈ B := by
        rw [mem_insert, mem_insert] at he
        obtain rfl | rfl | he := he
        · simp_all
        · simp_all
        · exact he
      obtain ⟨h₁, h₂, h₃⟩ := ih e (hB he hc) c' o hc
      exact ⟨mem_insert_of_mem h₁, h₂, fun e' he' hc' => h₃ e' (hB he' hc') hc'⟩

variable {l r : C → Ev N} {ε : C → Bool}

section Weights

variable {ι k : Type*} [Field k] (P)

/-- The factor of a crossing `c`.  Seen with both strands pointing up, the one from the left passes
it at the event `l c` and the one from the right at `r c`; the first one is on top if `ε c` holds.
`U` are the coefficients of the crossings of strands that point up. -/
def Picture.strandWeight (U : Fin n → Fin n → Bool → ι → ι → ι → ι → k) (g : Fin n → ι → kˣ)
    (l r : C → Ev N) (ε : C → Bool) (μ : Ev N → ι) (c : C) : k :=
  (if !P.up (l c) && P.up (r c) then
    ((g (l c).1 (μ (l c)) * (g (l c).1 (μ (predEv (l c))))⁻¹ : kˣ) : k) else 1) *
  U (l c).1 (r c).1 (ε c) (μ (predEv (l c))) (μ (predEv (r c))) (μ (r c)) (μ (l c))

variable {P}

theorem Picture.crossWeight_endCoeff {U : Fin n → Fin n → Bool → ι → ι → ι → ι → k}
    {g : Fin n → ι → kˣ} {c : C} (ho : P.leftOver c = (ε c == (P.up (l c) == P.up (r c))))
    (hl : P.up (predEv (l c)) = P.up (l c)) (hr : P.up (predEv (r c)) = P.up (r c))
    (μ : Ev N → ι) :
    P.crossWeight (endCoeff U g) (fun c => if P.up (l c) = P.up (r c) then l c else r c)
      (fun c => if P.up (l c) = P.up (r c) then r c else l c) μ c =
        P.strandWeight U g l r ε μ c := by
  have e (p : Ev N) : (predEv p).1 = p.1 := rfl
  cases h : P.up (l c) <;> cases h' : P.up (r c) <;> rw [h] at hl ho <;> rw [h'] at hr ho <;>
    simp [crossWeight, strandWeight, below, above, ty, h, h', hl, hr, ho, endCoeff, e]

end Weights

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
  {Q : ObjectProperty (Hopf.FDRep k A)} [Q.IsMonoidal] [RightRigidCategory Q.FullSubcategory]
  [BraidedCategory Q.FullSubcategory] {F : Fin n → Q.FullSubcategory} {ι : Type*}
  {p : Fin n → ι → Prop} [∀ i, DecidablePred (p i)]
  {b : ∀ i, Module.Basis {x // p i x} k (F i).obj.V}

omit [RightRigidCategory Q.FullSubcategory] in
theorem upCoeff_eq_zero {i j : Fin n} {o : Bool} {x y y' x' : ι} (h : ¬ (p j y' ∧ p i x')) :
    upCoeff b i j o x y y' x' = 0 := by
  have e : formTensor (basisForm (b j) y') (basisForm (b i) x') = 0 := by
    refine TensorProduct.ext' fun u v => ?_
    rw [formTensor_tmul]
    by_cases hy : p j y'
    · rw [basisForm_eq_zero (b i) fun hx => h ⟨hy, hx⟩]
      simp
    · rw [basisForm_eq_zero (b j) hy]
      simp
  exact LinearMap.congr_fun e _

variable [RibbonCategory Q.FullSubcategory] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {g : Fin n → ι → kˣ}
  (hg : ∀ i x, pairFrom (U := (F i).obj.V) (V := ((F i)ᘁ : Q.FullSubcategory).obj.V)
    (RibbonCategory.leftEvaluation (F i)).hom.1 (basisVec (b i) x) =
      (g i x : k) • dualForm (b i) x)
  [DecidableEq C] [Fintype C] (hl : ∀ c, P.kind (l c) = some (c, ε c))
  (hr : ∀ c, P.kind (r c) = some (c, !ε c))
  (ho : ∀ c, P.leftOver c = (ε c == (P.up (l c) == P.up (r c))))
  {w : List (Slice (Fin n) (NoCoupon (Fin n)))} (h : Steps P w [] univ univ)

include hg hl hr ho in
/-- The value of a sweep as a sum over all families of indices. -/
theorem Steps.evalPath_eq_sum_univ :
    (evalPath F (noCouponMap F) w h.isPath).hom.1 (1 : k) =
      ∑ μ : Ev N → ι, (∏ c, P.strandWeight (upCoeff b) g l r ε μ c) *
        ∏ q with P.kind q = none, P.turnWeight (turnCoeff p g) μ q := by
  have m : Ev N → ι := fun _ => Classical.arbitrary ι
  have hp {e e' : Ev N} {c : C} {o : Bool} (he : P.kind e = some (c, o))
      (he' : P.kind e' = some (c, o)) : e = e' :=
    (h.passage e' (mem_univ _) c o he').2.2 e (mem_univ _) he
  refine (h.lineCov_evalPath (cov := endForm b) (X := endCoeff (upCoeff b) g) (E := turnCoeff p g)
    (lineCov_comp_crossing b hg) (lineCov_comp_cup b hg) (lineCov_comp_cap b hg)
    (fun i t x y => ?_) (l := fun c => if P.up (l c) = P.up (r c) then l c else r c)
    (r := fun c => if P.up (l c) = P.up (r c) then r c else l c)
    (fun e c he => ?_) (fun e c he => ?_) m).trans ?_
  · by_cases hxy : x = y
    · rw [hxy]
    · rw [turnCoeff, turnCoeff, if_neg (by simp [hxy]), if_neg (by simp [Ne.symm hxy])]
  · rw [ho] at he
    by_cases hu : P.up (l c) = P.up (r c)
    · simp only [hu, if_true]
      exact hp (o := ε c) (by simpa [hu] using he) (hl c)
    · simp only [hu, if_false]
      exact hp (o := !ε c) (by simpa [beq_false_of_ne hu] using he) (hr c)
  · rw [ho] at he
    by_cases hu : P.up (l c) = P.up (r c)
    · simp only [hu, if_true]
      exact hp (o := !ε c) (by simpa [hu] using he) (hr c)
    · simp only [hu, if_false]
      exact hp (o := ε c) (by simpa [beq_false_of_ne hu] using he) (hl c)
  · have e : familiesOver (univ.filter fun e => P.upper e ∈ (univ : Finset (Ev N))) m = univ := by
      ext μ
      simp [mem_familiesOver]
    rw [e]
    refine sum_congr rfl fun μ _ => ?_
    congr 1
    exact prod_congr rfl fun c _ => Picture.crossWeight_endCoeff (ho c)
      (h.passage _ (mem_univ _) c _ (hl c)).2.1 (h.passage _ (mem_univ _) c _ (hr c)).2.1 μ

include hg hl hr ho in
/-- **The value of a sweep is a state sum.**  Let `U i j o x y y' x'` be the coefficient of
`b j y' ⊗ b i x'` in the image of `b i x ⊗ b j y` under the crossing in which the strand of the
module `i` is on top for `o = true`, and let the second duality of the module `i` be the first one
after the diagonal operator `g i`. -/
theorem Steps.evalPath_eq_sum {U : Fin n → Fin n → Bool → ι → ι → ι → ι → k}
    (hU : ∀ i j o x y y' x' (hx : p i x) (hy : p j y) (hy' : p j y') (hx' : p i x'),
      formTensor ((b j).coord ⟨y', hy'⟩) ((b i).coord ⟨x', hx'⟩)
        ((crossing (F i) (F j) o).hom.1 (b i ⟨x, hx⟩ ⊗ₜ[k] b j ⟨y, hy⟩)) = U i j o x y y' x') :
    (evalPath F (noCouponMap F) w h.isPath).hom.1 (1 : k) =
      ∑ μ : Ev N → ι with (∀ e, p e.1 (μ e)) ∧ ∀ e, P.kind e = none → μ e = μ (predEv e),
        (∏ e with P.kind e = none, ((g e.1 (μ e) ^ (-P.turn e) : kˣ) : k)) *
          ∏ c, P.strandWeight U g l r ε μ c := by
  rw [h.evalPath_eq_sum_univ hg hl hr ho, ← sum_filter_of_ne
    (p := fun μ => (∀ e, p e.1 (μ e)) ∧ ∀ e, P.kind e = none → μ e = μ (predEv e))]
  · refine sum_congr rfl fun μ hμ => ?_
    rw [mem_filter_univ] at hμ
    rw [mul_comm]
    congr 1
    · refine prod_congr rfl fun q hq => ?_
      rw [mem_filter_univ] at hq
      rw [Picture.turnWeight, turnCoeff, if_pos ⟨hμ.2 q hq, hμ.1 q⟩]
    · refine prod_congr rfl fun c _ => ?_
      rw [Picture.strandWeight, Picture.strandWeight]
      congr 1
      refine Eq.trans ?_ (hU (l c).1 (r c).1 (ε c) _ _ _ _ (hμ.1 (predEv (l c)))
        (hμ.1 (predEv (r c))) (hμ.1 (r c)) (hμ.1 (l c)))
      rw [upCoeff, basisForm_of_mem _ (hμ.1 (r c)), basisForm_of_mem _ (hμ.1 (l c)),
        basisVec_of_mem _ (show p (l c).1 (μ (predEv (l c))) from hμ.1 (predEv (l c))),
        basisVec_of_mem _ (show p (r c).1 (μ (predEv (r c))) from hμ.1 (predEv (r c)))]
  · intro μ _ hne
    have hnone (e : Ev N) (he : P.kind e = none) : μ e = μ (predEv e) ∧ p e.1 (μ e) := by
      by_contra hc
      refine hne (mul_eq_zero_of_right _ (prod_eq_zero (i := e) (by simp [he]) ?_))
      rw [Picture.turnWeight, turnCoeff, if_neg hc]
    refine ⟨fun e => ?_, fun e he => (hnone e he).1⟩
    cases hk : P.kind e with
    | none => exact (hnone e hk).2
    | some q =>
      obtain ⟨c, o⟩ := q
      have hc : p (r c).1 (μ (r c)) ∧ p (l c).1 (μ (l c)) := by
        by_contra hc
        refine hne (mul_eq_zero_of_left (prod_eq_zero (mem_univ c) ?_) _)
        exact mul_eq_zero_of_right _ (upCoeff_eq_zero hc)
      by_cases hε : o = ε c
      · exact (h.passage e (mem_univ _) c o hk).2.2 (l c) (mem_univ _) (hε ▸ hl c) ▸ hc.2
      · refine (h.passage e (mem_univ _) c o hk).2.2 (r c) (mem_univ _) ?_ ▸ hc.1
        rw [hr c]
        cases o <;> cases h : ε c <;> simp_all

end Canon.BeadCalculus.Sweep

end
