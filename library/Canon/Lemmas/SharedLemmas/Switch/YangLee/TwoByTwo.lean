import Canon.Lemmas.YangLeeNet.Quartic
import Canon.Lemmas.SharedLemmas.Switch.YangLee.TorusNets
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Ground states of the two by two honeycomb torus

The faces `(0, 1)`, `(1, 0)` and `(1, 1)` are erased along one side each, a side that the faces
erased later do not have. A string net that these three faces fix is then given by its values at
the five admissible labellings with trivial labels on the three sides, and every five values
occur. The loop of the face `(0, 0)` minus `d` is in these coordinates `-v vᵀ` for the vector `v`
of `critical`, so the ground states have dimension four.

* `finrank_groundStates_two`: the dimension is four, for every parameter, given that the loops of
  the faces commute on string nets.
-/

namespace SharedLemmas.GoldenNet

open YangLee.StringNet YangLeeNet

section General

variable {E K : Type*} [CommRing K] (p : Param K) (h : Hexagon E)

/-- One erasure of the first side: where it is `τ`, the value that a fixed function takes there
by `Hexagon.eq_loop_of_isFixed`. -/
noncomputable def extendOver (g : (E → Bool) → K) (c : E → Bool) : K :=
  if c (h.side 0) then p.d * ∑ x with x 0 = false, h.weightAt p c x * g (h.relabel c x) else g c

/-- A fixed function is its own extension. -/
theorem extendOver_eq_self {f : (E → Bool) → K} (hf : h.IsFixed p f)
    (h0 : IsUnit (1 + p.d ^ 2)) : extendOver p h f = f := by
  funext c
  unfold extendOver
  split_ifs with hc
  · exact (h.eq_loop_of_isFixed p hf h0 hc).symm
  · rfl

/-- The extension vanishes where an edge that the hexagon keeps is `τ`, if the function does. -/
theorem extendOver_apply_eq_zero {g : (E → Bool) → K} {e : E} (he : ∀ i, h.side i ≠ e)
    (hg : ∀ c, c e = true → g c = 0) {c : E → Bool} (hc : c e = true) : extendOver p h g c = 0 := by
  unfold extendOver
  split_ifs with h1
  · rw [Finset.sum_eq_zero, mul_zero]
    intro x _
    rw [hg _ ((h.relabel_of_forall_ne c x he).trans hc), mul_zero]
  · exact hg c hc

/-- On functions that vanish where the first side is `τ`, the extension is `1 + d • loop`. -/
theorem extendOver_eq_add {g : (E → Bool) → K} (hg : ∀ c, c (h.side 0) = true → g c = 0) :
    extendOver p h g = g + p.d • h.loop p g := by
  funext c
  simp only [extendOver, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Hexagon.loop_apply]
  split_ifs with hc
  · rw [hg c hc, zero_add, Finset.sum_filter]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    split_ifs with hx
    · rfl
    · rw [hg _ (by simpa using hx), mul_zero]
  · rw [Finset.sum_eq_zero, mul_zero, add_zero]
    intro x _
    rcases hx : x 0 with _ | _
    · refine mul_eq_zero_of_left ?_ _
      rw [Hexagon.weightAt, weight, Finset.prod_eq_zero (Finset.mem_univ 0)]
      simp [corner, hc, hx]
    · rw [hg _ (by simpa using hx), mul_zero]

end General

namespace TwoByTwo

/-- A face of the two by two torus, counted from the side `k`. -/
def hexagon (f : ZMod 2 × ZMod 2) (k : Fin 6) : Hexagon (TorusEdge 2 2) :=
  (face (by decide) (by decide) f).shift k

/-- The face `(0, 1)` from its side to be erased. -/
def first : Hexagon (TorusEdge 2 2) := hexagon (0, 1) 4

/-- The face `(1, 0)` from its side to be erased. -/
def second : Hexagon (TorusEdge 2 2) := hexagon (1, 0) 5

/-- The face `(1, 1)` from its side to be erased. -/
def third : Hexagon (TorusEdge 2 2) := hexagon (1, 1) 5

/-- The face `(0, 0)`, that is left at the end. -/
def root : Hexagon (TorusEdge 2 2) := hexagon (0, 0) 0

/-- The edges in the order in which they are stored. -/
def edges : List (TorusEdge 2 2) :=
  [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1),
    (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]

/-- The labelling stored as a list. -/
def labelling (l : List Bool) (e : TorusEdge 2 2) : Bool :=
  l.getD (e.1.val * 4 + e.2.1.val * 2 + e.2.2.val) false

/-- Storing a labelling and reading it gives it back. -/
theorem labelling_map (c : TorusEdge 2 2 → Bool) : labelling (edges.map c) = c := by
  funext ⟨k, i, j⟩
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

/-- The stored labelling with the sides of a hexagon relabelled. -/
def relabel (h : Hexagon (TorusEdge 2 2)) (l : List Bool) (x : Fin 6 → Bool) : List Bool :=
  edges.map fun e =>
    ((List.finRange 6).find? fun i => h.side i == e).elim (labelling l e) x

/-- Relabelling a stored labelling relabels the labelling. -/
theorem labelling_relabel (h : Hexagon (TorusEdge 2 2)) (l : List Bool) (x : Fin 6 → Bool) :
    labelling (relabel h l x) = h.relabel (labelling l) x := by
  rw [relabel, labelling_map]
  funext e
  rcases hf : (List.finRange 6).find? (fun i => h.side i == e) with _ | i
  · rw [Option.elim_none, h.relabel_of_forall_ne]
    intro i hi
    simp [List.find?_eq_none] at hf
    exact hf i hi
  · have := List.find?_some hf
    simp only [beq_iff_eq] at this
    simp [← this]

/-- All labellings of six sides. -/
def sideLabellings : List (Fin 6 → Bool) :=
  (List.finRange 64).map fun n i => n.val.testBit i.val

/-- A sum over the labellings of six sides, as the sum of a list. -/
theorem sum_sideLabellings {M : Type*} [AddCommMonoid M] (f : (Fin 6 → Bool) → M) :
    ∑ x, f x = (sideLabellings.map f).sum := by
  have h1 : sideLabellings.Nodup := by decide +kernel
  have h2 : ∀ x, x ∈ sideLabellings := by decide +kernel
  rw [← List.sum_toFinset f h1]
  exact (Finset.sum_congr (Finset.eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (h2 x))
    fun _ _ => rfl).symm

/-- A finite combination of stored labellings, with coefficients. -/
abbrev Comb : Type := List (Quartic × List Bool)

variable {K : Type*} [CommRing K] (p : Param K)

/-- The value of a function on a combination. -/
def value (g : (TorusEdge 2 2 → Bool) → K) (t : Comb) : K :=
  (t.map fun q => q.1.eval p * g (labelling q.2)).sum

/-- The terms of the loop of `h` at a stored labelling that pass `keep`, times `r`. -/
def loopTerms (h : Hexagon (TorusEdge 2 2)) (keep : (Fin 6 → Bool) → Bool) (r : Quartic)
    (l : List Bool) : Comb :=
  sideLabellings.filterMap fun x =>
    if keep x then
      let w := Quartic.weight (labelling l ∘ h.leg) (labelling l ∘ h.side) x
      if w = Quartic.zero then none else some (r.mul w, relabel h l x)
    else none

/-- The value of a function on the terms of a loop. -/
theorem value_loopTerms (g : (TorusEdge 2 2 → Bool) → K) (h : Hexagon (TorusEdge 2 2))
    (keep : (Fin 6 → Bool) → Bool) (r : Quartic) (l : List Bool) :
    value p g (loopTerms h keep r l) =
      r.eval p * ∑ x with keep x = true,
        h.weightAt p (labelling l) x * g (h.relabel (labelling l) x) := by
  rw [Finset.sum_filter, sum_sideLabellings, value, loopTerms]
  induction sideLabellings with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons, mul_add, ← ih]
    by_cases hk : keep x = true
    · simp only [hk, if_true]
      split_ifs with hw
      · have : h.weightAt p (labelling l) x = 0 := by
          rw [Hexagon.weightAt, ← Quartic.eval_weight, hw, Quartic.eval_zero]
        simp [this]
      · simp [Quartic.eval_mul, Quartic.eval_weight, labelling_relabel, Hexagon.weightAt,
          mul_assoc]
    · simp [hk]

/-- Erasure of the first side of `h` in every term. -/
def erase (h : Hexagon (TorusEdge 2 2)) (t : Comb) : Comb :=
  t.flatMap fun q =>
    if labelling q.2 (h.side 0) then loopTerms h (fun x => !x 0) (q.1.mul Quartic.dim) q.2
    else [q]

/-- Erasing a side of all terms is evaluating the extension of the function. -/
theorem value_erase (g : (TorusEdge 2 2 → Bool) → K) (h : Hexagon (TorusEdge 2 2)) (t : Comb) :
    value p g (erase h t) = value p (extendOver p h g) t := by
  induction t with
  | nil => simp [value, erase]
  | cons q qs ih =>
    simp only [value, erase, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    unfold extendOver
    split_ifs with hq
    · refine (value_loopTerms p g h _ _ _).trans ?_
      simp [Quartic.eval_mul, Quartic.eval_dim, mul_assoc]
    · simp

/-- The three erasures in turn. -/
noncomputable def extend (g : (TorusEdge 2 2 → Bool) → K) : (TorusEdge 2 2 → Bool) → K :=
  extendOver p first (extendOver p second (extendOver p third g))

/-- The five admissible labellings with trivial erased sides, stored. -/
def reduced : Fin 5 → List Bool :=
  ![[false, false, false, false, false, false, false, false, false, false, false, false],
    [false, true, false, true, false, true, false, true, false, false, false, false],
    [true, false, false, true, false, true, false, true, true, true, false, false],
    [true, true, false, false, false, false, false, false, true, true, false, false],
    [true, true, false, true, false, true, false, true, true, true, false, false]]

/-- Whether the erased sides of a stored labelling are trivial. -/
def isReduced (l : List Bool) : Bool :=
  !(labelling l (first.side 0) || labelling l (second.side 0) || labelling l (third.side 0))

/-- The loop of the last face at a stored reduced labelling, after the three erasures. -/
def rootTerms (i : Fin 5) : Comb :=
  erase third (erase second (erase first (loopTerms root (fun _ => true) .one (reduced i))))

/-- The coefficient of a reduced labelling in a combination. -/
def coeff (t : Comb) (j : Fin 5) : Quartic :=
  t.foldr (fun q r => if q.2 = reduced j then Quartic.add q.1 r else r) .zero

/-- The vector `v` of the condition that the last face puts on five reduced values. -/
def critical : Fin 5 → Quartic :=
  ![⟨1, 0, 0, 0⟩, ⟨1, 0, -1, 0⟩, ⟨1, 0, -1, 0⟩, ⟨1, 0, -1, 0⟩, ⟨0, 3, 0, -2⟩]

/-- The loop of the last face is `d - v vᵀ` in reduced coordinates. -/
theorem coeff_rootTerms (i j : Fin 5) :
    (coeff (rootTerms i) j).add ((critical i).mul (critical j)) =
      if i = j then Quartic.dim else Quartic.zero := by
  revert i j; decide +kernel

/-- Every admissible term of the last loop is one of the reduced labellings. -/
theorem mem_rootTerms (i : Fin 5) :
    (rootTerms i).all (fun q =>
      decide (IsAdmissible (unroll (labelling q.2)) → ∃ j, q.2 = reduced j)) = true := by
  revert i; decide +kernel

/-- All lists of `n` labels. -/
def allLists : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allLists n).flatMap fun l => [false :: l, true :: l]

/-- Every list of labels is among those of its length. -/
theorem mem_allLists : ∀ l : List Bool, l ∈ allLists l.length
  | [] => List.mem_cons_self ..
  | a :: l => by
    simp only [List.length_cons, allLists, List.mem_flatMap]
    exact ⟨l, mem_allLists l, by cases a <;> simp⟩

/-- An admissible labelling with trivial erased sides is one of the five. -/
theorem exists_reduced {c : TorusEdge 2 2 → Bool} (hc : IsAdmissible (unroll c))
    (h1 : c (first.side 0) = false) (h2 : c (second.side 0) = false)
    (h3 : c (third.side 0) = false) : ∃ j, c = labelling (reduced j) := by
  have key : (allLists 12).all (fun l =>
      !isReduced l ||
        decide (IsAdmissible (unroll (labelling l)) → ∃ j, l = reduced j)) = true := by
    decide +kernel
  have hm : edges.map c ∈ allLists 12 := by simpa [edges] using mem_allLists (edges.map c)
  have := List.all_eq_true.1 key _ hm
  simp only [isReduced, labelling_map, h1, h2, h3, Bool.or_false, Bool.not_false, Bool.not_true,
    Bool.false_or, decide_eq_true_eq] at this
  obtain ⟨j, hj⟩ := this hc
  exact ⟨j, (labelling_map c).symm.trans (congrArg labelling hj)⟩

/-- The five reduced labellings are admissible, distinct and reduced. -/
theorem reduced_spec :
    (∀ j, IsAdmissible (unroll (labelling (reduced j))) ∧ isReduced (reduced j) = true) ∧
      ∀ i j, labelling (reduced i) = labelling (reduced j) → i = j := by
  refine ⟨by decide +kernel, fun i j h => ?_⟩
  have key : ∀ i j, edges.map (labelling (reduced i)) = edges.map (labelling (reduced j)) →
      i = j := by decide +kernel
  exact key i j (by rw [h])

/-- A function on reduced values, as a sum over the five labellings. -/
theorem value_rootTerms {g : (TorusEdge 2 2 → Bool) → K}
    (hg : ∀ c, ¬IsAdmissible (unroll c) → g c = 0) (i : Fin 5) :
    value p g (rootTerms i) = ∑ j, (coeff (rootTerms i) j).eval p * g (labelling (reduced j)) := by
  have h := mem_rootTerms i
  generalize rootTerms i = t at h ⊢
  induction t with
  | nil => simp [value, coeff, Quartic.eval_zero]
  | cons q qs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := ih h.2
    simp only [value, List.map_cons, List.sum_cons, coeff, List.foldr_cons] at ih ⊢
    rw [ih]
    by_cases ha : IsAdmissible (unroll (labelling q.2))
    · obtain ⟨j0, hj0⟩ := h.1 ha
      have hne : ∀ j, (q.2 = reduced j) ↔ j = j0 := fun j =>
        ⟨fun e => reduced_spec.2 _ _ (congrArg labelling (e.symm.trans hj0)), fun e => e ▸ hj0⟩
      simp only [hne, apply_ite (Quartic.eval p), Quartic.eval_add]
      symm
      rw [Finset.sum_congr rfl (g := fun j => (if j = j0 then q.1.eval p * g (labelling q.2) else 0)
        + Quartic.eval p (qs.foldr (fun q r => if q.2 = reduced j then q.1.add r else r)
          Quartic.zero) * g (labelling (reduced j))) fun j _ => ?_, Finset.sum_add_distrib,
        Finset.sum_ite_eq', if_pos (Finset.mem_univ j0)]
      split_ifs with e
      · rw [hj0, e]; ring
      · ring
    · rw [hg _ ha, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [if_neg fun e => ha (by rw [e]; exact (reduced_spec.1 j).1)]

/-- The loop of the last face on an extension, in reduced coordinates. -/
theorem loop_root_extend {g : (TorusEdge 2 2 → Bool) → K}
    (hg : ∀ c, ¬IsAdmissible (unroll c) → g c = 0) (i : Fin 5) :
    root.loop p (extend p g) (labelling (reduced i)) =
      p.d * g (labelling (reduced i)) -
        (critical i).eval p * ∑ j, (critical j).eval p * g (labelling (reduced j)) := by
  have h1 : value p g (rootTerms i) = root.loop p (extend p g) (labelling (reduced i)) := by
    rw [rootTerms, value_erase, value_erase, value_erase, value_loopTerms, Quartic.eval_one,
      one_mul, Hexagon.loop_apply]
    simp [extend]
  have hc : ∀ j, (coeff (rootTerms i) j).eval p =
      (if i = j then p.d else 0) - (critical i).eval p * (critical j).eval p := by
    intro j
    have := congrArg (Quartic.eval p) (coeff_rootTerms i j)
    rw [Quartic.eval_add, Quartic.eval_mul, apply_ite (Quartic.eval p), Quartic.eval_dim,
      Quartic.eval_zero] at this
    linear_combination this
  rw [← h1, value_rootTerms p hg, Finset.mul_sum]
  simp only [hc, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, mul_assoc]

end TwoByTwo

namespace TwoByTwo

/-- The side that each erasure removes is kept by the faces erased after it. -/
theorem erased_kept : (∀ i, third.side i ≠ second.side 0) ∧
    (∀ i, third.side i ≠ first.side 0) ∧ ∀ i, second.side i ≠ first.side 0 := by
  decide +kernel

variable {K : Type*} [CommRing K] {p : Param K}

/-- A string net fixed by the three erased faces vanishes when it does at the five reduced
labellings. -/
theorem eq_zero_of_reduced {F : (TorusEdge 2 2 → Bool) → K} (h0 : IsUnit (1 + p.d ^ 2))
    (hF : F ∈ stringNets 2 2 K) (hz : ∀ j, F (labelling (reduced j)) = 0)
    (f1 : first.IsFixed p F) (f2 : second.IsFixed p F) (f3 : third.IsFixed p F) : F = 0 := by
  have base : ∀ c, c (first.side 0) = false → c (second.side 0) = false →
      c (third.side 0) = false → F c = 0 := fun c c1 c2 c3 =>
    (em (IsAdmissible (unroll c))).elim
      (fun hc => by obtain ⟨j, rfl⟩ := exists_reduced hc c1 c2 c3; exact hz j) (hF c)
  -- a hexagon that fixes `F` lifts the vanishing over its first side
  have lift : ∀ (h : Hexagon (TorusEdge 2 2)), h.IsFixed p F → ∀ P : (TorusEdge 2 2 → Bool) → Prop,
      (∀ c x, P c → P (h.relabel c x)) → (∀ c, P c → c (h.side 0) = false → F c = 0) →
      ∀ c, P c → F c = 0 := by
    intro h hf P hP hb c hc
    rcases e : c (h.side 0) with _ | _
    · exact hb c hc e
    rw [h.eq_loop_of_isFixed p hf h0 e, Finset.sum_eq_zero, mul_zero]
    intro x hx
    rw [hb _ (hP c x hc) (by simpa using hx), mul_zero]
  have h2 : ∀ c, c (first.side 0) = false → c (second.side 0) = false → F c = 0 :=
    fun c c1 c2 => lift third f3 (fun c => c (first.side 0) = false ∧ c (second.side 0) = false)
      (fun c x hc => ⟨(third.relabel_of_forall_ne c x erased_kept.2.1).trans hc.1,
        (third.relabel_of_forall_ne c x erased_kept.1).trans hc.2⟩)
      (fun c hc => base c hc.1 hc.2) c ⟨c1, c2⟩
  have h1 : ∀ c, c (first.side 0) = false → F c = 0 :=
    lift second f2 (fun c => c (first.side 0) = false)
      (fun c x hc => (second.relabel_of_forall_ne c x erased_kept.2.2).trans hc) h2
  exact funext fun c => lift first f1 (fun _ => True) (fun _ _ h => h) (fun c _ => h1 c) c trivial

variable (p) in
/-- The loop of a counted hexagon is the loop of its face. -/
theorem loop_hexagon (f : ZMod 2 × ZMod 2) (k : Fin 6) :
    (hexagon f k).loop p = (face (by decide) (by decide) f).loop p :=
  Hexagon.loop_shift p _ k

/-- A string net supported on reduced labellings extends to one that the three faces fix and
that has the same reduced values. -/
theorem extend_spec {g : (TorusEdge 2 2 → Bool) → K} (hg : g ∈ stringNets 2 2 K)
    (hge : ∀ c, c (first.side 0) = true ∨ c (second.side 0) = true ∨ c (third.side 0) = true →
      g c = 0)
    (comm : ∀ f g, ∀ F ∈ stringNets 2 2 K, (face (a := 2) (b := 2) (by decide) (by decide) f).loop p
        ((face (by decide) (by decide) g).loop p F) =
      (face (by decide) (by decide) g).loop p ((face (by decide) (by decide) f).loop p F)) :
    extend p g ∈ stringNets 2 2 K ∧ first.IsFixed p (extend p g) ∧
      second.IsFixed p (extend p g) ∧ third.IsFixed p (extend p g) := by
  have e3 := extendOver_eq_add p third fun c h => hge c (Or.inr (Or.inr h))
  have e2 := extendOver_eq_add p second fun c hc =>
    extendOver_apply_eq_zero p third erased_kept.1 (fun c' h => hge c' (Or.inr (Or.inl h))) hc
  have e1 := extendOver_eq_add p first fun c hc =>
    extendOver_apply_eq_zero p second erased_kept.2.2 (fun c' h =>
      extendOver_apply_eq_zero p third erased_kept.2.1 (fun c'' h' => hge c'' (Or.inl h')) h) hc
  have add_mem' : ∀ f k (F : (TorusEdge 2 2 → Bool) → K), F ∈ stringNets 2 2 K →
      F + p.d • (hexagon f k).loop p F ∈ stringNets 2 2 K ∧
        (hexagon f k).IsFixed p (F + p.d • (hexagon f k).loop p F) := fun f k F hF => by
    rw [Hexagon.IsFixed, loop_hexagon]
    exact isFixed_fixing p _ _ f hF
  have pres : ∀ f k f' k' (F : (TorusEdge 2 2 → Bool) → K), F ∈ stringNets 2 2 K →
      (hexagon f k).IsFixed p F →
      (hexagon f k).IsFixed p (F + p.d • (hexagon f' k').loop p F) := fun f k f' k' F hs hF => by
    simp only [Hexagon.IsFixed, loop_hexagon] at hF ⊢
    rw [map_add, map_smul, comm f f' F hs, hF, map_smul, smul_add, smul_comm]
  obtain ⟨s3, f3⟩ := add_mem' (1, 1) 5 g hg
  obtain ⟨s2, f2⟩ := add_mem' (1, 0) 5 _ s3
  obtain ⟨s1, f1⟩ := add_mem' (0, 1) 4 _ s2
  have eq : extend p g = _ := e1.trans (by rw [e2, e3])
  rw [eq]
  exact ⟨s1, f1, pres _ _ _ _ _ s2 f2, pres _ _ _ _ _ s2 (pres _ _ _ _ _ s3 f3)⟩

end TwoByTwo

open TwoByTwo

/-- The ground states of the two by two torus have dimension four, when the loops of its faces
commute. -/
theorem finrank_groundStates_two {K : Type*} [Field K] [CharZero K] (p : Param K)
    (ha : (2 : ℕ) ≠ 1) (hb : (2 : ℕ) ≠ 1)
    (comm : ∀ f g, ∀ F ∈ stringNets 2 2 K, (face ha hb f).loop p ((face ha hb g).loop p F) =
      (face ha hb g).loop p ((face ha hb f).loop p F)) :
    Module.finrank K (groundStates p (a := 2) (b := 2) ha hb) = 4 := by
  have h0 : IsUnit (1 + p.d ^ 2) := by
    refine isUnit_iff_ne_zero.2 fun h => ?_
    have : p.d = -2 := by linear_combination h - p.d_sq
    rw [this] at h
    norm_num at h
  have mem_iff : ∀ F, F ∈ groundStates p ha hb ↔
      F ∈ stringNets 2 2 K ∧ first.IsFixed p F ∧ second.IsFixed p F ∧ third.IsFixed p F ∧
        root.IsFixed p F := by
    intro F
    simp only [groundStates, Submodule.mem_inf, Submodule.mem_iInf, first, second, third, root,
      Hexagon.IsFixed, loop_hexagon, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    refine and_congr_right fun _ => ⟨fun h => ⟨h _, h _, h _, h _⟩, fun h f => ?_⟩
    obtain ⟨f1, f2⟩ := f
    fin_cases f1 <;> fin_cases f2
    exacts [h.2.2.2, h.1, h.2.1, h.2.2.1]
  let R : groundStates p ha hb →ₗ[K] (Fin 5 → K) :=
    { toFun := fun F j => F.1 (labelling (reduced j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨F, hF⟩ h
    obtain ⟨hs, f1, f2, f3, -⟩ := (mem_iff F).1 hF
    exact Subtype.ext (eq_zero_of_reduced h0 hs (fun j => congrFun h j) f1 f2 f3)
  let l : (Fin 5 → K) →ₗ[K] K := ∑ j, (critical j).eval p • LinearMap.proj j
  have hl : ∀ u, l u = ∑ j, (critical j).eval p * u j := fun u => by simp [l]
  have hv : (critical 0).eval p = (1 : K) := by simp [critical, Quartic.eval]
  have hrange : LinearMap.range R = LinearMap.ker l := by
    refine le_antisymm ?_ fun u hu => ?_
    · rintro _ ⟨⟨F, hF⟩, rfl⟩
      obtain ⟨hs, f1, f2, f3, f4⟩ := (mem_iff F).1 hF
      have := loop_root_extend p hs 0
      rw [TwoByTwo.extend, extendOver_eq_self p third f3 h0, extendOver_eq_self p second f2 h0,
        extendOver_eq_self p first f1 h0, f4, hv, one_mul, Pi.smul_apply, smul_eq_mul] at this
      rw [LinearMap.mem_ker, hl]
      exact sub_eq_self.1 this.symm
    · classical
      let g : (TorusEdge 2 2 → Bool) → K := fun c =>
        ∑ j, if c = labelling (reduced j) then u j else 0
      have hgz : ∀ j, g (labelling (reduced j)) = u j := fun j => by
        simp only [g]
        rw [Finset.sum_eq_single j (fun i _ hi => if_neg fun e => hi (reduced_spec.2 _ _ e).symm)
          (by simp), if_pos rfl]
      have hgs : g ∈ stringNets 2 2 K := fun c hc => Finset.sum_eq_zero fun j _ =>
        if_neg fun e => hc (by rw [e]; exact (reduced_spec.1 j).1)
      have hge : ∀ c, c (first.side 0) = true ∨ c (second.side 0) = true ∨
          c (third.side 0) = true → g c = 0 := fun c hc => Finset.sum_eq_zero fun j _ =>
        if_neg fun e => by
          have hr := (reduced_spec.1 j).2
          simp only [isReduced, ← e, Bool.not_eq_true', Bool.or_eq_false_iff] at hr
          simp [hr] at hc
      obtain ⟨s, f1, f2, f3⟩ := extend_spec hgs hge comm
      have hG : ∀ j, TwoByTwo.extend p g (labelling (reduced j)) = u j := fun j => by
        have hr := (reduced_spec.1 j).2
        simp only [isReduced, Bool.not_eq_true', Bool.or_eq_false_iff] at hr
        simp [TwoByTwo.extend, extendOver, hr, hgz]
      have f4 : root.IsFixed p (TwoByTwo.extend p g) := by
        refine sub_eq_zero.1 (eq_zero_of_reduced (F := _ - p.d • _) h0
          (sub_mem ?_ (Submodule.smul_mem _ _ s)) (fun j => ?_) ?_ ?_ ?_)
        · rw [root, loop_hexagon]; exact loop_mem_stringNets p ha hb _ s
        · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, loop_root_extend p hgs, hG, hgz]
          simp only [hgz, ← hl, LinearMap.mem_ker.1 hu]
          ring
        all_goals
          simp only [Hexagon.IsFixed, first, second, third, root, loop_hexagon] at f1 f2 f3 ⊢
          rw [map_sub, map_smul, comm _ _ _ s]
          simp only [f1, f2, f3, map_smul, smul_sub]
      exact ⟨⟨_, (mem_iff _).2 ⟨s, f1, f2, f3, f4⟩⟩, funext hG⟩
  have hsurj : LinearMap.range l = ⊤ := LinearMap.range_eq_top.2 fun r =>
    ⟨fun j => if j = 0 then r else 0, by simp [hl, hv]⟩
  have := l.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at this
  rw [← LinearMap.finrank_range_of_inj hinj, hrange]
  omega

end SharedLemmas.GoldenNet
