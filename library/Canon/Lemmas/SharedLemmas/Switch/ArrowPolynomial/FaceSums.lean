import Canon.Lemmas.SharedLemmas.Switch.ArrowPolynomial.StateSum
import Canon.Lemmas.SharedLemmas.Switch.ArrowPolynomial.TriangleFlip

/-!
# Sums over the splices at the corners of a face

The sum of the terms of the partial states can be expanded at the corners of a small face, and by
the skein tables most of the terms cancel there: a curl gives a factor `-A ^ 3` or `-A ^ (-3)`, a
bigon of a strand over another one drops out, and a triangle may be replaced by the one on the other
side of the strands.

## Main definitions

* `corner`: a partial state with other splices at the corners of a face.

## Main results

* `sum_partialStates`: the expansion of a sum over partial states.
* `IsFace.sum_curl`, `IsFace.sum_bigon`, `IsFace.Flips.sum_eq`: the three kinds of faces.
-/

open Diagram Finset LaurentPolynomial Virtual

namespace SharedLemmas.ArrowPolynomial

variable {D D' : PD} {k : ℕ}

/-- The partial state `t` with other splices at the corners `a` of a face: `m i` is the splice at
the corner `i` as it is seen from the face. -/
noncomputable def corner (a : Fin k → D.Dart) (t : D.Crossing → Option Bool)
    (m : Fin k → Option Bool) : D.Crossing → Option Bool :=
  Function.extend (fun i => (a i).1) (fun i => (m i).map (D.isOver (a i) == ·)) t

variable {a : Fin k → D.Dart} {t : D.Crossing → Option Bool}

/-- The splices at the corners of a face. -/
theorem corner_apply (ha : Function.Injective fun i => (a i).1) (m : Fin k → Option Bool)
    (i : Fin k) : corner a t m (a i).1 = (m i).map (D.isOver (a i) == ·) :=
  ha.extend_apply (g := fun i => (m i).map (D.isOver (a i) == ·)) t i

/-- The splices at the corners of a face, as they are seen from it. -/
theorem map_corner (ha : Function.Injective fun i => (a i).1) (m : Fin k → Option Bool)
    (i : Fin k) : (corner a t m (a i).1).map (D.isOver (a i) == ·) = m i := by
  rw [corner_apply ha]
  exact (by decide : ∀ (q : Bool) (κ : Option Bool), (κ.map (q == ·)).map (q == ·) = κ) _ _

/-- The splices away from the corners. -/
theorem corner_of_ne (m : Fin k → Option Bool) {c : D.Crossing} (hc : ∀ i, (a i).1 ≠ c) :
    corner a t m c = t c :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hc i hi

/-- The sum over the partial states, expanded at the corners of a face; the other choices are
those of another diagram. -/
theorem sum_partialStates {M : Type*} [AddCommMonoid M] {f : D'.Crossing → D.Crossing}
    (hf : Function.Injective f) (ha : Function.Injective fun i => (a i).1) {v : D.Crossing → Bool}
    {w : D'.Crossing → Bool} (hva : ∀ i, v (a i).1 = false)
    (hw : ∀ x, w x = true ↔ v (f x) = true ∨ ∃ i, (a i).1 = f x)
    (hv : ∀ c, (∀ x, f x ≠ c) → (∀ i, (a i).1 ≠ c) → v c = true)
    (F : (D.Crossing → Option Bool) → M) :
    ∑ t ∈ partialStates v, F t = ∑ s ∈ partialStates w, ∑ m : Fin k → Bool,
      F (corner a (Function.extend f s fun _ => none) (some ∘ m)) := by
  have hfar : ∀ (s : D'.Crossing → Option Bool) (m : Fin k → Bool) (x : D'.Crossing),
      (∀ i, (a i).1 ≠ f x) → corner a (Function.extend f s fun _ => none) (some ∘ m) (f x) = s x :=
    fun s m x hx => (corner_of_ne _ hx).trans (hf.extend_apply _ _ _)
  have hnone : ∀ (s : D'.Crossing → Option Bool) (m : Fin k → Bool) (c : D.Crossing),
      (∀ i, (a i).1 ≠ c) → (∀ x, f x ≠ c) →
        corner a (Function.extend f s fun _ => none) (some ∘ m) c = none :=
    fun s m c hc hc' => (corner_of_ne _ hc).trans
      (Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hc' x hx)
  rw [← sum_product']
  symm
  refine sum_bij (fun q _ => corner a (Function.extend f q.1 fun _ => none) (some ∘ q.2))
    (fun q hq => ?_) (fun q hq q' hq' h => ?_) (fun t ht => ?_) fun _ _ => rfl
  · refine mem_filter.2 ⟨mem_univ _, fun c => ?_⟩
    have hq' := (mem_filter.1 (mem_product.1 hq).1).2
    by_cases hc : ∃ i, (a i).1 = c
    · obtain ⟨i, rfl⟩ := hc
      rw [corner_apply ha, hva]
      rfl
    · have hc₁ := not_exists.1 hc
      by_cases hc' : ∃ x, f x = c
      · obtain ⟨x, rfl⟩ := hc'
        rw [hfar _ _ _ hc₁, hq' x, Bool.eq_iff_iff, hw, or_iff_left hc]
      · rw [hnone _ _ c hc₁ (not_exists.1 hc'), hv c (not_exists.1 hc') hc₁]
        rfl
  · have h₁ := (mem_filter.1 (mem_product.1 hq).1).2
    have h₂ := (mem_filter.1 (mem_product.1 hq').1).2
    refine Prod.ext (funext fun x => ?_) (funext fun i => ?_)
    · by_cases hx : ∃ i, (a i).1 = f x
      · have hx' := (hw x).2 (Or.inr hx)
        rw [Option.isNone_iff_eq_none.1 ((h₁ x).trans hx'),
          Option.isNone_iff_eq_none.1 ((h₂ x).trans hx')]
      · rw [← hfar q.1 q.2 x (not_exists.1 hx), ← hfar q'.1 q'.2 x (not_exists.1 hx)]
        exact congrFun h (f x)
    · refine Option.some.inj ((map_corner (t := Function.extend f q.1 fun _ => none) ha
        (some ∘ q.2) i).symm.trans ?_)
      exact (congrArg (Option.map _) (congrFun h (a i).1)).trans (map_corner ha (some ∘ q'.2) i)
  · have ht' := (mem_filter.1 ht).2
    refine ⟨(fun x => if w x then none else t (f x),
        fun i => D.isOver (a i) == (t (a i).1).getD false),
      mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, fun x => ?_⟩, mem_univ _⟩, funext fun c => ?_⟩
    · show (if w x then none else t (f x)).isNone = w x
      cases h : w x with
      | true => rfl
      | false =>
        rw [if_neg Bool.false_ne_true, ht', ← Bool.not_eq_true]
        exact fun h' => Bool.false_ne_true (h.symm.trans ((hw x).2 (Or.inl h')))
    · by_cases hc : ∃ i, (a i).1 = c
      · obtain ⟨i, rfl⟩ := hc
        rw [corner_apply ha]
        exact (by decide : ∀ (q : Bool) (κ : Option Bool), κ.isNone = false →
          some (q == (q == κ.getD false)) = κ) _ _ ((ht' (a i).1).trans (hva i))
      · by_cases hc' : ∃ x, f x = c
        · obtain ⟨x, rfl⟩ := hc'
          rw [hfar _ _ _ (not_exists.1 hc)]
          show (if w x then none else t (f x)) = _
          cases h : w x with
          | true => exact (Option.isNone_iff_eq_none.1
              ((ht' (f x)).trans (((hw x).1 h).resolve_right hc))).symm
          | false => rfl
        · rw [hnone _ _ c (not_exists.1 hc) (not_exists.1 hc'), Option.isNone_iff_eq_none.1
            ((ht' c).trans (hv c (not_exists.1 hc') (not_exists.1 hc)))]

/-- The term of a state that leaves alone all but some corners of a face. -/
theorem stateTerm_corner (o : D.Orientation) (ha : Function.Injective fun i => (a i).1)
    (ht : ∀ i, t (a i).1 = none) (m : Fin k → Bool) :
    stateTerm o (corner a t (some ∘ m)) =
      MvPolynomial.C (T (∑ i, spliceExponent (some (D.isOver (a i) == m i)))) *
        (MvPolynomial.C (T (∑ c, spliceExponent (t c))) *
          loopWeight (loopNumbers o (corner a t (some ∘ m)))) := by
  have h : ∑ i, spliceExponent (some (D.isOver (a i) == m i)) = ∑ c,
      (spliceExponent (corner a t (some ∘ m) c) - spliceExponent (t c)) := by
    refine Fintype.sum_of_injective _ ha _ _ (fun c hc => ?_) fun i => ?_
    · rw [corner_of_ne _ fun i hi => hc ⟨i, hi⟩, sub_self]
    · rw [corner_apply ha, ht]
      exact (sub_zero _).symm
  rw [h, sum_sub_distrib, ← mul_assoc, ← map_mul, ← T_add, sub_add_cancel]
  rfl

/-- Splices at the corners of a face that agree once its sides are contracted. -/
theorem IsFace.loopWeight_corner [NeZero k] (h : IsFace a) (o : D.Orientation)
    (t : D.Crossing → Option Bool) {m m' : Fin k → Option Bool} {n : ℕ}
    (hm : FaceRel n (faceData (fun i => o.out (a i)) m) (faceData (fun i => o.out (a i)) m')) :
    loopWeight (loopNumbers o (corner a t m)) =
      MvPolynomial.C delta ^ n * loopWeight (loopNumbers o (corner a t m')) := by
  rw [← loopWeight_add_replicate]
  refine congrArg _ (h.loopNumbers_eq o (fun c hc => ?_) ?_)
  · rw [corner_of_ne _ hc, corner_of_ne _ hc]
  · simpa only [map_corner h.injective] using hm

/-- A partial state that leaves the corners of a face alone. -/
theorem corner_none (ha : Function.Injective fun i => (a i).1) (ht : ∀ i, t (a i).1 = none) :
    corner a t (fun _ => none) = t := by
  funext c
  by_cases hc : ∃ i, (a i).1 = c
  · obtain ⟨i, rfl⟩ := hc
    rw [ht i]
    exact corner_apply ha (fun _ => none) i
  · exact corner_of_ne _ fun i hi => hc ⟨i, hi⟩

/-- A sum over the words in two letters, by their first letter. -/
theorem sum_vecCons {M : Type*} [AddCommMonoid M] {n : ℕ} (F : (Fin (n + 1) → Bool) → M) :
    ∑ m, F m = ∑ m : Fin n → Bool, F (Matrix.vecCons true m) +
      ∑ m : Fin n → Bool, F (Matrix.vecCons false m) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- The value `d` as a constant. -/
theorem C_delta : (MvPolynomial.C delta : MvPolynomial ℕ+ ℤ[T;T⁻¹]) =
    -MvPolynomial.C (T 2) - MvPolynomial.C (T (-2)) := by
  rw [delta, map_sub, map_neg]

/-- A curl multiplies the terms by a power of `-A ^ 3`. -/
theorem IsFace.sum_curl {a : Fin 1 → D.Dart} (h : IsFace a) (o : D.Orientation)
    (ht : ∀ i, t (a i).1 = none) :
    ∑ m : Fin 1 → Bool, stateTerm o (corner a t (some ∘ m)) =
      MvPolynomial.C (-T (if D.isOver (a 0) then -3 else 3)) * stateTerm o t := by
  obtain ⟨h₁, h₂⟩ := faceRel_curl fun i => o.out (a i)
  have key : ∀ q : Bool, (-T (if q then -3 else 3) : ℤ[T;T⁻¹]) =
      T (spliceExponent (some (q == true))) * delta + T (spliceExponent (some (q == false))) := by
    rintro (_ | _)
    · show -T 3 = T 1 * (-T 2 - T (-2)) + T (-1)
      rw [mul_sub, mul_neg, ← T_add, ← T_add]
      ring_nf
    · show -T (-3) = T (-1) * (-T 2 - T (-2)) + T 1
      rw [mul_sub, mul_neg, ← T_add, ← T_add]
      ring_nf
  rw [key, map_add, map_mul, stateTerm]
  simp only [sum_vecCons, Fintype.sum_subsingleton _ ![], stateTerm_corner o h.injective ht,
    h.loopWeight_corner o t h₁, h.loopWeight_corner o t h₂, corner_none h.injective ht,
    Fin.sum_univ_one, Matrix.cons_val_zero]
  ring

/-- A bigon with one strand over the other drops out. -/
theorem IsFace.sum_bigon {a : Fin 2 → D.Dart} (h : IsFace a) (o : D.Orientation)
    (ht : ∀ i, t (a i).1 = none) (hq : D.isOver (a 0) ≠ D.isOver (a 1)) :
    ∑ m : Fin 2 → Bool, stateTerm o (corner a t (some ∘ m)) = stateTerm o t := by
  obtain ⟨h₁, h₂, h₃⟩ := faceRel_bigon fun i => o.out (a i)
  simp only [sum_vecCons, Fintype.sum_subsingleton _ ![], stateTerm_corner o h.injective ht,
    h.loopWeight_corner o t h₁, h.loopWeight_corner o t h₂, h.loopWeight_corner o t h₃,
    corner_none h.injective ht, Fin.sum_univ_two, Matrix.cons_val, C_delta]
  rw [stateTerm]
  generalize D.isOver (a 0) = q at hq
  generalize D.isOver (a 1) = q' at hq
  obtain rfl : q' = !q := by revert q q'; decide
  cases q <;> norm_num [spliceExponent] <;> ring

/-- Three states at the corners of a triangle cancel each other. -/
theorem IsFace.sum_triangle {a : Fin 3 → D.Dart} (h : IsFace a) (o : D.Orientation)
    (ht : ∀ i, t (a i).1 = none) (hq : D.isOver (a 0) ≠ D.isOver (a 1)) :
    ∑ m : Fin 3 → Bool, stateTerm o (corner a t (some ∘ m)) =
      stateTerm o (corner a t (some ∘ ![false, false, true])) +
        ∑ b, ∑ b', stateTerm o (corner a t (some ∘ ![b, b', false])) := by
  obtain ⟨h₁, h₂⟩ := faceRel_triangle fun i => o.out (a i)
  have hcancel : stateTerm o (corner a t (some ∘ ![true, true, true])) +
      stateTerm o (corner a t (some ∘ ![true, false, true])) +
        stateTerm o (corner a t (some ∘ ![false, true, true])) = 0 := by
    simp only [stateTerm_corner o h.injective ht, h.loopWeight_corner o t h₁,
      h.loopWeight_corner o t h₂, Fin.sum_univ_three, Matrix.cons_val, C_delta]
    generalize D.isOver (a 0) = q at hq
    generalize D.isOver (a 1) = q' at hq
    obtain rfl : q' = !q := by revert q q'; decide
    simp only [T_add _ (spliceExponent (some (D.isOver (a 2) == _))), map_mul]
    cases q <;> norm_num [spliceExponent] <;> ring
  simp only [sum_vecCons, Fintype.sum_subsingleton _ ![], Fintype.sum_bool]
  linear_combination hcancel

section Flip

variable {a : Fin 3 → D.Dart} {h : IsFace a} {π : Equiv.Perm D.Dart} {e : D.Crossing ≃ D'.Crossing}
  {r : D.Crossing → ZMod 4} {o : D.Orientation} {o' : D'.Orientation}

/-- The corners of the triangle on the other side of a third move lie on the same strands. -/
theorem isOver_relabel_opp
    (hover : ∀ x i, (t x ≠ none ∨ ∃ j, (a j).1 = x) → D'.isOver (e x, i + r x) = D.isOver (x, i))
    (i : Fin 3) : D'.isOver (relabel e r (D.opp (a i))) = D.isOver (a i) := by
  refine (hover _ _ (Or.inr ⟨i, rfl⟩)).trans ?_
  rw [D.isOver_eq, show D.isOver (a i) = D.isOver ((a i).1, (a i).2) from rfl, D.isOver_eq]
  exact congrArg (· == D.oddOver (a i).1)
    ((by decide : ∀ j : ZMod 4, decide (j + 2 = 1 ∨ j + 2 = 3) = decide (j = 1 ∨ j = 3)) (a i).2)

/-- The terms of two states on the two sides of a third move. -/
theorem IsFace.Flips.stateTerm_eq (hπ : h.Flips π) (hloops : D.loops = D'.loops)
    (hedge : ∀ d, D'.edge (relabel e r d) = relabel e r (π (D.edge (π.symm d))))
    (hout : ∀ x i, o'.out (e x, i + r x) = o.out (x, i)) (ht : ∀ i, t (a i).1 = none)
    (hover : ∀ x i, (t x ≠ none ∨ ∃ j, (a j).1 = x) → D'.isOver (e x, i + r x) = D.isOver (x, i))
    {m m' : Fin 3 → Bool}
    (hm : FaceRel 0 (faceData (fun i => o.out (a i)) (some ∘ m))
      (flippedData (fun i => o.out (a i)) (some ∘ m')))
    (hexp : ∑ i, spliceExponent (some (D.isOver (a i) == m i)) =
      ∑ i, spliceExponent (some (D.isOver (a i) == m' i))) :
    stateTerm o (corner a t (some ∘ m)) =
      stateTerm o' (corner (fun i => relabel e r (D.opp (a i))) (fun x => t (e.symm x))
        (some ∘ m')) := by
  have h' := hπ.isFace hedge
  have hq := isOver_relabel_opp hover
  have hcor : ∀ i, (corner (fun i => relabel e r (D.opp (a i))) (fun x => t (e.symm x))
      (some ∘ m') (e (a i).1)).map (D.isOver (a i) == ·) = (some ∘ m') i := fun i => by
    rw [← hq i]
    exact map_corner h'.injective (some ∘ m') i
  have hfar : ∀ x, (∀ i, (a i).1 ≠ x) → corner (fun i => relabel e r (D.opp (a i)))
      (fun x => t (e.symm x)) (some ∘ m') (e x) = t x := fun x hx => by
    rw [corner_of_ne _ fun i hi => hx i (e.injective hi), e.symm_apply_apply]
  have hnum : loopNumbers o (corner a t (some ∘ m)) = loopNumbers o'
      (corner (fun i => relabel e r (D.opp (a i))) (fun x => t (e.symm x)) (some ∘ m')) := by
    refine hπ.loopNumbers_eq hloops hedge (fun x i hx => hover x i ?_) hout (fun x hx => ?_) ?_
    · by_cases hc : ∃ j, (a j).1 = x
      · exact Or.inr hc
      · rw [hfar x fun j hj => hc ⟨j, hj⟩] at hx
        exact Or.inl hx
    · rw [hfar x hx, corner_of_ne _ hx]
    · simpa only [hcor, map_corner h.injective] using hm
  rw [stateTerm_corner o h.injective ht, stateTerm_corner o' h'.injective
    fun i => (congrArg t (e.symm_apply_apply _)).trans (ht i)]
  simp only [hq, hexp, hnum]
  rw [← e.sum_comp]
  simp only [e.symm_apply_apply]

/-- The sums over the splices at the corners of a triangle agree on the two sides of a third
move. -/
theorem IsFace.Flips.sum_eq (hπ : h.Flips π) (hloops : D.loops = D'.loops)
    (hedge : ∀ d, D'.edge (relabel e r d) = relabel e r (π (D.edge (π.symm d))))
    (hout : ∀ x i, o'.out (e x, i + r x) = o.out (x, i)) (ht : ∀ i, t (a i).1 = none)
    (hover : ∀ x i, (t x ≠ none ∨ ∃ j, (a j).1 = x) → D'.isOver (e x, i + r x) = D.isOver (x, i))
    (hq : D.isOver (a 0) ≠ D.isOver (a 1)) :
    ∑ m : Fin 3 → Bool, stateTerm o (corner a t (some ∘ m)) =
      ∑ m : Fin 3 → Bool, stateTerm o' (corner (fun i => relabel e r (D.opp (a i)))
        (fun x => t (e.symm x)) (some ∘ m)) := by
  obtain ⟨h₁, h₂⟩ := faceRel_flipped fun i => o.out (a i)
  have hq' := isOver_relabel_opp hover
  rw [h.sum_triangle o ht hq, (hπ.isFace hedge).sum_triangle o'
    (fun i => (congrArg t (e.symm_apply_apply _)).trans (ht i)) (by rwa [hq', hq']),
    hπ.stateTerm_eq hloops hedge hout ht hover h₁ rfl]
  have key : ∀ b b' : Bool, stateTerm o (corner a t (some ∘ ![b, b', false])) =
      stateTerm o' (corner (fun i => relabel e r (D.opp (a i))) (fun x => t (e.symm x))
        (some ∘ ![!b', !b, false])) := fun b b' => by
    refine hπ.stateTerm_eq hloops hedge hout ht hover (h₂ b b') ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    generalize D.isOver (a 0) = q at hq
    generalize D.isOver (a 1) = q' at hq
    congr 1
    revert q q' b b'
    decide
  simp only [key, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  ring

end Flip

end SharedLemmas.ArrowPolynomial
