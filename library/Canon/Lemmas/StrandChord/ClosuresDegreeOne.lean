/-
Closures of diagrams with at most one chord, and terms of degree one of products.
-/
import Canon.Lemmas.ChordDiagram.SplitDeframe
import Canon.Lemmas.StrandChord.ClosuresChords

/-!
# Closures in degree zero and one

The closure of the empty diagram is the diagram without chords; the closure of a chord between two
strands is counted on the circle `c` exactly when both strands lie on `c`; turning strands upside
down changes the class of a chord by the product of the signs of its two ends.  In a product of
series that begin with `1` the terms of degree one add up.

## Main results

* `StrandChord.ChordAlgebra.glue_of_chord_keep`: turning strands at the ends of a chord.
* `StrandChord.ChordAlgebra.closures_one`: the closure of the empty diagram.
* `StrandChord.ChordAlgebra.onlyOn_closures_of_chord`: the self-chord coefficient of a closure.
* `GradedCompletion.component_one_list_prod`: the term of degree one of a product.
-/

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜]

/-- The term of degree one of a product of two series that begin with `1` is the sum of their
terms of degree one. -/
theorem component_one_mul_eq_add {x y : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 1)
    (hy : component 𝒜 0 y = 1) :
    component 𝒜 1 (x * y) = component 𝒜 1 x + component 𝒜 1 y := by
  rw [component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, hx, hy, one_mul, mul_one]
  exact add_comm _ _

/-- A product of series that begin with `1` begins with `1`. -/
theorem component_zero_list_prod {l : List (GradedCompletion 𝒜)}
    (h : ∀ x ∈ l, component 𝒜 0 x = 1) : component 𝒜 0 l.prod = 1 := by
  induction l with
  | nil => exact component_zero_one
  | cons x l ih =>
    rw [List.prod_cons, component_zero_mul, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), one_mul]

/-- The term of degree one of a product of series that begin with `1` is the sum of their terms
of degree one. -/
theorem component_one_list_prod {l : List (GradedCompletion 𝒜)}
    (h : ∀ x ∈ l, component 𝒜 0 x = 1) :
    component 𝒜 1 l.prod = (l.map (component 𝒜 1)).sum := by
  induction l with
  | nil => rw [List.prod_nil, component_one, if_neg one_ne_zero, List.map_nil, List.sum_nil]
  | cons x l ih =>
    have hl : ∀ y ∈ l, component 𝒜 0 y = 1 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.prod_cons, component_one_mul_eq_add (h x List.mem_cons_self)
      (component_zero_list_prod hl), ih hl, List.map_cons, List.sum_cons]

/-- The inverse of a series that begins with `1` begins with `1`. -/
theorem component_zero_ringInverse {x : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 1) :
    component 𝒜 0 (Ring.inverse x) = 1 := by
  have h := congrArg (component 𝒜 0)
    (Ring.mul_inverse_cancel x (isUnit_of_component_zero_eq_one x hx))
  rwa [component_zero_mul, hx, one_mul, component_zero_one] at h

/-- The term of degree one of the inverse of a series that begins with `1` is the negative of
the term of degree one of the series. -/
theorem component_one_ringInverse {x : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 1) :
    component 𝒜 1 (Ring.inverse x) = -component 𝒜 1 x := by
  have h := congrArg (component 𝒜 1)
    (Ring.mul_inverse_cancel x (isUnit_of_component_zero_eq_one x hx))
  rw [component_one_mul_eq_add hx (component_zero_ringInverse hx), component_one,
    if_neg one_ne_zero] at h
  exact eq_neg_of_add_eq_zero_right h

end GradedCompletion

namespace StrandChord

open ChordDiagram Diagram

variable {ι : Type*} [DecidableEq ι] {k : ℕ}

namespace ChordAlgebra

variable (R : Type*) [CommRing R]

/-- Turning strands upside down, each strand kept in its place, gives the chord between two
different strands the sign `-1` when exactly one of the two is turned. -/
theorem glue_of_chord_keep (r : ι → Bool) {i j : ι} (h : i ≠ j) :
    glue R (fun s => (s, 0)) r (of R ι (chord i j)) =
      (if r i = r j then (1 : ℤ) else -1) • of R ι (chord i j) := by
  have hp : Function.Injective (fun s : ι => (s, 0)) := fun _ _ e => (Prod.mk.inj e).1
  have hne : ((i, 0) : ι × ℕ) ≠ (j, 0) := fun e => h (Prod.mk.inj e).1
  have hU : Raw.IsValid ({s((i, 0), (j, 0))} : Finset (Sym2 (ι × ℕ))) :=
    Raw.isValid_singleton hne
  have hsame : ∀ x ∈ Raw.points ({s((i, 0), (j, 0))} : Finset (Sym2 (ι × ℕ))),
      ∀ y ∈ Raw.points ({s((i, 0), (j, 0))} : Finset (Sym2 (ι × ℕ))), x.1 = y.1 → x = y := by
    intro x hx y hy hxy
    rw [Raw.points_singleton, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    all_goals first | rfl | exact absurd hxy h | exact absurd hxy.symm h
  rw [chord_eq_ofRaw h, glue_of R hp, glueSign_ofRaw hU,
    glue_ofRaw hU hp r (φ := id) (fun _ _ => rfl)
      (fun _ _ _ _ _ hlt => absurd hlt (lt_irrefl 0))
      (fun x hx y hy hxy hlt => absurd (congrArg Prod.snd (hsame x hx y hy hxy)) hlt.ne)]
  congr 1
  · rw [Raw.points_singleton, Finset.filter_insert, Finset.filter_singleton]
    cases hi : r i <;> cases hj : r j <;> simp [Finset.card_pair hne]

/-- The closure of the empty diagram is the diagram without chords. -/
theorem closures_one {comp : ι → Fin k} {o : Fin k → List ι} (ho : ∀ s i, s ∈ o i ↔ comp s = i)
    (hnd : ∀ i, (o i).Nodup) :
    closures R comp o 1 = Space.ofWords R fun _ => [] := by
  have e := closures_glue_const_prod_chord R ho hnd ([] : List (Unit × ι × ι)) (by simp) (by simp)
    (fun _ => 0) (by simp) false
  simp only [List.map_nil, List.prod_nil] at e
  rw [glue_one (fun _ _ h => (Prod.mk.inj h).1)] at e
  rw [e]
  congr 1
  funext c
  simp

/-- The closure of a chord between two different strands has on a circle one foot for each of
the two strands that lies on the circle. -/
theorem closures_of_chord {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) {a b : ι} (h : a ≠ b) :
    closures R comp o (of R ι (chord a b)) = Space.ofWords R fun c =>
      List.replicate ((if comp a = c then 1 else 0) + if comp b = c then 1 else 0) 0 := by
  have e := closures_glue_const_prod_chord R ho hnd [((), a, b)] (by simpa using h) (by simp)
    (fun _ => 0) (fun _ _ _ _ _ => Subsingleton.elim _ _) false
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at e
  rw [glue_of_chord_keep R _ h, if_pos rfl, one_smul] at e
  rw [e]
  congr 1
  funext c
  have hflat : ∀ l : List ι,
      (l.flatMap fun x => if false = true then
          ((List.filter (fun d : Unit × ι × ι => decide (d.2.1 = x ∨ d.2.2 = x))
            [((), a, b)]).map fun _ => 0).reverse
        else (List.filter (fun d : Unit × ι × ι => decide (d.2.1 = x ∨ d.2.2 = x))
            [((), a, b)]).map fun _ => 0) =
        List.replicate (l.countP fun x => decide (a = x ∨ b = x)) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, ih, List.countP_cons, if_neg (by decide)]
      by_cases hx : a = x ∨ b = x
      · simp [hx, List.replicate_succ]
      · simp [hx]
  rw [hflat]
  congr 1
  have hcount : ∀ l : List ι, l.countP (fun x => decide (a = x ∨ b = x)) =
      l.count a + l.count b := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.countP_cons, List.count_cons, List.count_cons, ih]
      rcases eq_or_ne a x with rfl | ha
      · simp [Ne.symm h, h]
        ring
      · rcases eq_or_ne b x with rfl | hb
        · simp [ha.symm]
          ring
        · simp [ha, hb, ha.symm, hb.symm]
  rw [hcount, (hnd c).count, (hnd c).count]
  simp only [ho]

/-- The closure of a chord between two different strands is counted on the circle `c` exactly
when both strands lie on `c`. -/
theorem onlyOn_closures_of_chord {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) {a b : ι} (h : a ≠ b)
    (c : Fin k) :
    onlyOn R c (fun _ => (1 : R)) (closures R comp o (of R ι (chord a b))) =
      if comp a = c ∧ comp b = c then 1 else 0 := by
  obtain ⟨n, hn⟩ : ∃ n : Fin k → ℕ,
      n = fun e => (if comp a = e then 1 else 0) + if comp b = e then 1 else 0 := ⟨_, rfl⟩
  have hcode : IsCode fun e => List.replicate (n e) 0 := by
    intro e x hx
    have hx0 : x = 0 := List.eq_of_mem_replicate hx
    subst hx0
    simp only [List.count_replicate_self, hn]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp
  rw [closures_of_chord R ho hnd h, show (fun e => List.replicate
      ((if comp a = e then 1 else 0) + if comp b = e then 1 else 0) (0 : ℕ)) =
    fun e => List.replicate (n e) 0 by rw [hn], onlyOn_ofWords R c _ hcode, onlyWords]
  refine if_congr ?_ rfl rfl
  simp only [List.replicate_eq_nil_iff, hn]
  constructor
  · intro hall
    by_contra hc
    rcases not_and_or.mp hc with ha | hb
    · have := hall _ ha
      simp at this
    · have := hall _ hb
      simp at this
  · rintro ⟨ha, hb⟩ e he
    simp [ha, hb, Ne.symm he]

end ChordAlgebra

end StrandChord
