/-
Coarse components of a boundary cut a group in two.
-/
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation

/-!
# Cuts of a group by coarse components of a boundary

The Cayley graph of a group for a finite set `S` of steps has the edges `g ↦ s * g`.  It is
`ρ`-simply connected when a mod 2 label of the edges with sum zero along all closed walks of
length at most `ρ` is a coboundary.  For a set `Ω` call two boundary points related when a walk of
length at most `ρ` joins them.  Then each class of related boundary points has a side: a set whose
boundary edges are exactly the edges that leave `Ω` at the class.

Translations on the right are the symmetries of the graph.

## Main results

* `LowDimensionalTopology.exists_isSide`: each class of boundary points has a side.
* `LowDimensionalTopology.IsSide.eq_or_eq_compl`: the side is unique up to complement.
* `LowDimensionalTopology.IsSide.mem_iff_of_walk`: walks that avoid the class stay on one side.
* `LowDimensionalTopology.IsSide.image_mul_right`: sides translate.
-/

open scoped Classical

namespace LowDimensionalTopology

variable {K : Type*} [Group K]

/-- The end of the walk along `l` from `g`. -/
def endPoint : List K → K → K
  | [], g => g
  | s :: l, g => endPoint l (s * g)

/-- The sum of the labels `f` along the walk along `l` from `g`. -/
def walkSum (f : K → K → ZMod 2) : List K → K → ZMod 2
  | [], _ => 0
  | s :: l, g => f s g + walkSum f l (s * g)

/-- The end of a walk commutes with translation. -/
theorem endPoint_mul_right (l : List K) (g k : K) : endPoint l (g * k) = endPoint l g * k := by
  induction l generalizing g with
  | nil => rfl
  | cons s l ih => simp only [endPoint, ← mul_assoc, ih]

/-- The end of a concatenated walk. -/
theorem endPoint_append (l l' : List K) (g : K) :
    endPoint (l ++ l') g = endPoint l' (endPoint l g) := by
  induction l generalizing g with
  | nil => rfl
  | cons s l ih => exact ih _

/-- A walk telescopes a coboundary. -/
theorem walkSum_sub (F : K → ZMod 2) (l : List K) (g : K) :
    walkSum (fun s x => F (s * x) - F x) l g = F (endPoint l g) - F g := by
  induction l generalizing g with
  | nil => simp [walkSum, endPoint]
  | cons s l ih => simp [walkSum, endPoint, ih]

/-- The Cayley graph for `S` is `ρ`-simply connected: a mod 2 label of the edges whose sum along
every closed walk of length at most `ρ` vanishes is a coboundary. -/
def IsSimplyConnectedWithin (S : Finset K) (ρ : ℕ) : Prop :=
  ∀ f : K → K → ZMod 2,
    (∀ l : List K, (∀ s ∈ l, s ∈ S) → l.length ≤ ρ → endPoint l 1 = 1 →
      ∀ g, walkSum f l g = 0) →
    ∃ F : K → ZMod 2, ∀ s ∈ S, ∀ g, F (s * g) = F g + f s g

/-- A walk of length at most `r` along `S` leads from `a` to `b`. -/
def Near (S : Finset K) (r : ℕ) (a b : K) : Prop :=
  ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ l.length ≤ r ∧ endPoint l a = b

/-- The points of `Ω` from which a step of `S` leaves it. -/
def boundary (S : Finset K) (Ω : Set K) : Set K :=
  {g | g ∈ Ω ∧ ∃ s ∈ S, s * g ∉ Ω}

/-- Two boundary points joined by a short walk. -/
def NearBoundary (S : Finset K) (ρ : ℕ) (Ω : Set K) (a b : K) : Prop :=
  a ∈ boundary S Ω ∧ b ∈ boundary S Ω ∧ Near S ρ a b

/-- The class of a boundary point for the chains of short walks. -/
def component (S : Finset K) (ρ : ℕ) (Ω : Set K) (a : K) : Set K :=
  {b | Relation.EqvGen (NearBoundary S ρ Ω) a b}

/-- The edge from `g` along `s` leaves `Ω` at a point of `C`, in one of the two directions. -/
def Crosses (Ω C : Set K) (s g : K) : Prop :=
  (g ∈ Ω ∧ s * g ∉ Ω ∧ g ∈ C) ∨ (g ∉ Ω ∧ s * g ∈ Ω ∧ s * g ∈ C)

/-- The boundary edges of `A` are exactly the edges that leave `Ω` at `C`. -/
def IsSide (S : Finset K) (Ω C A : Set K) : Prop :=
  ∀ s ∈ S, ∀ g, ((g ∈ A ↔ s * g ∉ A) ↔ Crosses Ω C s g)

variable {S : Finset K} {ρ : ℕ} {Ω C A B : Set K}

/-- A chain from a boundary point stays on the boundary. -/
theorem component_subset_boundary {a : K} (ha : a ∈ boundary S Ω) :
    component S ρ Ω a ⊆ boundary S Ω := by
  intro b hb
  have key : ∀ x y, Relation.EqvGen (NearBoundary S ρ Ω) x y →
      (x ∈ boundary S Ω ↔ y ∈ boundary S Ω) := by
    intro x y h
    induction h with
    | rel _ _ h => exact iff_of_true h.1 h.2.1
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key a b hb).1 ha

theorem self_mem_component (a : K) : a ∈ component S ρ Ω a := Relation.EqvGen.refl a

/-- A boundary point near a point of a class belongs to the class. -/
theorem mem_component_of_near {a b c : K} (hb : b ∈ component S ρ Ω a) (hbb : b ∈ boundary S Ω)
    (hc : c ∈ boundary S Ω) (h : Near S ρ b c) : c ∈ component S ρ Ω a :=
  hb.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hbb, hc, h⟩)

/-- A nonempty intersection makes two classes equal. -/
theorem component_eq_of_mem {a b : K} (hb : b ∈ component S ρ Ω a) :
    component S ρ Ω b = component S ρ Ω a := by
  ext c
  exact ⟨fun hc => hb.trans _ _ _ hc, fun hc => (hb.symm _ _).trans _ _ _ hc⟩

/-- The first parts of a walk of length at most `r` are walks of length at most `r`. -/
theorem near_endPoint_take {l : List K} (hl : ∀ s ∈ l, s ∈ S) {r : ℕ} (hr : l.length ≤ r) (g : K)
    (i : ℕ) : Near S r g (endPoint (l.take i) g) :=
  ⟨l.take i, fun s hs => hl s (List.mem_of_mem_take hs),
    (List.length_take_le' _ _).trans hr, rfl⟩

/-- **Each class of boundary points has a side.** -/
theorem exists_isSide (hS : IsSimplyConnectedWithin S ρ) (hSinv : ∀ s ∈ S, s⁻¹ ∈ S)
    {a : K} (ha : a ∈ boundary S Ω) :
    ∃ A, IsSide S Ω (component S ρ Ω a) A := by
  set C := component S ρ Ω a with hC
  let f : K → K → ZMod 2 := fun s g => if Crosses Ω C s g then 1 else 0
  let χ : K → ZMod 2 := fun g => if g ∈ Ω then 1 else 0
  obtain ⟨F, hF⟩ := hS f fun l hl hlen hend g => by
    have hclosed : endPoint l g = g := by
      rw [← one_mul g, endPoint_mul_right, hend]
    -- the positions of the walk
    by_cases hmeet : ∃ i, endPoint (l.take i) g ∈ C
    · -- then every crossing of the walk is at the class
      obtain ⟨i, hi⟩ := hmeet
      have hall : ∀ j, endPoint (l.take j) g ∈ boundary S Ω → endPoint (l.take j) g ∈ C := by
        intro j hj
        refine mem_component_of_near hi (component_subset_boundary ha hi) hj ?_
        -- walk on from the earlier position, or around the closed walk
        rcases le_total i j with hij | hji
        · refine ⟨(l.take j).drop i, fun s hs =>
            hl s (List.mem_of_mem_take (List.mem_of_mem_drop hs)),
            ?_, ?_⟩
          · exact le_trans (by simp) ((List.length_take_le' j l).trans hlen)
          · rw [← endPoint_append]
            congr 1
            rw [← Nat.min_eq_left hij, ← List.take_take, Nat.min_eq_left hij]
            exact List.take_append_drop i (l.take j)
        · refine ⟨l.drop i ++ l.take j, fun s hs => ?_, ?_, ?_⟩
          · rcases List.mem_append.1 hs with h | h
            exacts [hl s (List.mem_of_mem_drop h), hl s (List.mem_of_mem_take h)]
          · simp only [List.length_append, List.length_drop, List.length_take]
            omega
          · rw [← endPoint_append, ← List.append_assoc, List.take_append_drop, endPoint_append,
              hclosed]
      have key : ∀ (m : List K) (j : ℕ), l.drop j = m →
          walkSum f m (endPoint (l.take j) g) =
            walkSum (fun s x => χ (s * x) - χ x) m (endPoint (l.take j) g) := by
        intro m
        induction m with
        | nil => intros; rfl
        | cons s m ih =>
          intro j hj
          have hjl : j < l.length := by
            by_contra h
            rw [List.drop_eq_nil_of_le (not_lt.1 h)] at hj
            simp at hj
          rw [List.drop_eq_getElem_cons hjl, List.cons.injEq] at hj
          have hnext : endPoint (l.take (j + 1)) g = s * endPoint (l.take j) g := by
            rw [List.take_succ_eq_append_getElem hjl, endPoint_append, hj.1]
            rfl
          simp only [walkSum]
          rw [← hnext, ih (j + 1) hj.2, hnext]
          congr 1
          have hs : s ∈ S := hl s (hj.1 ▸ List.getElem_mem hjl)
          set x := endPoint (l.take j) g with hx
          by_cases h1 : x ∈ Ω <;> by_cases h2 : s * x ∈ Ω
          · simp [f, χ, Crosses, h1, h2]
          · have hb : x ∈ C := hall j ⟨h1, s, hs, h2⟩
            simp [f, χ, Crosses, h1, h2, hb]
          · have hb : s * x ∈ C := by
              rw [← hnext]
              refine hall (j + 1) ?_
              rw [hnext]
              exact ⟨h2, s⁻¹, hSinv s hs, by simpa using h1⟩
            simp [f, χ, Crosses, h1, h2, hb]
          · simp [f, χ, Crosses, h1, h2]
      have h0 := key l 0 rfl
      simp only [List.take_zero, endPoint] at h0
      rw [h0, walkSum_sub, hclosed, sub_self]
    · push Not at hmeet
      have key : ∀ (m : List K) (j : ℕ), l.drop j = m →
          walkSum f m (endPoint (l.take j) g) = 0 := by
        intro m
        induction m with
        | nil => intros; rfl
        | cons s m ih =>
          intro j hj
          have hjl : j < l.length := by
            by_contra h
            rw [List.drop_eq_nil_of_le (not_lt.1 h)] at hj
            simp at hj
          rw [List.drop_eq_getElem_cons hjl, List.cons.injEq] at hj
          have hnext : endPoint (l.take (j + 1)) g = s * endPoint (l.take j) g := by
            rw [List.take_succ_eq_append_getElem hjl, endPoint_append, hj.1]
            rfl
          simp only [walkSum]
          have h1 := hmeet j
          have h2 := hmeet (j + 1)
          rw [hnext] at h2
          rw [← hnext, ih (j + 1) hj.2]
          simp [f, Crosses, h1, h2]
      simpa [List.take_zero, endPoint] using key l 0 rfl
  refine ⟨{g | F g = 1}, fun s hs g => ?_⟩
  simp only [Set.mem_ofPred_eq, hF s hs g, f]
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2 (F g) with h | h <;> split_ifs <;> simp_all

/-- Along a step, membership in a side changes exactly at a crossing. -/
theorem IsSide.mem_iff (hA : IsSide S Ω C A) {s : K} (hs : s ∈ S) {g : K}
    (h : ¬ Crosses Ω C s g) : s * g ∈ A ↔ g ∈ A := by
  have := hA s hs g
  tauto

/-- The complement of a side is a side. -/
theorem IsSide.compl (hA : IsSide S Ω C A) : IsSide S Ω C Aᶜ := fun s hs g => by
  have := hA s hs g
  simp only [Set.mem_compl_iff, not_not]
  rw [← this]
  tauto

/-- A side is unique up to complement, the steps generating. -/
theorem IsSide.eq_or_eq_compl (hgen : ∀ g : K, ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ endPoint l 1 = g)
    (hA : IsSide S Ω C A) (hB : IsSide S Ω C B) : B = A ∨ B = Aᶜ := by
  have hconst : ∀ g, (g ∈ A ↔ g ∈ B) ↔ ((1 : K) ∈ A ↔ (1 : K) ∈ B) := by
    intro g
    obtain ⟨l, hl, rfl⟩ := hgen g
    generalize (1 : K) = x
    induction l generalizing x with
    | nil => rfl
    | cons s l ih =>
      have hA' := hA s (hl s (by simp)) x
      have hB' := hB s (hl s (by simp)) x
      have hih := ih (fun t ht => hl t (by simp [ht])) (s * x)
      simp only [endPoint]
      tauto
  by_cases h : (1 : K) ∈ A ↔ (1 : K) ∈ B
  · left
    ext g
    have := hconst g
    tauto
  · right
    ext g
    have := hconst g
    simp only [Set.mem_compl_iff]
    tauto

/-- A walk that avoids the class stays on one side. -/
theorem IsSide.mem_iff_of_walk (hA : IsSide S Ω C A) {l : List K} (hl : ∀ s ∈ l, s ∈ S) {x : K}
    (hno : ∀ i, endPoint (l.take i) x ∉ C) : endPoint l x ∈ A ↔ x ∈ A := by
  have key : ∀ i, i ≤ l.length → (endPoint (l.take i) x ∈ A ↔ x ∈ A) := by
    intro i
    induction i with
    | zero => simp [endPoint]
    | succ i ih =>
      intro hi
      have h := hno (i + 1)
      rw [List.take_succ_eq_append_getElem (by omega), endPoint_append] at h ⊢
      simp only [endPoint] at h ⊢
      refine (hA.mem_iff (hl _ (List.getElem_mem _)) ?_).trans (ih (by omega))
      rintro (⟨-, -, hc⟩ | ⟨-, -, hc⟩)
      exacts [hno i hc, h hc]
  simpa using key l.length le_rfl

/-- Translation carries boundaries to boundaries. -/
theorem boundary_image_mul_right (Ω : Set K) (k : K) :
    boundary S ((· * k) '' Ω) = (· * k) '' boundary S Ω := by
  ext g
  simp [boundary, mul_assoc]

/-- Translation carries classes to classes. -/
theorem component_image_mul_right (Ω : Set K) (a k : K) :
    component S ρ ((· * k) '' Ω) (a * k) = (· * k) '' component S ρ Ω a := by
  have key : ∀ (Ω : Set K) k x y, Relation.EqvGen (NearBoundary S ρ Ω) x y →
      Relation.EqvGen (NearBoundary S ρ ((· * k) '' Ω)) (x * k) (y * k) := by
    intro Ω k x y h
    induction h with
    | rel x y h =>
      obtain ⟨hx, hy, l, hl, hlen, hend⟩ := h
      refine Relation.EqvGen.rel _ _ ⟨?_, ?_, l, hl, hlen, by rw [endPoint_mul_right, hend]⟩ <;>
        rw [boundary_image_mul_right]
      exacts [⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩]
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm _ _
    | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
  ext b
  refine ⟨fun hb => ⟨b * k⁻¹, ?_, by simp⟩, ?_⟩
  · have := key _ k⁻¹ _ _ hb
    rw [Set.image_image, mul_inv_cancel_right] at this
    simpa [component, mul_assoc] using this
  · rintro ⟨x, hx, rfl⟩
    exact key Ω k a x hx

/-- Translation carries sides to sides. -/
theorem IsSide.image_mul_right (hA : IsSide S Ω C A) (k : K) :
    IsSide S ((· * k) '' Ω) ((· * k) '' C) ((· * k) '' A) := by
  intro s hs g
  have := hA s hs (g * k⁻¹)
  simpa [Crosses, mul_assoc] using this

end LowDimensionalTopology
