/-
The grading of the lowering words by their colours.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringQuotient
import Canon.RootSystem.Basic
import Mathlib.RingTheory.Finiteness.Lattice

/-!
# The grading by colours

The content of a word is the vector of the numbers of its letters of each colour.  The Cartan
generators preserve the span of the words of one content, the lowering modes add a simple root
and the raising modes subtract one.

## Main declarations

* `LoweringWord.content`, `LoweringWord.graded`, `LoweringWord.gradedBar`.
* `LoweringWord.lowerBar`, `LoweringWord.raiseBar`, `LoweringWord.kBar`, `LoweringWord.vacBar`.
-/

namespace QuantumGroup

namespace QuantumAffine

namespace LoweringWord

open Module

variable {I : Type*} [DecidableEq I]

/-- The numbers of the letters of each colour of a word. -/
def content (w : List (I × ℤ)) : I → ℤ :=
  fun i => ((w.map Prod.fst).count i : ℤ)

/-- The content of a word with one letter added. -/
theorem content_cons (a : I × ℤ) (w : List (I × ℤ)) :
    content (a :: w) = content w + Pi.single a.1 1 := by
  funext i
  by_cases h : a.1 = i
  · subst h; simp [content]
  · simp [content, h, Ne.symm h]

/-- The content is a nonnegative vector. -/
theorem content_nonneg (w : List (I × ℤ)) : 0 ≤ content w :=
  fun _ => Int.natCast_nonneg _

/-- The sum of the content is the length. -/
theorem sum_content [Fintype I] (w : List (I × ℤ)) : ∑ i, content w i = w.length := by
  induction w with
  | nil => simp [content]
  | cons a w ih => simp [content_cons, Finset.sum_add_distrib, ih]

/-- The colours enter the zero modes through the weight of the content. -/
theorem sum_map_cartan [Fintype I] (C : CartanDatum I) (i : I) (w : List (I × ℤ)) :
    (w.map fun a => C.cartan i a.1).sum = C.toWeight (content w) i := by
  have hw : ∀ β : I → ℤ, C.toWeight β i = ∑ j, β j * C.cartan i j := fun β => by
    simp [CartanDatum.toWeight, CartanDatum.simpleRoot, Finset.sum_apply]
  induction w with
  | nil => simp [content, hw]
  | cons a w ih =>
    simp [content_cons, hw, ih, add_mul, Finset.sum_add_distrib, Pi.single_apply, add_comm]

variable (C : CartanDatum I) (q : ℂˣ) (wt : I → ℤ) (η : I → ℤ → ℂ)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (e : Basis (List (I × ℤ)) ℂ V)

/-- The span of the words of a content. -/
noncomputable def graded (ν : I → ℤ) : Submodule ℂ V :=
  Submodule.span ℂ (e '' {w | content w = ν})

/-- The span of the words of at most a given length. -/
noncomputable def atMost (n : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ (e '' {w | w.length ≤ n})

/-- The classes of the vectors of a content. -/
noncomputable def gradedBar (ν : I → ℤ) : Submodule ℂ (V ⧸ radical C q wt η e) :=
  (graded e ν).map (Submodule.mkQ _)

/-- The lowering modes on the quotient. -/
noncomputable def lowerBar (j : I) (l : ℤ) : Module.End ℂ (V ⧸ radical C q wt η e) :=
  onQuotient _ ⟨lower e j l, lower_mem_preserving j l⟩

/-- The raising modes on the quotient. -/
noncomputable def raiseBar (j : I) (l : ℤ) : Module.End ℂ (V ⧸ radical C q wt η e) :=
  onQuotient _ ⟨raise C q wt η e j l, raise_mem_preserving j l⟩

/-- The zero modes on the quotient. -/
noncomputable def kBar (s : ℤˣ) (i : I) : Module.End ℂ (V ⧸ radical C q wt η e) :=
  onQuotient _ ⟨kOp C q wt e s i, kOp_mem_preserving s i⟩

/-- The class of the empty word. -/
noncomputable def vacBar : V ⧸ radical C q wt η e :=
  Submodule.Quotient.mk (e [])

variable {C q wt η} {e}

/-- The words are in the spans of their contents. -/
theorem basis_mem_graded (w : List (I × ℤ)) : e w ∈ graded e (content w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

omit [DecidableEq I] in
/-- An operator maps a span of words into a subspace as soon as it does so on the words. -/
theorem apply_mem_of_basis {P : Set (List (I × ℤ))} {N : Submodule ℂ V} (f : Module.End ℂ V)
    (h : ∀ w ∈ P, f (e w) ∈ N) {y : V} (hy : y ∈ Submodule.span ℂ (e '' P)) : f y ∈ N := by
  refine (Submodule.span_le (p := N.comap f)).2 ?_ hy
  rintro _ ⟨w, hw, rfl⟩
  exact h w hw

/-- Lowering adds a simple root. -/
theorem lower_mem_graded (j : I) (l : ℤ) {ν : I → ℤ} {y : V} (hy : y ∈ graded e ν) :
    lower e j l y ∈ graded e (ν + Pi.single j 1) := by
  refine apply_mem_of_basis _ (fun w hw => ?_) hy
  rw [lower_basis, ← show content w = ν from hw, ← content_cons (j, l)]
  exact basis_mem_graded _

/-- The `h`'s preserve the content. -/
theorem imag_mem_graded (i : I) (r : ℤ) (ν : I → ℤ) :
    imag C q η e i r ∈ preserving (graded e ν) := by
  intro y hy
  refine apply_mem_of_basis _ (fun w hw => ?_) hy
  obtain rfl : content w = ν := hw
  simp only [imag, Basis.constr_basis]
  clear hy
  induction w with
  | nil =>
    rw [imagWord]
    exact Submodule.smul_mem _ _ (basis_mem_graded _)
  | cons a w ih =>
    rw [imagWord]
    refine sub_mem ?_ (Submodule.smul_mem _ _ ?_)
    · rw [content_cons]; exact lower_mem_graded _ _ ih
    · rw [show content (a :: w) = content ((a.1, a.2 + r) :: w) by simp [content_cons]]
      exact basis_mem_graded _

/-- The zero modes preserve the content. -/
theorem kOp_mem_graded (s : ℤˣ) (i : I) (ν : I → ℤ) :
    kOp C q wt e s i ∈ preserving (graded e ν) := by
  intro y hy
  refine apply_mem_of_basis _ (fun w hw => ?_) hy
  rw [kOp_basis]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, rfl⟩)

/-- The `φ`'s preserve the content. -/
theorem cartan_mem_graded (s : ℤˣ) (i : I) (n : ℤ) (ν : I → ℤ) :
    cartan C q wt η e s i n ∈ preserving (graded e ν) :=
  cartan_mem_subalgebra _ (fun s i => kOp_mem_graded s i ν) (fun i r => imag_mem_graded i r ν) s i n

/-- Raising subtracts a simple root. -/
theorem raise_mem_graded (p : I) (a : ℤ) {ν : I → ℤ} {y : V} (hy : y ∈ graded e ν) :
    raise C q wt η e p a y ∈ graded e (ν - Pi.single p 1) := by
  refine apply_mem_of_basis _ (fun w hw => ?_) hy
  obtain rfl : content w = ν := hw
  clear hy
  induction w with
  | nil => simp
  | cons x w ih =>
    obtain ⟨j, l⟩ := x
    rw [← lower_basis, ← Module.End.mul_apply, raise_mul_lower, LinearMap.add_apply,
      Module.End.mul_apply, content_cons]
    refine add_mem ?_ ?_
    · rw [add_sub_right_comm]
      exact lower_mem_graded _ _ ih
    · split_ifs with h
      · subst h
        rw [add_sub_cancel_right]
        exact Submodule.smul_mem _ _ (sub_mem (cartan_mem_graded _ _ _ _ _ (basis_mem_graded w))
          (cartan_mem_graded _ _ _ _ _ (basis_mem_graded w)))
      · simp

/-- Raising shortens the words. -/
theorem raise_mem_atMost [Fintype I] (p : I) (a : ℤ) {n : ℕ} {y : V} (hy : y ∈ atMost e (n + 1)) :
    raise C q wt η e p a y ∈ atMost e n := by
  refine apply_mem_of_basis _ (fun w hw => ?_) hy
  have h := raise_mem_graded (C := C) (q := q) (wt := wt) (η := η) p a (basis_mem_graded (e := e) w)
  refine Submodule.span_mono (Set.image_mono fun u hu => ?_) h
  have := congrArg (fun f => ∑ i, f i) (show content u = content w - Pi.single p 1 from hu)
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_content, Finset.sum_pi_single',
    Finset.mem_univ, if_true] at this
  simp only [Set.mem_ofPred_eq] at hw ⊢
  omega

/-- Lowering on classes. -/
theorem lowerBar_mk (j : I) (l : ℤ) (y : V) :
    lowerBar C q wt η e j l (Submodule.Quotient.mk y) = Submodule.Quotient.mk (lower e j l y) :=
  rfl

/-- Raising on classes. -/
theorem raiseBar_mk (j : I) (l : ℤ) (y : V) :
    raiseBar C q wt η e j l (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (raise C q wt η e j l y) :=
  rfl

/-- Lowering adds a simple root on classes. -/
theorem lowerBar_mem_gradedBar (j : I) (l : ℤ) {ν : I → ℤ} {z : V ⧸ radical C q wt η e}
    (hz : z ∈ gradedBar C q wt η e ν) :
    lowerBar C q wt η e j l z ∈ gradedBar C q wt η e (ν + Pi.single j 1) := by
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨_, lower_mem_graded j l hy, rfl⟩

/-- Raising subtracts a simple root on classes. -/
theorem raiseBar_mem_gradedBar (j : I) (l : ℤ) {ν : I → ℤ} {z : V ⧸ radical C q wt η e}
    (hz : z ∈ gradedBar C q wt η e ν) :
    raiseBar C q wt η e j l z ∈ gradedBar C q wt η e (ν - Pi.single j 1) := by
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨_, raise_mem_graded j l hy, rfl⟩

/-- The zero modes act on the classes of a content by the weight. -/
theorem kBar_apply [Fintype I] (s : ℤˣ) (i : I) {ν : I → ℤ} {z : V ⧸ radical C q wt η e}
    (hz : z ∈ gradedBar C q wt η e ν) :
    kBar C q wt η e s i z =
      ((qPow C q i ^ ((s : ℤ) * (wt i - C.toWeight ν i)) : ℂˣ) : ℂ) • z := by
  obtain ⟨y, hy, rfl⟩ := hz
  refine congrArg (Submodule.mkQ _)
    (?_ : kOp C q wt e s i y = ((qPow C q i ^ ((s : ℤ) * (wt i - C.toWeight ν i)) : ℂˣ) : ℂ) • y)
  refine LinearMap.eqOn_span (f := kOp C q wt e s i) (g := ((qPow C q i ^
    ((s : ℤ) * (wt i - C.toWeight ν i)) : ℂˣ) : ℂ) • LinearMap.id) ?_ hy
  rintro _ ⟨w, rfl, rfl⟩
  rw [kOp_basis, sum_map_cartan]
  rfl

/-- A negative content has no nonzero class. -/
theorem gradedBar_eq_bot_of_not_nonneg {ν : I → ℤ} (hν : ¬ 0 ≤ ν) :
    gradedBar C q wt η e ν = ⊥ := by
  have h : {w : List (I × ℤ) | content w = ν} = ∅ :=
    Set.eq_empty_of_forall_notMem fun w hw => hν (hw ▸ content_nonneg w)
  rw [gradedBar, graded, h, Set.image_empty, Submodule.span_empty, Submodule.map_bot]

/-- The contents exhaust the quotient. -/
theorem iSup_gradedBar : ⨆ ν, gradedBar C q wt η e ν = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  refine (Submodule.mem_comap (f := Submodule.mkQ (radical C q wt η e))).1 ?_
  refine Submodule.span_le.2 ?_ (e.mem_span y)
  rintro _ ⟨w, rfl⟩
  exact Submodule.mem_iSup_of_mem (content w) ⟨_, basis_mem_graded w, rfl⟩

/-- A vector whose component at the empty word and whose raisings vanish modulo the radical lies
in the radical. -/
theorem mem_radical_of_raise {y : V} (h0 : e.coord [] y = 0)
    (h : ∀ p a, raise C q wt η e p a y ∈ radical C q wt η e) : y ∈ radical C q wt η e := by
  rw [mem_radical]
  intro s
  rcases List.eq_nil_or_concat' s with rfl | ⟨s, x, rfl⟩
  · simpa [QuantumLoop.raisingString] using h0
  · rw [QuantumLoop.raisingString, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Module.End.mul_apply]
    exact mem_radical.1 (h x.1 x.2) s

end LoweringWord

end QuantumAffine

end QuantumGroup
