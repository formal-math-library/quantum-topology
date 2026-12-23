/-
Enumeration of the roots of a Cartan datum, and the roots of the types `A₁`, `A₂`, `B₂`, `G₂`.
-/
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
# The roots of the Cartan data of rank at most two

The roots of a Cartan datum are the elements obtained from the simple roots by the reflections
`r_i β = β - ⟨β, α_i^∨⟩ α_i` of the root lattice (`rootReflection_mem_roots`,
`exists_rootOfWord_of_mem_roots`).  A set of root lattice elements that contains the simple
roots and is stable under these reflections contains all roots (`roots_subset_of_stable`); so a
finite list of elements, each obtained from a simple root by a word of reflections, is the set
of all roots as soon as it contains the simple roots and is stable (`mem_roots_iff_of_words`).
The weight of a root is the image of a simple root under an element of the Weyl group
(`exists_weylGroup_of_mem_roots`), and this describes the roots when a root lattice element is
determined by its weight (`mem_roots_iff_toWeight`).

This gives the roots of the Cartan data `typeA 1`, `typeA 2`, `typeB2` and `typeG2` in root
lattice coordinates.  In `typeB2` and `typeG2` the first simple root is the short one.  For
`typeB2` the greatest and the least roots, also among the short and the long roots, and the
square lengths of the roots are given.  The affine datum `affineA1` has the roots
`(n + 1) α₀ + n α₁` and `n α₀ + (n + 1) α₁` (`mem_roots_affineA1`).
-/

namespace QuantumGroup

namespace CartanDatum

section Choose

variable {α : Type*} [PartialOrder α] [Zero α] {S : Set α} {a : α}

/-- A choice of a greatest element of a set is its greatest element. -/
theorem dite_choose_eq_of_isGreatest [Decidable (∃ a ∈ S, ∀ b ∈ S, b ≤ a)] (h : IsGreatest S a) :
    (if h : ∃ a ∈ S, ∀ b ∈ S, b ≤ a then h.choose else 0) = a := by
  have h' : ∃ a ∈ S, ∀ b ∈ S, b ≤ a := ⟨a, h.1, fun _ hb => h.2 hb⟩
  rw [dif_pos h']
  exact IsGreatest.unique ⟨h'.choose_spec.1, fun b hb => h'.choose_spec.2 b hb⟩ h

/-- A choice of a least element of a set is its least element. -/
theorem dite_choose_eq_of_isLeast [Decidable (∃ a ∈ S, ∀ b ∈ S, b ≥ a)] (h : IsLeast S a) :
    (if h : ∃ a ∈ S, ∀ b ∈ S, b ≥ a then h.choose else 0) = a := by
  have h' : ∃ a ∈ S, ∀ b ∈ S, b ≥ a := ⟨a, h.1, fun _ hb => h.2 hb⟩
  rw [dif_pos h']
  exact IsLeast.unique ⟨h'.choose_spec.1, fun b hb => h'.choose_spec.2 b hb⟩ h

end Choose

variable {I : Type*} (C : CartanDatum I)

/-- A simple reflection of the weight lattice is an involution. -/
theorem simpleReflection_simpleReflection_apply (i : I) (x : I → ℤ) :
    C.simpleReflection i (C.simpleReflection i x) = x := by
  funext j
  simp only [simpleReflection, simpleRoot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    C.cartan_diag]
  ring

/-- The simple reflection `s_i` as a linear automorphism of the weight lattice. -/
def weightReflection (i : I) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ) where
  toFun := C.simpleReflection i
  map_add' x y := by
    funext j
    simp only [simpleReflection, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' c x := by
    funext j
    simp only [simpleReflection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  invFun := C.simpleReflection i
  left_inv := C.simpleReflection_simpleReflection_apply i
  right_inv := C.simpleReflection_simpleReflection_apply i

theorem weightReflection_apply (i : I) (x : I → ℤ) :
    C.weightReflection i x = C.simpleReflection i x :=
  rfl

/-- The simple reflections lie in the Weyl group. -/
theorem weightReflection_mem_weylGroup (i : I) : C.weightReflection i ∈ C.weylGroup :=
  Subgroup.subset_closure ⟨i, fun _ => rfl⟩

/-- A set of weights that is stable under every simple reflection is stable under the Weyl
group and under the inverses of its elements. -/
theorem weylGroup_apply_mem_and {S : Set (I → ℤ)}
    (hS : ∀ i, ∀ x ∈ S, C.simpleReflection i x ∈ S)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) :
    (∀ x ∈ S, w x ∈ S) ∧ ∀ x ∈ S, w⁻¹ x ∈ S := by
  induction hw using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨i, hi⟩ := hs
    refine ⟨fun x hx => by rw [hi]; exact hS i x hx, fun x hx => ?_⟩
    have h1 : s (C.simpleReflection i x) = x := by
      rw [hi, C.simpleReflection_simpleReflection_apply]
    have h : s⁻¹ x = C.simpleReflection i x := by
      conv_lhs => rw [← h1]
      exact s.symm_apply_apply _
    rw [h]
    exact hS i x hx
  | one => exact ⟨fun x hx => hx, fun x hx => by simpa using hx⟩
  | mul a b _ _ iha ihb =>
    refine ⟨fun x hx => iha.1 _ (ihb.1 x hx), fun x hx => ?_⟩
    rw [mul_inv_rev]
    exact ihb.2 _ (iha.2 x hx)
  | inv a _ iha => exact ⟨iha.2, fun x hx => by simpa using iha.1 x hx⟩

/-- A set of weights that is stable under every simple reflection is stable under the Weyl
group. -/
theorem weylGroup_apply_mem {S : Set (I → ℤ)} (hS : ∀ i, ∀ x ∈ S, C.simpleReflection i x ∈ S)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) {x : I → ℤ} (hx : x ∈ S) : w x ∈ S :=
  (C.weylGroup_apply_mem_and hS hw).1 x hx

variable [Fintype I]

/-- The weight of a root lattice element is its product with the Cartan matrix. -/
theorem toWeight_eq_mulVec (β : I → ℤ) : C.toWeight β = C.cartan.mulVec β := by
  funext j
  rw [toWeight_apply]
  simp [Matrix.mulVec, dotProduct, mul_comm]

variable [DecidableEq I]

/-- If the Cartan matrix has nonzero determinant, a root lattice element is determined by its
weight. -/
theorem toWeight_injective_of_det_ne_zero (h : C.cartan.det ≠ 0) :
    Function.Injective C.toWeight := by
  intro β γ hβγ
  apply Matrix.mulVec_injective_of_det_ne_zero h
  rw [← toWeight_eq_mulVec, ← toWeight_eq_mulVec, hβγ]

/-- The simple roots are roots. -/
theorem single_mem_roots (i : I) : Pi.single i 1 ∈ C.roots :=
  ⟨_, ⟨i, Pi.single_eq_same i 1, fun _ hj => Pi.single_eq_of_ne hj 1⟩,
    Relation.ReflTransGen.refl⟩

/-- The reflection `β ↦ β - ⟨β, α_i^∨⟩ α_i` of the root lattice, in root lattice
coordinates. -/
def rootReflection (i : I) (β : I → ℤ) : I → ℤ :=
  β - C.toWeight β i • Pi.single i 1

/-- The weight of a reflected root lattice element is the reflected weight. -/
theorem toWeight_rootReflection (i : I) (β : I → ℤ) :
    C.toWeight (C.rootReflection i β) = C.simpleReflection i (C.toWeight β) := by
  rw [rootReflection, toWeight_sub, toWeight_smul, toWeight_single, simpleReflection]

/-- The roots are stable under the reflections of the root lattice. -/
theorem rootReflection_mem_roots (i : I) {β : I → ℤ} (hβ : β ∈ C.roots) :
    C.rootReflection i β ∈ C.roots := by
  obtain ⟨α, hα, hαβ⟩ := hβ
  exact ⟨α, hα, hαβ.tail ⟨i, by simp [rootReflection], fun j hj => by simp [rootReflection, hj]⟩⟩

/-- Induction on the roots: a property of the simple roots that is stable under the reflections
of the root lattice holds for every root. -/
theorem roots_induction {P : (I → ℤ) → Prop} (hsimple : ∀ i, P (Pi.single i 1))
    (hstable : ∀ i, ∀ β ∈ C.roots, P β → P (C.rootReflection i β)) {β : I → ℤ}
    (hβ : β ∈ C.roots) : P β := by
  obtain ⟨α, ⟨i, hi, h⟩, hαβ⟩ := hβ
  have key : α ∈ C.roots ∧ P α := by
    have hα : α = Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [hi, Pi.single_eq_same]
      · rw [h j hj, Pi.single_eq_of_ne hj]
    exact hα ▸ ⟨C.single_mem_roots i, hsimple i⟩
  suffices hk : β ∈ C.roots ∧ P β from hk.2
  induction hαβ with
  | refl => exact key
  | @tail β γ _ hβγ ih =>
    obtain ⟨k, hk, hk'⟩ := hβγ
    have hγ : γ = C.rootReflection k β := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp [rootReflection, hk]
      · simp [rootReflection, hj, hk' j hj]
    exact hγ ▸ ⟨C.rootReflection_mem_roots k ih.1, hstable k β ih.1 ih.2⟩

/-- Enumeration of the roots: if `R` is a set of root lattice elements that contains the simple
roots and is stable under the reflections of the root lattice, then every root lies in `R`. -/
theorem roots_subset_of_stable {R : Set (I → ℤ)}
    (hsimple : ∀ i, Pi.single i 1 ∈ R) (hstable : ∀ i, ∀ β ∈ R, C.rootReflection i β ∈ R) :
    C.roots ⊆ R :=
  fun _ hβ => C.roots_induction hsimple (fun i β _ h => hstable i β h) hβ

omit [DecidableEq I] in
/-- The weight of a root is the image of a simple root under an element of the Weyl group. -/
theorem exists_weylGroup_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ w ∈ C.weylGroup, ∃ i, C.toWeight β = w (C.simpleRoot i) := by
  classical
  refine C.roots_induction (P := fun β => ∃ w ∈ C.weylGroup, ∃ i, C.toWeight β = w (C.simpleRoot i))
    (fun i => ⟨1, one_mem _, i, by rw [toWeight_single]; rfl⟩) ?_ hβ
  rintro i β - ⟨w, hw, j, hj⟩
  refine ⟨C.weightReflection i * w, mul_mem (C.weightReflection_mem_weylGroup i) hw, j, ?_⟩
  rw [toWeight_rootReflection, hj, LinearEquiv.mul_apply, weightReflection_apply]

omit [DecidableEq I] in
/-- If a root lattice element is determined by its weight, the roots are the elements whose
weight is the image of a simple root, as a weight, under an element of the Weyl group. -/
theorem mem_roots_iff_toWeight (hinj : Function.Injective C.toWeight) {β : I → ℤ} :
    β ∈ C.roots ↔ ∃ w ∈ C.weylGroup, ∃ i, C.toWeight β = w (C.simpleRoot i) := by
  classical
  refine ⟨C.exists_weylGroup_of_mem_roots, ?_⟩
  rintro ⟨w, hw, i, hi⟩
  have hS : ∀ j, ∀ x ∈ C.toWeight '' C.roots, C.simpleReflection j x ∈ C.toWeight '' C.roots := by
    rintro j x ⟨γ, hγ, rfl⟩
    exact ⟨C.rootReflection j γ, C.rootReflection_mem_roots j hγ, C.toWeight_rootReflection j γ⟩
  obtain ⟨γ, hγ, hγ'⟩ :=
    C.weylGroup_apply_mem hS hw ⟨Pi.single i 1, C.single_mem_roots i, C.toWeight_single i⟩
  rw [← hi] at hγ'
  exact hinj hγ' ▸ hγ

/-- The root lattice element obtained from the simple root `α_i` by applying the reflections
of the word `l`, the last letter first. -/
def rootOfWord (p : List I × I) : I → ℤ :=
  p.1.foldr C.rootReflection (Pi.single p.2 1)

/-- An element obtained from a simple root by a word of reflections is a root. -/
theorem rootOfWord_mem_roots (p : List I × I) : C.rootOfWord p ∈ C.roots := by
  obtain ⟨l, i⟩ := p
  induction l with
  | nil => exact C.single_mem_roots i
  | cons j l ih => exact C.rootReflection_mem_roots j ih

/-- Every root is obtained from a simple root by a word of reflections. -/
theorem exists_rootOfWord_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ p : List I × I, β = C.rootOfWord p :=
  C.roots_induction (P := fun β => ∃ p : List I × I, β = C.rootOfWord p)
    (fun i => ⟨([], i), rfl⟩) (fun i _ _ ⟨p, hp⟩ => ⟨(i :: p.1, p.2), by rw [hp]; rfl⟩) hβ

/-- Enumeration of the roots: a list of elements given by words of reflections, containing the
simple roots and stable under the reflections of the root lattice, is the list of all roots. -/
theorem mem_roots_iff_of_words (W : List (List I × I))
    (hsimple : ∀ i, Pi.single i 1 ∈ W.map C.rootOfWord)
    (hstable : ∀ i, ∀ β ∈ W.map C.rootOfWord, C.rootReflection i β ∈ W.map C.rootOfWord)
    (β : I → ℤ) : β ∈ C.roots ↔ β ∈ W.map C.rootOfWord := by
  constructor
  · intro hβ
    exact C.roots_subset_of_stable (R := {γ | γ ∈ W.map C.rootOfWord}) hsimple hstable hβ
  · intro hβ
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hβ
    exact C.rootOfWord_mem_roots p

/-- The roots of type `A₁` are the simple root and its opposite. -/
theorem mem_roots_typeA1 (β : Fin 1 → ℤ) : β ∈ (typeA 1).roots ↔ β ∈ [![1], ![-1]] := by
  rw [mem_roots_iff_of_words (typeA 1) [([], 0), ([0], 0)] (by decide) (by decide)]
  have : List.map (typeA 1).rootOfWord [([], 0), ([0], 0)] = [![1], ![-1]] := by decide
  rw [this]

/-- The six roots of type `A₂`. -/
theorem mem_roots_typeA2 (β : Fin 2 → ℤ) :
    β ∈ (typeA 2).roots ↔ β ∈ [![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1]] := by
  rw [mem_roots_iff_of_words (typeA 2)
    [([1], 0), ([], 1), ([], 0), ([0], 0), ([1], 1), ([1, 0], 0)] (by decide) (by decide)]
  have : List.map (typeA 2).rootOfWord [([1], 0), ([], 1), ([], 0), ([0], 0), ([1], 1), ([1, 0], 0)]
      = [![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1]] := by decide
  rw [this]

/-- The eight roots of type `B₂`; the first simple root is short. -/
theorem mem_roots_typeB2 (β : Fin 2 → ℤ) :
    β ∈ typeB2.roots ↔ β ∈ [![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1],
      ![-2, -1]] := by
  rw [mem_roots_iff_of_words typeB2
    [([0], 1), ([1], 0), ([], 1), ([], 0), ([0], 0), ([1], 1), ([1, 0], 0), ([0, 1], 1)]
    (by decide) (by decide)]
  have : List.map typeB2.rootOfWord
      [([0], 1), ([1], 0), ([], 1), ([], 0), ([0], 0), ([1], 1), ([1, 0], 0), ([0, 1], 1)]
      = [![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1], ![-2, -1]] := by
    decide
  rw [this]

/-- The twelve roots of type `G₂`; the first simple root is short. -/
theorem mem_roots_typeG2 (β : Fin 2 → ℤ) :
    β ∈ typeG2.roots ↔ β ∈ [![3, 2], ![3, 1], ![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0],
      ![0, -1], ![-1, -1], ![-2, -1], ![-3, -1], ![-3, -2]] := by
  rw [mem_roots_iff_of_words typeG2
    [([1, 0], 1), ([0], 1), ([0, 1], 0), ([1], 0), ([], 1), ([], 0), ([0], 0), ([1], 1),
      ([1, 0], 0), ([0, 1, 0], 0), ([0, 1], 1), ([1, 0, 1], 1)] (by decide) (by decide)]
  have : List.map typeG2.rootOfWord
      [([1, 0], 1), ([0], 1), ([0, 1], 0), ([1], 0), ([], 1), ([], 0), ([0], 0), ([1], 1),
        ([1, 0], 0), ([0, 1, 0], 0), ([0, 1], 1), ([1, 0, 1], 1)]
      = [![3, 2], ![3, 1], ![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1],
        ![-2, -1], ![-3, -1], ![-3, -2]] := by
    decide
  rw [this]

section Positive

variable {C} {L : List (I → ℤ)}

omit [DecidableEq I] in
/-- The positive roots of a Cartan datum whose roots are the elements of the list `L` are the
elements of `L` with nonnegative coefficients. -/
theorem mem_positiveRoots_iff_of_forall_mem (hL : ∀ β, β ∈ C.roots ↔ β ∈ L) (β : I → ℤ) :
    β ∈ C.positiveRoots ↔ β ∈ L.filter fun γ => ∀ i, 0 ≤ γ i := by
  rw [List.mem_filter, decide_eq_true_eq, ← hL]
  rfl

omit [DecidableEq I] in
/-- The set of positive roots of a Cartan datum whose roots are the elements of the list `L`. -/
theorem positiveRoots_eq_of_forall_mem (hL : ∀ β, β ∈ C.roots ↔ β ∈ L) :
    C.positiveRoots = ↑(L.filter fun γ => ∀ i, 0 ≤ γ i).toFinset := by
  ext β
  rw [mem_positiveRoots_iff_of_forall_mem hL, Finset.mem_coe, List.mem_toFinset]

end Positive

/-- The positive root of type `A₁`. -/
theorem positiveRoots_typeA1 : (typeA 1).positiveRoots = ↑({![1]} : Finset (Fin 1 → ℤ)) := by
  rw [positiveRoots_eq_of_forall_mem mem_roots_typeA1]
  exact congrArg _ (by decide)

/-- The three positive roots of type `A₂`. -/
theorem positiveRoots_typeA2 :
    (typeA 2).positiveRoots = ↑({![1, 1], ![0, 1], ![1, 0]} : Finset (Fin 2 → ℤ)) := by
  rw [positiveRoots_eq_of_forall_mem mem_roots_typeA2]
  exact congrArg _ (by decide)

/-- The four positive roots of type `B₂`. -/
theorem positiveRoots_typeB2 :
    typeB2.positiveRoots = ↑({![2, 1], ![1, 1], ![0, 1], ![1, 0]} : Finset (Fin 2 → ℤ)) := by
  rw [positiveRoots_eq_of_forall_mem mem_roots_typeB2]
  exact congrArg _ (by decide)

/-- The six positive roots of type `G₂`. -/
theorem positiveRoots_typeG2 :
    typeG2.positiveRoots =
      ↑({![3, 2], ![3, 1], ![2, 1], ![1, 1], ![0, 1], ![1, 0]} : Finset (Fin 2 → ℤ)) := by
  rw [positiveRoots_eq_of_forall_mem mem_roots_typeG2]
  exact congrArg _ (by decide)

/-! ### Extremal roots of type `B₂`

In root lattice coordinates the roots of `typeB2` are ordered coordinatewise.  The greatest root
is `2 α₁ + α₂`, the greatest of the short roots is `α₁ + α₂`; the least ones are their
opposites.  The square lengths of the roots are `2` and `4`. -/

/-- The greatest root of type `B₂` is `2 α₁ + α₂`. -/
theorem typeB2_isGreatest_roots : IsGreatest typeB2.roots ![2, 1] := by
  refine ⟨(mem_roots_typeB2 _).2 (by decide), fun β hβ i => ?_⟩
  have key : ∀ β ∈ [![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1],
      ![-2, -1]], ∀ i, β i ≤ (![2, 1] : Fin 2 → ℤ) i := by decide
  exact key β ((mem_roots_typeB2 β).1 hβ) i

/-- The least root of type `B₂` is `-(2 α₁ + α₂)`. -/
theorem typeB2_isLeast_roots : IsLeast typeB2.roots ![-2, -1] := by
  refine ⟨(mem_roots_typeB2 _).2 (by decide), fun β hβ i => ?_⟩
  have key : ∀ β ∈ [![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1],
      ![-2, -1]], ∀ i, (![-2, -1] : Fin 2 → ℤ) i ≤ β i := by decide
  exact key β ((mem_roots_typeB2 β).1 hβ) i

/-- The greatest square length of a root of type `B₂` is `4`. -/
theorem typeB2_isGreatest_rootNorm : IsGreatest (typeB2.rootNorm '' typeB2.roots) 4 := by
  refine ⟨⟨![0, 1], (mem_roots_typeB2 _).2 (by decide), by decide⟩, ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  have key : ∀ β ∈ [![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1],
      ![-2, -1]], typeB2.rootNorm β ≤ 4 := by decide
  exact key β ((mem_roots_typeB2 β).1 hβ)

/-- The least square length of a root of type `B₂` is `2`. -/
theorem typeB2_isLeast_rootNorm : IsLeast (typeB2.rootNorm '' typeB2.roots) 2 := by
  refine ⟨⟨![1, 0], (mem_roots_typeB2 _).2 (by decide), by decide⟩, ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  have key : ∀ β ∈ [![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1],
      ![-2, -1]], 2 ≤ typeB2.rootNorm β := by decide
  exact key β ((mem_roots_typeB2 β).1 hβ)

/-- A root of type `B₂` has the least square length exactly when its square length is `2`. -/
theorem typeB2_forall_rootNorm_le_iff {β : Fin 2 → ℤ} (hβ : β ∈ typeB2.roots) :
    (∀ γ ∈ typeB2.roots, typeB2.rootNorm β ≤ typeB2.rootNorm γ) ↔ typeB2.rootNorm β = 2 := by
  constructor
  · intro h
    exact le_antisymm (h ![1, 0] ((mem_roots_typeB2 _).2 (by decide)))
      (typeB2_isLeast_rootNorm.2 ⟨β, hβ, rfl⟩)
  · intro h γ hγ
    rw [h]
    exact typeB2_isLeast_rootNorm.2 ⟨γ, hγ, rfl⟩

/-- A root of type `B₂` has the greatest square length exactly when its square length is
`4`. -/
theorem typeB2_forall_rootNorm_ge_iff {β : Fin 2 → ℤ} (hβ : β ∈ typeB2.roots) :
    (∀ γ ∈ typeB2.roots, typeB2.rootNorm γ ≤ typeB2.rootNorm β) ↔ typeB2.rootNorm β = 4 := by
  constructor
  · intro h
    exact le_antisymm (typeB2_isGreatest_rootNorm.2 ⟨β, hβ, rfl⟩)
      (h ![0, 1] ((mem_roots_typeB2 _).2 (by decide)))
  · intro h γ hγ
    rw [h]
    exact typeB2_isGreatest_rootNorm.2 ⟨γ, hγ, rfl⟩

/-- The greatest of the roots of least square length of type `B₂` is `α₁ + α₂`. -/
theorem typeB2_isGreatest_short :
    IsGreatest {β | β ∈ typeB2.roots ∧ ∀ γ ∈ typeB2.roots, typeB2.rootNorm β ≤ typeB2.rootNorm γ}
      ![1, 1] := by
  have h11 : (![1, 1] : Fin 2 → ℤ) ∈ typeB2.roots := (mem_roots_typeB2 _).2 (by decide)
  refine ⟨⟨h11, (typeB2_forall_rootNorm_le_iff h11).2 (by decide)⟩, fun β hβ i => ?_⟩
  have key : ∀ β ∈ [![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1],
      ![-2, -1]], typeB2.rootNorm β = 2 → ∀ i, β i ≤ (![1, 1] : Fin 2 → ℤ) i := by decide
  exact key β ((mem_roots_typeB2 β).1 hβ.1) ((typeB2_forall_rootNorm_le_iff hβ.1).1 hβ.2) i

/-- The least of the roots of least square length of type `B₂` is `-(α₁ + α₂)`. -/
theorem typeB2_isLeast_short :
    IsLeast {β | β ∈ typeB2.roots ∧ ∀ γ ∈ typeB2.roots, typeB2.rootNorm β ≤ typeB2.rootNorm γ}
      ![-1, -1] := by
  have h11 : (![-1, -1] : Fin 2 → ℤ) ∈ typeB2.roots := (mem_roots_typeB2 _).2 (by decide)
  refine ⟨⟨h11, (typeB2_forall_rootNorm_le_iff h11).2 (by decide)⟩, fun β hβ i => ?_⟩
  have key : ∀ β ∈ [![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1],
      ![-2, -1]], typeB2.rootNorm β = 2 → ∀ i, (![-1, -1] : Fin 2 → ℤ) i ≤ β i := by decide
  exact key β ((mem_roots_typeB2 β).1 hβ.1) ((typeB2_forall_rootNorm_le_iff hβ.1).1 hβ.2) i

/-- The greatest of the roots of greatest square length of type `B₂` is `2 α₁ + α₂`. -/
theorem typeB2_isGreatest_long :
    IsGreatest {β | β ∈ typeB2.roots ∧ ∀ γ ∈ typeB2.roots, typeB2.rootNorm β ≥ typeB2.rootNorm γ}
      ![2, 1] :=
  ⟨⟨typeB2_isGreatest_roots.1,
    (typeB2_forall_rootNorm_ge_iff typeB2_isGreatest_roots.1).2 (by decide)⟩,
    fun _ hβ => typeB2_isGreatest_roots.2 hβ.1⟩

/-! ### Finite type in rank at most two

A Cartan datum of rank one is of finite type, and one of rank two is of finite type as soon as
`a 0 1 * a 1 0 < 4`.  So the data `typeA 1`, `typeA 2`, `typeB2` and `typeG2` are of finite type;
they are indecomposable. -/

/-- A Cartan datum of rank one is of finite type: the square length of `n α` is `2 d n ^ 2`. -/
theorem isFiniteType_of_fin_one (C : CartanDatum (Fin 1)) : C.IsFiniteType := by
  intro β hβ
  have h0 : β 0 ≠ 0 := fun h => hβ (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
  have hd : (0 : ℤ) < C.d 0 := by exact_mod_cast C.d_pos 0
  have e : C.rootNorm β = 2 * C.d 0 * β 0 ^ 2 := by
    simp only [rootNorm, form, toWeight, simpleRoot, Fin.sum_univ_one, Pi.smul_apply,
      smul_eq_mul, C.cartan_diag 0]
    ring
  rw [e]
  positivity

/-- A Cartan datum of rank two with `a 0 1 * a 1 0 < 4` is of finite type: the discriminant of
the square length, a quadratic form in two variables, is negative. -/
theorem isFiniteType_of_fin_two (C : CartanDatum (Fin 2)) (h : C.cartan 0 1 * C.cartan 1 0 < 4) :
    C.IsFiniteType := by
  intro β hβ
  have hd0 : (0 : ℤ) < C.d 0 := by exact_mod_cast C.d_pos 0
  have hd1 : (0 : ℤ) < C.d 1 := by exact_mod_cast C.d_pos 1
  have hs := C.symm 0 1
  have e : C.rootNorm β =
      2 * C.d 0 * β 0 ^ 2 + 2 * C.d 0 * C.cartan 0 1 * (β 0 * β 1) + 2 * C.d 1 * β 1 ^ 2 := by
    simp only [rootNorm, form, toWeight, simpleRoot, Fin.sum_univ_two, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, C.cartan_diag 0, C.cartan_diag 1]
    linear_combination (-(β 0 * β 1)) * hs
  have h0 : β 0 ≠ 0 ∨ β 1 ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hβ (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
  have hD : 0 < 4 * (C.d 0 : ℤ) * C.d 1 - (C.d 0 * C.cartan 0 1) ^ 2 := by
    have e' : ((C.d 0 : ℤ) * C.cartan 0 1) ^ 2 =
        C.d 0 * C.d 1 * (C.cartan 0 1 * C.cartan 1 0) := by
      linear_combination ((C.d 0 : ℤ) * C.cartan 0 1) * hs
    rw [e']
    nlinarith [mul_pos hd0 hd1]
  have key : 2 * (C.d 0 : ℤ) * (2 * C.d 0 * β 0 ^ 2 + 2 * C.d 0 * C.cartan 0 1 * (β 0 * β 1) +
      2 * C.d 1 * β 1 ^ 2) = (2 * C.d 0 * β 0 + C.d 0 * C.cartan 0 1 * β 1) ^ 2 +
        (4 * C.d 0 * C.d 1 - (C.d 0 * C.cartan 0 1) ^ 2) * β 1 ^ 2 := by
    ring
  have hpos : 0 < (2 * (C.d 0 : ℤ) * β 0 + C.d 0 * C.cartan 0 1 * β 1) ^ 2 +
      (4 * C.d 0 * C.d 1 - (C.d 0 * C.cartan 0 1) ^ 2) * β 1 ^ 2 := by
    by_cases hb : β 1 = 0
    · have ha : β 0 ≠ 0 := by tauto
      have h2 : 0 < (2 * (C.d 0 : ℤ) * β 0) ^ 2 := by positivity
      simpa [hb] using h2
    · have h2 : 0 < (4 * (C.d 0 : ℤ) * C.d 1 - (C.d 0 * C.cartan 0 1) ^ 2) * β 1 ^ 2 :=
        mul_pos hD (by positivity)
      nlinarith [sq_nonneg (2 * (C.d 0 : ℤ) * β 0 + C.d 0 * C.cartan 0 1 * β 1)]
  rw [← key] at hpos
  rw [e]
  exact pos_of_mul_pos_right hpos (by positivity)

/-- Type `A₁` is of finite type and indecomposable. -/
theorem typeA1_isFiniteType_and_isIndecomposable :
    (typeA 1).IsFiniteType ∧ (typeA 1).IsIndecomposable :=
  ⟨isFiniteType_of_fin_one _, by decide⟩

/-- Type `A₂` is of finite type and indecomposable. -/
theorem typeA2_isFiniteType_and_isIndecomposable :
    (typeA 2).IsFiniteType ∧ (typeA 2).IsIndecomposable :=
  ⟨isFiniteType_of_fin_two _ (by decide), by decide⟩

/-- Type `B₂` is of finite type and indecomposable. -/
theorem typeB2_isFiniteType_and_isIndecomposable :
    typeB2.IsFiniteType ∧ typeB2.IsIndecomposable :=
  ⟨isFiniteType_of_fin_two _ (by decide), by decide⟩

/-- Type `G₂` is of finite type and indecomposable. -/
theorem typeG2_isFiniteType_and_isIndecomposable :
    typeG2.IsFiniteType ∧ typeG2.IsIndecomposable :=
  ⟨isFiniteType_of_fin_two _ (by decide), by decide⟩

/-- The reflections of the root lattice of the affine datum `A₁⁽¹⁾` in coordinates. -/
theorem rootReflection_affineA1 (β : Fin 2 → ℤ) :
    affineA1.rootReflection 0 β = ![2 * β 1 - β 0, β 1] ∧
      affineA1.rootReflection 1 β = ![β 0, 2 * β 0 - β 1] := by
  have e00 : affineA1.cartan 0 0 = 2 := by decide
  have e01 : affineA1.cartan 0 1 = -2 := by decide
  have e10 : affineA1.cartan 1 0 = -2 := by decide
  have e11 : affineA1.cartan 1 1 = 2 := by decide
  constructor <;> funext j <;> fin_cases j <;>
    simp [rootReflection, toWeight, simpleRoot, Fin.sum_univ_two, e00, e01, e10, e11] <;> ring

/-- The elements `(n + 1) α₀ + n α₁` and `n α₀ + (n + 1) α₁` are roots of the affine datum
`A₁⁽¹⁾`, for every natural number `n`. -/
theorem mem_roots_affineA1 (n : ℕ) :
    (![(n : ℤ) + 1, n] : Fin 2 → ℤ) ∈ affineA1.roots ∧
      (![(n : ℤ), n + 1] : Fin 2 → ℤ) ∈ affineA1.roots := by
  induction n with
  | zero =>
    have e0 : (![((0 : ℕ) : ℤ) + 1, (0 : ℕ)] : Fin 2 → ℤ) = Pi.single 0 1 := by
      funext j
      fin_cases j <;> simp
    have e1 : (![((0 : ℕ) : ℤ), (0 : ℕ) + 1] : Fin 2 → ℤ) = Pi.single 1 1 := by
      funext j
      fin_cases j <;> simp
    rw [e0, e1]
    exact ⟨single_mem_roots _ 0, single_mem_roots _ 1⟩
  | succ n ih =>
    have h1 := affineA1.rootReflection_mem_roots 0 ih.2
    rw [(rootReflection_affineA1 _).1] at h1
    have h2 := affineA1.rootReflection_mem_roots 1 ih.1
    rw [(rootReflection_affineA1 _).2] at h2
    have e1 : (![((n + 1 : ℕ) : ℤ) + 1, (n + 1 : ℕ)] : Fin 2 → ℤ) =
        ![2 * (![(n : ℤ), n + 1] : Fin 2 → ℤ) 1 - (![(n : ℤ), n + 1] : Fin 2 → ℤ) 0,
          (![(n : ℤ), n + 1] : Fin 2 → ℤ) 1] := by
      funext j
      fin_cases j <;> simp
      ring
    have e2 : (![((n + 1 : ℕ) : ℤ), (n + 1 : ℕ) + 1] : Fin 2 → ℤ) =
        ![(![(n : ℤ) + 1, n] : Fin 2 → ℤ) 0,
          2 * (![(n : ℤ) + 1, n] : Fin 2 → ℤ) 0 - (![(n : ℤ) + 1, n] : Fin 2 → ℤ) 1] := by
      funext j
      fin_cases j <;> simp
      ring
    rw [e1, e2]
    exact ⟨h1, h2⟩

end CartanDatum

end QuantumGroup
