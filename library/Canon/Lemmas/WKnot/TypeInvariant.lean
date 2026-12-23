import Canon.WKnot.TypeInvariant
import Canon.Lemmas.WKnot.FiniteType
import Canon.Lemmas.WKnot.SignSum

/-!
# Invariants of type `m` of long w-knots: first properties

The extension of a map on long w-knots to singular diagrams is the value of its linear
extension on the resolution; invariants of type `0` are the constants; the sum of the signs is
of type `1`; the coefficients of an expansion in degree `d` are of type `d`.
-/

namespace WKnot

open Finset

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

namespace SingularDiagram

/-- On a diagram without semi-virtual crossings the extension is the map itself. -/
theorem extension_of_semivirtual_eq_empty (V : LongWKnot → A) {K : SingularDiagram}
    (h : K.semivirtual = ∅) : IsOfType.extension V K = V (LongWKnot.mk K.diagram) := by
  unfold IsOfType.extension
  rw [h, powerset_empty, sum_singleton, prod_empty, Finset.sdiff_self, prod_empty, one_mul,
    one_smul]
  exact congrArg (fun G => V (LongWKnot.mk G)) K.diagram.erase_empty

/-- On a diagram with one semi-virtual crossing `i` the extension is the difference of the
values on the diagram and on the diagram without that crossing, times the sign of `i`. -/
theorem extension_of_semivirtual_eq_singleton (V : LongWKnot → A) {K : SingularDiagram} {i : ℕ}
    (h : K.semivirtual = {i}) :
    IsOfType.extension V K = K.diagram.sign i •
      (V (LongWKnot.mk K.diagram) - V (LongWKnot.mk (K.diagram.erase {i}))) := by
  unfold IsOfType.extension
  have hp : ({i} : Finset ℕ).powerset = {∅, {i}} := rfl
  rw [h, hp, sum_insert (by simp), sum_singleton, prod_empty, sdiff_empty, prod_singleton,
    one_mul, prod_singleton, Finset.sdiff_self, prod_empty, mul_one, smul_sub, neg_smul,
    K.diagram.erase_empty]
  abel

/-- The extension commutes with homomorphisms of the group of values. -/
theorem extension_comp (f : A →+ B) (V : LongWKnot → A) (K : SingularDiagram) :
    IsOfType.extension (fun L => f (V L)) K = f (IsOfType.extension V K) := by
  unfold IsOfType.extension
  rw [map_sum]
  exact sum_congr rfl fun S _ => (map_zsmul f _ _).symm

/-- The extension is additive in the map. -/
theorem extension_add (V V' : LongWKnot → A) (K : SingularDiagram) :
    IsOfType.extension (fun L => V L + V' L) K =
      IsOfType.extension V K + IsOfType.extension V' K := by
  unfold IsOfType.extension
  rw [← sum_add_distrib]
  exact sum_congr rfl fun S _ => smul_add _ _ _

/-- The extension of the opposite map is the opposite. -/
theorem extension_neg (V : LongWKnot → A) (K : SingularDiagram) :
    IsOfType.extension (fun L => -V L) K = -IsOfType.extension V K := by
  unfold IsOfType.extension
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun S _ => smul_neg _ _

/-- The extension of a map with values in a rational vector space is the value of its linear
extension on the resolution. -/
theorem linearCombination_resolution [Module ℚ A] (V : LongWKnot → A) (K : SingularDiagram) :
    Finsupp.linearCombination ℚ V K.resolution = IsOfType.extension V K :=
  K.linearCombination_resolution_eq_sum V

/-- The extension of a constant map vanishes on every diagram with a semi-virtual crossing. -/
theorem extension_const (c : A) (K : SingularDiagram) (h : K.semivirtual.Nonempty) :
    IsOfType.extension (fun _ => c) K = 0 := by
  unfold IsOfType.extension
  rw [← sum_smul, K.sum_powerset_prod_sign h, zero_smul]

end SingularDiagram

namespace LongGaussDiagram

/-- A diagram without crossings is the empty diagram. -/
theorem eq_of_crossings_eq_zero {G : LongGaussDiagram} (h : G.crossings = 0) :
    G = ⟨[], by decide⟩ := by
  have ht : tails G.word = [] := List.length_eq_zero_iff.1 h
  have hh : heads G.word = [] := by
    have := G.isGaussWord.2
    rw [ht] at this
    exact this.eq_nil
  refine ext_word (List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_)
  cases x with
  | inl a => exact absurd (mem_tails.2 hx) (by rw [ht]; exact List.not_mem_nil)
  | inr a => exact absurd (mem_heads.2 hx) (by rw [hh]; exact List.not_mem_nil)

/-- The sign of a crossing of a diagram is `1` or `-1`. -/
theorem sign_eq_one_or {G : LongGaussDiagram} {i : ℕ} (hi : i < G.crossings) :
    G.sign i = 1 ∨ G.sign i = -1 := by
  have h : G.sign i = (((G.arrowAt i).2 : ℤˣ) : ℤ) := G.sign_fst (G.arrowAt_mem hi)
  rcases Int.units_eq_one_or (G.arrowAt i).2 with e | e <;> rw [e] at h
  · exact Or.inl h
  · exact Or.inr h

/-- Making a crossing virtual lowers the number of crossings. -/
theorem crossings_erase_lt (G : LongGaussDiagram) {i : ℕ} (hi : i < G.crossings) :
    (G.erase {i}).crossings < G.crossings := by
  have hv : Valid (G.word.filter fun x => (fun a : ℕ × ℤˣ => decide (a.1 ∉ ({i} : Finset ℕ)))
      (arrowOf x)) := G.valid_word.filter fun a : ℕ × ℤˣ => decide (a.1 ∉ ({i} : Finset ℕ))
  have ht : tails (G.word.filter fun x => (fun a : ℕ × ℤˣ =>
      decide (a.1 ∉ ({i} : Finset ℕ))) (arrowOf x)) =
      (tails G.word).filter fun a => decide (a.1 ∉ ({i} : Finset ℕ)) :=
    tails_filter_arrowOf (fun a : ℕ × ℤˣ => decide (a.1 ∉ ({i} : Finset ℕ))) G.word
  unfold erase crossings
  rw [word_ofWord hv, tails_renumberSigned, List.length_map]
  exact (congrArg List.length ht).trans_lt (List.length_filter_lt_length_iff_exists.2
    ⟨G.arrowAt i, G.arrowAt_mem hi, by simp [arrowAt]⟩)

end LongGaussDiagram

/-- Constant maps are invariants of type `m`, for every `m`. -/
theorem isOfType_const (c : A) (m : ℕ) : IsOfType (fun _ : LongWKnot => c) m := fun K hK =>
  K.extension_const c (card_pos.1 (Nat.zero_lt_of_lt hK))

/-- An invariant of type `m` is of type `n` for every `n ≥ m`. -/
theorem IsOfType.mono {V : LongWKnot → A} {m n : ℕ} (h : IsOfType V m) (hmn : m ≤ n) :
    IsOfType V n := fun K hK => h K (lt_of_le_of_lt hmn hK)

/-- The sum of two invariants of type `m` is of type `m`. -/
theorem IsOfType.add {V V' : LongWKnot → A} {m : ℕ} (h : IsOfType V m) (h' : IsOfType V' m) :
    IsOfType (fun L => V L + V' L) m := fun K hK => by
  rw [K.extension_add, h K hK, h' K hK, add_zero]

/-- The opposite of an invariant of type `m` is of type `m`. -/
theorem IsOfType.neg {V : LongWKnot → A} {m : ℕ} (h : IsOfType V m) :
    IsOfType (fun L => -V L) m := fun K hK => by
  rw [K.extension_neg, h K hK, neg_zero]

/-- The composite of an invariant of type `m` with a homomorphism of abelian groups is of
type `m`. -/
theorem IsOfType.comp {V : LongWKnot → A} {m : ℕ} (h : IsOfType V m) (f : A →+ B) :
    IsOfType (fun L => f (V L)) m := fun K hK => by
  rw [K.extension_comp, h K hK, map_zero]

/-- An invariant is of type `m` when its composite with a one-to-one homomorphism is. -/
theorem IsOfType.of_comp_injective {V : LongWKnot → A} {m : ℕ} {f : A →+ B}
    (hf : Function.Injective f) (h : IsOfType (fun L => f (V L)) m) : IsOfType V m :=
  fun K hK => hf (by rw [← K.extension_comp, h K hK, map_zero])

/-- The invariants of type `0` are the constant maps. -/
theorem isOfType_zero_iff (V : LongWKnot → A) :
    IsOfType V 0 ↔ ∀ L, V L = V (LongWKnot.mk ⟨[], by decide⟩) := by
  constructor
  · intro h
    have key : ∀ n, ∀ G : LongGaussDiagram, G.crossings = n →
        V (LongWKnot.mk G) = V (LongWKnot.mk ⟨[], by decide⟩) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro G hG
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [LongGaussDiagram.eq_of_crossings_eq_zero hG]
        · have hi : 0 < G.crossings := hG ▸ hn
          have h0 := h ⟨G, {0}, by simpa using hi⟩ (by simp)
          rw [SingularDiagram.extension_of_semivirtual_eq_singleton V rfl] at h0
          have hV : V (LongWKnot.mk G) = V (LongWKnot.mk (G.erase {0})) := by
            rcases LongGaussDiagram.sign_eq_one_or hi with hs | hs <;> rw [hs] at h0
            · rwa [one_smul, sub_eq_zero] at h0
            · rwa [neg_smul, one_smul, neg_eq_zero, sub_eq_zero] at h0
          rw [hV]
          exact ih _ (hG ▸ G.crossings_erase_lt hi) _ rfl
    intro L
    obtain ⟨G, rfl⟩ := LongWKnot.exists_mk_eq L
    exact key _ G rfl
  · intro h
    have e : V = fun _ => V (LongWKnot.mk ⟨[], by decide⟩) := funext h
    rw [e]
    exact isOfType_const _ 0

/-- A map with values in a rational vector space is of type `m` exactly when its linear
extension vanishes on the step `m + 1` of the Vassiliev filtration. -/
theorem isOfType_iff_forall_mem_vassilievFiltration [Module ℚ A] (V : LongWKnot → A) (m : ℕ) :
    IsOfType V m ↔ ∀ x ∈ vassilievFiltration (m + 1), Finsupp.linearCombination ℚ V x = 0 := by
  constructor
  · intro h x hx
    unfold vassilievFiltration at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨K, hK, rfl⟩ := hy
      rw [K.linearCombination_resolution]
      exact h K hK
    | zero => exact map_zero _
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, hy, smul_zero]
  · intro h K hK
    rw [← K.linearCombination_resolution]
    exact h _ (Submodule.subset_span ⟨K, hK, rfl⟩)

/-- The sum of the signs of the crossings is an invariant of type `1`. -/
theorem isOfType_signSum_one : IsOfType LongWKnot.signSum 1 := fun K hK =>
  K.sum_powerset_signSum_erase hK

/-- The coefficients in degree `d` of an expansion are invariants of type `d`: the composite
of the term of degree `d` of an expansion with a linear functional is of type `d`. -/
theorem isOfType_of_isExpansion {Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion}
    (hZ : IsExpansion Z) (d : ℕ) (W : ↥(ArrowSpace.degreePart d) →ₗ[ℚ] ℚ) :
    IsOfType (fun L => W (Z (Finsupp.single L 1) d)) d := by
  intro K hK
  have e : Finsupp.linearCombination ℚ (fun L => W (Z (Finsupp.single L 1) d)) =
      W ∘ₗ ArrowSpace.Completion.term d ∘ₗ Z := by
    refine Finsupp.lhom_ext fun L c => ?_
    rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one L c, map_smul]
    rfl
  rw [← K.linearCombination_resolution, e]
  show W (Z K.resolution d) = 0
  rw [(hZ K).1 d (mem_range.2 hK), map_zero]

/-- Every weight system integrates to an invariant of type `m`: for a linear functional `W`
on the arrow diagrams of degree `m` there is an invariant of type `m` whose extension to a
diagram with exactly `m` semi-virtual crossings is the value of `W` on its arrow diagram. -/
theorem exists_isOfType_of_weightSystem (m : ℕ) (W : ↥(ArrowSpace.degreePart m) →ₗ[ℚ] ℚ) :
    ∃ V : LongWKnot → ℚ, IsOfType V m ∧
      ∀ (K : SingularDiagram) (y : ArrowSpace.degreePart m),
        K.semivirtual.card = m → (y : ArrowSpace) = K.symbol → IsOfType.extension V K = W y := by
  refine ⟨fun L => W (expansionMap (Finsupp.single L 1) m),
    isOfType_of_isExpansion isExpansion_expansionMap m W, fun K y hK hy => ?_⟩
  have e : Finsupp.linearCombination ℚ (fun L => W (expansionMap (Finsupp.single L 1) m)) =
      W ∘ₗ ArrowSpace.Completion.term m ∘ₗ expansionMap := by
    refine Finsupp.lhom_ext fun L c => ?_
    rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one L c, map_smul]
    rfl
  rw [← K.linearCombination_resolution, e]
  subst hK
  show W (expansionMap K.resolution K.semivirtual.card) = W y
  exact congrArg W (Subtype.ext ((isExpansion_expansionMap K).2.trans hy.symm))

end WKnot
