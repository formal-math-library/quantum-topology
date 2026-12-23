/-
Tests for the universal weight system of a metrized Lie superalgebra.
-/
import Canon.LieSuper.WeightSystem
import Canon.ChordDiagram.Algebra
import Canon.ChordDiagram.WeightSystem.Sanity
import Canon.Lemmas.ChordDiagram.Code
import Canon.LieSuper.Metrized.Sanity
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Tests for the universal weight system of a metrized Lie superalgebra

* The Koszul exponent: sorted words, exchange of two neighbours, the words of two chords.
* The signed state sum of the words with at most three chords.
* The universal weight system is well defined: its value at a diagram is the state sum of any
  Gauss code of the diagram over any homogeneous basis; the values are even and central. When the
  odd part is zero there is no sign and any basis will do.
* Values: `1` at the empty diagram, the quadratic Casimir element at the chord, the two diagrams
  with two chords, a diagram with three chords.
* The four-term relation: for the generators of `ChordDiagram.fourTerm`, so that the universal
  weight system composed with a linear functional on the supercentre is an element of
  `ChordDiagram.weightSystem`.
* Multiplicativity: the state sum, the weight of words and the universal weight system take a
  word followed by a word in other letters to the product, so that the universal weight system
  is a homomorphism of algebras from the algebra of chord diagrams `ChordDiagram.Space K 1`.
* With an orthonormal basis there is no odd part and no sign.
* Examples: the rotation algebra `so(3)`, that is `ℚ³` with the cross product and the dot
  product, and `gl(1|1)` with the supertrace form: the Casimir element `c` at the chord and
  `c² + h²` at the two chords that cross.
-/

namespace LieSuper

namespace WeightSystemSanity

open UniversalEnveloping universalWeightSystem

/-- Two odd chords that cross give the sign `-1`. -/
theorem koszul_cross : koszul [((0 : ℕ), (1 : ZMod 2)), (1, 1), (0, 1), (1, 1)] = 1 := by
  decide

/-- Two odd chords that do not cross give no sign. -/
theorem koszul_parallel : koszul [((0 : ℕ), (1 : ZMod 2)), (0, 1), (1, 1), (1, 1)] = 0 := by
  decide

/-- An even chord and an odd chord that cross give no sign. -/
theorem koszul_mixed : koszul [((0 : ℕ), (0 : ZMod 2)), (1, 1), (0, 0), (1, 1)] = 0 := by
  decide

section Koszul

variable {α : Type*} [LinearOrder α]

/-- A word whose letters are in weakly increasing order has Koszul exponent `0`: nothing has to
be exchanged. -/
theorem koszul_sorted (l : List (α × ZMod 2)) (h : l.Pairwise fun x y => x.1 ≤ y.1) :
    koszul l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    have hf : (l.filter fun y => y.1 < x.1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      simpa using h.1 y hy
    show x.2 * ((l.filter fun y => y.1 < x.1).map Prod.snd).sum + koszul l = 0
    rw [hf, ih h.2]
    simp

/-- Exchanging two neighbours with different letters changes the Koszul exponent by the product
of their degrees, as the rule `S (u ⊗ v) = (-1)^(p(u) p(v)) v ⊗ u` asks. With `koszul_sorted`
this determines the Koszul exponent of every word. -/
theorem koszul_exchange (l₁ l₂ : List (α × ZMod 2)) (x y : α × ZMod 2) (h : x.1 ≠ y.1) :
    koszul (l₁ ++ x :: y :: l₂) = koszul (l₁ ++ y :: x :: l₂) + x.2 * y.2 :=
  koszul_swap l₁ l₂ x y h

/-- A word without odd letters has Koszul exponent `0`: even letters are exchanged without
sign. -/
theorem koszul_of_even (l : List (α × ZMod 2)) (h : ∀ x ∈ l, x.2 = 0) : koszul l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [koszul, h x List.mem_cons_self, zero_mul, zero_add]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

end Koszul

section StateSum

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] (g : LieSuperalgebraB R L)
  {J : Type*} [Fintype J] (x y : J → L) (par : J → ZMod 2)

/-- The state sum of the empty word is `1`. -/
theorem stateSum_nil : stateSum g x y par ([] : List (Fin 0)) = 1 := by
  simp [stateSum, wordProd, sign]

/-- The state sum of the word of one chord is the sum of the products `x i * y i`. -/
theorem stateSum_chord :
    stateSum g x y par [(0 : Fin 1), 0] = ∑ i, ι g (x i) * ι g (y i) := by
  unfold stateSum
  rw [← (Equiv.funUnique (Fin 1) J).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [koszul, wordProd, sign]

/-- The state sum of the word of two chords that cross: the product of the vectors `x i`, `x j`,
`y i`, `y j` in this order, with the sign `-1` when both labels are odd. -/
theorem stateSum_cross :
    stateSum g x y par [(0 : Fin 2), 1, 0, 1] =
      ∑ i, ∑ j, sign R (par i * par j) • (ι g (x i) * ι g (x j) * ι g (y i) * ι g (y j)) := by
  unfold stateSum
  rw [← (finTwoArrowEquiv J).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hk : koszul ([(0 : Fin 2), 1, 0, 1].map fun a =>
      (a, par ((finTwoArrowEquiv J).symm (i, j) a))) = par i * par j := by
    simp [koszul, mul_comm]
  rw [hk]
  simp [wordProd, mul_assoc]

/-- The state sum of the word of two chords that do not cross is the product of the state sums of
the two chords, without sign. -/
theorem stateSum_parallel :
    stateSum g x y par [(0 : Fin 2), 0, 1, 1] =
      (∑ i, ι g (x i) * ι g (y i)) * ∑ j, ι g (x j) * ι g (y j) := by
  unfold stateSum
  rw [← (finTwoArrowEquiv J).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hk : koszul ([(0 : Fin 2), 0, 1, 1].map fun a =>
      (a, par ((finTwoArrowEquiv J).symm (i, j) a))) = 0 := by
    simp [koszul]
  rw [hk]
  simp [wordProd, mul_assoc, sign]

/-- The state sum of the word `i j k i k j` of three chords, the chord `i` crossing the chords
`j` and `k`, which do not cross. -/
theorem stateSum_three :
    stateSum g x y par [(0 : Fin 3), 1, 2, 0, 2, 1] =
      ∑ ℓ : Fin 3 → J, sign R (par (ℓ 0) * (par (ℓ 1) + par (ℓ 2))) •
        (ι g (x (ℓ 0)) * ι g (x (ℓ 1)) * ι g (x (ℓ 2)) * ι g (y (ℓ 0)) * ι g (y (ℓ 2)) *
          ι g (y (ℓ 1))) := by
  unfold stateSum
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hk : koszul ([(0 : Fin 3), 1, 2, 0, 2, 1].map fun a => (a, par (ℓ a))) =
      par (ℓ 0) * (par (ℓ 1) + par (ℓ 2)) := by
    simp [koszul]
    linear_combination (par (ℓ 2) * par (ℓ 1)) * h2
  rw [hk]
  simp [wordProd, mul_assoc]

end StateSum

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  (g : LieSuperalgebraB K L) {B : LinearMap.BilinForm K L}

/-- The vectors of the homogeneous basis are homogeneous, of the degree shown by the index. -/
theorem homogeneousBasis_mem (i : Σ i : ZMod 2, Module.Free.ChooseBasisIndex K (g.part i)) :
    homogeneousBasis g i ∈ g.part i.1 :=
  DirectSum.IsInternal.collectedBasis_mem _ _ i

section Choices

variable {α I : Type*} [LinearOrder α] [Fintype α] [Fintype I] [DecidableEq I]

/-- **The weight of a word does not depend on the homogeneous basis nor on the names of the
letters.** For any homogeneous basis `b` of `g`, any alphabet `α` and any word `v` in which every
letter of `α` occurs twice, the weight of the word `v` with its letters renamed injectively by
natural numbers is the signed state sum of `v` over `b` and its dual basis. -/
theorem codeWeight_map_eq_stateSum (h : g.IsMetrized B) (b : Module.Basis I K L)
    {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i)) (v : List α)
    (hv : ∀ a : α, v.count a = 2) (f : α → ℕ) (hf : Function.Injective f) :
    codeWeight g B h.nondegenerate (v.map f) =
      stateSum g b (B.dualBasis h.nondegenerate b) par v := by
  have hmem : ∀ a : α, f a ∈ v.map f := fun a =>
    List.mem_map_of_mem (List.count_pos_iff.mp (by rw [hv a]; norm_num))
  let e : α ≃ {n // n ∈ v.map f} := Equiv.ofBijective (fun a => ⟨f a, hmem a⟩)
    ⟨fun a a' h => hf (congrArg Subtype.val h), fun ⟨n, hn⟩ => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hn
      exact ⟨a, rfl⟩⟩
  have hatt : (v.map f).attach = v.map e := by
    apply List.map_injective_iff.mpr Subtype.val_injective
    rw [List.attach_map_subtype_val, List.map_map]
    rfl
  unfold codeWeight
  rw [hatt]
  exact (wordSum_map_equiv g e (homogeneousBasis g)
    (B.dualBasis h.nondegenerate (homogeneousBasis g)) Sigma.fst v fun a _ => hv a).trans
    (wordSum_basis_indep g h b hb (homogeneousBasis g) (homogeneousBasis_mem g) v hv)

/-- **The weight of a word does not depend on the base point**: rotating a word in which every
letter occurs twice does not change its weight. -/
theorem codeWeight_rotate [CharZero K] (h : g.IsMetrized B) (w : List ℕ)
    (hw : ∀ a ∈ w, w.count a = 2) (n : ℕ) :
    codeWeight g B h.nondegenerate (w.rotate n) = codeWeight g B h.nondegenerate w := by
  have e1 := codeWeight_map_eq_stateSum g h (homogeneousBasis g) (homogeneousBasis_mem g)
    (w.attach.rotate n) (fun a => by
      convert ((List.rotate_perm w.attach n).count_eq a).trans
        ((List.count_attach (l := w) (a := a)).trans (hw a.1 a.2))) Subtype.val
    Subtype.val_injective
  rw [List.map_rotate, List.attach_map_subtype_val] at e1
  rw [e1]
  exact wordSum_rotate g two_ne_zero h (homogeneousBasis g) (homogeneousBasis_mem g) w.attach
    (fun a => by convert (List.count_attach (l := w) (a := a)).trans (hw a.1 a.2)) n

/-- **The weight of a word does not depend on the names of the chords**: renaming the letters
of a word in which every letter occurs twice, injectively, does not change its weight. -/
theorem codeWeight_map (h : g.IsMetrized B) (w : List ℕ) (hw : ∀ a ∈ w, w.count a = 2)
    (f : ℕ → ℕ) (hf : ∀ a ∈ w, ∀ b ∈ w, f a = f b → a = b) :
    codeWeight g B h.nondegenerate (w.map f) = codeWeight g B h.nondegenerate w := by
  have e1 := codeWeight_map_eq_stateSum g h (homogeneousBasis g) (homogeneousBasis_mem g)
    w.attach (fun a => by convert (List.count_attach (l := w) (a := a)).trans (hw a.1 a.2))
    (fun a => f a.1) fun a a' e => Subtype.ext (hf a.1 a.2 a'.1 a'.2 e)
  rw [List.attach_map_val] at e1
  exact e1

/-- **The universal weight system is well defined**: its value at the diagram of a Gauss code is
the weight of the word of that code, whatever the code of the diagram, that is, whatever the base
point on the circle and the names of the chords. -/
theorem coe_universalWeightSystem_mk [CharZero K] (h : g.IsMetrized B) {w : Fin 1 → List ℕ}
    (hw : ChordDiagram.IsCode w) :
    (universalWeightSystem g B h (ChordDiagram.OnCircles.mk w hw) : UniversalEnveloping g) =
      codeWeight g B h.nondegenerate (w 0) := by
  have hcount : ∀ {w' : Fin 1 → List ℕ}, ChordDiagram.IsCode w' →
      ∀ a ∈ w' 0, (w' 0).count a = 2 := fun hw' a ha => by
    have := hw' 0 a ha
    rwa [Fin.sum_univ_one] at this
  have hspec := Classical.choose_spec (ChordDiagram.OnCircles.mk w hw).2
  have hD : ChordDiagram.OnCircles.mk _ hspec.1 = ChordDiagram.OnCircles.mk w hw :=
    Subtype.ext hspec.2
  obtain ⟨r, f, hf, hw'⟩ := (ChordDiagram.OnCircles.mk_eq_mk_iff hw hspec.1).mp hD
  show codeWeight g B h.nondegenerate (Classical.choose (ChordDiagram.OnCircles.mk w hw).2 0) = _
  rw [hw' 0, codeWeight_map g h _ (fun a ha => by
      rw [(List.rotate_perm (w 0) (r 0)).count_eq]
      exact hcount hw a (List.mem_rotate.mp ha)) f fun a ha b hb =>
      hf a (ChordDiagram.mem_flat.mpr ⟨0, List.mem_rotate.mp ha⟩) b
        (ChordDiagram.mem_flat.mpr ⟨0, List.mem_rotate.mp hb⟩),
    codeWeight_rotate g h _ (hcount hw)]

/-- **The universal weight system by any basis and any code.** For a homogeneous basis `b` of
`g`, an alphabet `α` and a word `v` in which every letter of `α` occurs twice, the value of the
universal weight system at the chord diagram with the Gauss code `v`, the letters being named by
natural numbers in any way, is the signed state sum of `v` over `b` and its dual basis. -/
theorem coe_universalWeightSystem_mk_map [CharZero K] (h : g.IsMetrized B)
    (b : Module.Basis I K L) {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i)) (v : List α)
    (hv : ∀ a : α, v.count a = 2) (f : α → ℕ) (hf : Function.Injective f)
    (hc : ChordDiagram.IsCode fun _ : Fin 1 => v.map f) :
    (universalWeightSystem g B h (ChordDiagram.OnCircles.mk (fun _ => v.map f) hc) :
        UniversalEnveloping g) = stateSum g b (B.dualBasis h.nondegenerate b) par v := by
  rw [coe_universalWeightSystem_mk, codeWeight_map_eq_stateSum g h b hb v hv f hf]

/-- **For a Lie algebra there is no sign.** When the odd part of `g` is zero, the value of the
universal weight system at the diagram with the Gauss code `v` is the sum, over all ways of giving
a vector of a basis `b` of `g` to each chord, of the products along `v` of these vectors at the
first end points and of the dual vectors at the second end points. Any basis will do. This is the
universal weight system of a metrized Lie algebra. -/
theorem coe_universalWeightSystem_mk_map_of_part_one_eq_bot [CharZero K] (h : g.IsMetrized B)
    (hg : g.part 1 = ⊥) (b : Module.Basis I K L) (v : List α) (hv : ∀ a : α, v.count a = 2)
    (f : α → ℕ) (hf : Function.Injective f)
    (hc : ChordDiagram.IsCode fun _ : Fin 1 => v.map f) :
    (universalWeightSystem g B h (ChordDiagram.OnCircles.mk (fun _ => v.map f) hc) :
        UniversalEnveloping g) =
      ∑ ℓ : α → I, wordProd (fun a => ι g (b (ℓ a)))
        (fun a => ι g (B.dualBasis h.nondegenerate b (ℓ a))) v := by
  have h0 : g.part 0 = ⊤ := by
    have := g.isCompl.sup_eq_top
    rwa [hg, sup_bot_eq] at this
  rw [coe_universalWeightSystem_mk_map g h b (par := fun _ => 0)
    (fun i => by rw [h0]; trivial) v hv f hf hc]
  unfold stateSum
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [koszul_of_even _ (by simp), sign_zero, one_smul]

/-- The universal weight system takes the value `1` at the diagram without chords. -/
theorem coe_universalWeightSystem_empty [CharZero K] (h : g.IsMetrized B) :
    (universalWeightSystem g B h (ChordDiagram.OnCircles.mk (fun _ => []) (by decide)) :
        UniversalEnveloping g) = 1 := by
  have key := coe_universalWeightSystem_mk_map g h (homogeneousBasis g) (homogeneousBasis_mem g)
    ([] : List (Fin 0)) (fun a => a.elim0) Fin.val Fin.val_injective (by decide)
  rw [stateSum_nil] at key
  exact key

/-- The universal weight system takes the diagram with one chord to the **quadratic Casimir
element** `∑ i, e i * e* i`, computed in any homogeneous basis `e`. -/
theorem coe_universalWeightSystem_chord [CharZero K] (h : g.IsMetrized B)
    (b : Module.Basis I K L) {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i)) :
    (universalWeightSystem g B h (ChordDiagram.OnCircles.mk (fun _ => [0, 0]) (by decide)) :
        UniversalEnveloping g) = ∑ i, ι g (b i) * ι g (B.dualBasis h.nondegenerate b i) := by
  have key := coe_universalWeightSystem_mk_map g h b hb [(0 : Fin 1), 0] (by decide) Fin.val
    Fin.val_injective (by decide)
  rw [stateSum_chord] at key
  exact key

/-- The universal weight system at the diagram with two chords that cross: the sum of the
products `e i * e j * e* i * e* j` over a homogeneous basis, with the sign `-1` when `e i` and
`e j` are both odd. -/
theorem coe_universalWeightSystem_cross [CharZero K] (h : g.IsMetrized B)
    (b : Module.Basis I K L) {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i)) :
    (universalWeightSystem g B h
        (ChordDiagram.OnCircles.mk (fun _ => [0, 1, 0, 1]) (by decide)) : UniversalEnveloping g) =
      ∑ i, ∑ j, sign K (par i * par j) • (ι g (b i) * ι g (b j) *
        ι g (B.dualBasis h.nondegenerate b i) * ι g (B.dualBasis h.nondegenerate b j)) := by
  have key := coe_universalWeightSystem_mk_map g h b hb [(0 : Fin 2), 1, 0, 1] (by decide) Fin.val
    Fin.val_injective (by decide)
  rw [stateSum_cross] at key
  exact key

/-- The universal weight system takes the diagram with two chords that do not cross to the
square of the quadratic Casimir element. -/
theorem coe_universalWeightSystem_parallel [CharZero K] (h : g.IsMetrized B)
    (b : Module.Basis I K L) {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i)) :
    (universalWeightSystem g B h
        (ChordDiagram.OnCircles.mk (fun _ => [0, 0, 1, 1]) (by decide)) : UniversalEnveloping g) =
      (∑ i, ι g (b i) * ι g (B.dualBasis h.nondegenerate b i)) *
        ∑ j, ι g (b j) * ι g (B.dualBasis h.nondegenerate b j) := by
  have key := coe_universalWeightSystem_mk_map g h b hb [(0 : Fin 2), 0, 1, 1] (by decide) Fin.val
    Fin.val_injective (by decide)
  rw [stateSum_parallel] at key
  exact key

/-- The universal weight system at the diagram with the Gauss code `i j k i k j`: the sum of the
products `e i * e j * e k * e* i * e* k * e* j`, with the sign `-1` when `e i` is odd and exactly
one of `e j`, `e k` is odd. For a Lie algebra there is no sign. -/
theorem coe_universalWeightSystem_three [CharZero K] (h : g.IsMetrized B)
    (b : Module.Basis I K L) {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i)) :
    (universalWeightSystem g B h
        (ChordDiagram.OnCircles.mk (fun _ => [0, 1, 2, 0, 2, 1]) (by decide)) :
        UniversalEnveloping g) =
      ∑ ℓ : Fin 3 → I, sign K (par (ℓ 0) * (par (ℓ 1) + par (ℓ 2))) •
        (ι g (b (ℓ 0)) * ι g (b (ℓ 1)) * ι g (b (ℓ 2)) * ι g (B.dualBasis h.nondegenerate b (ℓ 0)) *
          ι g (B.dualBasis h.nondegenerate b (ℓ 2)) *
          ι g (B.dualBasis h.nondegenerate b (ℓ 1))) := by
  have key := coe_universalWeightSystem_mk_map g h b hb [(0 : Fin 3), 1, 2, 0, 2, 1] (by decide)
    Fin.val Fin.val_injective (by decide)
  rw [stateSum_three] at key
  exact key

/-- For an abelian metrized Lie superalgebra the universal weight system does not see that two
chords cross: its value at the two crossing chords is the square of the Casimir element, as for
two chords that do not cross. The Koszul sign of two odd chords that cross makes up for the
exchange of the odd factors. -/
theorem coe_universalWeightSystem_cross_of_abelian [CharZero K] (h : g.IsMetrized B)
    (hab : g.bracket = 0) (b : Module.Basis I K L) {par : I → ZMod 2}
    (hb : ∀ i, b i ∈ g.part (par i)) :
    (universalWeightSystem g B h
        (ChordDiagram.OnCircles.mk (fun _ => [0, 1, 0, 1]) (by decide)) : UniversalEnveloping g) =
      (∑ i, ι g (b i) * ι g (B.dualBasis h.nondegenerate b i)) *
        ∑ j, ι g (b j) * ι g (B.dualBasis h.nondegenerate b j) := by
  rw [coe_universalWeightSystem_cross g h b hb, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hbd := dualBasis_mem_part h.nondegenerate b h.even hb i
  have hrel := ι_mul_ι (hb j) hbd
  rw [hab, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero, ← sign_mul] at hrel
  have hs : sign K (par i * par j) * sign K (par j * par i) = 1 := by
    rw [mul_comm (par j), sign_mul_self]
  calc sign K (par i * par j) • (ι g (b i) * ι g (b j) * ι g (B.dualBasis h.nondegenerate b i) *
        ι g (B.dualBasis h.nondegenerate b j))
      = sign K (par i * par j) • (ι g (b i) * (ι g (b j) * ι g (B.dualBasis h.nondegenerate b i)) *
        ι g (B.dualBasis h.nondegenerate b j)) := by simp only [mul_assoc]
    _ = (sign K (par i * par j) * sign K (par j * par i)) • (ι g (b i) *
        (ι g (B.dualBasis h.nondegenerate b i) * ι g (b j)) *
        ι g (B.dualBasis h.nondegenerate b j)) := by
      rw [hrel, mul_smul_comm, smul_mul_assoc, smul_smul]
    _ = _ := by rw [hs, one_smul]; simp only [mul_assoc]

end Choices

/-- The values of the universal weight system are even elements of `U(g)`. -/
theorem coe_universalWeightSystem_mem_part_zero [CharZero K] (h : g.IsMetrized B)
    (D : ChordDiagram.OnCircles 1) :
    (universalWeightSystem g B h D : UniversalEnveloping g) ∈ part g 0 :=
  wordSum_mem_part_zero g _ _ Sigma.fst (homogeneousBasis_mem g)
    (dualBasis_mem_part h.nondegenerate _ h.even (homogeneousBasis_mem g)) _ fun a => by
      have hc := (Classical.choose_spec D.2).1 0 a.1 a.2
      rw [Fin.sum_univ_one] at hc
      convert (List.count_attach (l := Classical.choose D.2 0) (a := a)).trans hc

/-- The values of the universal weight system are central: they commute with every element of
`U(g)`. -/
theorem universalWeightSystem_mul_comm [CharZero K] (h : g.IsMetrized B)
    (D : ChordDiagram.OnCircles 1) (u : UniversalEnveloping g) :
    (universalWeightSystem g B h D : UniversalEnveloping g) * u =
      u * universalWeightSystem g B h D :=
  mul_comm_of_mem_superCenter (coe_universalWeightSystem_mem_part_zero g h D)
    (universalWeightSystem g B h D).2 u

/-- **The universal weight system satisfies the four-term relation.** The four diagrams differ
by the place of one end point of the chord `c`: just before or just after the first end point of
the chord `a`, or just before or just after its second end point, in the direction of the circle;
the codes are read from the other end point of `c`, which is no restriction, since the value does
not depend on the base point. The alternating sum of the four values vanishes. -/
theorem coe_universalWeightSystem_fourTerm [CharZero K] (h : g.IsMetrized B) (a c : ℕ)
    (P Q R : List ℕ)
    (h₁ : ChordDiagram.IsCode fun _ : Fin 1 => c :: (P ++ c :: a :: (Q ++ a :: R)))
    (h₂ : ChordDiagram.IsCode fun _ : Fin 1 => c :: (P ++ a :: c :: (Q ++ a :: R)))
    (h₃ : ChordDiagram.IsCode fun _ : Fin 1 => c :: (P ++ a :: (Q ++ c :: a :: R)))
    (h₄ : ChordDiagram.IsCode fun _ : Fin 1 => c :: (P ++ a :: (Q ++ a :: c :: R))) :
    (universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ h₁) : UniversalEnveloping g) -
      universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ h₂) +
      universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ h₃) -
      universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ h₄) = 0 := by
  have hcount : ∀ {w : List ℕ}, (ChordDiagram.IsCode fun _ : Fin 1 => w) → ∀ x ∈ w, w.count x = 2 :=
    fun hw x hx => by
      have := hw 0 x hx
      rwa [Fin.sum_univ_one] at this
  -- the letters `a` and `c` are different and do not occur in `P`, `Q`, `R`
  have hc2 := hcount h₁ c (by simp)
  have ha2 := hcount h₁ a (by simp)
  have hac : a ≠ c := by
    rintro rfl
    simp only [List.count_cons_self, List.count_append] at hc2
    omega
  rw [List.count_cons_self, List.count_append, List.count_cons_self, List.count_cons_of_ne hac,
    List.count_append, List.count_cons_of_ne hac] at hc2
  rw [List.count_cons_of_ne (Ne.symm hac), List.count_append, List.count_cons_of_ne (Ne.symm hac),
    List.count_cons_self, List.count_append, List.count_cons_self] at ha2
  have hcP : c ∉ P := List.count_eq_zero.mp (by omega)
  have hcQ : c ∉ Q := List.count_eq_zero.mp (by omega)
  have hcR : c ∉ R := List.count_eq_zero.mp (by omega)
  have haP : a ∉ P := List.count_eq_zero.mp (by omega)
  have haQ : a ∉ Q := List.count_eq_zero.mp (by omega)
  have haR : a ∉ R := List.count_eq_zero.mp (by omega)
  -- the common alphabet: the letters of the first word
  let a' : {n // n ∈ c :: (P ++ c :: a :: (Q ++ a :: R))} := ⟨a, by simp⟩
  let c' : {n // n ∈ c :: (P ++ c :: a :: (Q ++ a :: R))} := ⟨c, by simp⟩
  let P' : List {n // n ∈ c :: (P ++ c :: a :: (Q ++ a :: R))} :=
    P.attachWith _ fun x hx => by simp [hx]
  let Q' : List {n // n ∈ c :: (P ++ c :: a :: (Q ++ a :: R))} :=
    Q.attachWith _ fun x hx => by simp [hx]
  let R' : List {n // n ∈ c :: (P ++ c :: a :: (Q ++ a :: R))} :=
    R.attachWith _ fun x hx => by simp [hx]
  have hP' : P'.map Subtype.val = P := List.attachWith_map_subtype_val _
  have hQ' : Q'.map Subtype.val = Q := List.attachWith_map_subtype_val _
  have hR' : R'.map Subtype.val = R := List.attachWith_map_subtype_val _
  have key : ∀ (v : List {n // n ∈ c :: (P ++ c :: a :: (Q ++ a :: R))}) (w : List ℕ)
      (hw : ChordDiagram.IsCode fun _ : Fin 1 => w), v.map Subtype.val = w →
      (∀ x ∈ c :: (P ++ c :: a :: (Q ++ a :: R)), x ∈ w) →
      (universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ hw) : UniversalEnveloping g) =
        stateSum g (homogeneousBasis g) (B.dualBasis h.nondegenerate (homogeneousBasis g))
          Sigma.fst v := by
    intro v w hw hv hmem
    rw [coe_universalWeightSystem_mk]
    show codeWeight g B h.nondegenerate w = _
    rw [← hv]
    refine codeWeight_map_eq_stateSum g h (homogeneousBasis g) (homogeneousBasis_mem g) v
      (fun x => ?_) Subtype.val Subtype.val_injective
    have e := List.count_map_of_injective v Subtype.val Subtype.val_injective x
    rw [hv, hcount hw x.1 (hmem x.1 x.2)] at e
    convert e.symm
  have hm : ∀ x : ℕ, x ∈ c :: (P ++ c :: a :: (Q ++ a :: R)) ↔ x = c ∨ x = a ∨ x ∈ P ∨ x ∈ Q ∨
      x ∈ R := by
    intro x
    simp only [List.mem_cons, List.mem_append]
    tauto
  rw [key (c' :: (P' ++ c' :: a' :: (Q' ++ a' :: R'))) _ h₁ (by simp [hP', hQ', hR', a', c'])
      (fun x hx => hx),
    key (c' :: (P' ++ a' :: c' :: (Q' ++ a' :: R'))) _ h₂ (by simp [hP', hQ', hR', a', c'])
      (fun x hx => by
        rw [hm] at hx
        simp only [List.mem_cons, List.mem_append]
        tauto),
    key (c' :: (P' ++ a' :: (Q' ++ c' :: a' :: R'))) _ h₃ (by simp [hP', hQ', hR', a', c'])
      (fun x hx => by
        rw [hm] at hx
        simp only [List.mem_cons, List.mem_append]
        tauto),
    key (c' :: (P' ++ a' :: (Q' ++ a' :: c' :: R'))) _ h₄ (by simp [hP', hQ', hR', a', c'])
      (fun x hx => by
        rw [hm] at hx
        simp only [List.mem_cons, List.mem_append]
        tauto)]
  have hne : a' ≠ c' := fun e => hac (congrArg Subtype.val e)
  have hnot : ∀ {x : ℕ} {X : List ℕ} (hx : x ∈ c :: (P ++ c :: a :: (Q ++ a :: R)))
      (H : ∀ y ∈ X, y ∈ c :: (P ++ c :: a :: (Q ++ a :: R))), x ∉ X →
      (⟨x, hx⟩ : {n // n ∈ c :: (P ++ c :: a :: (Q ++ a :: R))}) ∉ X.attachWith _ H :=
    fun hx H hxX hmem => hxX ((List.mem_attachWith H _).mp hmem)
  exact wordSum_fourTerm g h (homogeneousBasis g) (homogeneousBasis_mem g) a' c' hne P' Q' R'
    (hnot _ _ haP) (hnot _ _ haQ) (hnot _ _ haR) (hnot _ _ hcP) (hnot _ _ hcQ) (hnot _ _ hcR)

section FourTermSpace

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  (g : LieSuperalgebraB K L) {B : LinearMap.BilinForm K L}

/-- Inserting a letter into a word after an initial stretch. -/
theorem insertIdx_append_length (P l : List ℕ) (n b : ℕ) :
    (P ++ l).insertIdx (P.length + n) b = P ++ l.insertIdx n b := by
  induction P with
  | nil => simp
  | cons x P ih =>
    rw [List.cons_append, List.length_cons, Nat.add_right_comm, List.insertIdx_succ_cons, ih,
      List.cons_append]

/-- A word of one circle is a Gauss code when every letter of it occurs twice. -/
theorem isCode_const_iff {w : List ℕ} :
    (ChordDiagram.IsCode fun _ : Fin 1 => w) ↔ ∀ x ∈ w, w.count x = 2 := by
  constructor
  · intro hw x hx
    have := hw 0 x hx
    rwa [Fin.sum_univ_one] at this
  · intro hw c x hx
    rw [Fin.sum_univ_one]
    exact hw x hx

/-- The weight of a word in which every letter occurs twice does not change under rotations. -/
theorem codeWeight_eq_of_isRotated [CharZero K] (h : g.IsMetrized B) {w v : List ℕ}
    (hw : ∀ x ∈ w, w.count x = 2) (hr : w ~r v) :
    codeWeight g B h.nondegenerate v = codeWeight g B h.nondegenerate w := by
  obtain ⟨n, rfl⟩ := hr
  exact codeWeight_rotate g h w hw n

/-- The four-term relation for the weights of words, the fixed end point of the moving chord `c`
being the first letter. -/
theorem codeWeight_fourTerm_cons [CharZero K] (h : g.IsMetrized B) (a c : ℕ) (P Q R : List ℕ)
    (h₁ : ∀ x ∈ c :: (P ++ c :: a :: (Q ++ a :: R)),
      (c :: (P ++ c :: a :: (Q ++ a :: R))).count x = 2) :
    codeWeight g B h.nondegenerate (c :: (P ++ c :: a :: (Q ++ a :: R))) -
      codeWeight g B h.nondegenerate (c :: (P ++ a :: c :: (Q ++ a :: R))) +
      codeWeight g B h.nondegenerate (c :: (P ++ a :: (Q ++ c :: a :: R))) -
      codeWeight g B h.nondegenerate (c :: (P ++ a :: (Q ++ a :: c :: R))) = 0 := by
  have p₂ : (c :: (P ++ a :: c :: (Q ++ a :: R))).Perm (c :: (P ++ c :: a :: (Q ++ a :: R))) :=
    (List.Perm.append_left P (List.Perm.swap c a _)).cons c
  have p₃ : (c :: (P ++ a :: (Q ++ c :: a :: R))).Perm (c :: (P ++ c :: a :: (Q ++ a :: R))) := by
    refine List.Perm.cons c (List.Perm.append_left P ?_)
    refine (List.Perm.cons a (List.perm_middle (l₁ := Q) (l₂ := a :: R) (a := c))).trans ?_
    exact List.Perm.swap c a _
  have p₄ : (c :: (P ++ a :: (Q ++ a :: c :: R))).Perm (c :: (P ++ c :: a :: (Q ++ a :: R))) := by
    refine List.Perm.trans ?_ p₃
    exact List.Perm.cons c (List.Perm.append_left P
      (List.Perm.cons a (List.Perm.append_left Q (List.Perm.swap c a R))))
  have code : ∀ {v : List ℕ}, v.Perm (c :: (P ++ c :: a :: (Q ++ a :: R))) →
      ChordDiagram.IsCode fun _ : Fin 1 => v := fun {v} hp =>
    isCode_const_iff.mpr fun x hx => by
      rw [hp.count_eq]
      exact h₁ x (hp.mem_iff.mp hx)
  have key := coe_universalWeightSystem_fourTerm g h a c P Q R (code (List.Perm.refl _))
    (code p₂) (code p₃) (code p₄)
  simpa only [coe_universalWeightSystem_mk] using key

/-- The four-term relation for the weights of words: the moving end point of the chord `b` is
put just before and just after each of the two end points of the chord `a`, wherever the other
end point of `b` is. -/
theorem codeWeight_fourTerm [CharZero K] (h : g.IsMetrized B) (a b : ℕ) (P Q R : List ℕ)
    (h₁ : ∀ x ∈ P ++ b :: a :: (Q ++ a :: R), (P ++ b :: a :: (Q ++ a :: R)).count x = 2) :
    codeWeight g B h.nondegenerate (P ++ b :: a :: (Q ++ a :: R)) -
      codeWeight g B h.nondegenerate (P ++ a :: b :: (Q ++ a :: R)) +
      codeWeight g B h.nondegenerate (P ++ a :: (Q ++ b :: a :: R)) -
      codeWeight g B h.nondegenerate (P ++ a :: (Q ++ a :: b :: R)) = 0 := by
  -- the four words are rearrangements of the first one
  have p₂ : (P ++ a :: b :: (Q ++ a :: R)).Perm (P ++ b :: a :: (Q ++ a :: R)) :=
    List.Perm.append_left P (List.Perm.swap b a _)
  have p₃ : (P ++ a :: (Q ++ b :: a :: R)).Perm (P ++ b :: a :: (Q ++ a :: R)) := by
    refine List.Perm.append_left P ?_
    refine (List.Perm.cons a (List.perm_middle (l₁ := Q) (l₂ := a :: R) (a := b))).trans ?_
    exact List.Perm.swap b a _
  have p₄ : (P ++ a :: (Q ++ a :: b :: R)).Perm (P ++ b :: a :: (Q ++ a :: R)) :=
    List.Perm.trans (List.Perm.append_left P
      (List.Perm.cons a (List.Perm.append_left Q (List.Perm.swap b a R)))) p₃
  have tw : ∀ {v : List ℕ}, v.Perm (P ++ b :: a :: (Q ++ a :: R)) → ∀ x ∈ v, v.count x = 2 :=
    fun {v} hp x hx => by
      rw [hp.count_eq]
      exact h₁ x (hp.mem_iff.mp hx)
  have rot : ∀ l l' : List ℕ, (∀ x ∈ l ++ l', (l ++ l').count x = 2) →
      codeWeight g B h.nondegenerate (l ++ l') = codeWeight g B h.nondegenerate (l' ++ l) :=
    fun l l' hl => (codeWeight_eq_of_isRotated g h hl List.isRotated_append).symm
  -- the chords `a` and `b` are different, and `b` has one more end point
  have hb2 := h₁ b (by simp)
  have hab : a ≠ b := by
    rintro rfl
    simp only [List.count_append, List.count_cons_self] at hb2
    omega
  simp only [List.count_append, List.count_cons_self, List.count_cons_of_ne hab] at hb2
  have hmem : b ∈ P ∨ b ∈ Q ∨ b ∈ R := by
    by_contra hcon
    simp only [not_or] at hcon
    rw [List.count_eq_zero_of_not_mem hcon.1, List.count_eq_zero_of_not_mem hcon.2.1,
      List.count_eq_zero_of_not_mem hcon.2.2] at hb2
    omega
  rcases hmem with hP | hQ | hR
  · obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem hP
    have e₁ := rot P₁ (b :: (P₂ ++ b :: a :: (Q ++ a :: R))) (by simpa using tw (List.Perm.refl _))
    have e₂ := rot P₁ (b :: (P₂ ++ a :: b :: (Q ++ a :: R))) (by simpa using tw p₂)
    have e₃ := rot P₁ (b :: (P₂ ++ a :: (Q ++ b :: a :: R))) (by simpa using tw p₃)
    have e₄ := rot P₁ (b :: (P₂ ++ a :: (Q ++ a :: b :: R))) (by simpa using tw p₄)
    have k := codeWeight_fourTerm_cons g h a b P₂ Q (R ++ P₁) (tw (by
      have hp := List.perm_append_comm (l₁ := b :: (P₂ ++ b :: a :: (Q ++ a :: R))) (l₂ := P₁)
      simp only [List.append_assoc, List.cons_append] at hp ⊢
      exact hp))
    simp only [List.append_assoc, List.cons_append] at e₁ e₂ e₃ e₄ k ⊢
    rw [e₁, e₂, e₃, e₄]
    exact k
  · obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem hQ
    have e₁ := rot (P ++ b :: a :: Q₁) (b :: (Q₂ ++ a :: R))
      (by simpa using tw (List.Perm.refl _))
    have e₂ := rot (P ++ a :: b :: Q₁) (b :: (Q₂ ++ a :: R)) (by simpa using tw p₂)
    have e₃ := rot (P ++ a :: Q₁) (b :: (Q₂ ++ b :: a :: R)) (by simpa using tw p₃)
    have e₄ := rot (P ++ a :: Q₁) (b :: (Q₂ ++ a :: b :: R)) (by simpa using tw p₄)
    have k := codeWeight_fourTerm_cons g h a b Q₂ (R ++ P) Q₁ (tw (by
      have hp := List.perm_append_comm (l₁ := b :: (Q₂ ++ b :: a :: R)) (l₂ := P ++ a :: Q₁)
      simp only [List.append_assoc, List.cons_append] at hp p₃ ⊢
      exact hp.trans p₃))
    simp only [List.append_assoc, List.cons_append] at e₁ e₂ e₃ e₄ k ⊢
    rw [e₁, e₂, e₃, e₄, ← k]
    abel
  · obtain ⟨R₁, R₂, rfl⟩ := List.append_of_mem hR
    have e₁ := rot (P ++ b :: a :: (Q ++ a :: R₁)) (b :: R₂)
      (by simpa using tw (List.Perm.refl _))
    have e₂ := rot (P ++ a :: b :: (Q ++ a :: R₁)) (b :: R₂) (by simpa using tw p₂)
    have e₃ := rot (P ++ a :: (Q ++ b :: a :: R₁)) (b :: R₂) (by simpa using tw p₃)
    have e₄ := rot (P ++ a :: (Q ++ a :: b :: R₁)) (b :: R₂) (by simpa using tw p₄)
    have k := codeWeight_fourTerm_cons g h a b (R₂ ++ P) Q R₁ (tw (by
      have hp := List.perm_append_comm (l₁ := b :: R₂) (l₂ := P ++ b :: a :: (Q ++ a :: R₁))
      simp only [List.append_assoc, List.cons_append] at hp ⊢
      exact hp))
    simp only [List.append_assoc, List.cons_append] at e₁ e₂ e₃ e₄ k ⊢
    rw [e₁, e₂, e₃, e₄]
    exact k

/-- A word with the letter `a` at the places `i < j`. -/
theorem exists_eq_append_of_getElem? {W : List ℕ} {a i j : ℕ} (hij : i < j)
    (hi : W[i]? = some a) (hj : W[j]? = some a) :
    ∃ P Q R : List ℕ, W = P ++ a :: (Q ++ a :: R) ∧ P.length = i ∧
      P.length + (1 + Q.length) = j := by
  obtain ⟨hi', hia⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', hja⟩ := List.getElem?_eq_some_iff.mp hj
  have e1 : W = W.take i ++ a :: W.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i W, List.drop_eq_getElem_cons hi', hia]
  have hd : (W.drop (i + 1))[j - i - 1]? = some a := by
    rw [List.getElem?_drop, ← hj]
    congr 1
    omega
  obtain ⟨hd', hda⟩ := List.getElem?_eq_some_iff.mp hd
  have e2 : W.drop (i + 1) = (W.drop (i + 1)).take (j - i - 1) ++
      a :: (W.drop (i + 1)).drop (j - i - 1 + 1) := by
    conv_lhs => rw [← List.take_append_drop (j - i - 1) (W.drop (i + 1)),
      List.drop_eq_getElem_cons hd', hda]
  refine ⟨W.take i, (W.drop (i + 1)).take (j - i - 1), (W.drop (i + 1)).drop (j - i - 1 + 1),
    ?_, ?_, ?_⟩
  · rw [← e2]
    exact e1
  · rw [List.length_take]
    omega
  · rw [List.length_take, List.length_take]
    omega

/-- The four-term relation for the weights of words, in terms of insertions: the moving end
point of the chord `b` is put just before and just after the places `i < j` of the chord `a`. -/
theorem codeWeight_fourTerm_insertIdx [CharZero K] (h : g.IsMetrized B) (W : List ℕ)
    (a b i j : ℕ) (hij : i < j) (hi : W[i]? = some a) (hj : W[j]? = some a)
    (h₁ : ∀ x ∈ W.insertIdx i b, (W.insertIdx i b).count x = 2) :
    codeWeight g B h.nondegenerate (W.insertIdx i b) -
      codeWeight g B h.nondegenerate (W.insertIdx (i + 1) b) +
      codeWeight g B h.nondegenerate (W.insertIdx j b) -
      codeWeight g B h.nondegenerate (W.insertIdx (j + 1) b) = 0 := by
  obtain ⟨P, Q, R, rfl, rfl, rfl⟩ := exists_eq_append_of_getElem? hij hi hj
  have e₁ : (P ++ a :: (Q ++ a :: R)).insertIdx P.length b = P ++ b :: a :: (Q ++ a :: R) := by
    have := insertIdx_append_length P (a :: (Q ++ a :: R)) 0 b
    simpa using this
  have e₂ : (P ++ a :: (Q ++ a :: R)).insertIdx (P.length + 1) b =
      P ++ a :: b :: (Q ++ a :: R) := by
    rw [insertIdx_append_length, List.insertIdx_succ_cons, List.insertIdx_zero]
  have e₃ : (P ++ a :: (Q ++ a :: R)).insertIdx (P.length + (1 + Q.length)) b =
      P ++ a :: (Q ++ b :: a :: R) := by
    rw [insertIdx_append_length, add_comm 1, List.insertIdx_succ_cons]
    have := insertIdx_append_length Q (a :: R) 0 b
    rw [add_zero, List.insertIdx_zero] at this
    rw [this]
  have e₄ : (P ++ a :: (Q ++ a :: R)).insertIdx (P.length + (1 + Q.length) + 1) b =
      P ++ a :: (Q ++ a :: b :: R) := by
    have hQ := insertIdx_append_length Q (a :: R) 1 b
    rw [List.insertIdx_succ_cons, List.insertIdx_zero] at hQ
    have hP := insertIdx_append_length P (a :: (Q ++ a :: R)) (Q.length + 1 + 1) b
    rw [List.insertIdx_succ_cons, hQ] at hP
    rw [← hP]
    congr 1
    omega
  rw [e₁] at h₁
  rw [e₁, e₂, e₃, e₄]
  exact codeWeight_fourTerm g h a b P Q R h₁

/-- **The universal weight system satisfies the four-term relations**: its alternating sum over
the four diagrams of a generator of `ChordDiagram.fourTerm` vanishes. -/
theorem coe_universalWeightSystem_fourTerm_insertAt [CharZero K] (h : g.IsMetrized B)
    (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ)
    (h₁ : ChordDiagram.IsCode (ChordDiagram.insertAt w 0 i₁ b))
    (h₂ : ChordDiagram.IsCode (ChordDiagram.insertAt w 0 (i₁ + 1) b))
    (h₃ : ChordDiagram.IsCode (ChordDiagram.insertAt w 0 i₂ b))
    (h₄ : ChordDiagram.IsCode (ChordDiagram.insertAt w 0 (i₂ + 1) b))
    (ha₁ : (w 0)[i₁]? = some a) (ha₂ : (w 0)[i₂]? = some a) (hne : i₁ ≠ i₂) :
    (universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ h₁) : UniversalEnveloping g) -
      universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ h₂) +
      universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ h₃) -
      universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ h₄) = 0 := by
  have hins : ∀ i, ChordDiagram.insertAt w 0 i b 0 = (w 0).insertIdx i b := fun i => by
    unfold ChordDiagram.insertAt
    rw [Function.update_self]
  have htw : ∀ {i}, ChordDiagram.IsCode (ChordDiagram.insertAt w 0 i b) →
      ∀ x ∈ (w 0).insertIdx i b, ((w 0).insertIdx i b).count x = 2 := fun {i} hc x hx => by
    have := hc 0 x (by rw [hins]; exact hx)
    rwa [Fin.sum_univ_one, hins] at this
  simp only [coe_universalWeightSystem_mk, hins]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact codeWeight_fourTerm_insertIdx g h (w 0) a b i₁ i₂ hlt ha₁ ha₂ (htw h₁)
  · rw [← codeWeight_fourTerm_insertIdx g h (w 0) a b i₂ i₁ hlt ha₂ ha₁ (htw h₃)]
    abel

/-- **The weight systems of a metrized Lie superalgebra are weight systems**: composed with a
linear functional on the supercentre and restricted to the chord diagrams of order `n`, the
universal weight system is an element of `ChordDiagram.weightSystem`. -/
theorem universalWeightSystem_mem_weightSystem [CharZero K] (h : g.IsMetrized B)
    (ξ : superCenter (part g) →ₗ[K] K) (n : ℕ) :
    (fun D : {D : ChordDiagram.OnCircles 1 // D.order = n} =>
      ξ (universalWeightSystem g B h D.1)) ∈ ChordDiagram.weightSystem K n := by
  refine ChordDiagram.WeightSystemSanity.mem_weightSystem_of_fourTerm_identity K n ?_
  intro w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
  obtain rfl : c₁ = 0 := Subsingleton.elim _ _
  obtain rfl : c₂ = 0 := Subsingleton.elim _ _
  have hne' : i₁ ≠ i₂ := fun e => hne (by rw [e])
  have hi₁ : i₁ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₁).1
  have hi₂ : i₂ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₂).1
  have hord : ∀ {i} (hc : ChordDiagram.IsCode (ChordDiagram.insertAt w 0 i b)),
      i ≤ (w 0).length → (ChordDiagram.OnCircles.mk _ hc).order = ((w 0).length + 1) / 2 :=
    fun {i} hc hi => by
      rw [ChordDiagram.OnCircles.order_mk, Fin.sum_univ_one]
      unfold ChordDiagram.insertAt
      rw [Function.update_self, List.length_insertIdx_of_le_length hi]
  have o₁ := hord h₁ hi₁.le
  have o₂ := hord h₂ hi₁
  have o₃ := hord h₃ hi₂.le
  have o₄ := hord h₄ hi₂
  by_cases hn : ((w 0).length + 1) / 2 = n
  · rw [ChordDiagram.WeightSystemSanity.extendByZero_of_order_eq K n _ _ (o₁.trans hn),
      ChordDiagram.WeightSystemSanity.extendByZero_of_order_eq K n _ _ (o₂.trans hn),
      ChordDiagram.WeightSystemSanity.extendByZero_of_order_eq K n _ _ (o₃.trans hn),
      ChordDiagram.WeightSystemSanity.extendByZero_of_order_eq K n _ _ (o₄.trans hn)]
    have key : universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ h₁) -
        universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ h₂) +
        universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ h₃) -
        universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ h₄) = 0 :=
      Subtype.ext (coe_universalWeightSystem_fourTerm_insertAt g h w a b i₁ i₂ h₁ h₂ h₃ h₄
        ha₁ ha₂ hne')
    show ξ _ - ξ _ + ξ _ - ξ _ = 0
    rw [← map_sub, ← map_add, ← map_sub, key, map_zero]
  · rw [ChordDiagram.WeightSystemSanity.extendByZero_of_order_ne K n _ _ (by rw [o₁]; exact hn),
      ChordDiagram.WeightSystemSanity.extendByZero_of_order_ne K n _ _ (by rw [o₂]; exact hn),
      ChordDiagram.WeightSystemSanity.extendByZero_of_order_ne K n _ _ (by rw [o₃]; exact hn),
      ChordDiagram.WeightSystemSanity.extendByZero_of_order_ne K n _ _ (by rw [o₄]; exact hn)]
    simp

end FourTermSpace

section Append

/-- The Koszul exponent of two words one after the other, when no letter of the second is smaller
than a letter of the first: the sum of the two exponents. -/
theorem koszul_append_of_le {α : Type*} [LinearOrder α] (l₁ l₂ : List (α × ZMod 2))
    (h : ∀ x ∈ l₁, ∀ y ∈ l₂, x.1 ≤ y.1) : koszul (l₁ ++ l₂) = koszul l₁ + koszul l₂ := by
  induction l₁ with
  | nil => simp [koszul]
  | cons x l ih =>
    have h0 : l₂.filter (fun y => y.1 < x.1) = [] :=
      List.filter_eq_nil_iff.mpr fun y hy => by
        simpa using h x (by simp) y hy
    rw [List.cons_append, koszul, koszul, ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx'),
      List.filter_append, h0, List.append_nil, add_assoc]

/-- The ordered product along two words without a common letter, one after the other. -/
theorem wordProd_append {α A : Type*} [DecidableEq α] [Monoid A] (x y : α → A) (u v : List α)
    (h : ∀ a ∈ u, a ∉ v) : wordProd x y (u ++ v) = wordProd x y u * wordProd x y v := by
  induction u with
  | nil => simp [wordProd]
  | cons a u ih =>
    have ha : a ∉ v := h a (by simp)
    rw [List.cons_append, wordProd, wordProd, ih fun c hc => h c (List.mem_cons_of_mem _ hc),
      mul_assoc]
    simp [ha]

end Append

section AppendSum

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] (g : LieSuperalgebraB R L)
  {J : Type*} [Fintype J] (x y : J → L) (par : J → ZMod 2)
  {α β : Type*} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]

/-- **The signed state sum is multiplicative**: the state sum of a word followed by a word in
other letters is the product of the two state sums, when every letter occurs twice. The alphabet
of the long word is the sum of the two alphabets, with the letters of the first word first. -/
theorem stateSum_append (u : List α) (v : List β) (hu : ∀ a ∈ u, u.count a = 2)
    (hv : ∀ b ∈ v, v.count b = 2) :
    stateSum g x y par
        ((u.map fun a => toLex (Sum.inl a)) ++ v.map fun b => toLex (Sum.inr b) : List (α ⊕ₗ β)) =
      stateSum g x y par u * stateSum g x y par v := by
  have hl : Function.Injective fun a : α => (toLex (Sum.inl a) : α ⊕ₗ β) := fun a a' e =>
    Sum.inl_injective (toLex.injective e)
  have hr : Function.Injective fun b : β => (toLex (Sum.inr b) : α ⊕ₗ β) := fun b b' e =>
    Sum.inr_injective (toLex.injective e)
  unfold stateSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  refine Fintype.sum_equiv ((Equiv.arrowCongr (ofLex : α ⊕ₗ β ≃ α ⊕ β) (Equiv.refl J)).trans
    (Equiv.sumArrowEquivProdArrow α β J)) _ _ fun ℓ => ?_
  have e1 : ∀ a, ((Equiv.arrowCongr (ofLex : α ⊕ₗ β ≃ α ⊕ β) (Equiv.refl J)).trans
      (Equiv.sumArrowEquivProdArrow α β J) ℓ).1 a = ℓ (toLex (Sum.inl a)) := fun a => rfl
  have e2 : ∀ b, ((Equiv.arrowCongr (ofLex : α ⊕ₗ β ≃ α ⊕ β) (Equiv.refl J)).trans
      (Equiv.sumArrowEquivProdArrow α β J) ℓ).2 b = ℓ (toLex (Sum.inr b)) := fun b => rfl
  simp only [e1, e2]
  rw [wordProd_append _ _ _ _ (by
      intro c hc hc'
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hc
      obtain ⟨b, -, hb⟩ := List.mem_map.mp hc'
      exact Sum.inr_ne_inl (toLex.injective hb)),
    @wordProd_map _ _ _ _ LinearOrder.toDecidableEq _ _ hl,
    @wordProd_map _ _ _ _ LinearOrder.toDecidableEq _ _ hr, List.map_append, List.map_map,
    List.map_map,
    koszul_append_of_le _ _ (by
      intro p hp q hq
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hq
      exact Sum.Lex.inl_le_inr a b), sign_add, smul_mul_smul_comm]
  congr 3
  · exact koszul_map_of_injective _ hl (fun a => par (ℓ (toLex (Sum.inl a)))) _ u rfl hu
  · exact koszul_map_of_injective _ hr (fun b => par (ℓ (toLex (Sum.inr b)))) _ v rfl hv

end AppendSum

section AppendWeight

/-- Counting a letter in two words with their letters renamed into disjoint parts of a common
alphabet, one after the other. -/
theorem count_append_map {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (i : α → γ) (j : β → γ) (hi : Function.Injective i) (hj : Function.Injective j)
    (hij : ∀ a b, i a ≠ j b) (u : List α) (v : List β) :
    (∀ a, (u.map i ++ v.map j).count (i a) = u.count a) ∧
      ∀ b, (u.map i ++ v.map j).count (j b) = v.count b := by
  refine ⟨fun a => ?_, fun b => ?_⟩
  · have h0 : i a ∉ v.map j := fun hc => by
      obtain ⟨b, -, hb⟩ := List.mem_map.mp hc
      exact hij a b hb.symm
    rw [List.count_append, List.count_eq_zero_of_not_mem h0, add_zero,
      List.count_map_of_injective _ _ hi]
  · have h0 : j b ∉ u.map i := fun hc => by
      obtain ⟨a, -, ha⟩ := List.mem_map.mp hc
      exact hij a b ha
    rw [List.count_append, List.count_eq_zero_of_not_mem h0, zero_add,
      List.count_map_of_injective _ _ hj]

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  (g : LieSuperalgebraB K L) {B : LinearMap.BilinForm K L}

/-- **The weight of words is multiplicative**: the weight of a word followed by a word in other
letters is the product of the two weights, when every letter occurs twice. -/
theorem codeWeight_append (h : g.IsMetrized B) (u v : List ℕ) (hu : ∀ a ∈ u, u.count a = 2)
    (hv : ∀ a ∈ v, v.count a = 2) (huv : ∀ a ∈ u, a ∉ v) :
    codeWeight g B h.nondegenerate (u ++ v) =
      codeWeight g B h.nondegenerate u * codeWeight g B h.nondegenerate v := by
  have hl : Function.Injective fun a : {n // n ∈ u} =>
      (toLex (Sum.inl a) : {n // n ∈ u} ⊕ₗ {n // n ∈ v}) := fun a a' e =>
    Sum.inl_injective (toLex.injective e)
  have hr : Function.Injective fun b : {n // n ∈ v} =>
      (toLex (Sum.inr b) : {n // n ∈ u} ⊕ₗ {n // n ∈ v}) := fun b b' e =>
    Sum.inr_injective (toLex.injective e)
  have hlr : ∀ (a : {n // n ∈ u}) (b : {n // n ∈ v}),
      (toLex (Sum.inl a) : {n // n ∈ u} ⊕ₗ {n // n ∈ v}) ≠ toLex (Sum.inr b) := fun a b e =>
    Sum.inl_ne_inr (toLex.injective e)
  have key := codeWeight_map_eq_stateSum g h (homogeneousBasis g) (homogeneousBasis_mem g)
    ((u.attach.map fun a => toLex (Sum.inl a)) ++ v.attach.map fun b => toLex (Sum.inr b) :
      List ({n // n ∈ u} ⊕ₗ {n // n ∈ v}))
    (fun c => by
      rcases c with a | b
      · refine ((@count_append_map _ _ _ LinearOrder.toDecidableEq LinearOrder.toDecidableEq
          LinearOrder.toDecidableEq _ _ hl hr hlr u.attach v.attach).1 a).trans ?_
        convert (List.count_attach (l := u) (a := a)).trans (hu a.1 a.2)
      · refine ((@count_append_map _ _ _ LinearOrder.toDecidableEq LinearOrder.toDecidableEq
          LinearOrder.toDecidableEq _ _ hl hr hlr u.attach v.attach).2 b).trans ?_
        convert (List.count_attach (l := v) (a := b)).trans (hv b.1 b.2))
    (fun c => Sum.elim Subtype.val Subtype.val (ofLex c))
    (by
      rintro (a | b) (a' | b') e
      · exact congrArg (fun t => toLex (Sum.inl t)) (Subtype.ext e)
      · exact (huv a.1 a.2 (by rw [show a.1 = b'.1 from e]; exact b'.2)).elim
      · exact (huv a'.1 a'.2 (by rw [← show b.1 = a'.1 from e]; exact b.2)).elim
      · exact congrArg (fun t => toLex (Sum.inr t)) (Subtype.ext e))
  rw [List.map_append, List.map_map, List.map_map, stateSum_append g _ _ _ u.attach v.attach
    (fun a _ => by convert (List.count_attach (l := u) (a := a)).trans (hu a.1 a.2))
    fun b _ => by convert (List.count_attach (l := v) (a := b)).trans (hv b.1 b.2)] at key
  have e1 : (List.map ((fun c => Sum.elim Subtype.val Subtype.val (ofLex c)) ∘
      fun a : {n // n ∈ u} => (toLex (Sum.inl a) : {n // n ∈ u} ⊕ₗ {n // n ∈ v})) u.attach) = u :=
    List.attach_map_subtype_val u
  have e2 : (List.map ((fun c => Sum.elim Subtype.val Subtype.val (ofLex c)) ∘
      fun b : {n // n ∈ v} => (toLex (Sum.inr b) : {n // n ∈ u} ⊕ₗ {n // n ∈ v})) v.attach) = v :=
    List.attach_map_subtype_val v
  rw [e1, e2] at key
  exact key

end AppendWeight

section Multiplicative

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  (g : LieSuperalgebraB K L) {B : LinearMap.BilinForm K L}

/-- **The universal weight system is multiplicative.** When `u`, `v` and `u ++ v` are Gauss
codes, so that `u` and `v` have no letter in common, the diagram with the code `u ++ v` is the
connected sum of the diagrams with the codes `u` and `v`, and its value is the product of their
values. -/
theorem coe_universalWeightSystem_append [CharZero K] (h : g.IsMetrized B) {u v : List ℕ}
    (hu : ChordDiagram.IsCode fun _ : Fin 1 => u) (hv : ChordDiagram.IsCode fun _ : Fin 1 => v)
    (huv : ChordDiagram.IsCode fun _ : Fin 1 => u ++ v) :
    (universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ huv) : UniversalEnveloping g) =
      universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ hu) *
        universalWeightSystem g B h (ChordDiagram.OnCircles.mk _ hv) := by
  have hcu : ∀ a ∈ u, u.count a = 2 := fun a ha => by
    have := hu 0 a ha
    rwa [Fin.sum_univ_one] at this
  have hcv : ∀ a ∈ v, v.count a = 2 := fun a ha => by
    have := hv 0 a ha
    rwa [Fin.sum_univ_one] at this
  have hdis : ∀ a ∈ u, a ∉ v := fun a ha hav => by
    have := huv 0 a (List.mem_append_left v ha)
    rw [Fin.sum_univ_one, List.count_append, hcu a ha, hcv a hav] at this
    omega
  rw [coe_universalWeightSystem_mk, coe_universalWeightSystem_mk, coe_universalWeightSystem_mk]
  exact codeWeight_append g h u v hcu hcv hdis

/-- **The universal weight system is a homomorphism of algebras**: there is a homomorphism of
algebras from the algebra of chord diagrams on the circle, `ChordDiagram.Space K 1` (the chord
diagrams modulo the four-term relations, the product being the connected sum), to `U(g)` that
takes the class of every chord diagram to the value of the universal weight system, and all its
values lie in the supercentre. -/
theorem exists_algHom_universalWeightSystem [CharZero K] (h : g.IsMetrized B) :
    ∃ Φ : ChordDiagram.Space K 1 →ₐ[K] UniversalEnveloping g,
      (∀ D : ChordDiagram.OnCircles 1,
        Φ (ChordDiagram.Space.of K D) = universalWeightSystem g B h D) ∧
      ∀ a, Φ a ∈ superCenter (part g) := by
  have h4 : ChordDiagram.fourTerm K 1 ≤ LinearMap.ker (Finsupp.linearCombination K
      fun D => (universalWeightSystem g B h D : UniversalEnveloping g)) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    obtain rfl : c₁ = 0 := Subsingleton.elim _ _
    obtain rfl : c₂ = 0 := Subsingleton.elim _ _
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
    exact coe_universalWeightSystem_fourTerm_insertAt g h w a b i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂
      fun e => hne (by rw [e])
  let Φ : ChordDiagram.Space K 1 →ₗ[K] UniversalEnveloping g :=
    (ChordDiagram.fourTerm K 1).liftQ _ h4
  have hΦ : ∀ D, Φ (ChordDiagram.Space.of K D) = universalWeightSystem g B h D := fun D => by
    show Finsupp.linearCombination K _ (Finsupp.single D 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have hmul₁ : ∀ A : ChordDiagram.OnCircles 1,
      Φ ∘ₗ LinearMap.mul K (ChordDiagram.Space K 1) (ChordDiagram.Space.of K A) =
        LinearMap.mul K (UniversalEnveloping g) (Φ (ChordDiagram.Space.of K A)) ∘ₗ Φ := fun A => by
    refine ChordDiagram.Space.hom_ext fun D => ?_
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hc : ∀ {w' : Fin 1 → List ℕ}, ChordDiagram.IsCode w' →
        ∀ a ∈ w' 0, (w' 0).count a = 2 := fun hw' a ha => by
      have := hw' 0 a ha
      rwa [Fin.sum_univ_one] at this
    have hs : ChordDiagram.sumWords 0 u w 0 =
        (u 0).map (fun a => 2 * a + 1) ++ (w 0).map fun a => 2 * a := by
      unfold ChordDiagram.sumWords ChordDiagram.spliceWords
      rw [ChordDiagram.prependAt_self]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mul_apply', LinearMap.mul_apply',
      ChordDiagram.Space.mul_eq_connectedSum, ChordDiagram.Space.connectedSum_of_mk_eq_of, hΦ,
      hΦ, hΦ, coe_universalWeightSystem_mk, coe_universalWeightSystem_mk,
      coe_universalWeightSystem_mk, hs, codeWeight_append g h _ _
        (fun a ha => by
          obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ha
          rw [List.count_map_of_injective _ _ ChordDiagram.injective_two_mul_add_one]
          exact hc hu c hc')
        (fun a ha => by
          obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ha
          rw [List.count_map_of_injective _ _ ChordDiagram.injective_two_mul]
          exact hc hw c hc')
        (fun a ha ha' => by
          obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
          obtain ⟨d, -, hd⟩ := List.mem_map.mp ha'
          exact ChordDiagram.two_mul_add_one_ne_two_mul c d hd.symm),
      codeWeight_map g h _ (hc hu) _ fun a _ b _ e => ChordDiagram.injective_two_mul_add_one e,
      codeWeight_map g h _ (hc hw) _ fun a _ b _ e => ChordDiagram.injective_two_mul e]
  have hmul : ∀ a b, Φ (a * b) = Φ a * Φ b := fun a b => by
    have h2 : Φ ∘ₗ (LinearMap.mul K (ChordDiagram.Space K 1)).flip b =
        (LinearMap.mul K (UniversalEnveloping g)).flip (Φ b) ∘ₗ Φ :=
      ChordDiagram.Space.hom_ext fun A => LinearMap.congr_fun (hmul₁ A) b
    exact LinearMap.congr_fun h2 a
  have hone : Φ 1 = 1 := by
    rw [ChordDiagram.Space.one_eq_of, hΦ]
    exact coe_universalWeightSystem_empty g h
  have hcen : (superCenter (part g)).mkQ ∘ₗ Φ = 0 :=
    ChordDiagram.Space.hom_ext fun D => by
      rw [LinearMap.comp_apply, hΦ, LinearMap.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact (universalWeightSystem g B h D).2
  exact ⟨AlgHom.ofLinearMap Φ hone hmul, hΦ, fun a =>
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun hcen a)⟩

end Multiplicative

open LieSuperalgebraB.Witness

section Orthonormal

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- The dual basis is determined by its pairings with the basis: a family `v` with
`B (v i) (b j) = 1` for `i = j` and `0` otherwise is the dual basis of `b`. -/
theorem dualBasis_eq_of_apply {B : LinearMap.BilinForm K L} (hB : B.Nondegenerate)
    (b : Module.Basis I K L) (v : I → L) (hv : ∀ i j, B (v i) (b j) = if i = j then 1 else 0)
    (i : I) : B.dualBasis hB b i = v i := by
  rw [← sub_eq_zero]
  refine hB.1 _ fun y => ?_
  have hlin : B (B.dualBasis hB b i - v i) = 0 := by
    refine b.ext fun j => ?_
    rw [map_sub, LinearMap.sub_apply, LinearMap.BilinForm.apply_dualBasis_left, hv i j,
      LinearMap.zero_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  rw [hlin, LinearMap.zero_apply]

/-- An orthonormal basis is its own dual basis. -/
theorem dualBasis_eq_self {B : LinearMap.BilinForm K L} (hB : B.Nondegenerate)
    (b : Module.Basis I K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) :
    B.dualBasis hB b = b :=
  Module.Basis.eq_of_apply_eq fun i => dualBasis_eq_of_apply hB b b hb i

variable (g : LieSuperalgebraB K L) {B : LinearMap.BilinForm K L}

/-- An odd vector is isotropic for the form of a metrized Lie superalgebra. -/
theorem apply_self_eq_zero_of_mem_part_one [CharZero K] (h : g.IsMetrized B) {x : L}
    (hx : x ∈ g.part 1) : B x x = 0 := by
  have hs := h.supersymmetric 1 1 x x hx hx
  simp only [ZMod.val_one, mul_one, pow_one, neg_one_mul] at hs
  have h2 : (2 : K) * B x x = 0 := by linear_combination hs
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

omit [Fintype I] in
/-- A homogeneous orthonormal basis of a metrized Lie superalgebra has no odd vector. -/
theorem eq_zero_of_orthonormal [CharZero K] (h : g.IsMetrized B) (b : Module.Basis I K L)
    {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i))
    (ho : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (i : I) : par i = 0 := by
  rcases zmod_two_cases (par i) with h0 | h1
  · exact h0
  · have hi := hb i
    rw [h1] at hi
    have := apply_self_eq_zero_of_mem_part_one g h hi
    rw [ho i i, if_pos rfl] at this
    exact absurd this one_ne_zero

omit [Fintype I] in
/-- A metrized Lie superalgebra with a homogeneous orthonormal basis has no odd part: it is a
Lie algebra. -/
theorem part_one_eq_bot_of_orthonormal [CharZero K] (h : g.IsMetrized B) (b : Module.Basis I K L)
    {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i))
    (ho : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) : g.part 1 = ⊥ := by
  have htop : g.part 0 = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have := hb i
    rwa [eq_zero_of_orthonormal g h b hb ho i] at this
  have := g.isCompl.inf_eq_bot
  rwa [htop, top_inf_eq] at this

/-- Orthonormal bases. A metrized Lie superalgebra with a homogeneous orthonormal basis `e` has
no odd part, since the form is supersymmetric, and its universal weight system takes the diagram
with two chords that cross to the sum of the products `e i * e j * e i * e j`. -/
theorem coe_universalWeightSystem_cross_of_orthonormal [FiniteDimensional K L] [CharZero K]
    (h : g.IsMetrized B)
    (b : Module.Basis I K L) {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i))
    (ho : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) :
    g.part 1 = ⊥ ∧
      (universalWeightSystem g B h
          (ChordDiagram.OnCircles.mk (fun _ => [0, 1, 0, 1]) (by decide)) :
          UniversalEnveloping g) =
        ∑ i, ∑ j, ι g (b i) * ι g (b j) * ι g (b i) * ι g (b j) := by
  refine ⟨part_one_eq_bot_of_orthonormal g h b hb ho, ?_⟩
  rw [coe_universalWeightSystem_cross g h b hb, dualBasis_eq_self h.nondegenerate b ho]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [eq_zero_of_orthonormal g h b hb ho i, zero_mul, sign_zero, one_smul]

end Orthonormal

/-- The standard basis of the rotation algebra is orthonormal for the dot product. -/
theorem dotForm_basisFun (i j : Fin 3) :
    dotForm (Pi.basisFun ℚ (Fin 3) i) (Pi.basisFun ℚ (Fin 3) j) = if i = j then 1 else 0 := by
  rw [dotForm_apply, Pi.basisFun_apply, Pi.basisFun_apply, single_one_dotProduct,
    Pi.single_apply]

/-- In the enveloping algebra of the rotation algebra the images of two vectors commute up to the
image of their cross product. -/
theorem rotation_ι_mul_ι (x y : Fin 3 → ℚ) :
    ι rotation x * ι rotation y = ι rotation y * ι rotation x + ι rotation (crossProduct x y) := by
  have h := ι_mul_ι (g := rotation) (mem_evenPart_zero x) (mem_evenPart_zero y)
  rw [rotation_bracket] at h
  simpa using h

/-- A Lie superalgebra on `ℚ³` without odd part whose bracket is the cross product is the rotation
algebra. -/
theorem eq_rotation {g : LieSuperalgebraB ℚ (Fin 3 → ℚ)} (hg : g.part 1 = ⊥)
    (hbr : ∀ x y, g.bracket x y = crossProduct x y) : g = rotation := by
  have hp : g.part = rotation.part := by
    funext i
    rcases zmod_two_cases i with rfl | rfl
    · have h0 := g.isCompl.sup_eq_top
      rw [hg, sup_bot_eq] at h0
      rw [h0]
      exact evenPart_zero.symm
    · rw [hg]
      exact evenPart_one.symm
  have hb : g.bracket = rotation.bracket := LinearMap.ext₂ hbr
  obtain ⟨p, c, b, m, s, j⟩ := g
  simp only at hp hb
  subst hp hb
  rfl

/-- The coordinate vectors of `ℚ³`. -/
theorem single_eq (a : ℚ) :
    Pi.single (0 : Fin 3) a = ![a, 0, 0] ∧ Pi.single (1 : Fin 3) a = ![0, a, 0] ∧
      Pi.single (2 : Fin 3) a = ![0, 0, a] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;> simp

/-- The adjoint representation of the rotation algebra sends the Casimir element to `-2`. -/
theorem rotationAd_casimir :
    rotationAd (ι rotation ![1, 0, 0] * ι rotation ![1, 0, 0] +
      ι rotation ![0, 1, 0] * ι rotation ![0, 1, 0] +
      ι rotation ![0, 0, 1] * ι rotation ![0, 0, 1]) = -2 := by
  simp only [map_add, map_mul, rotationAd_ι]
  refine LinearMap.ext fun v => ?_
  ext k
  fin_cases k <;> simp [cross_apply] <;> ring

/-- Example. The universal weight system of the rotation algebra `so(3)`, that is `ℚ³` with the
cross product and the dot product, at the chord diagram with one chord: the Casimir element
`c = e₀ ^ 2 + e₁ ^ 2 + e₂ ^ 2`. -/
theorem so3_coe_universalWeightSystem_chord (g : LieSuperalgebraB ℚ (Fin 3 → ℚ))
    (B : LinearMap.BilinForm ℚ (Fin 3 → ℚ)) (h : g.IsMetrized B) (hg : g.part 1 = ⊥)
    (hbr : ∀ x y, g.bracket x y = crossProduct x y) (hB : ∀ x y, B x y = x ⬝ᵥ y) :
    (universalWeightSystem g B h (ChordDiagram.OnCircles.mk (fun _ => [0, 0]) (by decide)) :
        UniversalEnveloping g) = ∑ i : Fin 3, ι g (Pi.single i 1) * ι g (Pi.single i 1) := by
  obtain rfl := eq_rotation hg hbr
  obtain rfl : B = dotForm := LinearMap.ext₂ hB
  rw [coe_universalWeightSystem_chord rotation h (Pi.basisFun ℚ (Fin 3))
    (par := fun _ => 0) fun i => mem_evenPart_zero _,
    dualBasis_eq_self _ _ dotForm_basisFun]
  simp only [Pi.basisFun_apply]

/-- Example. The universal weight system of the rotation algebra at the chord diagram with two
chords that cross is `c ^ 2 + c`, where `c` is its value at the diagram with one chord, the
Casimir element: the value of the classical weight system of `so(3)`. -/
theorem so3_coe_universalWeightSystem_cross (g : LieSuperalgebraB ℚ (Fin 3 → ℚ))
    (B : LinearMap.BilinForm ℚ (Fin 3 → ℚ)) (h : g.IsMetrized B) (hg : g.part 1 = ⊥)
    (hbr : ∀ x y, g.bracket x y = crossProduct x y) (hB : ∀ x y, B x y = x ⬝ᵥ y) :
    (universalWeightSystem g B h (ChordDiagram.OnCircles.mk (fun _ => [0, 1, 0, 1]) (by decide)) :
        UniversalEnveloping g) =
      universalWeightSystem g B h (ChordDiagram.OnCircles.mk (fun _ => [0, 0]) (by decide)) *
        universalWeightSystem g B h (ChordDiagram.OnCircles.mk (fun _ => [0, 0]) (by decide)) +
      universalWeightSystem g B h (ChordDiagram.OnCircles.mk (fun _ => [0, 0]) (by decide)) := by
  rw [so3_coe_universalWeightSystem_chord g B h hg hbr hB]
  obtain rfl := eq_rotation hg hbr
  obtain rfl : B = dotForm := LinearMap.ext₂ hB
  rw [coe_universalWeightSystem_cross rotation h (Pi.basisFun ℚ (Fin 3))
    (par := fun _ => 0) fun i => mem_evenPart_zero _,
    dualBasis_eq_self _ _ dotForm_basisFun]
  obtain ⟨e0, e1, e2⟩ := single_eq 1
  simp only [Fin.sum_univ_three, Pi.basisFun_apply, e0, e1, e2, mul_zero, sign_zero, one_smul]
  have r1 := rotation_ι_mul_ι ![1, 0, 0] ![0, 1, 0]
  have r2 := rotation_ι_mul_ι ![0, 1, 0] ![0, 0, 1]
  have r3 := rotation_ι_mul_ι ![0, 0, 1] ![1, 0, 0]
  have c1 : crossProduct ![(1 : ℚ), 0, 0] ![0, 1, 0] = ![0, 0, 1] := by simp [cross_apply]
  have c2 : crossProduct ![(0 : ℚ), 1, 0] ![0, 0, 1] = ![1, 0, 0] := by simp [cross_apply]
  have c3 : crossProduct ![(0 : ℚ), 0, 1] ![1, 0, 0] = ![0, 1, 0] := by simp [cross_apply]
  rw [c1] at r1
  rw [c2] at r2
  rw [c3] at r3
  generalize ι rotation ![1, 0, 0] = a at *
  generalize ι rotation ![0, 1, 0] = b at *
  generalize ι rotation ![0, 0, 1] = c at *
  have hr1 : a * b - b * a - c = 0 := by rw [r1]; abel
  have hr2 : b * c - c * b - a = 0 := by rw [r2]; abel
  have hr3 : c * a - a * c - b = 0 := by rw [r3]; abel
  have key : a * a * a * a + a * b * a * b + a * c * a * c + (b * a * b * a + b * b * b * b +
        b * c * b * c) + (c * a * c * a + c * b * c * b + c * c * c * c) -
      ((a * a + b * b + c * c) * (a * a + b * b + c * c) + (a * a + b * b + c * c)) =
      -(a * (a * b - b * a - c) * b) + a * (c * a - a * c - b) * c + b * (a * b - b * a - c) * a -
        b * (b * c - c * b - a) * c - c * (c * a - a * c - b) * a + c * (b * c - c * b - a) * b +
        a * (b * c - c * b - a) + b * (c * a - a * c - b) + c * (a * b - b * a - c) := by
    noncomm_ring
  rw [hr1, hr2, hr3] at key
  simp only [mul_zero, zero_mul, neg_zero, add_zero, sub_zero] at key
  exact sub_eq_zero.mp key

/-- Example. The universal weight system of the rotation algebra takes different values at the
two chord diagrams with two chords: it does not only count the chords. -/
theorem so3_universalWeightSystem_cross_ne_parallel (g : LieSuperalgebraB ℚ (Fin 3 → ℚ))
    (B : LinearMap.BilinForm ℚ (Fin 3 → ℚ)) (h : g.IsMetrized B) (hg : g.part 1 = ⊥)
    (hbr : ∀ x y, g.bracket x y = crossProduct x y) (hB : ∀ x y, B x y = x ⬝ᵥ y) :
    universalWeightSystem g B h (ChordDiagram.OnCircles.mk (fun _ => [0, 1, 0, 1]) (by decide)) ≠
      universalWeightSystem g B h
        (ChordDiagram.OnCircles.mk (fun _ => [0, 0, 1, 1]) (by decide)) := by
  intro e
  have hcross := so3_coe_universalWeightSystem_cross g B h hg hbr hB
  have hchord := so3_coe_universalWeightSystem_chord g B h hg hbr hB
  obtain rfl := eq_rotation hg hbr
  obtain rfl : B = dotForm := LinearMap.ext₂ hB
  have e' := congrArg (fun z : superCenter (part rotation) =>
    rotationAd (z : UniversalEnveloping rotation)) e
  obtain ⟨e0, e1, e2⟩ := single_eq 1
  rw [hcross, hchord,
    coe_universalWeightSystem_parallel rotation h (Pi.basisFun ℚ (Fin 3))
      (par := fun _ => 0) fun i => mem_evenPart_zero _,
    dualBasis_eq_self _ _ dotForm_basisFun] at e'
  simp only [Fin.sum_univ_three, Pi.basisFun_apply, e0, e1, e2] at e'
  rw [map_add, map_mul, rotationAd_casimir] at e'
  have e3 := congrFun (LinearMap.congr_fun e' ![1, 0, 0]) 0
  norm_num at e3

/-- Example. There is a metrized Lie algebra on `ℚ³` whose bracket is the cross product and whose
form is the dot product, the rotation algebra `so(3)`, and its universal weight system takes
different values at the two chord diagrams with two chords. -/
theorem exists_so3_universalWeightSystem_cross_ne_parallel :
    ∃ (g : LieSuperalgebraB ℚ (Fin 3 → ℚ)) (B : LinearMap.BilinForm ℚ (Fin 3 → ℚ))
      (h : g.IsMetrized B), g.part 1 = ⊥ ∧ (∀ x y, g.bracket x y = crossProduct x y) ∧
      (∀ x y, B x y = x ⬝ᵥ y) ∧
      universalWeightSystem g B h (ChordDiagram.OnCircles.mk (fun _ => [0, 1, 0, 1]) (by decide)) ≠
        universalWeightSystem g B h
          (ChordDiagram.OnCircles.mk (fun _ => [0, 0, 1, 1]) (by decide)) :=
  ⟨rotation, dotForm, LieSuperalgebraB.MetrizedSanity.rotation_isMetrized_dotForm, evenPart_one,
    rotation_bracket, dotForm_apply,
    so3_universalWeightSystem_cross_ne_parallel _ _ _ evenPart_one rotation_bracket dotForm_apply⟩

section Gl11

open LieSuperalgebraB.Sanity LieSuperalgebraB.FormSanity LieSuperalgebraB.Witness Matrix

/-- In `U(gl(1|1))` the images of `G` and of the identity matrix `H` commute. -/
theorem gl11_ι_mul_comm_H (x : Matrix (Fin 2) (Fin 2) ℚ) :
    ι gl11 x * ι gl11 H = ι gl11 H * ι gl11 x := by
  have hom : ∀ (i : ZMod 2) (y : Matrix (Fin 2) (Fin 2) ℚ), y ∈ gl11.part i →
      ι gl11 y * ι gl11 H = ι gl11 H * ι gl11 y := by
    intro i y hy
    have h := ι_mul_ι (g := gl11) hy H_mem_even
    have hb : gl11.bracket y H = 0 := by
      rw [gl11_bracket_of_mem hy H_mem_even]
      have hH : H = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [H]
      simp [hH]
    rw [hb, map_zero, add_zero] at h
    simpa using h
  obtain ⟨a, ha, c, hc, rfl⟩ := exists_add_of_mem (g := gl11) x
  rw [map_add, add_mul, mul_add, hom 0 a ha, hom 1 c hc]

/-- The image `h` of the identity matrix is supercentral in `U(gl(1|1))`. -/
theorem gl11_ι_H_mem_superCenter : ι gl11 H ∈ superCenter (part gl11) :=
  mem_superCenter_of_mem_zero (ι_mem_part H_mem_even)
    (commute_of_commute_ι fun _ x _ => gl11_ι_mul_comm_H x)

/-- The image of `G` is not supercentral in `U(gl(1|1))`: it does not commute with the image of
`Q₊`. -/
theorem gl11_ι_G_notMem_superCenter : ι gl11 G ∉ superCenter (part gl11) := by
  intro hG
  have hc := mul_comm_of_mem_superCenter (ι_mem_part G_mem_even) hG (ι gl11 Qp)
  have h := ι_mul_ι (g := gl11) G_mem_even Qp_mem_odd
  rw [gl11_bracket_G_Qp, hc] at h
  have h0 : ι gl11 Qp = 0 := by simpa using h
  have hf := congrArg (lift (g := gl11) LinearMap.id fun i j x y hx hy => by
    simp only [LinearMap.id_apply]
    rw [gl11_bracket_of_mem hx hy]
    abel) h0
  rw [lift_ι, map_zero, LinearMap.id_apply] at hf
  have := congrFun (congrFun hf 1) 0
  simp [Qp] at this

/-- The matrix units are homogeneous in `gl(1|1)`: the unit at `(i, j)` has the degree of `i` plus
that of `j`. -/
theorem gl11_stdBasis_mem (p : Fin 2 × Fin 2) :
    Matrix.stdBasis ℚ (Fin 2) (Fin 2) p ∈ gl11.part (deg11 p.1 + deg11 p.2) := by
  obtain ⟨i, j⟩ := p
  rw [Matrix.stdBasis_eq_single]
  intro a c hac
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases c <;> simp_all [deg11]

/-- The dual basis of the matrix units of `gl(1|1)` for the supertrace form: the dual of the unit
at `(i, j)` is the unit at `(j, i)`, with the sign `-1` when `j` is the odd place. -/
theorem gl11_dualBasis_stdBasis (p : Fin 2 × Fin 2) :
    strForm.dualBasis LieSuperalgebraB.MetrizedSanity.gl11_isMetrized_strForm.nondegenerate
        (Matrix.stdBasis ℚ (Fin 2) (Fin 2)) p =
      (-1 : ℚ) ^ (deg11 p.2).val • Matrix.single p.2 p.1 1 :=
  dualBasis_eq_of_apply _ _
    (fun p : Fin 2 × Fin 2 => (-1 : ℚ) ^ (deg11 p.2).val • Matrix.single p.2 p.1 (1 : ℚ))
    (fun p q => by
      obtain ⟨i, j⟩ := p
      obtain ⟨k, l⟩ := q
      rw [Matrix.stdBasis_eq_single, strForm_apply]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [deg11, ZMod.val_one, Matrix.single]) p

/-- The four matrix units of `gl(1|1)` in terms of `h`, `G`, `Q₊` and `Q₋`. -/
theorem gl11_single_eq :
    Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) = H - G ∧
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) = Qm ∧
      Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ) = Qp ∧
      Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ) = G := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [H, G, Qp, Qm, Matrix.single]

/-- Example. The universal weight system of `gl(1|1)` with the form `⟨x, y⟩ = sTr (x y)`, at the
chord diagram with one chord: the quadratic Casimir element
`c = h² - 2 h G + Q₊ Q₋ - Q₋ Q₊`, with `h` the image of the identity matrix. -/
theorem gl11_coe_universalWeightSystem_chord :
    (universalWeightSystem gl11 strForm LieSuperalgebraB.MetrizedSanity.gl11_isMetrized_strForm
        (ChordDiagram.OnCircles.mk (fun _ => [0, 0]) (by decide)) : UniversalEnveloping gl11) =
      ι gl11 H * ι gl11 H - (2 : ℚ) • (ι gl11 H * ι gl11 G) + ι gl11 Qp * ι gl11 Qm -
        ι gl11 Qm * ι gl11 Qp := by
  have hM := LieSuperalgebraB.MetrizedSanity.gl11_isMetrized_strForm
  rw [coe_universalWeightSystem_chord gl11 hM (Matrix.stdBasis ℚ (Fin 2) (Fin 2))
    gl11_stdBasis_mem]
  simp only [gl11_dualBasis_stdBasis, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.stdBasis_eq_single]
  obtain ⟨e00, e01, e10, e11⟩ := gl11_single_eq
  have d0 : (deg11 0).val = 0 := rfl
  have d1 : (deg11 1).val = 1 := rfl
  rw [e00, e01, e10, e11, d0, d1]
  have hGH := gl11_ι_mul_comm_H G
  simp only [map_sub, pow_zero, pow_one, one_smul, neg_smul, map_neg]
  generalize ι gl11 H = h at *
  generalize ι gl11 G = γ at *
  generalize ι gl11 Qp = p at *
  generalize ι gl11 Qm = m at *
  rw [two_smul]
  have : (h - γ) * (h - γ) = h * h - h * γ - h * γ + γ * γ := by
    rw [sub_mul, mul_sub, mul_sub, hGH]
    abel
  rw [this]
  simp only [mul_neg]
  abel

/-- The relations between the images of `h`, `G`, `Q₊` and `Q₋` in `U(gl(1|1))`, each written as
an expression that vanishes: `h` commutes with the other three, `[G, Q₊] = Q₊`, `[G, Q₋] = -Q₋`,
`Q₋ Q₊ + Q₊ Q₋ = h` and the squares of `Q₊` and `Q₋` vanish. -/
theorem gl11_ι_relations :
    (ι gl11 G * ι gl11 H - ι gl11 H * ι gl11 G = 0 ∧
      ι gl11 Qp * ι gl11 H - ι gl11 H * ι gl11 Qp = 0 ∧
      ι gl11 Qm * ι gl11 H - ι gl11 H * ι gl11 Qm = 0) ∧
    (ι gl11 G * ι gl11 Qp - ι gl11 Qp * ι gl11 G - ι gl11 Qp = 0 ∧
      ι gl11 G * ι gl11 Qm - ι gl11 Qm * ι gl11 G + ι gl11 Qm = 0) ∧
    ι gl11 Qm * ι gl11 Qp + ι gl11 Qp * ι gl11 Qm - ι gl11 H = 0 ∧
    ι gl11 Qp * ι gl11 Qp = 0 ∧ ι gl11 Qm * ι gl11 Qm = 0 := by
  have r4 := ι_mul_ι (g := gl11) G_mem_even Qp_mem_odd
  have r5 := ι_mul_ι (g := gl11) G_mem_even Qm_mem_odd
  have r6 := ι_mul_ι (g := gl11) Qm_mem_odd Qp_mem_odd
  have r7 := ι_mul_ι (g := gl11) Qp_mem_odd Qp_mem_odd
  have r8 := ι_mul_ι (g := gl11) Qm_mem_odd Qm_mem_odd
  have hmm : gl11.bracket Qm Qm = 0 := by
    rw [gl11_bracket_of_mem Qm_mem_odd Qm_mem_odd]
    have : Qm * Qm = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Qm]
    simp [this]
  rw [gl11_bracket_G_Qp] at r4
  rw [gl11_bracket_G_Qm] at r5
  rw [gl11_bracket_Qm_Qp] at r6
  rw [gl11_bracket_Qp_Qp] at r7
  rw [hmm] at r8
  simp only [ZMod.val_zero, ZMod.val_one, mul_one, pow_zero, pow_one, one_smul, neg_smul,
    map_neg, map_zero, add_zero] at r4 r5 r6 r7 r8
  refine ⟨⟨sub_eq_zero.mpr (gl11_ι_mul_comm_H G), sub_eq_zero.mpr (gl11_ι_mul_comm_H Qp),
    sub_eq_zero.mpr (gl11_ι_mul_comm_H Qm)⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [r4]
    abel
  · rw [r5]
    abel
  · rw [r6]
    abel
  · have h2 : (2 : ℚ) • (ι gl11 Qp * ι gl11 Qp) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [r7]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · have h2 : (2 : ℚ) • (ι gl11 Qm * ι gl11 Qm) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [r8]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Example. For `gl(1|1)` with the supertrace form the universal weight system takes the
diagram with two chords that cross to `c² + h²`, where `c` is its value at the diagram with one
chord, the Casimir element, and `h` is the image of the identity matrix. This is the recursion of
Figueroa-O'Farrill, Kimura and Vaintrob for a chord that meets one other chord. -/
theorem gl11_coe_universalWeightSystem_cross :
    (universalWeightSystem gl11 strForm LieSuperalgebraB.MetrizedSanity.gl11_isMetrized_strForm
        (ChordDiagram.OnCircles.mk (fun _ => [0, 1, 0, 1]) (by decide)) :
        UniversalEnveloping gl11) =
      universalWeightSystem gl11 strForm LieSuperalgebraB.MetrizedSanity.gl11_isMetrized_strForm
          (ChordDiagram.OnCircles.mk (fun _ => [0, 0]) (by decide)) *
        universalWeightSystem gl11 strForm LieSuperalgebraB.MetrizedSanity.gl11_isMetrized_strForm
          (ChordDiagram.OnCircles.mk (fun _ => [0, 0]) (by decide)) +
      ι gl11 H * ι gl11 H := by
  have hM := LieSuperalgebraB.MetrizedSanity.gl11_isMetrized_strForm
  rw [gl11_coe_universalWeightSystem_chord,
    coe_universalWeightSystem_cross gl11 hM (Matrix.stdBasis ℚ (Fin 2) (Fin 2)) gl11_stdBasis_mem]
  simp only [gl11_dualBasis_stdBasis, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.stdBasis_eq_single]
  obtain ⟨e00, e01, e10, e11⟩ := gl11_single_eq
  have d0 : deg11 0 = 0 := rfl
  have d1 : deg11 1 = 1 := rfl
  have d2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [e00, e01, e10, e11, d0, d1]
  simp only [map_sub, pow_zero, pow_one, one_smul, neg_smul, map_neg, ZMod.val_zero, ZMod.val_one,
    add_zero, zero_add, mul_zero, mul_one, sign_zero, sign_one, d2, two_smul]
  obtain ⟨⟨r1, r2, r3⟩, ⟨r4, r5⟩, r6, r7, r8⟩ := gl11_ι_relations
  generalize ι gl11 H = h at *
  generalize ι gl11 G = γ at *
  generalize ι gl11 Qp = p at *
  generalize ι gl11 Qm = m at *
  have hcert :
      (γ * h - h * γ) * γ * h + (γ * h - h * γ) * h * γ - (γ * h - h * γ) * h * h +
        γ * (γ * h - h * γ) * h + h * (γ * h - h * γ) - h * (γ * h - h * γ) * γ +
        2 * (h * γ * (γ * h - h * γ)) - h * h * (γ * h - h * γ) + m * (γ * h - h * γ) * p -
        p * (γ * h - h * γ) * m - 2 * (p * m * (γ * h - h * γ)) + (γ * m - m * γ + m) * h * p -
        2 * (h * (γ * m - m * γ + m) * p) - p * (γ * m - m * γ + m) * h -
        (γ * p - p * γ - p) * h * m + 2 * (h * (γ * p - p * γ - p) * m) +
        m * (γ * p - p * γ - p) * h + (m * h - h * m) * γ * p - (m * h - h * m) * p +
        (m * h - h * m) * p * γ - (m * h - h * m) * p * h - h * (m * h - h * m) * p +
        2 * (p * (m * h - h * m) * γ) - 2 * (p * (m * h - h * m) * h) - (m * m) * p * p +
        3 * (p * (m * m) * p) + (m * p + p * m - h) * γ * h + (m * p + p * m - h) * h -
        2 * ((m * p + p * m - h) * h * γ) + (m * p + p * m - h) * h * h -
        (m * p + p * m - h) * m * p + 2 * ((m * p + p * m - h) * p * m) +
        h * (m * p + p * m - h) * γ - h * (m * p + p * m - h) * h -
        3 * (p * (m * p + p * m - h) * m) - (p * h - h * p) * γ * m - 4 * ((p * h - h * p) * m) +
        (p * h - h * p) * m * γ - (p * h - h * p) * m * h + h * (p * h - h * p) * m +
        2 * ((p * p) * m * m) = 0 := by
    rw [r1, r2, r3, r4, r5, r6, r7, r8]
    simp only [mul_zero, zero_mul, add_zero, sub_zero]
  refine sub_eq_zero.mp (Eq.trans ?_ hcert)
  noncomm_ring

/-- The pair `(g, B)` is `gl(1|1)` with its supertrace form: the `2 × 2` matrices, even when
diagonal and odd when off the diagonal, the bracket of homogeneous matrices being the
supercommutator `x y - (-1)^(i j) y x`, with the form `B x y = str (x y)`, the supertrace of the
product. -/
def IsGl11 (g : LieSuperalgebraB ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (B : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ)) : Prop :=
  (∀ x, x ∈ g.part 0 ↔ x 0 1 = 0 ∧ x 1 0 = 0) ∧ (∀ x, x ∈ g.part 1 ↔ x 0 0 = 0 ∧ x 1 1 = 0) ∧
    (∀ (i j : ZMod 2) (x y : Matrix (Fin 2) (Fin 2) ℚ), x ∈ g.part i → y ∈ g.part j →
      g.bracket x y = x * y - (-1 : ℚ) ^ (i.val * j.val) • (y * x)) ∧
    ∀ x y, B x y = (x * y) 0 0 - (x * y) 1 1

/-- **An example with odd elements**: `gl(1|1)` with its supertrace form is a metrized Lie
superalgebra, and its universal weight system takes the diagram with one chord to the Casimir
element `h * h - 2 • (h * G) + Q₊ * Q₋ - Q₋ * Q₊`, where `h` is the image of the unit matrix, `G`
that of the matrix unit at the odd place and `Q₊`, `Q₋` those of the two odd matrix units. The
two odd terms come with opposite signs. -/
theorem exists_gl11_coe_universalWeightSystem_chord :
    ∃ (g : LieSuperalgebraB ℚ (Matrix (Fin 2) (Fin 2) ℚ))
      (B : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (h : g.IsMetrized B), IsGl11 g B ∧
      (universalWeightSystem g B h (ChordDiagram.OnCircles.mk (fun _ => [0, 0]) (by decide)) :
          UniversalEnveloping g) =
        ι g 1 * ι g 1 - (2 : ℚ) • (ι g 1 * ι g G) + ι g Qp * ι g Qm - ι g Qm * ι g Qp := by
  refine ⟨gl11, strForm, LieSuperalgebraB.MetrizedSanity.gl11_isMetrized_strForm,
    ⟨mem_gl11_part_zero, mem_gl11_part_one, fun i j x y hx hy => gl11_bracket_of_mem hx hy,
      fun x y => ?_⟩, ?_⟩
  · rw [strForm_apply]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · have hH : (1 : Matrix (Fin 2) (Fin 2) ℚ) = H := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [H]
    rw [hH]
    exact gl11_coe_universalWeightSystem_chord

end Gl11

end WeightSystemSanity

end LieSuper
