import Canon.LieSuper.ClosedUniversalWeightSystem
import Canon.Lemmas.LieSuper.ClosedChord
import Canon.Lemmas.LieSuper.RotationTripod
import Canon.Lemmas.Jacobi.TwoChords
import Canon.LieSuper.WeightSystem.Sanity

/-!
# Tests of the universal weight system of a metrized Lie superalgebra on closed diagrams

* The numbering of the legs follows the places on the Wilson loop, not the names of the legs.
* The image in `U(g)` of the tensor of a numbered diagram: `1` without legs, the image of the
  Casimir tensor on two legs; it does not depend on the homogeneous basis.
* The universal weight system on closed diagrams: zero when the form does not metrize the Lie
  superalgebra; computed in any homogeneous basis with any numbering of the vertices; `1` on the
  loop without chords; the quadratic Casimir element on one chord, its square on two chords side
  by side, and the signed sum of the products `e i * e j * e* i * e* j` on two crossing chords.
* On every chord diagram it is the universal weight system on chord diagrams,
  `LieSuper.universalWeightSystem`, and it is the only linear map on the space of closed diagrams
  with these values. Its values are even and lie in the supercentre of `U(g)`.
* It does not depend on the base point, also as a value computed from a presentation, and is
  determined by the construction; it satisfies the relations AS, IHX and STU; on the
  tripod it is the difference of its values on the two diagrams with two chords, and it changes
  sign when two legs of the tripod are exchanged on the loop.
* Examples. The rotation algebra `so(3)` with the dot product: the Casimir element `c` on one
  chord, `c ^ 2 + c` on two crossing chords, `-c` on the tripod, both from the STU relation and
  from the tensor of the tripod, and `-2 c` on the wheel with two spokes; the values on the two
  diagrams with two chords differ. The Lie superalgebra `gl(1|1)` with the supertrace form: the
  Casimir element `c = h² - 2 h G + Q₊ Q₋ - Q₋ Q₊` on one chord, `c² + h²` on two crossing chords
  and `-h²` on the tripod.
-/

namespace LieSuperalgebraB

namespace ClosedUniversalWeightSystemSanity

open Jacobi LieSuper

section LegIndex

/-- Value. The leg at the place `i` of the list of the legs has the number `i`. -/
theorem legIndex_get (D : TangleDiagram Unit) (i : Fin (D.legs ()).length) :
    D.legIndex ((D.legs ()).get i) = i :=
  D.legIndex.apply_symm_apply i

/-- Value. The two legs of the strut are numbered in the order of their list. -/
theorem legIndex_strut :
    (SmallDiagram.strut.legIndex (0 : Fin 2) : ℕ) = 0 ∧
      (SmallDiagram.strut.legIndex (1 : Fin 2) : ℕ) = 1 :=
  ⟨congrArg Fin.val (legIndex_get SmallDiagram.strut ⟨0, by decide⟩),
    congrArg Fin.val (legIndex_get SmallDiagram.strut ⟨1, by decide⟩)⟩

/-- Value. The numbers follow the places on the loop and not the names of the legs: when the two
legs of the strut exchange their places, they exchange their numbers. -/
theorem legIndex_permLegs_strut :
    (((SmallDiagram.strut.permLegs (Equiv.swap (0 : Fin 2) (1 : Fin 2))).legIndex
        (1 : Fin 2) : Fin _) : ℕ) = 0 ∧
      (((SmallDiagram.strut.permLegs (Equiv.swap (0 : Fin 2) (1 : Fin 2))).legIndex
        (0 : Fin 2) : Fin _) : ℕ) = 1 :=
  ⟨congrArg Fin.val (legIndex_get (SmallDiagram.strut.permLegs _) ⟨0, by decide⟩),
    congrArg Fin.val (legIndex_get (SmallDiagram.strut.permLegs _) ⟨1, by decide⟩)⟩

/-- Property. When the legs are renamed by a permutation `σ`, so that `σ l` takes the place of
`l` on the loop, the leg `σ l` gets the number that `l` had. -/
theorem legIndex_permLegs (D : TangleDiagram Unit) (σ : Equiv.Perm D.L) (l : D.L) :
    (((D.permLegs σ).legIndex (σ l) : Fin _) : ℕ) = (D.legIndex l : ℕ) := by
  obtain ⟨i, rfl⟩ := D.legIndex.symm.surjective l
  rw [Equiv.apply_symm_apply]
  have hi : (i : ℕ) < ((D.permLegs σ).legs ()).length :=
    lt_of_lt_of_eq i.2 (List.length_map σ).symm
  have h1 : ((D.permLegs σ).legs ()).get ⟨i, hi⟩ = σ (D.legIndex.symm i) :=
    List.getElem_map σ
  rw [← h1, legIndex_get]

end LegIndex

section EnvelopingValue

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {g : LieSuperalgebraB K L}
  {B : LinearMap.BilinForm K L}

/-- Value. A diagram without vertices and without legs has the image `1` in `U(g)`: the empty
product. -/
theorem envelopingValue_zero_zero (b : g.HomogeneousBasis ι) (D : Diagram (Fin 0) (Fin 0)) :
    g.envelopingValue B b D = 1 :=
  envelopingValue_eq_one B b rfl rfl D

/-- Value. The diagram without vertices on two legs, the chord, has as image in `U(g)` the image
of the Casimir tensor: the sum of the Casimir coefficients times the products of two basis
vectors, the vector of the first leg on the left. -/
theorem envelopingValue_zero_two (b : g.HomogeneousBasis ι) (D : Diagram (Fin 0) (Fin 2)) :
    g.envelopingValue B b D =
      ∑ i, ∑ j, casimirMatrix B b.basis i j •
        (UniversalEnveloping.ι g (b.basis i) * UniversalEnveloping.ι g (b.basis j)) :=
  envelopingValue_eq_sum_casimirMatrix B b rfl rfl D

/-- Property. The image in `U(g)` of the tensor of a numbered diagram does not depend on the
homogeneous basis in which it is computed. -/
theorem envelopingValue_eq_of_homogeneousBasis {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (b : g.HomogeneousBasis ι) (b' : g.HomogeneousBasis ι') {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) : g.envelopingValue B b' D = g.envelopingValue B b D :=
  envelopingValue_eq_of_basis b b' D

end EnvelopingValue

section Values

open ChordDiagram SmallDiagram

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {ι : Type*} [Fintype ι] [DecidableEq ι] {g : LieSuperalgebraB K L}
  {B : LinearMap.BilinForm K L}

/-- Default. When the form does not metrize the Lie superalgebra the universal weight system is
the zero map. -/
theorem closedUniversalWeightSystem_eq_zero_map (h : ¬ g.IsMetrized B) :
    g.closedUniversalWeightSystem B = 0 :=
  TangleSpace.hom_ext fun D =>
    (closedUniversalWeightSystem_of_not_isMetrized h D).trans (LinearMap.zero_apply _).symm

/-- Default. When the form does not metrize the Lie superalgebra the value is zero on every
closed diagram. -/
theorem closedUniversalWeightSystem_eq_zero (h : ¬ g.IsMetrized B) (D : TangleDiagram Unit) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) = 0 :=
  closedUniversalWeightSystem_of_not_isMetrized h D

/-- Property. The value may be computed in any homogeneous basis and with any numbering of the
trivalent vertices: it is the sum, over the labellings of the legs by basis vectors, of the
coefficient of the tensor of the diagram times the product in `U(g)` of the vectors of the
labels, in the order of the legs along the Wilson loop. -/
theorem closedUniversalWeightSystem_eq_sum (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (D : TangleDiagram Unit) {n : ℕ} (e : D.V ≃ Fin n) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) = ∑ a : Fin (D.legs ()).length → ι,
      g.tensorCoeff B b (D.graph.map
        (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) D.legIndex)) a •
      ((D.legs ()).map fun l => UniversalEnveloping.ι g (b.basis (a (D.legIndex l)))).prod := by
  rw [closedUniversalWeightSystem_eq_envelopingValue h b D e]
  unfold envelopingValue
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  have h1 : (fun i => UniversalEnveloping.ι g (b.basis (a i))) =
      (fun l => UniversalEnveloping.ι g (b.basis (a (D.legIndex l)))) ∘ (D.legs ()).get := by
    funext i
    exact congrArg (fun j => UniversalEnveloping.ι g (b.basis (a j))) (legIndex_get D i).symm
  rw [h1, ← List.map_ofFn, List.ofFn_get]

/-- Value. On the closed diagram without chords, the Wilson loop alone, the value is `1`. -/
theorem closedUniversalWeightSystem_empty (h : g.IsMetrized B) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ (TangleDiagram.empty Unit)) = 1 := by
  rw [closedUniversalWeightSystem_eq_envelopingValue h g.finiteHomogeneousBasis _
    (Equiv.equivOfIsEmpty Empty (Fin 0))]
  exact envelopingValue_zero_zero _ _

/-- Value. On the closed diagram with one chord the value is the image in `U(g)` of the Casimir
tensor of the form, in any homogeneous basis: the sum of the Casimir coefficients times the
products of two basis vectors. -/
theorem closedUniversalWeightSystem_strut (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ strut) =
      ∑ i, ∑ j, casimirMatrix B b.basis i j •
        (UniversalEnveloping.ι g (b.basis i) * UniversalEnveloping.ι g (b.basis j)) := by
  rw [closedUniversalWeightSystem_eq_envelopingValue h b _ (Equiv.equivOfIsEmpty Empty (Fin 0))]
  exact envelopingValue_zero_two b _

/-- Link. **On chord diagrams the universal weight system on closed diagrams is the universal
weight system on chord diagrams**: its value on the closed diagram of a chord diagram `D` is the
value at `D` of `LieSuper.universalWeightSystem`, the signed state sum over a homogeneous basis
and its dual basis. -/
theorem closedUniversalWeightSystem_ofChordDiagram (h : g.IsMetrized B) (D : OnCircles 1) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ (ofChordDiagram D)) =
      (universalWeightSystem g B h D : UniversalEnveloping g) := by
  obtain ⟨w, hw, rfl, -⟩ := exists_mk_leastCode D
  rw [closedUniversalWeightSystem_ofChordDiagram_mk h hw,
    WeightSystemSanity.coe_universalWeightSystem_mk]

/-- Link. The value on the closed diagram of a word in which every letter occurs twice, read from
any base point, is the value of the universal weight system on chord diagrams at the chord
diagram with that Gauss code. -/
theorem closedUniversalWeightSystem_chordTangle_eq (h : g.IsMetrized B) {w : Fin 1 → List ℕ}
    (hw : IsCode w) :
    g.closedUniversalWeightSystem B
        (TangleSpace.of _ _ (chordTangle (w 0) (count_eq_two_of_isCode hw))) =
      (universalWeightSystem g B h (OnCircles.mk w hw) : UniversalEnveloping g) := by
  rw [closedUniversalWeightSystem_chordTangle h, WeightSystemSanity.coe_universalWeightSystem_mk]

/-- Link. The closed diagram with one chord is the chord diagram with one chord. -/
theorem closedUniversalWeightSystem_strut_eq (h : g.IsMetrized B) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ strut) =
      (universalWeightSystem g B h (OnCircles.mk (fun _ => [0, 0]) (by decide)) :
        UniversalEnveloping g) := by
  rw [← closedUniversalWeightSystem_chordTangle_eq h (w := fun _ => [0, 0]) (by decide)]
  exact congrArg (g.closedUniversalWeightSystem B) (of_chordTangle_theta K _).symm

/-- Link. The closed diagram of two chords side by side is the chord diagram with the Gauss code
`aabb`. -/
theorem closedUniversalWeightSystem_parallelChords_eq (h : g.IsMetrized B) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ parallelChords) =
      (universalWeightSystem g B h (OnCircles.mk (fun _ => [0, 0, 1, 1]) (by decide)) :
        UniversalEnveloping g) := by
  rw [← closedUniversalWeightSystem_chordTangle_eq h (w := fun _ => [0, 0, 1, 1]) (by decide)]
  exact congrArg (g.closedUniversalWeightSystem B) (of_chordTangle_parallel K _).symm

/-- Link. The closed diagram of two crossing chords is the chord diagram with the Gauss code
`abab`. -/
theorem closedUniversalWeightSystem_crossedChords_eq (h : g.IsMetrized B) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ crossedChords) =
      (universalWeightSystem g B h (OnCircles.mk (fun _ => [0, 1, 0, 1]) (by decide)) :
        UniversalEnveloping g) := by
  rw [← closedUniversalWeightSystem_chordTangle_eq h (w := fun _ => [0, 1, 0, 1]) (by decide)]
  exact congrArg (g.closedUniversalWeightSystem B) (of_chordTangle_cross K _).symm

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Value. On the closed diagram with one chord the value is the **quadratic Casimir element**
`∑ i, e i * e* i`, for any homogeneous basis `e` and its dual basis `e*` for the form. -/
theorem closedUniversalWeightSystem_strut_eq_casimir (h : g.IsMetrized B)
    (b : Module.Basis I K L) {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i)) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ strut) =
      ∑ i, UniversalEnveloping.ι g (b i) *
        UniversalEnveloping.ι g (B.dualBasis h.nondegenerate b i) := by
  rw [closedUniversalWeightSystem_strut_eq h,
    WeightSystemSanity.coe_universalWeightSystem_chord g h b hb]

/-- Value. On two chords side by side the value is the square of the quadratic Casimir
element. -/
theorem closedUniversalWeightSystem_parallelChords (h : g.IsMetrized B)
    (b : Module.Basis I K L) {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i)) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ parallelChords) =
      (∑ i, UniversalEnveloping.ι g (b i) *
          UniversalEnveloping.ι g (B.dualBasis h.nondegenerate b i)) *
        ∑ j, UniversalEnveloping.ι g (b j) *
          UniversalEnveloping.ι g (B.dualBasis h.nondegenerate b j) := by
  rw [closedUniversalWeightSystem_parallelChords_eq h,
    WeightSystemSanity.coe_universalWeightSystem_parallel g h b hb]

/-- Value. On two crossing chords the value is the sum of the products `e i * e j * e* i * e* j`
over a homogeneous basis `e` with dual basis `e*`, with the sign `-1` when `e i` and `e j` are
both odd: the two odd vectors `e j` and `e* i` have changed their order. -/
theorem closedUniversalWeightSystem_crossedChords (h : g.IsMetrized B)
    (b : Module.Basis I K L) {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i)) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ crossedChords) =
      ∑ i, ∑ j, sign K (par i * par j) •
        (UniversalEnveloping.ι g (b i) * UniversalEnveloping.ι g (b j) *
          UniversalEnveloping.ι g (B.dualBasis h.nondegenerate b i) *
          UniversalEnveloping.ι g (B.dualBasis h.nondegenerate b j)) := by
  rw [closedUniversalWeightSystem_crossedChords_eq h,
    WeightSystemSanity.coe_universalWeightSystem_cross g h b hb]

/-- Example (orthonormal bases). A metrized Lie superalgebra with a homogeneous orthonormal basis
`e` has no odd part, since the form is supersymmetric, and the value on two crossing chords is
the sum of the products `e i * e j * e i * e j`. -/
theorem closedUniversalWeightSystem_crossedChords_of_orthonormal (h : g.IsMetrized B)
    (b : Module.Basis I K L) {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i))
    (ho : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) :
    g.part 1 = ⊥ ∧ g.closedUniversalWeightSystem B (TangleSpace.of _ _ crossedChords) =
      ∑ i, ∑ j, UniversalEnveloping.ι g (b i) * UniversalEnveloping.ι g (b j) *
        UniversalEnveloping.ι g (b i) * UniversalEnveloping.ι g (b j) := by
  rw [closedUniversalWeightSystem_crossedChords_eq h]
  exact WeightSystemSanity.coe_universalWeightSystem_cross_of_orthonormal g h b hb ho

/-- Property. **For a Lie algebra there is no sign.** When the odd part of `g` is zero, the value
on the closed diagram of a word `v` in which every letter occurs twice is the sum, over all ways
of giving a vector of a basis `b` of `g` to each letter, of the products along `v` of these
vectors at the first and of the dual vectors at the second occurrences. Any basis will do: this
is the universal weight system of a metrized Lie algebra. -/
theorem closedUniversalWeightSystem_chordTangle_of_part_one_eq_bot {α : Type*} [LinearOrder α]
    [Fintype α] (h : g.IsMetrized B) (hg : g.part 1 = ⊥) (b : Module.Basis I K L) (v : List α)
    (hv : ∀ a : α, v.count a = 2) (f : α → ℕ) (hf : Function.Injective f)
    (hc : IsCode fun _ : Fin 1 => v.map f) :
    g.closedUniversalWeightSystem B
        (TangleSpace.of _ _ (chordTangle (v.map f) (count_eq_two_of_isCode hc))) =
      ∑ ℓ : α → I, wordProd (fun a => UniversalEnveloping.ι g (b (ℓ a)))
        (fun a => UniversalEnveloping.ι g (B.dualBasis h.nondegenerate b (ℓ a))) v := by
  rw [← WeightSystemSanity.coe_universalWeightSystem_mk_map_of_part_one_eq_bot g h hg b v hv f hf
    hc]
  exact closedUniversalWeightSystem_chordTangle_eq h hc

/-- Value. When the odd part of `g` is zero, the value on two crossing chords is the sum of the
products `e i * e j * e* i * e* j` over any basis `e` with dual basis `e*`, without signs. -/
theorem closedUniversalWeightSystem_crossedChords_of_part_one_eq_bot (h : g.IsMetrized B)
    (hg : g.part 1 = ⊥) (b : Module.Basis I K L) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ crossedChords) =
      ∑ i, ∑ j, UniversalEnveloping.ι g (b i) * UniversalEnveloping.ι g (b j) *
        UniversalEnveloping.ι g (B.dualBasis h.nondegenerate b i) *
        UniversalEnveloping.ι g (B.dualBasis h.nondegenerate b j) := by
  have h0 : g.part 0 = ⊤ := by
    have := g.isCompl.sup_eq_top
    rwa [hg, sup_bot_eq] at this
  rw [closedUniversalWeightSystem_crossedChords h b (par := fun _ => 0) fun i => by
    rw [h0]
    trivial]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_zero, sign_zero, one_smul]

/-- Property (4T). The values on the closed diagrams of four words that differ by the place of
one end point of the chord `b`, just before or just after each of the two end points of the
chord `a`, satisfy the four-term relation. -/
theorem closedUniversalWeightSystem_fourTerm (h : g.IsMetrized B) (a b : ℕ) (P Q R : List ℕ)
    (h₁ : ∀ x ∈ P ++ b :: a :: (Q ++ a :: R), (P ++ b :: a :: (Q ++ a :: R)).count x = 2)
    (h₂ : ∀ x ∈ P ++ a :: b :: (Q ++ a :: R), (P ++ a :: b :: (Q ++ a :: R)).count x = 2)
    (h₃ : ∀ x ∈ P ++ a :: (Q ++ b :: a :: R), (P ++ a :: (Q ++ b :: a :: R)).count x = 2)
    (h₄ : ∀ x ∈ P ++ a :: (Q ++ a :: b :: R), (P ++ a :: (Q ++ a :: b :: R)).count x = 2) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ (chordTangle _ h₁)) -
        g.closedUniversalWeightSystem B (TangleSpace.of _ _ (chordTangle _ h₂)) +
        g.closedUniversalWeightSystem B (TangleSpace.of _ _ (chordTangle _ h₃)) -
        g.closedUniversalWeightSystem B (TangleSpace.of _ _ (chordTangle _ h₄)) = 0 := by
  rw [closedUniversalWeightSystem_chordTangle h, closedUniversalWeightSystem_chordTangle h,
    closedUniversalWeightSystem_chordTangle h, closedUniversalWeightSystem_chordTangle h]
  exact WeightSystemSanity.codeWeight_fourTerm g h a b P Q R h₁

/-- Property. The values lie in the supercentre of `U(g)`, on every closed diagram. -/
theorem closedUniversalWeightSystem_mem_superCenter (D : TangleDiagram Unit) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) ∈
        superCenter (UniversalEnveloping.part g) :=
  LieSuperalgebraB.closedUniversalWeightSystem_mem_superCenter g B D

/-- Property. **The universal weight system on closed diagrams is determined by its values on
chord diagrams**: a linear map on the space of closed diagrams that takes on every chord diagram
the value of the universal weight system on chord diagrams takes on the class of every closed
diagram the value of the universal weight system on closed diagrams. -/
theorem eq_closedUniversalWeightSystem_of_forall (h : g.IsMetrized B)
    (W : ClosedSpace K →ₗ[K] UniversalEnveloping g)
    (hW : ∀ C : OnCircles 1, W (TangleSpace.of K _ (ofChordDiagram C)) =
      (universalWeightSystem g B h C : UniversalEnveloping g)) (D : TangleDiagram Unit) :
    W (TangleSpace.of K _ D) = g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) := by
  have e : W = g.closedUniversalWeightSystem B := ClosedSpace.hom_ext_ofChordDiagram fun C => by
    rw [hW, closedUniversalWeightSystem_ofChordDiagram h]
  rw [e]

/-- Property. A submodule of `U(g)` that contains the values on the chord diagrams contains the
values on all closed diagrams. -/
theorem closedUniversalWeightSystem_mem_of_forall (P : Submodule K (UniversalEnveloping g))
    (hP : ∀ C : OnCircles 1, g.closedUniversalWeightSystem B
        (TangleSpace.of _ _ (ofChordDiagram C)) ∈ P)
    (D : TangleDiagram Unit) : g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) ∈ P := by
  have hle : (⊤ : Submodule K (ClosedSpace K)) ≤
      P.comap (g.closedUniversalWeightSystem B) := by
    rw [← span_range_ofChordDiagram K, Submodule.span_le]
    rintro _ ⟨C, rfl⟩
    exact hP C
  exact hle (Submodule.mem_top (x := TangleSpace.of K _ D))

/-- Property. The values are even elements of `U(g)`. -/
theorem closedUniversalWeightSystem_mem_part_zero (D : TangleDiagram Unit) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) ∈ UniversalEnveloping.part g 0 := by
  by_cases h : g.IsMetrized B
  · refine closedUniversalWeightSystem_mem_of_forall _ (fun C => ?_) D
    rw [closedUniversalWeightSystem_ofChordDiagram h]
    exact WeightSystemSanity.coe_universalWeightSystem_mem_part_zero g h C
  · rw [closedUniversalWeightSystem_of_not_isMetrized h]
    exact Submodule.zero_mem _

/-- Property. The values are central: they commute with every element of `U(g)`. -/
theorem closedUniversalWeightSystem_mul_comm (D : TangleDiagram Unit)
    (u : UniversalEnveloping g) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) * u =
        u * g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) :=
  mul_comm_of_mem_superCenter (closedUniversalWeightSystem_mem_part_zero D)
    (closedUniversalWeightSystem_mem_superCenter D) u

/-- Property. The value on two chords side by side is the square of the value on one chord. -/
theorem closedUniversalWeightSystem_parallelChords_eq_mul :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ parallelChords) =
      g.closedUniversalWeightSystem B (TangleSpace.of _ _ strut) *
          g.closedUniversalWeightSystem B (TangleSpace.of _ _ strut) := by
  by_cases h : g.IsMetrized B
  · rw [closedUniversalWeightSystem_parallelChords h (universalWeightSystem.homogeneousBasis g)
        (WeightSystemSanity.homogeneousBasis_mem g),
      closedUniversalWeightSystem_strut_eq_casimir h (universalWeightSystem.homogeneousBasis g)
        (WeightSystemSanity.homogeneousBasis_mem g)]
  · simp only [closedUniversalWeightSystem_of_not_isMetrized h, mul_zero]

/-- Property (STU). The value on the tripod, one trivalent vertex joined to three legs on the
loop, is the difference of the values on two chords side by side and on two crossing chords. -/
theorem closedUniversalWeightSystem_tripod :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ tripod) =
      g.closedUniversalWeightSystem B (TangleSpace.of _ _ parallelChords) -
        g.closedUniversalWeightSystem B (TangleSpace.of _ _ crossedChords) := by
  rw [← map_sub, TangleSpace.of_tripod_eq_sub]

/-- Property. The value on the wheel with two spokes is twice the difference of the values on
two chords side by side and on two crossing chords. -/
theorem closedUniversalWeightSystem_wheelDiagram_two :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ (wheelDiagram 2)) =
      2 • (g.closedUniversalWeightSystem B (TangleSpace.of _ _ parallelChords) -
        g.closedUniversalWeightSystem B (TangleSpace.of _ _ crossedChords)) := by
  rw [← map_sub, ← map_nsmul, TangleSpace.of_wheelDiagram_two]

end Values

section Relations

open SmallDiagram TangleDiagram

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- Property. The value is the same on two presentations of one closed diagram: it does not
depend on the names of the vertices nor on the point at which the Wilson loop is cut. -/
theorem closedUniversalWeightSystem_eq_of_iso {D E : TangleDiagram Unit}
    (hDE : Iso (fun _ => SiteKind.circle) D E) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ E) =
        g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) :=
  closedUniversalWeightSystem_iso hDE

/-- Property. The value does not depend on the base point: when the legs are listed from another
point of the Wilson loop, so that the list is rotated, the value is the same. -/
theorem closedUniversalWeightSystem_permLegs_of_isRotated (D : TangleDiagram Unit)
    (σ : Equiv.Perm D.L) (hσ : (D.legs ()).map σ ~r D.legs ()) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ (D.permLegs σ)) =
        g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) := by
  have he : ∀ y : HalfEdge D.V D.L, (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3))) (Equiv.refl D.L)) y = y := by
    rintro (⟨v, i⟩ | l) <;> rfl
  have he' : ∀ y : HalfEdge D.V D.L, (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3))) (Equiv.refl D.L)).symm y = y := by
    rintro (⟨v, i⟩ | l) <;> rfl
  refine closedUniversalWeightSystem_iso
    ⟨Equiv.refl D.V, Equiv.refl D.L, Diagram.ext fun x => ?_, fun s => ?_⟩
  · exact ((he _).trans (congrArg D.graph.pair (he' x))).symm
  · change ((D.legs s).map σ) ~r ((D.legs s).map (Equiv.refl D.L))
    rw [Equiv.coe_refl, List.map_id]
    exact hσ

/-- Value. The tripod read from its second leg has the same value as the tripod. -/
theorem closedUniversalWeightSystem_permLegs_finRotate_tripod :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ (tripod.permLegs (finRotate 3))) =
      g.closedUniversalWeightSystem B (TangleSpace.of _ _ tripod) :=
  closedUniversalWeightSystem_permLegs_of_isRotated tripod (finRotate 3) ⟨2, by decide⟩

/-- Property (AS). Exchanging two half-edges at a trivalent vertex changes the sign of the
value. -/
theorem closedUniversalWeightSystem_swapSlots_eq_neg (D : TangleDiagram Unit) (v : D.V)
    {i j : Fin 3} (hij : i ≠ j) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ (D.swapSlots v i j)) =
        -g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) :=
  closedUniversalWeightSystem_swapSlots D v hij

/-- Value. The order of the legs on the loop matters: the tripod with two of its legs exchanged
on the loop has the opposite value. -/
theorem closedUniversalWeightSystem_permLegs_swap_tripod :
    g.closedUniversalWeightSystem B
        (TangleSpace.of _ _ (tripod.permLegs (Equiv.swap (1 : Fin 3) (2 : Fin 3)))) =
      -g.closedUniversalWeightSystem B (TangleSpace.of _ _ tripod) := by
  rw [closedUniversalWeightSystem_iso TangleSpace.iso_swapSlots_tripod_permLegs]
  exact closedUniversalWeightSystem_swapSlots tripod () (by decide)

/-- Property (IHX). For an edge joining two trivalent vertices, the value is the sum of the
values on the two diagrams in which a half-edge at one end of the edge has changed places with
one of the two other half-edges at the other end. -/
theorem closedUniversalWeightSystem_eq_add_ihxSwap (D : TangleDiagram Unit) {v v' : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (v', 0)) (hvw : v ≠ v') :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) =
      g.closedUniversalWeightSystem B (TangleSpace.of _ _ (D.ihxSwap v v' 1 hD (by decide))) +
        g.closedUniversalWeightSystem B (TangleSpace.of _ _ (D.ihxSwap v v' 2 hD (by decide))) :=
  closedUniversalWeightSystem_ihx D hD hvw

/-- Property (STU). For two legs `p`, `q` that follow each other on the Wilson loop, the value
on the diagram in which they are merged at a new trivalent vertex is the difference of the
values on the diagram and on the diagram with `p` and `q` exchanged. -/
theorem closedUniversalWeightSystem_fuse_eq_sub (D : TangleDiagram Unit) {l₁ l₂ : List D.L}
    {p q : D.L} (hpq : p ≠ q) (hl : D.legs () = l₁ ++ p :: q :: l₂) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ (D.fuse p q hpq)) =
      g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) -
        g.closedUniversalWeightSystem B (TangleSpace.of _ _ (D.permLegs (Equiv.swap p q))) :=
  closedUniversalWeightSystem_fuse D hpq hl

/-- Property. The choice of the base point is harmless in the construction itself: in any
homogeneous basis, a diagram and the same diagram with its legs listed from another point of the
Wilson loop have the same image in `U(g)`. -/
theorem envelopingValue_permLegs_of_isRotated {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (D : TangleDiagram Unit) (σ : Equiv.Perm D.L)
    (hσ : (D.legs ()).map σ ~r D.legs ()) {n : ℕ} (e : D.V ≃ Fin n) :
    g.envelopingValue B b ((D.permLegs σ).graph.map
        (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) (D.permLegs σ).legIndex)) =
      g.envelopingValue B b (D.graph.map
        (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) D.legIndex)) :=
  (closedUniversalWeightSystem_eq_envelopingValue h b (D.permLegs σ) e).symm.trans
    ((closedUniversalWeightSystem_permLegs_of_isRotated D σ hσ).trans
      (closedUniversalWeightSystem_eq_envelopingValue h b D e))

/-- Property. The construction determines the universal weight system: a linear map on the space
of closed diagrams that gives to the class of every diagram the image in `U(g)` of its tensor,
read from one base point in one homogeneous basis, is the universal weight system. -/
theorem eq_closedUniversalWeightSystem_of_forall_envelopingValue {ι : Type*} [Fintype ι]
    [DecidableEq ι] (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (W : ClosedSpace K →ₗ[K] UniversalEnveloping g)
    (hW : ∀ D : TangleDiagram Unit, W (TangleSpace.of K _ D) = g.envelopingValue B b (D.graph.map
      (Equiv.sumCongr (Equiv.prodCongr (Fintype.equivFin D.V) (Equiv.refl (Fin 3)))
        D.legIndex))) :
    W = g.closedUniversalWeightSystem B :=
  TangleSpace.hom_ext fun D =>
    (hW D).trans (closedUniversalWeightSystem_eq_envelopingValue h b D _).symm

end Relations

section Rotation

open LieSuperalgebraB.Witness SmallDiagram

/-- Example. For the rotation algebra the value on the Wilson loop without chords is `1`: the
empty product, with no factor for the dimension of the algebra. -/
theorem closedUniversalWeightSystem_rotation_empty :
    rotation.closedUniversalWeightSystem dotForm
      (TangleSpace.of ℚ _ (TangleDiagram.empty Unit)) = 1 :=
  closedUniversalWeightSystem_empty isMetrized_rotation_dotForm

/-- Example. For the rotation algebra `so(3)`, that is `ℚ³` with the cross product and the dot
product, the value on the closed diagram with one chord is the Casimir element
`c = e₀ ^ 2 + e₁ ^ 2 + e₂ ^ 2`. -/
theorem closedUniversalWeightSystem_rotation_strut :
    rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ strut) =
      UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
        UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
        UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1] := by
  have hM := MetrizedSanity.rotation_isMetrized_dotForm
  rw [closedUniversalWeightSystem_strut_eq hM,
    WeightSystemSanity.so3_coe_universalWeightSystem_chord rotation dotForm hM evenPart_one
      rotation_bracket dotForm_apply]
  obtain ⟨e0, e1, e2⟩ := WeightSystemSanity.single_eq 1
  rw [Fin.sum_univ_three, e0, e1, e2]

/-- Example. For the rotation algebra the value on one chord is not zero, and it is not the
value `1` on the loop without chords: the universal weight system is not constant. -/
theorem closedUniversalWeightSystem_rotation_strut_ne :
    rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ strut) ≠ 0 ∧
      rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ strut) ≠
        rotation.closedUniversalWeightSystem dotForm
            (TangleSpace.of _ _ (TangleDiagram.empty Unit)) := by
  rw [closedUniversalWeightSystem_rotation_strut,
    closedUniversalWeightSystem_empty isMetrized_rotation_dotForm]
  refine ⟨rotation_casimir_ne_zero, fun h => ?_⟩
  have h2 := congrArg rotationAd h
  rw [map_add, map_add, map_mul, map_mul, map_mul, rotationAd_ι, rotationAd_ι, rotationAd_ι,
    map_one] at h2
  have h3 := congrArg (fun f : Module.End ℚ (Fin 3 → ℚ) => f ![1, 0, 0] 0) h2
  simp [cross_apply] at h3
  norm_num at h3

/-- Example. For the rotation algebra the value on two crossing chords is `c ^ 2 + c`, where `c`
is the value on one chord. -/
theorem closedUniversalWeightSystem_rotation_crossedChords :
    rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ crossedChords) =
      rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ strut) *
          rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ strut) +
        rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ strut) := by
  have hM := MetrizedSanity.rotation_isMetrized_dotForm
  rw [closedUniversalWeightSystem_crossedChords_eq hM, closedUniversalWeightSystem_strut_eq hM]
  exact WeightSystemSanity.so3_coe_universalWeightSystem_cross rotation dotForm hM evenPart_one
    rotation_bracket dotForm_apply

/-- Example. For the rotation algebra the value on the tripod is `-c`, minus the value on one
chord: the difference of `c ^ 2` on two chords side by side and `c ^ 2 + c` on two crossing
chords. -/
theorem closedUniversalWeightSystem_rotation_tripod :
    rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ tripod) =
      -rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ strut) := by
  rw [closedUniversalWeightSystem_tripod, closedUniversalWeightSystem_parallelChords_eq_mul,
    closedUniversalWeightSystem_rotation_crossedChords]
  abel

/-- Example. For the rotation algebra the value on the wheel with two spokes is `-2 c`. -/
theorem closedUniversalWeightSystem_rotation_wheelDiagram_two :
    rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ (wheelDiagram 2)) =
      -(2 • rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ strut)) := by
  rw [closedUniversalWeightSystem_wheelDiagram_two,
    closedUniversalWeightSystem_parallelChords_eq_mul,
    closedUniversalWeightSystem_rotation_crossedChords]
  abel

/-- Example. For the rotation algebra with the dot product and its standard basis, the tensor of
the numbered tripod is minus the alternating tensor, and its image
`-∑ ε i j k • e i * e j * e k` in `U(so(3))` is `-c`, minus the Casimir element: in the products
the vectors stand in the order of the numbers of the legs. -/
theorem envelopingValue_rotation_tripod :
    rotation.envelopingValue dotForm rotationBasis Diagram.tripod =
      -(UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
        UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
        UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1]) :=
  Witness.envelopingValue_rotation_tripod

/-- Example. The value on the tripod computed from the tensor of the tripod, without the STU
relation: for the rotation algebra it is `-c`, minus the Casimir element. The sign is that of
the tensor `-J` of the bracket at a trivalent vertex. -/
theorem closedUniversalWeightSystem_rotation_tripod_eq :
    rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ tripod) =
      -(UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
        UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
        UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1]) := by
  rw [closedUniversalWeightSystem_eq_envelopingValue isMetrized_rotation_dotForm rotationBasis _
    (Equiv.ofUnique Unit (Fin 1))]
  exact envelopingValue_rotation_tripod_map _

/-- Example. For the rotation algebra the values on two crossing chords and on two chords side
by side differ: the universal weight system does not only count the chords. -/
theorem closedUniversalWeightSystem_rotation_crossedChords_ne :
    rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ crossedChords) ≠
      rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ parallelChords) := by
  have hM := MetrizedSanity.rotation_isMetrized_dotForm
  rw [closedUniversalWeightSystem_crossedChords_eq hM,
    closedUniversalWeightSystem_parallelChords_eq hM]
  exact fun e => WeightSystemSanity.so3_universalWeightSystem_cross_ne_parallel rotation dotForm
    hM evenPart_one rotation_bracket dotForm_apply (Subtype.ext e)

/-- Example. For the rotation algebra the value on the tripod is not zero, so that the tripod
and the tripod with two legs exchanged on the loop, whose values are opposite, have different
values. -/
theorem closedUniversalWeightSystem_rotation_tripod_ne_zero :
    rotation.closedUniversalWeightSystem dotForm (TangleSpace.of _ _ tripod) ≠ 0 := by
  rw [closedUniversalWeightSystem_rotation_tripod_eq, neg_ne_zero]
  exact rotation_casimir_ne_zero

/-- Default. The zero form does not metrize the rotation algebra, and with it the value is zero
even on the closed diagram without chords, on which a metrized Lie superalgebra gives `1`. -/
theorem closedUniversalWeightSystem_rotation_zero (D : TangleDiagram Unit) :
    rotation.closedUniversalWeightSystem 0 (TangleSpace.of _ _ D) = 0 := by
  refine closedUniversalWeightSystem_of_not_isMetrized (fun h => ?_) D
  have h2 := h.nondegenerate.1 ![1, 0, 0] fun y => by simp
  have h3 := congrFun h2 0
  simp at h3

/-- Default. A non-degenerate form that is not invariant does not metrize the rotation algebra:
with the form `x₀ y₀ + x₁ y₁ + 2 x₂ y₂` the value is zero on every closed diagram, although the
Casimir tensor of the form exists. -/
theorem closedUniversalWeightSystem_rotation_diagForm (D : TangleDiagram Unit) :
    rotation.closedUniversalWeightSystem (diagForm ![1, 1, 2]) (TangleSpace.of _ _ D) = 0 :=
  closedUniversalWeightSystem_of_not_isMetrized MetrizedSanity.not_isMetrized_rotation_diagForm D

end Rotation

section Gl11

open LieSuperalgebraB.Sanity LieSuperalgebraB.FormSanity LieSuperalgebraB.Witness SmallDiagram

/-- Example. For `gl(1|1)` with the form `sTr (x y)` the value on the closed diagram with one
chord is the Casimir element `c = h² - 2 h G + Q₊ Q₋ - Q₋ Q₊`, with `h` the image of the identity
matrix: the two odd terms come with opposite signs. -/
theorem closedUniversalWeightSystem_gl11_strut :
    gl11.closedUniversalWeightSystem strForm (TangleSpace.of _ _ strut) =
      UniversalEnveloping.ι gl11 H * UniversalEnveloping.ι gl11 H -
          (2 : ℚ) • (UniversalEnveloping.ι gl11 H * UniversalEnveloping.ι gl11 G) +
        UniversalEnveloping.ι gl11 Qp * UniversalEnveloping.ι gl11 Qm -
        UniversalEnveloping.ι gl11 Qm * UniversalEnveloping.ι gl11 Qp := by
  rw [closedUniversalWeightSystem_strut_eq MetrizedSanity.gl11_isMetrized_strForm]
  exact WeightSystemSanity.gl11_coe_universalWeightSystem_chord

/-- Example. For `gl(1|1)` the value on two crossing chords is `c² + h²`, where `c` is the value
on one chord. -/
theorem closedUniversalWeightSystem_gl11_crossedChords :
    gl11.closedUniversalWeightSystem strForm (TangleSpace.of _ _ crossedChords) =
      gl11.closedUniversalWeightSystem strForm (TangleSpace.of _ _ strut) *
          gl11.closedUniversalWeightSystem strForm (TangleSpace.of _ _ strut) +
        UniversalEnveloping.ι gl11 H * UniversalEnveloping.ι gl11 H := by
  rw [closedUniversalWeightSystem_crossedChords_eq MetrizedSanity.gl11_isMetrized_strForm,
    closedUniversalWeightSystem_strut_eq MetrizedSanity.gl11_isMetrized_strForm]
  exact WeightSystemSanity.gl11_coe_universalWeightSystem_cross

/-- Example. For `gl(1|1)` the value on the tripod is `-h²`. -/
theorem closedUniversalWeightSystem_gl11_tripod :
    gl11.closedUniversalWeightSystem strForm (TangleSpace.of _ _ tripod) =
      -(UniversalEnveloping.ι gl11 H * UniversalEnveloping.ι gl11 H) := by
  rw [closedUniversalWeightSystem_tripod, closedUniversalWeightSystem_parallelChords_eq_mul,
    closedUniversalWeightSystem_gl11_crossedChords]
  abel

end Gl11

end ClosedUniversalWeightSystemSanity

end LieSuperalgebraB
