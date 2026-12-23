import Canon.Lemmas.RingTheory.FusionClosure
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The universal grading of a finite system of fusion rules

For a finite system of fusion rules with duality (`FusionClosure.IsFusionSystem`) let the
adjoint labels be the least set of labels that contains the constituents of every `i * dual i`
and is closed under products. Two labels are linked when the second is a constituent of the
product of an adjoint label with the first. This is an equivalence relation, any two constituents
of the same product are linked, and it is compatible with products on both sides, so its classes
form a group. The map from the labels to this group is a surjective grading, its fibre over the
identity is the set of adjoint labels, and it is universal among gradings of the system.

* `FusionClosure.IsFusionSystem.rotate`, `FusionClosure.IsFusionSystem.frobenius_right`: the
  cyclic symmetry of the multiplicities and Frobenius reciprocity on the right;
* `FusionClosure.IsAdjointLabel`: the adjoint labels;
* `FusionClosure.exists_universalGrading`: the universal grading.
-/

namespace FusionClosure

universe v u

variable {ι : Type u} {N : ι → ι → ι → ℕ} {one : ι} {dual : ι → ι}

/-- The adjoint labels: the constituents of every `i * dual i`, and the constituents of the
products of adjoint labels. -/
inductive IsAdjointLabel (N : ι → ι → ι → ℕ) (dual : ι → ι) : ι → Prop
  | base {i l : ι} (h : N i (dual i) l ≠ 0) : IsAdjointLabel N dual l
  | mul {a b l : ι} (ha : IsAdjointLabel N dual a) (hb : IsAdjointLabel N dual b)
      (h : N a b l ≠ 0) : IsAdjointLabel N dual l

/-- The adjoint labels lie in every set of labels that contains the constituents of every
`i * dual i` and is closed under products. -/
theorem IsAdjointLabel.induction_le {D : ι → Prop} (h0 : ∀ i l, N i (dual i) l ≠ 0 → D l)
    (hD : ∀ a b l, D a → D b → N a b l ≠ 0 → D l) {x : ι} (hx : IsAdjointLabel N dual x) :
    D x := by
  induction hx with
  | base h => exact h0 _ _ h
  | mul _ _ h iha ihb => exact hD _ _ _ iha ihb h

variable [Fintype ι] [DecidableEq ι]

namespace IsFusionSystem

/-- Cyclic symmetry of the multiplicities: `N i j k = N j (dual k) (dual i)`. -/
theorem rotate (h : IsFusionSystem N one dual) (i j k : ι) :
    N i j k = N j (dual k) (dual i) := by
  have h1 := h.assoc i j (dual k) one
  simp only [h.dual_one] at h1
  have e : ∀ u, (dual k = dual u) ↔ u = k :=
    fun u => ⟨fun hu => (Function.Involutive.injective h.dual_dual hu).symm, fun hu => by rw [hu]⟩
  simpa [e] using h1

/-- Frobenius reciprocity on the right: `N k (dual j) i = N i j k`. -/
theorem frobenius_right (h : IsFusionSystem N one dual) (i j k : ι) :
    N k (dual j) i = N i j k := by
  rw [← h.frobenius k (dual j) i, h.rotate i j k, h.rotate j (dual k) (dual i), h.dual_dual]

/-- A constituent of `(i * j) * k` is a constituent of `i * (j * k)`. -/
theorem exists_of_assoc_left (h : IsFusionSystem N one dual) {i j k u l : ι}
    (h1 : N i j u ≠ 0) (h2 : N u k l ≠ 0) : ∃ v, N j k v ≠ 0 ∧ N i v l ≠ 0 := by
  have hpos : (∑ v, N j k v * N i v l) ≠ 0 := by
    rw [← h.assoc i j k l]
    exact fun h0 => mul_ne_zero h1 h2 (Finset.sum_eq_zero_iff.1 h0 u (Finset.mem_univ u))
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  exact ⟨v, left_ne_zero_of_mul hv, right_ne_zero_of_mul hv⟩

/-- A constituent of `i * (j * k)` is a constituent of `(i * j) * k`. -/
theorem exists_of_assoc_right (h : IsFusionSystem N one dual) {i j k v l : ι}
    (h1 : N j k v ≠ 0) (h2 : N i v l ≠ 0) : ∃ u, N i j u ≠ 0 ∧ N u k l ≠ 0 := by
  have hpos : (∑ u, N i j u * N u k l) ≠ 0 := by
    rw [h.assoc i j k l]
    exact fun h0 => mul_ne_zero h1 h2 (Finset.sum_eq_zero_iff.1 h0 v (Finset.mem_univ v))
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  exact ⟨u, left_ne_zero_of_mul hu, right_ne_zero_of_mul hu⟩

/-- The unit label is an adjoint label. -/
theorem isAdjointLabel_one (h : IsFusionSystem N one dual) : IsAdjointLabel N dual one :=
  .base (i := one) (by simp [h.dual_one])

/-- The adjoint labels are closed under duality. -/
theorem isAdjointLabel_dual (h : IsFusionSystem N one dual) {x : ι}
    (hx : IsAdjointLabel N dual x) : IsAdjointLabel N dual (dual x) :=
  dual_mem h (D := {a | IsAdjointLabel N dual a}) (fun _ _ _ ha hb hl => .mul ha hb hl) hx

end IsFusionSystem

/-- Two labels are linked when the second is a constituent of the product of an adjoint label
with the first. -/
def AdjointLinked (N : ι → ι → ι → ℕ) (dual : ι → ι) (a b : ι) : Prop :=
  ∃ d, IsAdjointLabel N dual d ∧ N d a b ≠ 0

namespace AdjointLinked

variable (h : IsFusionSystem N one dual)

include h

/-- Linking is reflexive. -/
theorem refl (a : ι) : AdjointLinked N dual a a :=
  ⟨one, h.isAdjointLabel_one, by simp [h.one_left]⟩

/-- Linking is symmetric. -/
theorem symm {a b : ι} : AdjointLinked N dual a b → AdjointLinked N dual b a :=
  fun ⟨d, hd, hab⟩ => ⟨dual d, h.isAdjointLabel_dual hd, by rwa [h.frobenius]⟩

/-- Linking is transitive. -/
theorem trans {a b c : ι} : AdjointLinked N dual a b → AdjointLinked N dual b c →
    AdjointLinked N dual a c := by
  rintro ⟨d, hd, hab⟩ ⟨e, he, hbc⟩
  obtain ⟨u, hu, huc⟩ := h.exists_of_assoc_right hab hbc
  exact ⟨u, .mul he hd hu, huc⟩

/-- Two constituents of the same product are linked. -/
theorem of_same_product {i j a b : ι} (ha : N i j a ≠ 0) (hb : N i j b ≠ 0) :
    AdjointLinked N dual a b := by
  obtain ⟨u, hu, hub⟩ := h.exists_of_assoc_right (i := i) (j := dual i) (k := a) (v := j)
    (by rwa [h.frobenius]) hb
  exact ⟨u, .base hu, hub⟩

/-- Linking is compatible with multiplication on the right. -/
theorem mul_right {a a' c l l' : ι} (haa : AdjointLinked N dual a a') (hl : N a c l ≠ 0)
    (hl' : N a' c l' ≠ 0) : AdjointLinked N dual l l' := by
  obtain ⟨d, hd, hda⟩ := haa
  obtain ⟨v, hv, hvl⟩ := h.exists_of_assoc_left hda hl'
  exact trans h (of_same_product h hl hv) ⟨d, hd, hvl⟩

/-- A constituent of the product of a label with an adjoint label on its right is linked to the
label. -/
theorem of_mul_adjointLabel {d : ι} (hd : IsAdjointLabel N dual d) :
    ∀ {b v : ι}, N b d v ≠ 0 → AdjointLinked N dual b v := by
  refine IsAdjointLabel.induction_le (D := fun d => ∀ {b v : ι}, N b d v ≠ 0 →
    AdjointLinked N dual b v) ?_ ?_ hd
  · intro i l hl b v hv
    obtain ⟨w, hw, hwv⟩ := h.exists_of_assoc_right hl hv
    exact of_same_product h (by rwa [h.frobenius_right]) hwv
  · intro a c l ha hc hl b v hv
    obtain ⟨w, hw, hwv⟩ := h.exists_of_assoc_right hl hv
    exact trans h (ha hw) (hc hwv)

/-- Linking is compatible with multiplication on the left. -/
theorem mul_left {a a' c l l' : ι} (haa : AdjointLinked N dual a a') (hl : N c a l ≠ 0)
    (hl' : N c a' l' ≠ 0) : AdjointLinked N dual l l' := by
  obtain ⟨d, hd, hda⟩ := haa
  obtain ⟨w, hw, hwl⟩ := h.exists_of_assoc_right hda hl'
  exact mul_right h (of_mul_adjointLabel h hd hw) hl hwl

/-- A label is linked to the unit label exactly when it is an adjoint label. -/
theorem one_iff {a : ι} : AdjointLinked N dual one a ↔ IsAdjointLabel N dual a := by
  constructor
  · rintro ⟨d, hd, hda⟩
    rw [h.one_right] at hda
    by_cases hd' : d = a
    · exact hd' ▸ hd
    · simp [hd'] at hda
  · exact fun ha => ⟨a, ha, by simp [h.one_right]⟩

end AdjointLinked

/-- A map to a group that is multiplicative on constituents takes the value `1` on the adjoint
labels. -/
theorem IsAdjointLabel.map_eq_one (h : IsFusionSystem N one dual) {H : Type v} [Group H]
    {f : ι → H} (hf : ∀ i j l, N i j l ≠ 0 → f l = f i * f j) {x : ι}
    (hx : IsAdjointLabel N dual x) : f x = 1 := by
  refine IsAdjointLabel.induction_le (D := fun x => f x = 1) ?_ ?_ hx
  · intro i l hl
    have h1 : f one = 1 := by
      have h2 := hf one one one (by simp [h.one_left])
      rwa [left_eq_mul] at h2
    rw [hf i (dual i) l hl, ← hf i (dual i) one (by simp [h.dual_one]), h1]
  · intro a b l ha hb hl
    rw [hf a b l hl, ha, hb, mul_one]

/-- **The universal grading of a finite system of fusion rules.** There are a group `U` and a
surjective map `deg` from the labels to `U` that is multiplicative on constituents, whose fibre
over `1` is the set of adjoint labels, and through which every map to a group that is
multiplicative on constituents factors by a unique homomorphism. -/
theorem exists_universalGrading (h : IsFusionSystem N one dual) :
    ∃ (U : Type u) (_ : Group U) (deg : ι → U), Function.Surjective deg ∧
      (∀ i j l, N i j l ≠ 0 → deg l = deg i * deg j) ∧
      (∀ i, deg i = 1 ↔ IsAdjointLabel N dual i) ∧
      ∀ (H : Type v) [Group H] (f : ι → H), (∀ i j l, N i j l ≠ 0 → f l = f i * f j) →
        ∃! π : U →* H, ∀ i, π (deg i) = f i := by
  classical
  choose pick hpick using exists_ne_zero h
  let S : Setoid ι := ⟨AdjointLinked N dual, AdjointLinked.refl h, AdjointLinked.symm h,
    AdjointLinked.trans h⟩
  let deg : ι → Quotient S := Quotient.mk S
  have hdeg : ∀ {a b}, deg a = deg b ↔ AdjointLinked N dual a b := Quotient.eq
  let _ : Mul (Quotient S) := ⟨Quotient.map₂ pick fun a a' haa b b' hbb =>
    AdjointLinked.trans h (AdjointLinked.mul_right h haa (hpick a b) (hpick a' b))
      (AdjointLinked.mul_left h hbb (hpick a' b) (hpick a' b'))⟩
  have hmul : ∀ {i j l}, N i j l ≠ 0 → deg i * deg j = deg l := fun hl =>
    hdeg.2 (AdjointLinked.of_same_product h (hpick _ _) hl)
  let _ : One (Quotient S) := ⟨deg one⟩
  let _ : Inv (Quotient S) := ⟨fun x => deg (dual x.out)⟩
  have hassoc : ∀ x y z : Quotient S, x * y * z = x * (y * z) := by
    intro x y z
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    induction z using Quotient.ind with | _ c =>
    obtain ⟨v, hv, hvl⟩ := h.exists_of_assoc_left (hpick a b) (hpick (pick a b) c)
    show deg a * deg b * deg c = deg a * (deg b * deg c)
    rw [hmul (hpick a b), hmul (hpick _ c), hmul hv, hmul hvl]
  have hone : ∀ x : Quotient S, 1 * x = x := by
    intro x
    induction x using Quotient.ind with | _ a =>
    show deg one * deg a = deg a
    exact hmul (by simp [h.one_left])
  have hinv : ∀ x : Quotient S, x⁻¹ * x = 1 := by
    intro x
    show deg (dual x.out) * x = deg one
    conv_lhs => arg 2; rw [← Quotient.out_eq x]
    exact hmul (by simp [h.dual_one, h.dual_dual])
  let grp : Group (Quotient S) := Group.ofLeftAxioms hassoc hone hinv
  refine ⟨Quotient S, grp, deg, Quotient.mk_surjective,
    fun i j l hl => (hmul hl).symm, fun i => ?_, fun H _ f hf => ?_⟩
  · show deg i = deg one ↔ _
    rw [eq_comm, hdeg, AdjointLinked.one_iff h]
  · let π : Quotient S → H := Quotient.lift f fun a b ⟨d, hd, hab⟩ => by
      rw [hf d a b hab, IsAdjointLabel.map_eq_one h hf hd, one_mul]
    have hπ : ∀ x y : Quotient S, π (x * y) = π x * π y := by
      intro x y
      induction x using Quotient.ind with | _ a =>
      induction y using Quotient.ind with | _ b =>
      exact hf a b _ (hpick a b)
    refine ⟨MonoidHom.mk' π hπ, fun i => rfl, fun π' hπ' => ?_⟩
    · refine MonoidHom.ext fun x => ?_
      induction x using Quotient.ind with | _ a =>
      exact hπ' a

end FusionClosure
