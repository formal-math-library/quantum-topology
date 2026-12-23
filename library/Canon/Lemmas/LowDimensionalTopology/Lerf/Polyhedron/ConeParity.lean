/-
Parity of the cones from a vector over a cycle of edges of a cone tiling.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Tiling
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Wedge
import Mathlib.Algebra.CharP.Two
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The parity of the cones over a cycle

For a finite set of edges of a cone tiling with an even number of edges at each vertex and a
generic vector `q`, count modulo two the cones over the edges from `q` that contain a vector.
The count is constant in the interior of a triangle, as the cones at a vertex cancel.

## Main definitions

* `LowDimensionalTopology.Polyhedron.openCone`, `LowDimensionalTopology.Polyhedron.joinCone`
* `LowDimensionalTopology.Polyhedron.coneCount`

## Main results

* `LowDimensionalTopology.Polyhedron.IsConeTiling.coneCount_eq`
-/

open Set Topology MeasureTheory

noncomputable section

namespace LowDimensionalTopology.Polyhedron

variable {α : Type*}

/-- The positive combinations of the vectors of the points of a finite set. -/
def openCone (v : α → E3) (t : Finset α) : Set E3 :=
  {u | ∃ w : α → ℝ, (∀ a ∈ t, 0 < w a) ∧ u = ∑ a ∈ t, w a • v a}

/-- The positive combinations of `q` and the vectors of the points of a finite set. -/
def joinCone (q : E3) (v : α → E3) (e : Finset α) : Set E3 :=
  {u | ∃ r : ℝ, 0 < r ∧ ∃ y ∈ openCone v e, u = r • q + y}

/-- The parity of the number of cones from `q` over the edges in `z` that contain `u`. -/
def coneCount (q : E3) (v : α → E3) (z : Finset (Finset α)) (u : E3) : ZMod 2 :=
  ∑ e ∈ z, (joinCone q v e).indicator (fun _ => 1) u

/-- A segment leaves the positive quadrant as often, modulo two, as it crosses its two sides. -/
theorem ite_add_ite_quadrant {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (hb₀ : b₀ ≠ 0)
    (hb₁ : b₁ ≠ 0)
    (hne : ∀ s ∈ Ioo (0 : ℝ) 1, (1 - s) * a₀ + s * a₁ = 0 → (1 - s) * b₀ + s * b₁ ≠ 0)
    [Decidable (∃ s ∈ Ioo (0 : ℝ) 1, (1 - s) * b₀ + s * b₁ = 0 ∧ 0 < (1 - s) * a₀ + s * a₁)]
    [Decidable (∃ s ∈ Ioo (0 : ℝ) 1, (1 - s) * a₀ + s * a₁ = 0 ∧ 0 < (1 - s) * b₀ + s * b₁)] :
    ((if 0 < a₁ ∧ 0 < b₁ then 1 else 0) + if 0 < a₀ ∧ 0 < b₀ then 1 else 0 : ZMod 2) =
      (if ∃ s ∈ Ioo (0 : ℝ) 1, (1 - s) * b₀ + s * b₁ = 0 ∧ 0 < (1 - s) * a₀ + s * a₁
        then 1 else 0) +
        if ∃ s ∈ Ioo (0 : ℝ) 1, (1 - s) * a₀ + s * a₁ = 0 ∧ 0 < (1 - s) * b₀ + s * b₁
          then 1 else 0 := by
  have cross : ∀ {x₀ x₁ y₀ y₁ : ℝ}, y₀ ≠ 0 → y₁ ≠ 0 →
      ((∃ s ∈ Ioo (0 : ℝ) 1, (1 - s) * y₀ + s * y₁ = 0 ∧ 0 < (1 - s) * x₀ + s * x₁) ↔
        (y₀ < 0 ∧ 0 < y₁ ∧ 0 < x₀ * y₁ - x₁ * y₀) ∨
          (y₁ < 0 ∧ 0 < y₀ ∧ x₀ * y₁ - x₁ * y₀ < 0)) := by
    intro x₀ x₁ y₀ y₁ hy₀ hy₁
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, hy, hx⟩
      have hid : ((1 - s) * x₀ + s * x₁) * (y₁ - y₀) = x₀ * y₁ - x₁ * y₀ := by
        linear_combination (x₁ - x₀) * hy
      rcases hy₀.lt_or_gt with h | h
      · have : 0 < y₁ := by nlinarith
        exact Or.inl ⟨h, this, hid ▸ mul_pos hx (by linarith)⟩
      · have : y₁ < 0 := by nlinarith
        exact Or.inr ⟨this, h, hid ▸ mul_neg_of_pos_of_neg hx (by linarith)⟩
    · intro h
      have hd : y₁ - y₀ ≠ 0 := by
        rcases h with ⟨h, h', -⟩ | ⟨h, h', -⟩ <;> intro he <;> linarith
      refine ⟨-y₀ / (y₁ - y₀), ?_, by field_simp; ring, ?_⟩
      · rcases h with ⟨h, h', -⟩ | ⟨h, h', -⟩
        · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
        · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
            (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
      · rw [show (1 - -y₀ / (y₁ - y₀)) * x₀ + -y₀ / (y₁ - y₀) * x₁ =
          (x₀ * y₁ - x₁ * y₀) / (y₁ - y₀) by field_simp; ring]
        rcases h with ⟨h, h', hD⟩ | ⟨h, h', hD⟩
        · exact div_pos hD (by linarith)
        · exact div_pos_of_neg_of_neg hD (by linarith)
  set D := a₀ * b₁ - a₁ * b₀ with hD
  have hD' : b₀ * a₁ - b₁ * a₀ = -D := by rw [hD]; ring
  have hD0 : D = 0 → 0 < b₀ * b₁ ∧ 0 < a₀ * a₁ := by
    intro h0
    have key : ∀ {x₀ x₁ y₀ y₁ : ℝ}, y₀ ≠ 0 → y₁ ≠ 0 → x₀ * y₁ - x₁ * y₀ = 0 →
        (∀ s ∈ Ioo (0 : ℝ) 1, (1 - s) * y₀ + s * y₁ = 0 → (1 - s) * x₀ + s * x₁ ≠ 0) →
        0 < y₀ * y₁ := by
      intro x₀ x₁ y₀ y₁ hy₀ hy₁ h hn
      by_contra hc
      have hneg : y₀ * y₁ < 0 := (not_lt.1 hc).lt_of_ne (mul_ne_zero hy₀ hy₁)
      have hd : y₁ - y₀ ≠ 0 := fun he => by
        rw [show y₁ = y₀ by linarith] at hneg
        nlinarith [mul_self_nonneg y₀]
      refine hn (-y₀ / (y₁ - y₀)) ?_ (by field_simp; ring) ?_
      · rcases mul_neg_iff.1 hneg with ⟨h, h'⟩ | ⟨h, h'⟩
        · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
            (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
        · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
      · field_simp
        linear_combination h
    exact ⟨key hb₀ hb₁ h0 fun s hs h h' => hne s hs h' h,
      key ha₀ ha₁ (by rw [hD'] at *; linarith) hne⟩
  simp only [cross hb₀ hb₁, cross ha₀ ha₁, ← hD, hD', Left.neg_pos_iff, Left.neg_neg_iff]
  rcases ha₀.lt_or_gt with h₁ | h₁ <;> rcases ha₁.lt_or_gt with h₂ | h₂ <;>
    rcases hb₀.lt_or_gt with h₃ | h₃ <;> rcases hb₁.lt_or_gt with h₄ | h₄ <;>
    rcases lt_trichotomy D 0 with h₅ | h₅ | h₅ <;>
    simp only [h₁, h₁.not_gt, h₂, h₂.not_gt, h₃, h₃.not_gt, h₄, h₄.not_gt, h₅, and_self,
      and_true, true_and, and_false, false_and, or_false, false_or, or_self, if_true, if_false,
      lt_self_iff_false,
      zero_add, add_zero] <;>
    first
      | done
      | decide
      | (exfalso; nlinarith)
      | (exfalso; have := hD0 h₅; nlinarith)
      | simp [h₅.not_gt]


/-- The open cone of a triangle lies in its cone. -/
theorem openCone_subset_coneHull (v : α → E3) (t : Finset α) : openCone v t ⊆ coneHull v t :=
  fun _ ⟨w, hw, he⟩ => ⟨w, fun a ha => (hw a ha).le, he⟩

/-- An open cone is convex. -/
theorem convex_openCone (v : α → E3) (t : Finset α) : Convex ℝ (openCone v t) := by
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ r s hr hs hrs
  refine ⟨fun a => r * w a + s * w' a, fun a ha => ?_, ?_⟩
  · rcases hr.lt_or_eq with h | h
    · linarith [mul_pos h (hw a ha), mul_nonneg hs (hw' a ha).le]
    · simp [← h, show s = 1 by linarith, hw' a ha]
  · simp only [Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]

/-- The open cone of a triangle is not empty. -/
theorem openCone_nonempty (v : α → E3) (t : Finset α) : (openCone v t).Nonempty :=
  ⟨_, fun _ => 1, fun _ _ => one_pos, rfl⟩

/-- Two vectors span a proper subspace. -/
theorem span_pair_ne_top (x y : E3) : Submodule.span ℝ ({x, y} : Set E3) ≠ ⊤ := by
  classical
  intro hb
  have h2 : Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set E3)) ≤ 2 := by
    have := finrank_span_finset_le_card (R := ℝ) ({x, y} : Finset E3)
    simp only [Finset.coe_pair] at this
    exact this.trans Finset.card_le_two
  rw [hb, finrank_top, finrank_euclideanSpace_fin] at h2
  omega

/-- An open set has a point outside countably many proper subspaces. -/
theorem exists_notMem_of_countable {U : Set E3} (hU : IsOpen U) (hne : U.Nonempty)
    {S : Set (Submodule ℝ E3)} (hS : S.Countable) (hproper : ∀ W ∈ S, W ≠ ⊤) :
    ∃ u ∈ U, ∀ W ∈ S, u ∉ W := by
  by_contra hcon
  push Not at hcon
  have h0 : volume (⋃ W ∈ S, (W : Set E3)) = 0 :=
    (measure_biUnion_null_iff hS).2 fun W hW => Measure.addHaar_submodule _ W (hproper W hW)
  exact (hU.measure_pos volume hne).ne' (measure_mono_null (fun u hu => by
    obtain ⟨W, hW, huW⟩ := hcon u hu
    exact mem_iUnion₂.2 ⟨W, hW, huW⟩) h0)

/-- Coordinates for three independent vectors. -/
theorem exists_coord {q x y : E3} (hxy : LinearIndependent ℝ ![x, y])
    (hq : q ∉ Submodule.span ℝ ({x, y} : Set E3)) :
    ∃ F G H : E3 →ₗ[ℝ] ℝ, (∀ u, u = F u • q + G u • x + H u • y) ∧
      ∀ r s t : ℝ, F (r • q + s • x + t • y) = r ∧ G (r • q + s • x + t • y) = s ∧
        H (r • q + s • x + t • y) = t := by
  have hli : LinearIndependent ℝ (![q, x, y] : Fin 3 → E3) := by
    refine linearIndependent_finCons.2 ⟨hxy, ?_⟩
    rwa [Matrix.range_cons_cons_empty]
  set B := basisOfLinearIndependentOfCardEqFinrank hli (by simp) with hB
  have hBi : ⇑B = ![q, x, y] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  refine ⟨B.coord 0, B.coord 1, B.coord 2, fun u => ?_, fun r s t => ?_⟩
  · conv_lhs => rw [← B.sum_repr u]
    simp [Fin.sum_univ_three, hBi]
  · have e0 : q = B 0 := by simp [hBi]
    have e1 : x = B 1 := by simp [hBi]
    have e2 : y = B 2 := by simp [hBi]
    rw [e0, e1, e2]
    simp [Module.Basis.coord_apply]

namespace IsConeTiling

variable {v : α → E3} {Ω : Set E3} {T : Set (Finset α)}

/-- A positive combination over part of a triangle that lies in the cone of a triangle has the
same coordinates there. -/
theorem subset_of_mem_openCone (h : IsConeTiling v Ω T) {t t' e : Finset α} (ht : t ∈ T)
    (ht' : t' ∈ T) (het : e ⊆ t) {w w' : α → ℝ} (hw : ∀ a ∈ e, 0 < w a)
    (hw' : ∀ a ∈ t', 0 ≤ w' a) (he : ∑ a ∈ e, w a • v a = ∑ a ∈ t', w' a • v a) :
    ∀ a ∈ e, a ∈ t' ∧ w' a = w a := by
  classical
  intro a ha
  have h1 : ∑ b ∈ t, (if b ∈ e then w b else 0) • v b = ∑ b ∈ e, w b • v b := by
    rw [← Finset.sum_subset het fun b _ hb => by simp [hb]]
    exact Finset.sum_congr rfl fun b hb => by rw [if_pos hb]
  have := h.coord_eq t ht t' ht' _ w' (fun b _ => ?_) hw' (h1.trans he) a (het ha)
    (by simpa [ha] using hw a ha)
  · simpa [ha] using this
  · split_ifs with hb
    exacts [(hw b hb).le, le_rfl]

/-- An open cone of a triangle misses the cones of edges. -/
theorem notMem_coneHull_edge (h : IsConeTiling v Ω T) {t t' e : Finset α} (ht : t ∈ T)
    (ht' : t' ∈ T) (het : e ⊆ t') (hcard : e.card < 3) {u : E3} (hu : u ∈ openCone v t) :
    u ∉ coneHull v e := by
  classical
  rintro ⟨w', hw', he'⟩
  obtain ⟨w, hw, he⟩ := hu
  have h1 : u = ∑ b ∈ t', (if b ∈ e then w' b else 0) • v b := by
    rw [he', ← Finset.sum_subset het fun b _ hb => by simp [hb]]
    exact Finset.sum_congr rfl fun b hb => by rw [if_pos hb]
  have key := h.subset_of_mem_openCone ht ht' subset_rfl hw (fun b _ => by
    split_ifs with hb
    exacts [hw' b hb, le_rfl]) (he.symm.trans h1)
  have hsub : t ⊆ e := fun b hb => by
    by_contra hbe
    have := (key b hb).2
    rw [if_neg hbe] at this
    linarith [hw b hb]
  have := Finset.card_le_card hsub
  rw [h.card_eq t ht] at this
  omega

/-- The open cone of a triangle is open. -/
theorem isOpen_openCone (h : IsConeTiling v Ω T) {t : Finset α} (ht : t ∈ T) :
    IsOpen (openCone v t) := by
  classical
  set f : (↥t → ℝ) →ₗ[ℝ] E3 := Fintype.linearCombination ℝ fun a => v a with hf
  have hinj : Function.Injective f :=
    (linearIndependent_iff_injective_fintypeLinearCombination).1 (h.linearIndepOn t ht)
  have hsurj : Function.Surjective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [h.card_eq t ht])).1 hinj
  have he : openCone v t = f '' {w | ∀ a, 0 < w a} := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun a => w a, fun a => hw a a.2, ?_⟩
      simp only [hf, Fintype.linearCombination_apply]
      exact Finset.sum_coe_sort t fun a => w a • v a
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun a => if ha : a ∈ t then w ⟨a, ha⟩ else 1, fun a ha => by simp [ha, hw _], ?_⟩
      simp only [hf, Fintype.linearCombination_apply]
      rw [← Finset.sum_coe_sort t]
      exact Finset.sum_congr rfl fun a _ => by simp
  rw [he]
  refine f.isOpenMap_of_finiteDimensional hsurj _ ?_
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun a => isOpen_lt continuous_const (continuous_apply a)

/-- There are countably many triangles. -/
theorem countable (h : IsConeTiling v Ω T) : T.Countable := by
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := openCone v) (fun t ht t' ht' hne => ?_)
    (fun t ht => h.isOpen_openCone ht) fun t _ => openCone_nonempty v t
  refine Set.disjoint_left.2 fun u hu hu' => hne ?_
  obtain ⟨w, hw, he⟩ := hu
  obtain ⟨w', hw', he'⟩ := hu'
  refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [h.card_eq t ht, h.card_eq t' ht'])
  exact (h.subset_of_mem_openCone ht ht' subset_rfl hw (fun b hb => (hw' b hb).le)
    (he.symm.trans he') a ha).1

end IsConeTiling

variable [DecidableEq α]

/-- The open cone of a pair. -/
theorem mem_openCone_pair (v : α → E3) {a b : α} (hab : a ≠ b) {u : E3} :
    u ∈ openCone v {a, b} ↔ ∃ s > 0, ∃ t > 0, u = (s : ℝ) • v a + (t : ℝ) • v b := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w a, hw a (by simp), w b, hw b (by simp), Finset.sum_pair hab⟩
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨fun x => if x = a then s else t, fun x _ => ?_, ?_⟩
    · show (0 : ℝ) < if x = a then s else t
      split_ifs
      exacts [hs, ht]
    · rw [Finset.sum_pair hab]
      simp [hab.symm]

/-- Membership of a join in coordinates. -/
theorem mem_joinCone_pair {q : E3} (v : α → E3) {a b : α} (hab : a ≠ b) {F G H : E3 →ₗ[ℝ] ℝ}
    (hrep : ∀ u, u = F u • q + G u • v a + H u • v b)
    (huniq : ∀ r s t : ℝ, F (r • q + s • v a + t • v b) = r ∧
      G (r • q + s • v a + t • v b) = s ∧ H (r • q + s • v a + t • v b) = t) {u : E3} :
    u ∈ joinCone q v {a, b} ↔ 0 < F u ∧ 0 < G u ∧ 0 < H u := by
  constructor
  · rintro ⟨r, hr, y, hy, rfl⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := (mem_openCone_pair v hab).1 hy
    rw [← add_assoc, (huniq r s t).1, (huniq r s t).2.1, (huniq r s t).2.2]
    exact ⟨hr, hs, ht⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, h1, _, (mem_openCone_pair v hab).2 ⟨_, h2, _, h3, rfl⟩,
      (hrep u).trans (add_assoc _ _ _)⟩

namespace IsConeTiling

variable {v : α → E3} {Ω : Set E3} {T : Set (Finset α)}

/-- The two vectors of an edge are independent. -/
theorem linearIndependent_edge (h : IsConeTiling v Ω T) {t : Finset α} (ht : t ∈ T) {a b : α}
    (hab : a ≠ b) (hsub : ({a, b} : Finset α) ⊆ t) : LinearIndependent ℝ ![v a, v b] := by
  have h2 : LinearIndepOn ℝ v ({a, b} : Set α) :=
    (h.linearIndepOn t ht).mono (by
      rw [← Finset.coe_pair]
      exact Finset.coe_subset.2 hsub)
  rwa [LinearIndependent.pair_iff, ← LinearIndepOn.pair_iff v hab]

/-- **The parity of the cones over a cycle is constant in a triangle.** -/
theorem coneCount_eq (h : IsConeTiling v Ω T) (z : Finset (Finset α))
    (hz : ∀ e ∈ z, e.card = 2 ∧ ∃ t ∈ T, e ⊆ t)
    (heven : ∀ x, Even (z.filter (x ∈ ·)).card) {q : E3}
    (hq : ∀ e ∈ z, q ∉ Submodule.span ℝ (v '' (e : Set α))) {t : Finset α} (ht : t ∈ T)
    {p₀ p₁ : E3} (hp₀ : p₀ ∈ openCone v t) (hp₁ : p₁ ∈ openCone v t)
    (hoff₀ : ∀ e ∈ z, ∀ a ∈ e, p₀ ∉ Submodule.span ℝ ({q, v a} : Set E3))
    (hoff₁ : ∀ e ∈ z, ∀ a ∈ e, p₁ ∉ Submodule.span ℝ ({q, v a} : Set E3))
    (hseg : ∀ s ∈ Ioo (0 : ℝ) 1, (1 - s) • p₀ + s • p₁ ∉ Submodule.span ℝ ({q} : Set E3)) :
    coneCount q v z p₁ = coneCount q v z p₀ := by
  classical
  let J : α → ZMod 2 := fun a => if ∃ s ∈ Ioo (0 : ℝ) 1, ∃ r > 0, ∃ ρ > 0,
    (1 - s) • p₀ + s • p₁ = (r : ℝ) • q + (ρ : ℝ) • v a then 1 else 0
  have hedge : ∀ e ∈ z, (joinCone q v e).indicator (fun _ => (1 : ZMod 2)) p₁ +
      (joinCone q v e).indicator (fun _ => 1) p₀ = ∑ a ∈ e, J a := by
    intro e he
    obtain ⟨hcard, t', ht', het⟩ := hz e he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
    have hq' := hq _ he
    rw [Finset.coe_pair, image_pair] at hq'
    obtain ⟨F, G, H, hrep, huniq⟩ := exists_coord (h.linearIndependent_edge ht' hab het) hq'
    have hG : ∀ {p : E3}, p ∉ Submodule.span ℝ ({q, v b} : Set E3) → G p ≠ 0 := fun {p} hp h0 =>
      hp (Submodule.mem_span_pair.2 ⟨F p, H p, by
        conv_rhs => rw [hrep p, h0, zero_smul, add_zero]⟩)
    have hH : ∀ {p : E3}, p ∉ Submodule.span ℝ ({q, v a} : Set E3) → H p ≠ 0 := fun {p} hp h0 =>
      hp (Submodule.mem_span_pair.2 ⟨F p, G p, by
        conv_rhs => rw [hrep p, h0, zero_smul, add_zero]⟩)
    set σ : ℝ → E3 := fun s => (1 - s) • p₀ + s • p₁ with hσ
    have hlin : ∀ (L : E3 →ₗ[ℝ] ℝ) (s : ℝ), L (σ s) = (1 - s) * L p₀ + s * L p₁ := fun L s => by
      simp [hσ]
    have hσt : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ openCone v t := fun s hs =>
      convex_openCone v t hp₀ hp₁ (by linarith [hs.2]) hs.1 (by ring)
    -- the coordinate along `q` does not vanish over the closed sector
    have hS : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ G (σ s) → 0 ≤ H (σ s) → F (σ s) ≠ 0 := by
      intro s hs h1 h2 h0
      refine h.notMem_coneHull_edge ht ht' het (by omega) (hσt s hs)
        ⟨fun x => if x = a then G (σ s) else H (σ s), fun x _ => ite_nonneg h1 h2, ?_⟩
      rw [Finset.sum_pair hab]
      simp only [if_true, if_neg hab.symm]
      conv_lhs => rw [hrep (σ s), h0, zero_smul, zero_add]
    have hsign : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, 0 ≤ G (σ s) → 0 ≤ H (σ s) →
        0 ≤ G (σ s') → 0 ≤ H (σ s') → 0 < F (σ s) → 0 < F (σ s') := by
      intro s hs s' hs' g1 g2 g3 g4 hF
      by_contra hn
      have hn' : F (σ s') < 0 := (not_lt.1 hn).lt_of_ne (hS s' hs' g3 g4)
      set r := F (σ s) / (F (σ s) - F (σ s')) with hr
      have hr0 : 0 ≤ r := div_nonneg hF.le (by linarith)
      have hr1 : r ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have hmix : σ ((1 - r) * s + r * s') = (1 - r) • σ s + r • σ s' := by
        simp only [hσ]
        module
      have hmid : (1 - r) * s + r * s' ∈ Icc (0 : ℝ) 1 := by
        simpa using convex_Icc (0 : ℝ) 1 hs hs' (show 0 ≤ 1 - r by linarith) hr0 (by ring)
      refine hS _ hmid ?_ ?_ ?_
      all_goals rw [hmix, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      · exact add_nonneg (mul_nonneg (by linarith) g1) (mul_nonneg hr0 g3)
      · exact add_nonneg (mul_nonneg (by linarith) g2) (mul_nonneg hr0 g4)
      · rw [hr]
        field_simp [show F (σ s) - F (σ s') ≠ 0 by linarith]
        ring
    have hab0 : ∀ s ∈ Ioo (0 : ℝ) 1, (1 - s) * G p₀ + s * G p₁ = 0 →
        (1 - s) * H p₀ + s * H p₁ ≠ 0 := fun s hs h1 h2 => by
      refine hseg s hs (Submodule.mem_span_singleton.2 ⟨F (σ s), ?_⟩)
      conv_rhs => rw [show (1 - s) • p₀ + s • p₁ = σ s from rfl, hrep (σ s)]
      rw [← hlin] at h1 h2
      simp [h1, h2]
    have hmem : ∀ c : α, (c = a ∨ c = b) →
        ((∃ s ∈ Ioo (0 : ℝ) 1, ∃ r > 0, ∃ ρ > 0,
          (1 - s) • p₀ + s • p₁ = (r : ℝ) • q + (ρ : ℝ) • v c) ↔
        ∃ s ∈ Ioo (0 : ℝ) 1, 0 < F (σ s) ∧
          (c = a ∧ H (σ s) = 0 ∧ 0 < G (σ s) ∨ c = b ∧ G (σ s) = 0 ∧ 0 < H (σ s))) := by
      intro c hc
      refine exists_congr fun s => and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨r, hr, ρ, hρ, hs⟩
        change σ s = _ at hs
        rcases hc with rfl | rfl
        · have e := huniq r ρ 0
          rw [zero_smul, add_zero, ← hs] at e
          exact ⟨e.1 ▸ hr, Or.inl ⟨rfl, e.2.2, e.2.1 ▸ hρ⟩⟩
        · have e := huniq r 0 ρ
          rw [zero_smul, add_zero, ← hs] at e
          exact ⟨e.1 ▸ hr, Or.inr ⟨rfl, e.2.1, e.2.2 ▸ hρ⟩⟩
      · rintro ⟨hF, ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩⟩
        · exact ⟨_, hF, _, h1, by
            conv_lhs => rw [show (1 - s) • p₀ + s • p₁ = σ s from rfl, hrep (σ s)]
            simp [h0]⟩
        · exact ⟨_, hF, _, h1, by
            conv_lhs => rw [show (1 - s) • p₀ + s • p₁ = σ s from rfl, hrep (σ s)]
            simp [h0]⟩
    have hσ0 : σ 0 = p₀ := by simp [hσ]
    have hσ1 : σ 1 = p₁ := by simp [hσ]
    rw [Finset.sum_pair hab]
    simp only [J, hmem a (Or.inl rfl), hmem b (Or.inr rfl),
      hab, hab.symm, false_and, true_and, or_false, false_or, indicator_apply,
      mem_joinCone_pair v hab hrep huniq]
    by_cases hpos : ∃ s ∈ Icc (0 : ℝ) 1, 0 ≤ G (σ s) ∧ 0 ≤ H (σ s) ∧ 0 < F (σ s)
    · obtain ⟨s₀, hs₀, g1, g2, hF₀⟩ := hpos
      have hall : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ G (σ s) → 0 ≤ H (σ s) → 0 < F (σ s) :=
        fun s hs g3 g4 => hsign s₀ hs₀ s hs g1 g2 g3 g4 hF₀
      have hend : ∀ s ∈ Icc (0 : ℝ) 1, (0 < F (σ s) ∧ 0 < G (σ s) ∧ 0 < H (σ s)) ↔
          0 < G (σ s) ∧ 0 < H (σ s) := fun s hs =>
        ⟨fun h => h.2, fun h => ⟨hall s hs h.1.le h.2.le, h⟩⟩
      have hint : ∀ {L M : E3 →ₗ[ℝ] ℝ}, (L = G ∧ M = H ∨ L = H ∧ M = G) →
          ((∃ s ∈ Ioo (0 : ℝ) 1, 0 < F (σ s) ∧ M (σ s) = 0 ∧ 0 < L (σ s)) ↔
            ∃ s ∈ Ioo (0 : ℝ) 1, (1 - s) * M p₀ + s * M p₁ = 0 ∧
              0 < (1 - s) * L p₀ + s * L p₁) := by
        intro L M hLM
        refine exists_congr fun s => and_congr_right fun hs => ?_
        rw [← hlin, ← hlin]
        refine ⟨fun h => h.2, fun h => ⟨hall s (Ioo_subset_Icc_self hs) ?_ ?_, h⟩⟩ <;>
          rcases hLM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h.2.le, h.1.ge, h.1.ge, h.2.le]
      rw [← hσ1, ← hσ0]
      simp only [hend 1 (by simp), hend 0 (by simp)]
      rw [hσ1, hσ0]
      simp only [hint (Or.inl ⟨rfl, rfl⟩), hint (Or.inr ⟨rfl, rfl⟩)]
      exact ite_add_ite_quadrant (hG (hoff₀ _ he b (by simp))) (hG (hoff₁ _ he b (by simp)))
        (hH (hoff₀ _ he a (by simp))) (hH (hoff₁ _ he a (by simp))) hab0
    · push Not at hpos
      rw [if_neg, if_neg, if_neg, if_neg]
      · rintro ⟨s, hs, h1, h2, h3⟩
        linarith [hpos s (Ioo_subset_Icc_self hs) h2.ge h3.le]
      · rintro ⟨s, hs, h1, h2, h3⟩
        linarith [hpos s (Ioo_subset_Icc_self hs) h3.le h2.ge]
      · rintro ⟨h1, h2, h3⟩
        rw [← hσ0] at h1 h2 h3
        linarith [hpos 0 (by simp) h2.le h3.le]
      · rintro ⟨h1, h2, h3⟩
        rw [← hσ1] at h1 h2 h3
        linarith [hpos 1 (by simp) h2.le h3.le]
  rw [← CharTwo.add_eq_zero, coneCount, coneCount, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl hedge]
  rw [Finset.sum_comm' (s' := fun a => z.filter (a ∈ ·)) (t' := z.biUnion id) fun e a => by
    simp only [Finset.mem_filter, Finset.mem_biUnion, id]
    exact ⟨fun h => ⟨h, e, h⟩, fun h => h.1⟩]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨k, hk⟩ := heven a
  rw [Finset.sum_const, hk, add_nsmul, CharTwo.add_self_eq_zero]

end IsConeTiling

end LowDimensionalTopology.Polyhedron
