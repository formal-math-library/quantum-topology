/-
The points of the tetrahedra of an ordered gluing other than their vertices.
-/
import Canon.Ptolemy.ToManifold
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Monotone.Defs

/-!
# The complement of the vertices of an ordered gluing

In an ordered gluing two points of tetrahedra that are identified have the same coordinates up to
a relabelling that is increasing on the labels of nonzero coordinates, and this relabelling is
unique there. Points near one of two identified points follow the identifications of that point.

## Main results

* `TetrahedralGluing.isQuotientMap_idealMk`: the complement of the vertices as a quotient.
* `TetrahedralGluing.Carries.unique`: the relabelling is unique on the support.
* `TetrahedralGluing.Gap`, `TetrahedralGluing.Close`: neighbourhoods.
* `TetrahedralGluing.segment`: segments in a tetrahedron.
-/

noncomputable section

open Set Topology

universe v

namespace TetrahedralGluing

variable {τ : Type v} (g : TetrahedralGluing τ)

/-- A point of one of the tetrahedra that is not a vertex. -/
abbrev IdealPoint (τ : Type v) : Type v :=
  {z : Σ _ : τ, stdSimplex ℝ (Fin 4) // ∀ i, (z.2 : Fin 4 → ℝ) i ≠ 1}

/-- The barycentric coordinates of a point. -/
abbrev IdealPoint.coord (z : IdealPoint τ) : Fin 4 → ℝ :=
  z.1.2.1

lemma IdealPoint.coord_lt_one (z : IdealPoint τ) (i : Fin 4) : z.coord i < 1 :=
  lt_of_le_of_ne ((Finset.single_le_sum (fun j _ => z.1.2.2.1 j) (Finset.mem_univ i)).trans_eq
    z.1.2.2.2) (z.2 i)

lemma IdealPoint.ext {z z' : IdealPoint τ} (ht : z.1.1 = z'.1.1) (hx : z.coord = z'.coord) :
    z = z' := by
  obtain ⟨⟨t, x⟩, h⟩ := z
  obtain ⟨⟨t', x'⟩, h'⟩ := z'
  obtain rfl : t = t' := ht
  obtain rfl : x = x' := Subtype.ext hx
  rfl

/-- At least two coordinates are nonzero. -/
lemma IdealPoint.exists_two (z : IdealPoint τ) :
    ∃ i j, i < j ∧ z.coord i ≠ 0 ∧ z.coord j ≠ 0 := by
  by_contra! h
  have h1 : ∑ i, z.coord i = 1 := z.1.2.2.2
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  refine z.2 i ?_
  refine (Finset.sum_eq_single i ?_ ?_).symm.trans h1
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hlt | hlt
    · by_contra hj
      exact hi (h j i hlt hj)
    · exact h i j hlt hi
  · exact fun hi' => absurd (Finset.mem_univ i) hi'

/-- The point of the complement of the vertices given by a point of a tetrahedron. -/
def idealMk (z : IdealPoint τ) : ↥(g.idealVerticesᶜ) :=
  ⟨Quot.mk _ z.1, not_mem_idealVertices g z.2⟩

lemma isCornerPoint_iff_mem {p : g.space} : g.IsCornerPoint p ↔ p ∈ g.idealVertices := by
  refine ⟨fun h => ?_, isCornerPoint_of_mem⟩
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep p
  obtain ⟨i, hi : x.1 i = 1⟩ := h
  refine ⟨(t, i), congrArg (Quot.mk _) (congrArg (Sigma.mk t) (Subtype.ext (funext fun j => ?_)))⟩
  rcases eq_or_ne j i with rfl | hne
  · simp [hi]
  · have h2 := x.2.2
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hi] at h2
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => x.2.1 k).1 (by linarith) j
      (Finset.mem_erase.2 ⟨hne, Finset.mem_univ j⟩)
    simp [hne, h0]

lemma ne_one_of_notMem {z : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk g.Glued z ∉ g.idealVertices) (i : Fin 4) : (z.2 : Fin 4 → ℝ) i ≠ 1 :=
  fun hi => h (g.isCornerPoint_iff_mem.1 ⟨i, hi⟩)

lemma idealMk_surjective : Function.Surjective g.idealMk := by
  rintro ⟨p, hp⟩
  obtain ⟨z, rfl⟩ := Quot.exists_rep p
  exact ⟨⟨z, g.ne_one_of_notMem hp⟩, rfl⟩

lemma continuous_idealMk : Continuous g.idealMk :=
  (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _

lemma isQuotientMap_idealMk : IsQuotientMap g.idealMk := by
  have hopen : IsOpen (g.idealVerticesᶜ : Set g.space) :=
    (isClosed_of_subset_idealVertices subset_rfl).isOpen_compl
  have hq : IsQuotientMap ((g.idealVerticesᶜ).restrictPreimage (Quot.mk g.Glued)) :=
    isQuotientMap_quot_mk.restrictPreimage_isOpen hopen
  let e : IdealPoint τ ≃ₜ ↥(Quot.mk g.Glued ⁻¹' g.idealVerticesᶜ) :=
    Homeomorph.setCongr (s := {z : Σ _ : τ, stdSimplex ℝ (Fin 4) | ∀ i, (z.2 : Fin 4 → ℝ) i ≠ 1})
      (Set.ext fun z => ⟨fun h => not_mem_idealVertices g h, fun h => g.ne_one_of_notMem h⟩)
  exact hq.comp e.isQuotientMap

/-- Induction along the identifications of points that are not vertices. -/
lemma idealMk_induction {R : IdealPoint τ → IdealPoint τ → Prop} (hrefl : ∀ z, R z z)
    (hsymm : ∀ z z', R z z' → R z' z) (htrans : ∀ z z' z'', R z z' → R z' z'' → R z z'')
    (hstep : ∀ z z' : IdealPoint τ, g.Glued z.1 z'.1 → R z z') {z z' : IdealPoint τ}
    (h : g.idealMk z = g.idealMk z') : R z z' := by
  suffices ∀ a b, Relation.EqvGen g.Glued a b → ∀ (ha : ∀ i, (a.2 : Fin 4 → ℝ) i ≠ 1)
      (hb : ∀ i, (b.2 : Fin 4 → ℝ) i ≠ 1), R ⟨a, ha⟩ ⟨b, hb⟩ from
    this _ _ (Quot.eqvGen_exact (congrArg Subtype.val h)) z.2 z'.2
  intro a b hab
  induction hab with
  | rel a b hab => exact fun ha hb => hstep ⟨a, ha⟩ ⟨b, hb⟩ hab
  | refl a => exact fun ha _ => hrefl ⟨a, ha⟩
  | symm a b _ ih => exact fun ha hb => hsymm _ _ (ih hb ha)
  | trans a b c hab _ ih₁ ih₂ =>
    intro ha hc
    have hb : ∀ i, (b.2 : Fin 4 → ℝ) i ≠ 1 :=
      g.ne_one_of_notMem (Quot.eqvGen_sound hab ▸ not_mem_idealVertices g ha)
    exact htrans _ ⟨b, hb⟩ _ (ih₁ ha hb) (ih₂ hb hc)

/-- The relabelling `φ` carries `x` to `y` and is increasing on the labels of nonzero
coordinates. -/
def Carries (φ : Equiv.Perm (Fin 4)) (x y : Fin 4 → ℝ) : Prop :=
  (∀ i, y (φ i) = x i) ∧ ∀ i j, x i ≠ 0 → x j ≠ 0 → i < j → φ i < φ j

lemma Carries.refl (x : Fin 4 → ℝ) : Carries 1 x x :=
  ⟨fun _ => rfl, fun _ _ _ _ h => h⟩

lemma Carries.symm {φ : Equiv.Perm (Fin 4)} {x y : Fin 4 → ℝ} (h : Carries φ x y) :
    Carries φ⁻¹ y x := by
  refine ⟨fun i => ?_, fun i j hi hj hij => ?_⟩
  · rw [← h.1 (φ⁻¹ i), Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  · rw [Equiv.Perm.coe_inv]
    rcases lt_trichotomy (φ.symm i) (φ.symm j) with hlt | heq | hgt
    · exact hlt
    · exact absurd (φ.symm.injective heq) hij.ne
    · have := h.2 (φ.symm j) (φ.symm i) (by rwa [← h.1, Equiv.apply_symm_apply])
        (by rwa [← h.1, Equiv.apply_symm_apply]) hgt
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact absurd this hij.not_gt

lemma Carries.trans {φ ψ : Equiv.Perm (Fin 4)} {x y z : Fin 4 → ℝ} (h : Carries φ x y)
    (h' : Carries ψ y z) : Carries (ψ * φ) x z :=
  ⟨fun i => (h'.1 (φ i)).trans (h.1 i), fun i j hi hj hij =>
    h'.2 _ _ (by rwa [h.1]) (by rwa [h.1]) (h.2 i j hi hj hij)⟩

lemma eq_of_increasing : ∀ (φ : Equiv.Perm (Fin 4)) (S : Finset (Fin 4)),
    (∀ i, φ i ∈ S ↔ i ∈ S) → (∀ i ∈ S, ∀ j ∈ S, i < j → φ i < φ j) → ∀ i ∈ S, φ i = i := by
  decide

/-- The relabelling is unique on the labels of nonzero coordinates. -/
lemma Carries.unique {φ ψ : Equiv.Perm (Fin 4)} {x y : Fin 4 → ℝ} (h : Carries φ x y)
    (h' : Carries ψ x y) {i : Fin 4} (hi : x i ≠ 0) : φ i = ψ i := by
  classical
  have hc := h.trans h'.symm
  have := eq_of_increasing (ψ⁻¹ * φ) (Finset.univ.filter fun j => x j ≠ 0)
    (fun j => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hc.1 j])
    (fun a ha b hb => hc.2 a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2) i
    (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
  rw [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_eq] at this
  exact this

lemma carries_of_glued (hord : g.IsOrdered) {z z' : IdealPoint τ} {a : Fin 4} (ha : z.coord a = 0)
    (hc : ∀ c, z'.coord (g.vertexMap (z.1.1, a) c) = z.coord c) :
    Carries (g.vertexMap (z.1.1, a)) z.coord z'.coord :=
  ⟨hc, fun i j hi hj hij => hord (z.1.1, a) i j (fun e => hi (by rw [e]; exact ha))
    (fun e => hj (by rw [e]; exact ha)) hij⟩

/-- Distinct coordinates of `x`, and nonzero ones and `0`, differ by at least `2 δ`. -/
def Gap (δ : ℝ) (x : Fin 4 → ℝ) : Prop :=
  0 < δ ∧ δ < 1 / 6 ∧ (∀ i j, x i ≠ x j → 2 * δ ≤ |x i - x j|) ∧ ∀ i, x i ≠ 0 → 2 * δ ≤ |x i|

lemma Gap.mono {δ δ' : ℝ} {x : Fin 4 → ℝ} (h : Gap δ x) (h0 : 0 < δ') (hle : δ' ≤ δ) :
    Gap δ' x :=
  ⟨h0, hle.trans_lt h.2.1, fun i j hij => le_trans (by linarith) (h.2.2.1 i j hij),
    fun i hi => le_trans (by linarith) (h.2.2.2 i hi)⟩

lemma exists_gap (x : Fin 4 → ℝ) : ∃ δ, Gap δ x := by
  classical
  let F : Finset ℝ := ((Finset.univ.image fun p : Fin 4 × Fin 4 => |x p.1 - x p.2|) ∪
    (Finset.univ.image fun i => |x i|) ∪ {1 / 4}).filter (0 < ·)
  have hne : F.Nonempty := ⟨1 / 4, by simp [F]⟩
  refine ⟨F.min' hne / 2, half_pos (Finset.mem_filter.1 (F.min'_mem hne)).2,
    lt_of_le_of_lt (div_le_div_of_nonneg_right (F.min'_le (1 / 4) (by simp [F])) zero_le_two)
      (by norm_num), fun i j hij => ?_, fun i hi => ?_⟩
  · have := F.min'_le |x i - x j| (by simp [F, sub_eq_zero, hij])
    linarith
  · have := F.min'_le |x i| (by simp [F, hi])
    linarith

lemma Gap.carries {δ : ℝ} {φ : Equiv.Perm (Fin 4)} {x y : Fin 4 → ℝ} (h : Gap δ x)
    (hφ : Carries φ x y) : Gap δ y := by
  refine ⟨h.1, h.2.1, fun i j hij => ?_, fun i hi => ?_⟩
  · rw [← φ.apply_symm_apply i, ← φ.apply_symm_apply j, hφ.1, hφ.1] at hij ⊢
    exact h.2.2.1 _ _ hij
  · rw [← φ.apply_symm_apply i, hφ.1] at hi ⊢
    exact h.2.2.2 _ hi

/-- The point `y` is within `δ` of `x` in the same tetrahedron, coordinate by coordinate. -/
def Close (δ : ℝ) (y x : IdealPoint τ) : Prop :=
  y.1.1 = x.1.1 ∧ ∀ i, |y.coord i - x.coord i| < δ

lemma close_self {δ : ℝ} (h : 0 < δ) (x : IdealPoint τ) : Close δ x x :=
  ⟨rfl, fun i => by simpa using h⟩

lemma Close.ne_zero {δ : ℝ} {x y : IdealPoint τ} (hg : Gap δ x.coord) (h : Close δ y x) {i : Fin 4}
    (hi : x.coord i ≠ 0) : y.coord i ≠ 0 := fun h0 => by
  have h1 := h.2 i
  rw [h0, zero_sub, abs_neg] at h1
  linarith [hg.2.2.2 i hi, hg.1]

lemma isOpen_close (δ : ℝ) (x : IdealPoint τ) : IsOpen {y : IdealPoint τ | Close δ y x} := by
  refine continuous_subtype_val.isOpen_preimage
    {z : Σ _ : τ, stdSimplex ℝ (Fin 4) | z.1 = x.1.1 ∧ ∀ i, |(z.2 : Fin 4 → ℝ) i - x.coord i| < δ}
    (isOpen_sigma_iff.2 fun t => ?_)
  by_cases ht : t = x.1.1
  · have : (Sigma.mk t ⁻¹' {z : Σ _ : τ, stdSimplex ℝ (Fin 4) |
        z.1 = x.1.1 ∧ ∀ i, |(z.2 : Fin 4 → ℝ) i - x.coord i| < δ}) =
        ⋂ i, {w : stdSimplex ℝ (Fin 4) | |(w : Fin 4 → ℝ) i - x.coord i| < δ} := by
      ext w; simp [ht]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      ((((continuous_apply i).comp continuous_subtype_val).sub continuous_const).abs)
      continuous_const
  · convert isOpen_empty
    ext w; simp [ht]

/-- A coordinate over `2 / 3` is the only one. -/
lemma IdealPoint.eq_of_two_thirds_lt (z : IdealPoint τ) {i j : Fin 4} (hi : 2 / 3 < z.coord i)
    (hj : 1 / 3 < z.coord j) : i = j := by
  by_contra h
  have := (Finset.sum_le_sum_of_subset_of_nonneg (s := {i, j}) (Finset.subset_univ _)
    fun k _ _ => z.1.2.2.1 k).trans_eq z.1.2.2.2
  rw [Finset.sum_pair h] at this
  have : z.coord i + z.coord j ≤ 1 := this
  linarith

/-- The segment between two points of one tetrahedron. -/
def segment (x y : IdealPoint τ) (h : x.1.1 = y.1.1) : Path x y where
  toFun s := ⟨⟨x.1.1, ⟨fun i => (1 - (s : ℝ)) * x.coord i + (s : ℝ) * y.coord i,
      fun i => add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) (x.1.2.2.1 i))
        (mul_nonneg s.2.1 (y.1.2.2.1 i)), by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x.1.2.2.2, y.1.2.2.2]
      ring⟩⟩, fun i => ne_of_lt (by
    change (1 - (s : ℝ)) * x.coord i + (s : ℝ) * y.coord i < 1
    rcases le_total (s : ℝ) (1 / 2) with hs | hs <;>
      nlinarith [x.coord_lt_one i, y.coord_lt_one i, s.2.1, s.2.2])⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_sigmaMk.comp (Continuous.subtype_mk ?_ _)) _
    exact continuous_pi fun i => by fun_prop
  source' := IdealPoint.ext rfl (funext fun i => by simp [IdealPoint.coord])
  target' := IdealPoint.ext h (funext fun i => by simp [IdealPoint.coord])

lemma segment_coord (x y : IdealPoint τ) (h : x.1.1 = y.1.1) (s : unitInterval) (i : Fin 4) :
    (segment x y h s).coord i = (1 - (s : ℝ)) * x.coord i + (s : ℝ) * y.coord i :=
  rfl

end TetrahedralGluing

end
