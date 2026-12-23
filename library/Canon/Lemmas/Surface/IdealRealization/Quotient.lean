/-
The glued space of ideal triangles as a quotient: homeomorphisms onto it, non-compactness.
-/
import Canon.Lemmas.Surface.IdealRealization.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# The glued space of a side labelling as a quotient

* `Surface.mem_idealTriangle_iff`, `Surface.idealTriangle_sum_sq_lt_one`: membership in the ideal
  triangle in coordinates; the sum of the squares of the coordinates is less than `1` on it.
* `Surface.IdealRealization.homeomorphOfIsQuotientMap`: a quotient map from the disjoint union
  of the triangles onto a space `S` whose fibres are the gluing classes induces a homeomorphism
  from the glued space onto `S`.
* `Surface.isQuotientMap_of_closed`: a family of maps of the closed triangle into a Hausdorff
  space, sending the vertices and only them into a set `V`, gives a quotient map onto the
  complement of `V`.
* `Surface.IdealRealization.not_compactSpace`: the glued space of a non-empty family of
  triangles is not compact.
-/

open Topology

namespace Surface

variable {F E : Type*}

/-! ### The ideal triangle -/

/-- Membership in the ideal triangle, spelled out in the three barycentric coordinates. -/
theorem mem_idealTriangle_iff {x : Fin 3 → ℝ} :
    x ∈ idealTriangle ↔ (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 = 1 ∧ ∀ i, x i ≠ 1 := by
  simp only [idealTriangle, stdSimplex, Set.mem_ofPred_eq, Fin.sum_univ_three, and_assoc]

/-- The three barycentric coordinates of a point of the ideal triangle add up to `1`. -/
theorem idealTriangle_sum_three {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    x 0 + x 1 + x 2 = 1 :=
  (mem_idealTriangle_iff.1 hx).2.1

/-- A function on `Fin 3` is determined by its values at `k`, `k + 1`, `k + 2`. -/
theorem fin3_ext_cyclic {x y : Fin 3 → ℝ} (k : Fin 3) (h0 : x k = y k)
    (h1 : x (k + 1) = y (k + 1)) (h2 : x (k + 2) = y (k + 2)) : x = y := by
  funext i
  fin_cases k <;> fin_cases i <;> simp_all

/-- Two points of the ideal triangle with the same three coordinates are equal. -/
theorem idealTriangle_ext {x y : idealTriangle} (h0 : (x : Fin 3 → ℝ) 0 = (y : Fin 3 → ℝ) 0)
    (h1 : (x : Fin 3 → ℝ) 1 = (y : Fin 3 → ℝ) 1) (h2 : (x : Fin 3 → ℝ) 2 = (y : Fin 3 → ℝ) 2) :
    x = y :=
  Subtype.ext (fin3_ext_cyclic 0 h0 h1 h2)

/-- The coordinates of a point of the ideal triangle: non-negative, of sum `1`, less than `1`. -/
theorem idealTriangle_facts (x : idealTriangle) :
    0 ≤ (x : Fin 3 → ℝ) 0 ∧ 0 ≤ (x : Fin 3 → ℝ) 1 ∧ 0 ≤ (x : Fin 3 → ℝ) 2 ∧
      (x : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 = 1 ∧
      (x : Fin 3 → ℝ) 0 < 1 ∧ (x : Fin 3 → ℝ) 1 < 1 ∧ (x : Fin 3 → ℝ) 2 < 1 :=
  ⟨idealTriangle_nonneg x.2 0, idealTriangle_nonneg x.2 1, idealTriangle_nonneg x.2 2,
    idealTriangle_sum_three x.2, idealTriangle_lt_one x.2 0, idealTriangle_lt_one x.2 1,
    idealTriangle_lt_one x.2 2⟩

/-- The sum of the squares of three coordinates, written cyclically from any index. -/
theorem sum_sq_cyclic (x : Fin 3 → ℝ) (k : Fin 3) :
    x k ^ 2 + x (k + 1) ^ 2 + x (k + 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  fin_cases k <;> simp <;> ring

/-- On the ideal triangle the sum of the squares of the barycentric coordinates is less than
`1`: it equals `1` only at the vertices of the closed triangle. -/
theorem idealTriangle_sum_sq_lt_one {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1 := by
  have hs := idealTriangle_sum_three hx
  have a := idealTriangle_nonneg hx 0
  have b := idealTriangle_nonneg hx 1
  have c := idealTriangle_nonneg hx 2
  have a1 := idealTriangle_lt_one hx 0
  have b1 := idealTriangle_lt_one hx 1
  have c1 := idealTriangle_lt_one hx 2
  have pa := mul_nonneg a (sub_nonneg.2 a1.le)
  have pb := mul_nonneg b (sub_nonneg.2 b1.le)
  have pc := mul_nonneg c (sub_nonneg.2 c1.le)
  by_contra hcon
  push Not at hcon
  have ea : x 0 * (1 - x 0) = 0 := by nlinarith
  have eb : x 1 * (1 - x 1) = 0 := by nlinarith
  have ec : x 2 * (1 - x 2) = 0 := by nlinarith
  have ha : x 0 = 0 := by
    rcases mul_eq_zero.1 ea with h | h
    · exact h
    · linarith
  have hb : x 1 = 0 := by
    rcases mul_eq_zero.1 eb with h | h
    · exact h
    · linarith
  linarith

/-- The point with barycentric coordinates `(1 - t, t, 0)` lies in the ideal triangle for
`0 < t < 1`: it is the point at distance `t` from the vertex `0` on the side `0`. -/
theorem sideZero_mem {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (![1 - t, t, 0] : Fin 3 → ℝ) ∈ idealTriangle := by
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => ?_, by simp, fun i => ?_⟩
  · fin_cases i <;> simp <;> linarith
  · fin_cases i <;> simp <;> linarith

/-- A point of the ideal triangle, as a point of the closed triangle. -/
def toSimplex (x : idealTriangle) : stdSimplex ℝ (Fin 3) :=
  ⟨x.1, x.2.1⟩

/-- The coordinates of a point of the ideal triangle, seen in the closed triangle. -/
@[simp]
theorem toSimplex_apply (x : idealTriangle) (i : Fin 3) : toSimplex x i = (x : Fin 3 → ℝ) i :=
  rfl

/-- The inclusion of the ideal triangle into the closed triangle is continuous. -/
theorem continuous_toSimplex : Continuous toSimplex :=
  Continuous.subtype_mk continuous_subtype_val _

/-- The coordinates of a point of the closed triangle: non-negative, of sum `1`. -/
theorem stdSimplex_coords (x : stdSimplex ℝ (Fin 3)) :
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 := by
  have h := x.2.2
  rw [Fin.sum_univ_three] at h
  exact ⟨x.2.1 0, x.2.1 1, x.2.1 2, h⟩

/-- The coordinates of a point of the closed triangle given by a vector. -/
@[simp]
theorem stdSimplex_mk_apply (x : Fin 3 → ℝ) (h : x ∈ stdSimplex ℝ (Fin 3)) (i : Fin 3) :
    (⟨x, h⟩ : stdSimplex ℝ (Fin 3)) i = x i :=
  rfl

/-! ### The glued space -/

namespace IdealRealization

variable {side : F → Fin 3 → E}

/-- The projection from the disjoint union of the triangles to the glued space is a quotient
map. -/
theorem isQuotientMap_mk :
    IsQuotientMap fun p : (_ : F) × idealTriangle => mk side p.1 p.2 :=
  isQuotientMap_quot_mk (r := SideGlued side)

/-- The map induced on the glued space by continuous maps on the triangles is continuous. -/
theorem continuous_lift {Y : Type*} [TopologicalSpace Y] {Φ : F → idealTriangle → Y}
    (h : ∀ p q : (_ : F) × idealTriangle, SideGlued side p q → Φ p.1 p.2 = Φ q.1 q.2)
    (hΦ : ∀ f, Continuous (Φ f)) : Continuous (lift Φ h) :=
  (isQuotientMap_mk (side := side)).continuous_iff.2 (continuous_sigma hΦ)

/-- A quotient map from the disjoint union of the triangles onto a space `S` whose fibres are
the gluing classes induces a homeomorphism from the glued space onto `S`. -/
noncomputable def homeomorphOfIsQuotientMap {S : Type*} [TopologicalSpace S]
    (g : (_ : F) × idealTriangle → S) (hg : IsQuotientMap g)
    (hker : ∀ p q, g p = g q ↔ p = q ∨ SideGlued side p q) : IdealRealization side ≃ₜ S :=
  IsHomeomorph.homeomorph (lift (fun f x => g ⟨f, x⟩) fun p q h => (hker p q).2 (Or.inr h)) <| by
    refine isHomeomorph_iff_isQuotientMap_injective.2
      ⟨IsQuotientMap.of_comp_isQuotientMap (isQuotientMap_mk (side := side)) hg, ?_⟩
    intro a b hab
    obtain ⟨f, x, rfl⟩ := exists_rep a
    obtain ⟨f', x', rfl⟩ := exists_rep b
    rcases (hker ⟨f, x⟩ ⟨f', x'⟩).1 hab with h | h
    · rw [Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [eq_of_heq h]
    · exact mk_eq_mk_of_glued h

/-- The homeomorphism induced by a quotient map, on the point represented by `x` in the
triangle `f`. -/
@[simp]
theorem homeomorphOfIsQuotientMap_mk {S : Type*} [TopologicalSpace S]
    (g : (_ : F) × idealTriangle → S) (hg : IsQuotientMap g)
    (hker : ∀ p q, g p = g q ↔ p = q ∨ SideGlued side p q) (f : F) (x : idealTriangle) :
    homeomorphOfIsQuotientMap g hg hker (mk side f x) = g ⟨f, x⟩ :=
  rfl

/-- The sum of the squares of the barycentric coordinates, as a function on the glued space.  It
is less than `1` everywhere and tends to `1` towards the missing vertices. -/
noncomputable def sumSq (side : F → Fin 3 → E) : IdealRealization side → ℝ :=
  lift (fun _ x => (x : Fin 3 → ℝ) 0 ^ 2 + (x : Fin 3 → ℝ) 1 ^ 2 + (x : Fin 3 → ℝ) 2 ^ 2) <| by
    rintro p q ⟨k, l, -, -, hp, hq, h1, h2⟩
    rw [← sum_sq_cyclic p.2.1 k, ← sum_sq_cyclic q.2.1 l, hp, hq, h1, h2]
    ring

/-- The value of the sum of squares on the point represented by `x` in the triangle `f`. -/
theorem sumSq_mk (f : F) (x : idealTriangle) :
    sumSq side (mk side f x) =
      (x : Fin 3 → ℝ) 0 ^ 2 + (x : Fin 3 → ℝ) 1 ^ 2 + (x : Fin 3 → ℝ) 2 ^ 2 :=
  rfl

/-- The sum of squares is a continuous function on the glued space. -/
theorem continuous_sumSq : Continuous (sumSq side) := by
  refine continuous_lift _ fun f => ?_
  have h : ∀ i : Fin 3, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  exact (((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)

/-- The sum of squares is less than `1` on the glued space. -/
theorem sumSq_lt_one (y : IdealRealization side) : sumSq side y < 1 := by
  obtain ⟨f, x, rfl⟩ := exists_rep y
  rw [sumSq_mk]
  exact idealTriangle_sum_sq_lt_one x.2

/-- The space obtained by gluing a non-empty family of ideal triangles is not compact: the
vertices are missing. -/
theorem not_compactSpace [Nonempty F] : ¬ CompactSpace (IdealRealization side) := by
  intro hc
  obtain ⟨f⟩ := ‹Nonempty F›
  have hne : (Set.univ : Set (IdealRealization side)).Nonempty :=
    ⟨mk side f ⟨_, sideZero_mem (t := 1 / 2) (by norm_num) (by norm_num)⟩, trivial⟩
  obtain ⟨y₀, -, hmax⟩ :=
    isCompact_univ.exists_isMaxOn hne (continuous_sumSq (side := side)).continuousOn
  have hc1 : sumSq side y₀ < 1 := sumSq_lt_one y₀
  have hc0 : 0 ≤ sumSq side y₀ := by
    obtain ⟨f', x, rfl⟩ := exists_rep y₀
    rw [sumSq_mk]
    positivity
  set c := sumSq side y₀ with hc_def
  have ht0 : 0 < (1 - c) / 4 := by linarith
  have ht1 : (1 - c) / 4 < 1 := by linarith
  have hle : sumSq side (mk side f ⟨_, sideZero_mem ht0 ht1⟩) ≤ c :=
    hmax (Set.mem_univ _)
  rw [sumSq_mk] at hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hle
  nlinarith [sq_nonneg ((1 - c) / 4)]

end IdealRealization

/-! ### Triangles mapped into a Hausdorff space -/

/-- Maps `φ f` from the closed triangle to a Hausdorff space `X`, which send exactly the vertices
into `V` and cover the complement of `V`, induce a quotient map from the disjoint union of the
ideal triangles onto the complement of `V`. -/
theorem isQuotientMap_of_closed {X : Type*} [TopologicalSpace X] [T2Space X] [Finite F]
    (V : Set X) (φ : F → stdSimplex ℝ (Fin 3) → X) (hφ : ∀ f, Continuous (φ f))
    (hcover : ∀ y, y ∉ V → ∃ f x, φ f x = y)
    (hV : ∀ f x, φ f x ∈ V ↔ ∃ i, (x : Fin 3 → ℝ) i = 1)
    (g : (_ : F) × idealTriangle → (Vᶜ : Set X))
    (hg : ∀ p, (g p : X) = φ p.1 (toSimplex p.2)) :
    IsQuotientMap g := by
  have hgc : Continuous g := by
    refine IsInducing.subtypeVal.continuous_iff.2 ?_
    have : (Subtype.val ∘ g) = fun p => φ p.1 (toSimplex p.2) := funext hg
    rw [this]
    exact continuous_sigma fun f => (hφ f).comp continuous_toSimplex
  have lift : ∀ (f : F) (x : stdSimplex ℝ (Fin 3)), φ f x ∉ V →
      ∃ x' : idealTriangle, toSimplex x' = x := by
    intro f x hx
    exact ⟨⟨x.1, x.2, fun i hi => hx ((hV f x).2 ⟨i, hi⟩)⟩, rfl⟩
  rw [isQuotientMap_iff_isClosed]
  refine ⟨?_, fun s => ⟨fun hs => hs.preimage hgc, fun hs => ?_⟩⟩
  · intro y
    obtain ⟨f, x, hx⟩ := hcover y.1 y.2
    obtain ⟨x', rfl⟩ := lift f x (hx ▸ y.2)
    exact ⟨⟨f, x'⟩, Subtype.ext ((hg _).trans hx)⟩
  · rw [isClosed_sigma_iff] at hs
    have hA : ∀ f, ∃ A : Set (Fin 3 → ℝ), IsClosed A ∧
        Sigma.mk f ⁻¹' (g ⁻¹' s) = Subtype.val ⁻¹' A := fun f => by
      obtain ⟨A, hA, h⟩ := isClosed_induced_iff.1 (hs f)
      exact ⟨A, hA, h.symm⟩
    choose A hAc hAeq using hA
    have hK : IsClosed (⋃ f, φ f '' (Subtype.val ⁻¹' A f)) := by
      refine isClosed_iUnion_of_finite fun f => ?_
      exact (((hAc f).preimage continuous_subtype_val).isCompact.image (hφ f)).isClosed
    convert hK.preimage continuous_subtype_val using 1
    ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hy
      obtain ⟨f, x, hx⟩ := hcover y.1 y.2
      obtain ⟨x', rfl⟩ := lift f x (hx ▸ y.2)
      refine ⟨f, toSimplex x', ?_, hx⟩
      have : x' ∈ Sigma.mk f ⁻¹' (g ⁻¹' s) := by
        have : g ⟨f, x'⟩ = y := Subtype.ext ((hg _).trans hx)
        simpa [this] using hy
      rw [hAeq f] at this
      exact this
    · rintro ⟨f, x, hxA, hx⟩
      obtain ⟨x', rfl⟩ := lift f x (hx ▸ y.2)
      have h1 : x' ∈ Sigma.mk f ⁻¹' (g ⁻¹' s) := by rw [hAeq f]; exact hxA
      have : g ⟨f, x'⟩ = y := Subtype.ext ((hg _).trans hx)
      simpa [this] using h1

end Surface
