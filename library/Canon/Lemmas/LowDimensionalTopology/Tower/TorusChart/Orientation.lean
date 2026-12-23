/-
The orientation of the triangles of a triangulated torus.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Triangles
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Oriented triangles

An ordered triangle of a torus complex is positive if the image of its sides in a lift to the plane
turns forwards about the image of its centre.  Exactly one order of each triangle up to rotation
is positive, and two neighbouring triangles are positive together when they run through their
common edge in opposite directions: the four outer sides of the pair turn equally about both
centres.

## Main definitions and results

* `LowDimensionalTopology.Tower.IsPositive`, `LowDimensionalTopology.Tower.IsTorusComplex.isPositive_iff_not_swap`,
  `LowDimensionalTopology.Tower.IsTorusComplex.isPositive_iff_adjacent`.
-/

open Set Complex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The turn of the image of a segment about a point. -/
def sideTurn (φ : V → ℂ) (a b : V) (p : ℂ) : ℂ :=
  turn fun s => φ (AffineMap.lineMap a b s) - p

/-- The turn of the image of the three sides about a point. -/
def triTurn (φ : V → ℂ) (a b d : V) (p : ℂ) : ℂ :=
  sideTurn φ a b p + sideTurn φ b d p + sideTurn φ d a p

/-- The centre of a triangle. -/
def centre (a b d : V) : V :=
  triMap a b d ⟨1 / 3, 1 / 3⟩

/-- The centre does not see a rotation. -/
theorem centre_rotate (a b d : V) : centre b d a = centre a b d := by
  simp only [centre, triMap_apply]
  module

/-- The centre does not see a swap. -/
theorem centre_swap (a b d : V) : centre b a d = centre a b d := by
  simp only [centre, triMap_apply]
  module

/-- The order `a b d` turns forwards. -/
def IsPositive {X : Set V} (c : C(ℂ, X)) (a b d : V) : Prop :=
  ∃ φ, IsLift c φ (convexHull ℝ ({a, b, d} : Set V)) ∧
    0 < (triTurn φ a b d (φ (centre a b d))).im

/-- A rotation keeps the sign. -/
theorem IsPositive.rotate {X : Set V} {c : C(ℂ, X)} {a b d : V} (h : IsPositive c a b d) :
    IsPositive c b d a := by
  obtain ⟨φ, hφ, hpos⟩ := h
  refine ⟨φ, by rwa [show ({b, d, a} : Set V) = {a, b, d} by ext; simp; tauto], ?_⟩
  rw [centre_rotate]
  convert hpos using 2
  simp only [triTurn]
  ring

/-- The centre is in the triangle. -/
theorem centre_mem (a b d : V) : centre a b d ∈ convexHull ℝ ({a, b, d} : Set V) :=
  triMap_mem a b d ⟨by norm_num, by norm_num, by norm_num⟩

/-- A segment between vertices is in the triangle. -/
theorem lineMap_mem_hull {s : Set V} {a b : V} (ha : a ∈ s) (hb : b ∈ s) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : AffineMap.lineMap a b t ∈ convexHull ℝ s :=
  (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb) ht

section Sides

variable {φ : V → ℂ} {K : Set V} {a b : V} {p : ℂ}

/-- The path of a side is continuous. -/
theorem continuousOn_side (hφ : ContinuousOn φ K)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b s ∈ K) :
    ContinuousOn (fun s : ℝ => φ (AffineMap.lineMap a b s) - p) (Icc 0 1) :=
  (hφ.comp AffineMap.lineMap_continuous.continuousOn hK).sub continuousOn_const

/-- The reversed side turns back. -/
theorem sideTurn_reverse (hφ : ContinuousOn φ K)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b s ∈ K)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, φ (AffineMap.lineMap a b s) ≠ p) :
    sideTurn φ b a p = -sideTurn φ a b p := by
  rw [sideTurn, sideTurn,
    ← turn_reverse (continuousOn_side hφ hK) fun s hs => sub_ne_zero.2 (h0 s hs)]
  simp only [AffineMap.lineMap_apply_one_sub]

/-- A logarithm on a set holding the side shows its turn. -/
theorem sideTurn_eq {L : V → ℂ} (hL : ContinuousOn L K)
    (he : ∀ x ∈ K, φ x - p = Complex.exp (L x))
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b s ∈ K) :
    sideTurn φ a b p = L b - L a := by
  rw [sideTurn, turn_eq (hL.comp AffineMap.lineMap_continuous.continuousOn hK)
    fun s hs => he _ (hK s hs)]
  simp

end Sides

/-- The sides do not turn about a point off the image of the triangle. -/
theorem triTurn_eq_zero {φ : V → ℂ} {a b d : V} {p : ℂ}
    (hφ : ContinuousOn φ (convexHull ℝ ({a, b, d} : Set V)))
    (hp : ∀ x ∈ convexHull ℝ ({a, b, d} : Set V), φ x ≠ p) : triTurn φ a b d p = 0 := by
  obtain ⟨L, hL, he⟩ := ContinuousLog.hasLogOn_of_isCompact_convex
    ((Set.toFinite _).isCompact_convexHull ℝ) (convex_convexHull ℝ _) (hφ.sub continuousOn_const)
    fun x hx => sub_ne_zero.2 (hp x hx)
  rw [triTurn, sideTurn_eq hL he fun s hs => lineMap_mem_hull (by simp) (by simp) hs,
    sideTurn_eq hL he fun s hs => lineMap_mem_hull (by simp) (by simp) hs,
    sideTurn_eq hL he fun s hs => lineMap_mem_hull (by simp) (by simp) hs]
  ring

variable [FiniteDimensional ℝ V] [DecidableEq V] {F : Finset (Finset V)} {X : Set V}

namespace IsTorusComplex

variable (hF : IsTorusComplex F X)
include hF

/-- The coordinates of a triangle of the complex. -/
theorem exists_coord {a b d : V} (ht : ({a, b, d} : Finset V) ∈ hF.triangles) :
    a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ ∃ μ : V →ᵃ[ℝ] ℂ, ∀ z, μ (triMap a b d z) = z := by
  obtain ⟨htF, h3⟩ := hF.mem_triangles.1 ht
  obtain ⟨hab, had, hbd⟩ : a ≠ b ∧ a ≠ d ∧ b ≠ d := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;>
      simp at h3 <;>
      exact absurd (Finset.card_le_two.trans_lt' h3.ge) (lt_irrefl _)
  exact ⟨hab, had, hbd, exists_triCoord hab had hbd (hF.simplex _ htF).2.2.1⟩

omit [FiniteDimensional ℝ V] in
/-- A lift of a triangle. -/
theorem exists_triangle_lift {c : C(ℂ, X)} (hc : IsLatticeCover c) {a b d : V}
    (ht : ({a, b, d} : Finset V) ∈ hF.triangles) :
    ∃ φ, IsLift c φ (convexHull ℝ ({a, b, d} : Set V)) :=
  hc.exists_lift ((Set.toFinite _).isCompact_convexHull ℝ) (convex_convexHull ℝ _)
    (coe_triple a b d ▸ hF.hull_subset (hF.mem_triangles.1 ht).1)

/-- The sides avoid the centre. -/
theorem side_ne_centre {c : C(ℂ, X)} {φ : V → ℂ} {a b d : V}
    (ht : ({a, b, d} : Finset V) ∈ hF.triangles)
    (hφ : IsLift c φ (convexHull ℝ ({a, b, d} : Set V))) {z : ℂ} (hz : z ∈ planeTriangle)
    (hside : z.re = 0 ∨ z.im = 0 ∨ z.re + z.im = 1) :
    φ (triMap a b d z) ≠ φ (centre a b d) := fun e => by
  obtain ⟨-, -, -, μ, hμ⟩ := hF.exists_coord ht
  have := congrArg μ (hφ.injOn (triMap_mem a b d hz) (centre_mem a b d) e)
  rw [centre, hμ, hμ] at this
  subst this
  norm_num at hside

/-- **The sides turn about the centre, by whole turns.** -/
theorem triTurn_centre {c : C(ℂ, X)} {φ : V → ℂ} {a b d : V}
    (ht : ({a, b, d} : Finset V) ∈ hF.triangles)
    (hφ : IsLift c φ (convexHull ℝ ({a, b, d} : Set V))) :
    (triTurn φ a b d (φ (centre a b d))).im ≠ 0 ∧
      triTurn φ b a d (φ (centre a b d)) = -triTurn φ a b d (φ (centre a b d)) := by
  obtain ⟨-, -, -, μ, hμ⟩ := hF.exists_coord ht
  set p := φ (centre a b d)
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, φ (AffineMap.lineMap a b s) ≠ p := fun s hs => by
    rw [← triMap_ofReal a b d]
    exact hF.side_ne_centre ht hφ ⟨by simpa using hs.1, by simp, by simpa using hs.2⟩ (by simp)
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, φ (AffineMap.lineMap b d s) ≠ p := fun s hs => by
    rw [← triMap_second_side a]
    exact hF.side_ne_centre ht hφ ⟨by simpa using hs.2, by simpa using hs.1, by simp⟩ (by simp)
  have h3 : ∀ s ∈ Icc (0 : ℝ) 1, φ (AffineMap.lineMap d a s) ≠ p := fun s hs => by
    rw [← triMap_third_side a b]
    exact hF.side_ne_centre ht hφ ⟨by simp, by simpa using hs.2, by simp; linarith [hs.1]⟩ (by simp)
  have mem : ∀ {u v : V}, u ∈ ({a, b, d} : Set V) → v ∈ ({a, b, d} : Set V) →
      ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap u v s ∈ convexHull ℝ ({a, b, d} : Set V) :=
    fun hu hv s hs => lineMap_mem_hull hu hv hs
  have c1 := continuousOn_side (p := p) hφ.continuousOn (mem (u := a) (v := b) (by simp) (by simp))
  have c2 := continuousOn_side (p := p) hφ.continuousOn (mem (u := b) (v := d) (by simp) (by simp))
  have c3 := continuousOn_side (p := p) hφ.continuousOn (mem (u := d) (v := a) (by simp) (by simp))
  refine ⟨fun him => ?_, ?_⟩
  · have hexp : Complex.exp (triTurn φ a b d p) = 1 := by
      rw [triTurn, Complex.exp_add, Complex.exp_add, sideTurn, sideTurn, sideTurn,
        exp_turn c1 fun s hs => sub_ne_zero.2 (h1 s hs),
        exp_turn c2 fun s hs => sub_ne_zero.2 (h2 s hs),
        exp_turn c3 fun s hs => sub_ne_zero.2 (h3 s hs)]
      have h1' := h1 0 (left_mem_Icc.2 zero_le_one)
      have h2' := h2 0 (left_mem_Icc.2 zero_le_one)
      have h3' := h3 0 (left_mem_Icc.2 zero_le_one)
      simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h1' h2' h3' ⊢
      field_simp [sub_ne_zero.2 h1', sub_ne_zero.2 h2', sub_ne_zero.2 h3']
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
    have hn0 : n = 0 := by
      simpa [hn, Real.pi_ne_zero] using him
    refine turn_triangle_ne_zero (g := φ ∘ triMap a b d) (q := ⟨1 / 3, 1 / 3⟩)
      (hφ.continuousOn.comp (AffineMap.continuous_of_finiteDimensional _).continuousOn
        fun z hz => triMap_mem a b d hz)
      (hφ.injOn.comp (Function.LeftInverse.injective hμ).injOn fun z hz => triMap_mem a b d hz)
      (by norm_num) ?_
    simp only [Function.comp_apply, triMap_ofReal, triMap_second_side, triMap_third_side]
    calc _ = triTurn φ a b d p := rfl
      _ = 0 := by rw [hn, hn0]; simp
  · simp only [triTurn]
    rw [sideTurn_reverse hφ.continuousOn (mem (by simp) (by simp)) h1,
      sideTurn_reverse hφ.continuousOn (mem (by simp) (by simp)) h2,
      sideTurn_reverse hφ.continuousOn (mem (by simp) (by simp)) h3]
    ring

/-- Every lift shows the sign. -/
theorem isPositive_iff {c : C(ℂ, X)} (hc : IsLatticeCover c) {φ : V → ℂ} {a b d : V}
    (hφ : IsLift c φ (convexHull ℝ ({a, b, d} : Set V)))
    (ht : ({a, b, d} : Finset V) ∈ hF.triangles) :
    IsPositive c a b d ↔ 0 < (triTurn φ a b d (φ (centre a b d))).im := by
  refine ⟨fun ⟨ψ, hψ, hpos⟩ => ?_, fun h => ⟨φ, hφ, h⟩⟩
  obtain ⟨v, hv⟩ := hc.exists_eq_add hφ hψ (convex_convexHull ℝ _).isPreconnected
  have key : ∀ {u w : V}, u ∈ ({a, b, d} : Set V) → w ∈ ({a, b, d} : Set V) →
      (∀ s ∈ Icc (0 : ℝ) 1, φ (AffineMap.lineMap u w s) ≠ φ (centre a b d)) →
      sideTurn ψ u w (ψ (centre a b d)) = sideTurn φ u w (φ (centre a b d)) := by
    intro u w hu hw hne
    refine turn_congr (continuousOn_side hφ.continuousOn fun s hs => lineMap_mem_hull hu hw hs)
      (fun s hs => sub_ne_zero.2 (hne s hs)) fun s hs => ?_
    simp only [hv _ (lineMap_mem_hull hu hw hs), hv _ (centre_mem a b d)]
    ring
  rw [triTurn, key (by simp) (by simp) fun s hs => by
      rw [← triMap_ofReal a b d]
      exact hF.side_ne_centre ht hφ ⟨by simpa using hs.1, by simp, by simpa using hs.2⟩ (by simp),
    key (by simp) (by simp) fun s hs => by
      rw [← triMap_second_side a]
      exact hF.side_ne_centre ht hφ ⟨by simpa using hs.2, by simpa using hs.1, by simp⟩ (by simp),
    key (by simp) (by simp) fun s hs => by
      rw [← triMap_third_side a b]
      exact hF.side_ne_centre ht hφ ⟨by simp, by simpa using hs.2, by simp; linarith [hs.1]⟩
        (by simp)] at hpos
  exact hpos

/-- **One order of each triangle is positive.** -/
theorem isPositive_iff_not_swap {c : C(ℂ, X)} (hc : IsLatticeCover c) {a b d : V}
    (ht : ({a, b, d} : Finset V) ∈ hF.triangles) :
    IsPositive c a b d ↔ ¬ IsPositive c b a d := by
  obtain ⟨φ, hφ⟩ := hF.exists_triangle_lift hc ht
  obtain ⟨hne, hneg⟩ := hF.triTurn_centre ht hφ
  rw [hF.isPositive_iff hc hφ ht, hF.isPositive_iff hc (a := b) (b := a) (d := d)
    (by rwa [Set.insert_comm]) (by rwa [Finset.insert_comm]), centre_swap a b d, hneg,
    Complex.neg_im,
    not_lt, neg_nonpos]
  exact ⟨le_of_lt, fun h => h.lt_of_ne hne.symm⟩

/-- Inner points of a triangle avoid the outer sides of a pair. -/
theorem ne_outer {a b d q : V} (ht : ({a, b, d} : Finset V) ∈ hF.triangles)
    (hu : ({b, a, q} : Finset V) ∈ hF.triangles) (hdq : d ≠ q) {z : ℂ} (hz : z ∈ planeTriangle)
    (h1 : 0 < z.re) (h2 : z.re + z.im < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    triMap a b d z ≠ AffineMap.lineMap b d s ∧ triMap a b d z ≠ AffineMap.lineMap d a s ∧
      triMap a b d z ≠ AffineMap.lineMap a q s ∧ triMap a b d z ≠ AffineMap.lineMap q b s := by
  obtain ⟨-, had, hbd, μ, hμ⟩ := hF.exists_coord ht
  obtain ⟨-, -, -, ν, hν⟩ := hF.exists_coord hu
  have hu' : ({a, b, q} : Finset V) ∈ F := by
    rw [Finset.insert_comm]; exact (hF.mem_triangles.1 hu).1
  have other : ∀ {w : ℂ}, w ∈ planeTriangle → triMap a b d z = triMap b a q w →
      ∃ r : ℝ, z = (r : ℂ) ∧ w = ((1 - r : ℝ) : ℂ) := by
    intro w hw e
    have hm := hF.mem_segment_of_mem_mem (hF.mem_triangles.1 ht).1 hu' hdq had hbd
      (triMap_mem a b d hz) (by rw [e, Set.insert_comm]; exact triMap_mem b a q hw)
    rw [segment_eq_image_lineMap] at hm
    obtain ⟨r, -, hr⟩ := hm
    refine ⟨r, ?_, ?_⟩
    · rw [← hμ z, ← hr, ← triMap_ofReal a b d, hμ]
    · rw [← hν w, ← e, ← hr, ← AffineMap.lineMap_apply_one_sub b a r, ← triMap_ofReal b a q, hν]
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [← triMap_second_side a] at e
    have := Function.LeftInverse.injective hμ e
    subst this
    simp at h2
  · rw [← triMap_third_side a b] at e
    have := Function.LeftInverse.injective hμ e
    subst this
    simp at h1
  · rw [← triMap_second_side b] at e
    obtain ⟨r, hr, hw⟩ := other ⟨by simpa using hs.2, by simpa using hs.1, by simp⟩ e
    have e1 := congrArg Complex.re hw
    have e2 := congrArg Complex.im hw
    simp at e1 e2
    subst hr
    simp at h1
    linarith
  · rw [← triMap_third_side b a] at e
    obtain ⟨r, hr, hw⟩ := other ⟨by simp, by simpa using hs.2, by simp; linarith [hs.1]⟩ e
    have e1 := congrArg Complex.re hw
    simp at e1
    subst hr
    simp at h2
    linarith

/-- **Neighbours.**  Two triangles at an edge are positive together when they run through it in
opposite directions. -/
theorem isPositive_iff_adjacent {c : C(ℂ, X)} (hc : IsLatticeCover c) {a b d q : V}
    (ht : ({a, b, d} : Finset V) ∈ hF.triangles) (hu : ({b, a, q} : Finset V) ∈ hF.triangles)
    (hdq : d ≠ q) : IsPositive c a b d ↔ IsPositive c b a q := by
  obtain ⟨-, had, hbd, μ, hμ⟩ := hF.exists_coord ht
  obtain ⟨-, hbq, haq, ν, hν⟩ := hF.exists_coord hu
  set K₁ := convexHull ℝ ({a, b, d} : Set V)
  set K₂ := convexHull ℝ ({b, a, q} : Set V)
  have hu' : ({a, b, q} : Finset V) ∈ F := by
    rw [Finset.insert_comm]; exact (hF.mem_triangles.1 hu).1
  have hseg : ∀ x, x ∈ K₁ → x ∈ K₂ → x ∈ segment ℝ a b := fun x h1 h2 =>
    hF.mem_segment_of_mem_mem (hF.mem_triangles.1 ht).1 hu' hdq had hbd h1
      (by rwa [Set.insert_comm])
  have hinter : K₁ ∩ K₂ = segment ℝ a b := by
    refine Subset.antisymm (fun x hx => hseg x hx.1 hx.2) ?_
    rw [← convexHull_pair]
    exact subset_inter (convexHull_mono (by simp [Set.insert_subset_iff]))
      (convexHull_mono (by simp [Set.insert_subset_iff]))
  obtain ⟨φ₁, h₁⟩ := hF.exists_triangle_lift hc ht
  obtain ⟨φ₂, h₂⟩ := hF.exists_triangle_lift hc hu
  obtain ⟨φ, hφ, -⟩ := h₁.exists_union hc ((Set.toFinite _).isClosed_convexHull ℝ)
    ((Set.toFinite _).isClosed_convexHull ℝ) h₂
    (hinter ▸ (convex_segment a b).isPreconnected) ⟨a, hinter ▸ left_mem_segment ℝ a b⟩
  rw [hF.isPositive_iff hc (hφ.mono subset_union_left) ht,
    hF.isPositive_iff hc (hφ.mono subset_union_right) hu]
  set m₁ := φ (centre a b d)
  set m₂ := φ (centre b a q)
  let P : Fin 4 → V := ![b, d, a, q]
  let Q : ℂ → ℂ := fun p =>
    sideTurn φ b d p + sideTurn φ d a p + sideTurn φ a q p + sideTurn φ q b p
  have hPmem : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap (P i) (P (finRotate 4 i)) s ∈ K₁ ∪ K₂ := by
    intro i s hs
    fin_cases i
    · exact .inl (lineMap_mem_hull (by simp [P]) (by simp [P]) hs)
    · exact .inl (lineMap_mem_hull (by simp [P]) (by simp [P]) hs)
    · exact .inr (lineMap_mem_hull (by simp [P]) (by simp [P]) hs)
    · exact .inr (lineMap_mem_hull (by simp [P]) (by simp [P]) hs)
  have hQ : ∀ p, Q p = ∑ i, sideTurn φ (P i) (P (finRotate 4 i)) p := fun p => by
    simp [Q, P, Fin.sum_univ_four, finRotate_apply]
  have hmove : ∀ (x y : V), (∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ K₁ ∪ K₂ ∧
      ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap x y t ≠ AffineMap.lineMap (P i) (P (finRotate 4 i)) s) →
      Q (φ x) = Q (φ y) := by
    intro x y hxy
    rw [hQ, hQ]
    have := sum_turn_eq_of_homotopy (finRotate 4)
      (H := fun i st => φ (AffineMap.lineMap (P i) (P (finRotate 4 i)) st.1) -
        φ (AffineMap.lineMap x y st.2))
      (fun i => (hφ.continuousOn.comp (by fun_prop) fun st hst => hPmem i _ hst.1).sub
        (hφ.continuousOn.comp (by fun_prop) fun st hst => (hxy _ hst.2).1))
      (fun i st hst => sub_ne_zero.2 fun e =>
        (hxy _ hst.2).2 i _ hst.1 (hφ.injOn (hPmem i _ hst.1) (hxy _ hst.2).1 e).symm)
      fun i t _ => by simp
    simpa [sideTurn] using this
  have inner : ∀ {a b d q : V}, ({a, b, d} : Finset V) ∈ hF.triangles →
      ({b, a, q} : Finset V) ∈ hF.triangles → d ≠ q → ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap (centre a b d) (AffineMap.lineMap a b (1 / 2 : ℝ)) t ∈
          convexHull ℝ ({a, b, d} : Set V) ∧
        let y := AffineMap.lineMap (centre a b d) (AffineMap.lineMap a b (1 / 2 : ℝ)) t
        y ≠ AffineMap.lineMap b d s ∧ y ≠ AffineMap.lineMap d a s ∧
          y ≠ AffineMap.lineMap a q s ∧ y ≠ AffineMap.lineMap q b s := by
    intro a b d q ht hu hdq t ht' s hs
    have he : AffineMap.lineMap (centre a b d) (AffineMap.lineMap a b (1 / 2 : ℝ)) t =
        triMap a b d (AffineMap.lineMap (⟨1 / 3, 1 / 3⟩ : ℂ) ((1 / 2 : ℝ) : ℂ) t) := by
      rw [AffineMap.apply_lineMap, triMap_ofReal, centre]
    have hre : (AffineMap.lineMap (⟨1 / 3, 1 / 3⟩ : ℂ) ((1 / 2 : ℝ) : ℂ) t).re = 1 / 3 + t / 6 := by
      simp [AffineMap.lineMap_apply_module]; ring
    have him : (AffineMap.lineMap (⟨1 / 3, 1 / 3⟩ : ℂ) ((1 / 2 : ℝ) : ℂ) t).im = 1 / 3 - t / 3 := by
      simp [AffineMap.lineMap_apply_module]; ring
    have hz : AffineMap.lineMap (⟨1 / 3, 1 / 3⟩ : ℂ) ((1 / 2 : ℝ) : ℂ) t ∈ planeTriangle :=
      ⟨by rw [hre]; linarith [ht'.1], by rw [him]; linarith [ht'.2],
        by rw [hre, him]; linarith [ht'.1]⟩
    simp only [he]
    exact ⟨triMap_mem a b d hz, hF.ne_outer ht hu hdq hz (by rw [hre]; linarith [ht'.1])
      (by rw [hre, him]; linarith [ht'.1]) hs⟩
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have e₁ : Q m₁ = Q (φ (AffineMap.lineMap a b (1 / 2 : ℝ))) := hmove _ _ fun t ht' =>
    ⟨.inl (inner ht hu hdq t ht' 0 hI).1, fun i s hs => by
      obtain ⟨f1, f2, f3, f4⟩ := (inner ht hu hdq t ht' s hs).2
      fin_cases i
      exacts [by simpa [P, finRotate_apply] using f1, by simpa [P, finRotate_apply] using f2,
        by simpa [P, finRotate_apply] using f3, by simpa [P, finRotate_apply] using f4]⟩
  have e₂ : Q m₂ = Q (φ (AffineMap.lineMap b a (1 / 2 : ℝ))) := hmove _ _ fun t ht' =>
    ⟨.inr (inner hu ht hdq.symm t ht' 0 hI).1, fun i s hs => by
      obtain ⟨f1, f2, f3, f4⟩ := (inner hu ht hdq.symm t ht' s hs).2
      fin_cases i
      exacts [by simpa [P, finRotate_apply] using f3, by simpa [P, finRotate_apply] using f4,
        by simpa [P, finRotate_apply] using f1, by simpa [P, finRotate_apply] using f2]⟩
  have hmid : AffineMap.lineMap b a (1 / 2 : ℝ) = AffineMap.lineMap a b (1 / 2 : ℝ) := by
    rw [← AffineMap.lineMap_apply_one_sub a b]
    norm_num
  have hoff : ∀ {a b d q : V}, ({a, b, d} : Finset V) ∈ hF.triangles →
      ({b, a, q} : Finset V) ∈ hF.triangles → d ≠ q →
      centre a b d ∉ convexHull ℝ ({b, a, q} : Set V) := by
    intro a b d q ht hu hdq h
    obtain ⟨-, had, hbd, μ, hμ⟩ := hF.exists_coord ht
    have hm := hF.mem_segment_of_mem_mem (hF.mem_triangles.1 ht).1
      (by rw [Finset.insert_comm]; exact (hF.mem_triangles.1 hu).1) hdq had hbd (centre_mem a b d)
      (by rwa [Set.insert_comm])
    rw [segment_eq_image_lineMap] at hm
    obtain ⟨r, -, hr⟩ := hm
    have := congrArg μ hr
    rw [centre, ← triMap_ofReal a b d, hμ, hμ] at this
    have := congrArg Complex.im this
    norm_num at this
  have hab₁ : ∀ p, (∀ s ∈ Icc (0 : ℝ) 1, φ (AffineMap.lineMap a b s) ≠ p) →
      triTurn φ a b d p + triTurn φ b a q p = Q p := fun p hp => by
    simp only [triTurn, Q]
    rw [sideTurn_reverse hφ.continuousOn
      (fun s hs => .inl (lineMap_mem_hull (by simp) (by simp) hs)) hp]
    ring
  have z₁ : triTurn φ b a q m₁ = 0 := triTurn_eq_zero (hφ.continuousOn.mono subset_union_right)
    fun x hx e => hoff ht hu hdq (hφ.injOn (.inr hx) (.inl (centre_mem a b d)) e ▸ hx)
  have z₂ : triTurn φ a b d m₂ = 0 := triTurn_eq_zero (hφ.continuousOn.mono subset_union_left)
    fun x hx e => hoff hu ht hdq.symm (hφ.injOn (.inl hx) (.inr (centre_mem b a q)) e ▸ hx)
  have s₁ := hab₁ m₁ fun s hs => by
    rw [← triMap_ofReal a b d]
    exact hF.side_ne_centre ht (hφ.mono subset_union_left) ⟨by simpa using hs.1, by simp,
      by simpa using hs.2⟩ (by simp)
  have s₂ := hab₁ m₂ fun s hs => by
    rw [← AffineMap.lineMap_apply_one_sub b a s, ← triMap_ofReal b a q]
    exact hF.side_ne_centre hu (hφ.mono subset_union_right) ⟨by simpa using hs.2, by simp,
      by simp; linarith [hs.1]⟩ (by simp)
  rw [z₁, add_zero, e₁] at s₁
  rw [z₂, zero_add, e₂, hmid] at s₂
  rw [s₁, s₂]

end IsTorusComplex

end LowDimensionalTopology.Tower
