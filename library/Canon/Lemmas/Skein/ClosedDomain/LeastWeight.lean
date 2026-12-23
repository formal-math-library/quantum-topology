/-
Lemmas for the skein algebra of a closed surface without zero divisors: multicurves in normal
position for a pants pattern with positive corner numbers at a port.
-/
import Canon.Lemmas.Skein.ClosedDomain.ConeClass
import Canon.Lemmas.Skein.ClosedDomain.Finger
import Canon.Lemmas.Skein.ClosedDomain.SlideChain
import Canon.Lemmas.Surface.PantsPattern.CornerSlide
import Canon.Lemmas.Surface.VertexSlide.Multicurve

/-!
# Multicurves in normal position with a port of positive corners

Let a closed oriented surface be triangulated by a pants pattern, and let a smooth multicurve of
the surface be in normal position for the ideal triangulation of the complement of the vertices.
If all five corners of a pair of pants at one of its ports are cut off by arcs of the curve, then
the curve can be replaced by one with the same class in the skein algebra, again a smooth
multicurve in normal position, which meets the pants curve of this port in fewer points and no
pants curve in more points: by the slide of a run of corners across the vertex of the port when
two of the other five corners at this vertex are empty, and by pulling the innermost strand
across the vertex when exactly one is; when none is empty, the curve has a component around the
vertex.

## Main statements

* `Skein.smoothIsotopic_of_curveClass_eq`: smooth multicurves with the same class in the skein
  algebra are isotopic.
* `Surface.IdealTriangulation.IsNormalCurve.not_isSmoothMulticurve_of_forall_pos`: a curve in
  normal position with positive corner numbers at all corners of a vertex is not a multicurve of
  the closed surface.
* `Surface.IdealTriangulation.IsNormalCurve.exists_isSmoothMulticurve_of_isSlideStep`: the slide
  of a run across its vertex keeps the class and the multicurve.
* `Surface.IdealTriangulation.IsNormalCurve.exists_curveClass_eq_lt_of_forall_pos`: the
  reduction at a port of positive corners.
* `Surface.IdealTriangulation.IsNormalCurve.exists_portCorner_eq_zero_of_forall_le`: a
  multicurve in normal position with the least number of points on the pants curves has a
  corner which is not cut off at every port.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Sum

namespace Skein

open Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- **Smooth multicurves with the same class are isotopic.**  Two smooth multicurves of an
oriented surface with the same class in the skein algebra, over a nontrivial ring and for any
parameter, are smoothly isotopic: the classes of the smooth multicurves up to isotopy are a
basis. -/
theorem smoothIsotopic_of_curveClass_eq (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*)
    [CommRing R] [Nontrivial R] (A : Rˣ) {C C' : Set S} (hC : IsSmoothMulticurve C)
    (hC' : IsSmoothMulticurve C') (h : curveClass o R A C = curveClass o R A C') :
    SmoothIsotopic C C' := by
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R A
  have hbb : b (SmoothMulticurveClass.mk _ hC) = b (SmoothMulticurveClass.mk _ hC') := by
    rw [hb _ _ ⟨hC, rfl⟩, hb _ _ ⟨hC', rfl⟩]
    exact h
  exact (SmoothMulticurveClass.mk_eq_mk_iff hC hC').1 (b.injective hbb)

end Skein

namespace Surface

open IdealRealization Skein

namespace IdealTriangulation

section General

variable {F E : Type*} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {U : Opens S} {lam : IdealTriangulation U F E}
  {V : Set S}

open Classical in
/-- **A curve around a vertex is not essential.**  Let `T` be a triangulation of the oriented
surface `S` by closed triangles and `lam` its restriction to the complement `U` of the
vertices, a smooth ideal triangulation.  A subset of `U` in normal position whose corner
numbers are positive at all corners of one vertex is not a smooth multicurve of `S`: its
innermost curve around this vertex bounds a disc of `S`. -/
theorem IsNormalCurve.not_isSmoothMulticurve_of_forall_pos
    {o : Manifold.Orientation (𝓡∂ 2) S} {T : PuncturedIdealTriangulation S V F E}
    (hT : IsSmoothClosedTriangulation o T lam) (hb : ∀ f k, ¬ IsBoundarySide lam.side f k)
    {C : Set U} {k : E → ℤ} {x : F → Fin 3 → ℕ} (hC : lam.IsNormalCurve C k)
    (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1)) (c : F × Fin 3)
    (hpos : ∀ q, (cornerPerm lam.sideLeTwo hb).SameCycle c q → 0 < x q.1 q.2) :
    ¬ IsSmoothMulticurve (Subtype.val '' C : Set S) := by
  intro hmc
  have : Finite F := lam.finite_faces
  set σ := cornerPerm lam.sideLeTwo hb with hσ
  -- the numbers without the innermost curve
  obtain ⟨k', hk'⟩ := exists_forall_side_eq_add_add lam hb k
    fun q => if σ.SameCycle c q then -1 else 0
  have hpart : ∀ f j, partner lam.side f j = σ (f, j + 1) := fun f j => by
    rw [hσ, cornerPerm_apply]
    change partner lam.side f j = partner lam.side f (j + 1 + 2)
    rw [add_one_add_two]
  have hcyc : ∀ f j, σ.SameCycle c (partner lam.side f j) ↔ σ.SameCycle c (f, j + 1) :=
    fun f j => by
      rw [hpart]
      exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, by simp⟩⟩
  have hx' : ∀ f j, k' (lam.side f j) =
      ((x f j - if σ.SameCycle c (f, j) then 1 else 0 : ℕ) : ℤ) +
        (x f (j + 1) - if σ.SameCycle c (f, j + 1) then 1 else 0 : ℕ) := by
    intro f j
    have h0 := hk' f j
    simp only [hcyc] at h0
    rw [h0, hx f j]
    have h1 : σ.SameCycle c (f, j) → 0 < x f j := hpos (f, j)
    have h2 : σ.SameCycle c (f, j + 1) → 0 < x f (j + 1) := hpos (f, j + 1)
    by_cases hc1 : σ.SameCycle c (f, j) <;> by_cases hc2 : σ.SameCycle c (f, j + 1) <;>
      simp only [hc1, hc2, if_true, if_false, Nat.sub_zero]
    · rw [Nat.cast_pred (h1 hc1), Nat.cast_pred (h2 hc2)]
      ring
    · rw [Nat.cast_pred (h1 hc1)]
      ring
    · rw [Nat.cast_pred (h2 hc2)]
      ring
    · ring
  obtain ⟨n, γ, i₀, ε, m, t, f, a, b, y, hγ, rfl, hε, hcut, hab, -⟩ :=
    hC.exists_innermost hT.isSmooth hb hx hx' c fun ⟨g, l⟩ => by
      change x g l = (x g l - if σ.SameCycle c (g, l) then 1 else 0) +
        if σ.SameCycle c (g, l) then 1 else 0
      by_cases hq : σ.SameCycle c (g, l)
      · have : 0 < x g l := hpos (g, l) hq
        rw [if_pos hq]
        omega
      · rw [if_neg hq]
        omega
  obtain ⟨v, hv⟩ := hcut.exists_loopHomotopic_const (ι := Subtype.val) hT.side_eq
    hT.faceMap_eq hab
  have hv' : LoopHomotopic (fun s => (γ i₀ s : S)) fun _ => v := by
    have h := hv.comp_mul hε
    have hsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    simpa only [← mul_assoc, hsq, one_mul] using h
  rw [image_val_iUnion_range] at hmc
  exact hγ.toIsCurveSystem.coe_opens.not_nullHomotopic o hmc i₀ v hv'

/-- **A slide keeps the class and the multicurve.**  Let `T` be a triangulation of the oriented
surface `S` without boundary by closed triangles and `lam` its restriction to the complement `U`
of the vertices, a smooth ideal triangulation.  Let `C` be a subset of `U` in normal position
with the corner numbers `x` which is a smooth multicurve of `S`, and let the corner numbers `x'`
arise from `x` by the slide of a run across its vertex.  Then some subset of `U` in normal
position has the corner numbers `x'`, and it is a smooth multicurve of `S` with the same class
in the skein algebra of `S` as `C`. -/
theorem IsNormalCurve.exists_isSmoothMulticurve_of_isSlideStep [BoundarylessManifold (𝓡∂ 2) S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ)
    {T : PuncturedIdealTriangulation S V F E}
    (hT : IsSmoothClosedTriangulation o T lam) (hb : ∀ f l, ¬ IsBoundarySide lam.side f l)
    {C : Set U} {k : E → ℤ} {x x' : F → Fin 3 → ℕ} (hC : lam.IsNormalCurve C k)
    (hx : ∀ f l, k (lam.side f l) = x f l + x f (l + 1))
    (hmc : IsSmoothMulticurve (Subtype.val '' C : Set S))
    (hstep : IsSlideStep lam.side (cornerPerm lam.sideLeTwo hb) x x') :
    ∃ (C' : Set U) (k' : E → ℤ), lam.IsNormalCurve C' k' ∧
      (∀ f l, k' (lam.side f l) = x' f l + x' f (l + 1)) ∧
      IsSmoothMulticurve (Subtype.val '' C' : Set S) ∧
      curveClass o R A (Subtype.val '' C : Set S) = curveClass o R A (Subtype.val '' C') := by
  obtain ⟨C', k', hC', hx', hcl⟩ :=
    exists_isNormalCurve_curveClass_eq_of_isSlideStep o R A hT hb hC hx hstep
  obtain ⟨c, m, hrun, hsum⟩ := hstep
  have hk' : ∀ f l, k' (lam.side f l) = k (lam.side f l) +
      slideShift (cornerPerm lam.sideLeTwo hb) c m (f, l) +
        slideShift (cornerPerm lam.sideLeTwo hb) c m (partner lam.side f l) := fun f l => by
    rw [hx', hx]
    exact_mod_cast hsum f l
  exact ⟨C', k', hC', hx',
    (hC.isSmoothMulticurve_image_val_iff_of_slide hT hb hC' hx hrun hk').1 hmc, hcl⟩

/-- **A slide stays in the isotopy class.**  Let `T` be a triangulation of the oriented surface
`S` without boundary by closed triangles and `lam` its restriction to the complement `U` of the
vertices, a smooth ideal triangulation.  Let `C` be a subset of `U` in normal position with the
corner numbers `x` which is a smooth multicurve of `S`, and let the corner numbers `x'` arise
from `x` by the slide of a run across its vertex.  Then some subset of `U` in normal position
has the corner numbers `x'`, and it is a smooth multicurve of `S` which is isotopic to `C`. -/
theorem IsNormalCurve.exists_smoothIsotopic_of_isSlideStep [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {T : PuncturedIdealTriangulation S V F E}
    (hT : IsSmoothClosedTriangulation o T lam) (hb : ∀ f l, ¬ IsBoundarySide lam.side f l)
    {C : Set U} {k : E → ℤ} {x x' : F → Fin 3 → ℕ} (hC : lam.IsNormalCurve C k)
    (hx : ∀ f l, k (lam.side f l) = x f l + x f (l + 1))
    (hmc : IsSmoothMulticurve (Subtype.val '' C : Set S))
    (hstep : IsSlideStep lam.side (cornerPerm lam.sideLeTwo hb) x x') :
    ∃ (C' : Set U) (k' : E → ℤ), lam.IsNormalCurve C' k' ∧
      (∀ f l, k' (lam.side f l) = x' f l + x' f (l + 1)) ∧
      IsSmoothMulticurve (Subtype.val '' C' : Set S) ∧
      SmoothIsotopic (Subtype.val '' C : Set S) (Subtype.val '' C') := by
  obtain ⟨C', k', hC', hx', hmc', hcl⟩ :=
    hC.exists_isSmoothMulticurve_of_isSlideStep o ℤ (-1) hT hb hx hmc hstep
  exact ⟨C', k', hC', hx', hmc', smoothIsotopic_of_curveClass_eq o ℤ (-1) hmc hmc' hcl⟩

end General

end IdealTriangulation

/-- A maximal run of positive numbers: let `u` be numbers at the places of a cycle of length
ten which are positive at the places `5, …, 9` and vanish at two of the places `0, …, 4`.  Then
the places from the one after the last zero to the one before the first zero of the next turn
carry positive numbers. -/
theorem exists_run_of_two_zeros {u : ℕ → ℕ} (hper : ∀ n, u (n + 10) = u n)
    (hpos : ∀ n, 5 ≤ n → n < 10 → 0 < u n) {z₁ z₂ : ℕ} (h12 : z₁ < z₂) (h2 : z₂ ≤ 4)
    (hz₁ : u z₁ = 0) (hz₂ : u z₂ = 0) :
    ∃ a m b : ℕ, 1 ≤ a ∧ a ≤ 5 ∧ b + 1 < a ∧ a + m = b + 10 ∧ u (a - 1) = 0 ∧ u b = 0 ∧
      ∀ i < m, 0 < u (a + i) := by
  classical
  have hex : ∃ n, u n = 0 := ⟨z₁, hz₁⟩
  -- the first zero `b` and the last zero `zm` among the places `0, …, 4`
  obtain ⟨b, hb0, hbmin, hb1⟩ : ∃ b, u b = 0 ∧ (∀ n < b, u n ≠ 0) ∧ b ≤ z₁ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n hn => Nat.find_min hex hn, Nat.find_min' hex hz₁⟩
  obtain ⟨zm, hzm0, hzmax, hzm, hzm4⟩ : ∃ zm, u zm = 0 ∧ (∀ n, zm < n → n ≤ 4 → u n ≠ 0) ∧
      z₂ ≤ zm ∧ zm ≤ 4 :=
    ⟨Nat.findGreatest (fun n => u n = 0) 4,
      Nat.findGreatest_spec (P := fun n => u n = 0) h2 hz₂,
      fun n hn hn4 => Nat.findGreatest_is_greatest (P := fun n => u n = 0) hn hn4,
      Nat.le_findGreatest h2 hz₂, Nat.findGreatest_le 4⟩
  refine ⟨zm + 1, b + 9 - zm, b, by omega, by omega, by omega, by omega, hzm0, hb0,
    fun i hi => ?_⟩
  rcases Nat.lt_or_ge (zm + 1 + i) 5 with h5 | h5
  · exact Nat.pos_of_ne_zero (hzmax _ (by omega) (by omega))
  · rcases Nat.lt_or_ge (zm + 1 + i) 10 with h10 | h10
    · exact hpos _ h5 h10
    · obtain ⟨n, hn⟩ : ∃ n, zm + 1 + i = n + 10 := ⟨zm + 1 + i - 10, by omega⟩
      rw [hn, hper]
      exact Nat.pos_of_ne_zero (hbmin n (by omega))

namespace PantsPattern

variable {P Γ : Type*} {Q : PantsPattern P Γ}

/-- Of two corners at a port of a pair of pants, the earlier one is not the corner which follows
the later one in its triangle. -/
theorem localCorner_ne_of_lt :
    ∀ (c : Bool) (j : Fin 3) (i i' : Fin 5), i < i' →
      localCorner c j i ≠ ((localCorner c j i').1, (localCorner c j i').2 + 1) := by
  decide

variable (Q) in
/-- Of two corners of a pair of pants at a port, the earlier one is not the corner which
follows the later one in its triangle. -/
theorem portCorner_ne_of_lt (p : P) (j : Fin 3) {i i' : Fin 5} (h : i < i') :
    Q.portCorner p j i ≠ ((Q.portCorner p j i').1, (Q.portCorner p j i').2 + 1) := fun he =>
  localCorner_ne_of_lt (Q.colour p) j i i' h
    (Prod.ext (congrArg (fun a : (P × (Bool ⊕ Fin 3)) × Fin 3 => a.1.2) he)
      (congrArg (fun a : (P × (Bool ⊕ Fin 3)) × Fin 3 => a.2) he))

end PantsPattern

/-- The place of the first corner at a vertex of a pants pattern, counted from a place `a`
among the places `1, …, 5`. -/
theorem val_zero_sub_natCast {a : ℕ} (h1 : 1 ≤ a) (h5 : a ≤ 5) :
    ((0 : ZMod 10) - (a : ZMod 10)).val = 10 - a := by
  interval_cases a <;> rfl

/-- The place of the sixth corner at a vertex of a pants pattern, counted from a place `a`
among the places `0, …, 5`. -/
theorem val_five_sub_natCast {a : ℕ} (h5 : a ≤ 5) :
    ((5 : ZMod 10) - (a : ZMod 10)).val = 5 - a := by
  interval_cases a <;> rfl

namespace IdealTriangulation

section Pants

variable {P Γ : Type*} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {U : Opens S}
  {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)} {Q : PantsPattern P Γ}
  {V : Set S}

open PantsPattern in
/-- **Reduction at a port of positive corners.**  Let `T` be a triangulation of the oriented
surface `S` without boundary by a pants pattern `Q` and `lam` its restriction to the complement
`U` of the vertices, a smooth ideal triangulation.  Let `C` be a subset of `U` in normal
position which is a smooth multicurve of `S`.  If the five corners of a pair of pants at one of
its ports are all cut off by arcs of `C`, then some subset of `U` in normal position is a
smooth multicurve of `S` with the class of `C`, with fewer points on the pants curve of this
port and no more points on the other pants curves. -/
theorem IsNormalCurve.exists_curveClass_eq_lt_of_forall_pos
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ)
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side) {C : Set U}
    {k : Γ ⊕ P × Fin 3 × Bool → ℤ} {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    (hC : lam.IsNormalCurve C k) (hx : ∀ f l, k (lam.side f l) = x f l + x f (l + 1))
    (hmc : IsSmoothMulticurve (Subtype.val '' C : Set S))
    (p : P) (j : Fin 3)
    (hpos5 : ∀ i : Fin 5, 0 < x (Q.portCorner p j i).1 (Q.portCorner p j i).2) :
    ∃ (C₂ : Set U) (k₂ : Γ ⊕ P × Fin 3 × Bool → ℤ), lam.IsNormalCurve C₂ k₂ ∧
      IsSmoothMulticurve (Subtype.val '' C₂ : Set S) ∧
      curveClass o R A (Subtype.val '' C : Set S) = curveClass o R A (Subtype.val '' C₂) ∧
      k₂ (inl (Q.curve p j)) < k (inl (Q.curve p j)) ∧ ∀ c, k₂ (inl c) ≤ k (inl c) := by
  have hside : lam.side = Q.side := hST.side_eq.trans hQ
  have hb : ∀ f l, ¬ IsBoundarySide lam.side f l := fun f l => by
    rw [hside]
    exact Q.not_isBoundarySide_side f l
  have hσ : cornerPerm lam.sideLeTwo hb =
      cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side :=
    cornerPerm_congr hside _ _ _ _
  -- the other pair of pants on the curve of the port
  obtain ⟨p₂, j₂, hp₂, hj₂⟩ := Q.exists_curve_eq (Q.curve p j) (!Q.colour p)
  have hc' : Q.colour p = !Q.colour p₂ := by rw [hp₂, Bool.not_not]
  have hpp : p ≠ p₂ := by
    rintro rfl
    cases hp : Q.colour p <;> simp [hp] at hp₂
  -- the ten corners at the vertex, those of the other pair of pants first
  obtain ⟨w, hw⟩ : ∃ w : ZMod 10 → (P × (Bool ⊕ Fin 3)) × Fin 3,
      w = Q.vertexCorner p₂ j₂ p j := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ, ∀ n, u n = x (w (n : ZMod 10)).1 (w (n : ZMod 10)).2 :=
    ⟨_, fun _ => rfl⟩
  have hw5 : ∀ i : Fin 5, w (((i : ℕ) + 5 : ℕ) : ZMod 10) = Q.portCorner p j i := fun i => by
    rw [hw, Nat.cast_add, Nat.cast_ofNat, vertexCorner_add_five, vertexCorner_natCast]
  have hw0 : ∀ i : Fin 5, w ((i : ℕ) : ZMod 10) = Q.portCorner p₂ j₂ i := fun i => by
    rw [hw, vertexCorner_natCast]
  have hper : ∀ n, u (n + 10) = u n := fun n => by
    rw [hu, hu, Nat.cast_add, ZMod.natCast_self, add_zero]
  have hmod : ∀ n, u n = u (n % 10) := fun n => by
    rw [hu, hu, ZMod.natCast_mod]
  have hupos : ∀ n, 5 ≤ n → n < 10 → 0 < u n := fun n h5 h10 => by
    obtain ⟨i, rfl⟩ : ∃ i : Fin 5, n = (i : ℕ) + 5 := ⟨⟨n - 5, by omega⟩, by simp; omega⟩
    rw [hu, hw5]
    exact hpos5 i
  have hvert : ∀ i, Q.vert (w i).1 (w i).2 = Q.curve p₂ j₂ := fun i => by
    rw [hw]
    exact vert_vertexCorner hj₂.symm i
  -- the loop at the vertex is the side of the first and of the sixth corner
  have hs0 : lam.side (p₂, inr j₂) 1 = inl (Q.curve p₂ j₂) := by
    rw [hside]
    simp [PantsPattern.side]
  have hs5 : lam.side (p, inr j) 1 = inl (Q.curve p₂ j₂) := by
    rw [hside]
    simp [PantsPattern.side, hj₂]
  have hw0' : w 0 = ((p₂, inr j₂), 1) := by rw [hw]; rfl
  have hw5' : w 5 = ((p, inr j), 1) := by rw [hw]; rfl
  rw [← hj₂]
  by_cases hz2 : ∃ z₁ z₂ : ℕ, z₁ < z₂ ∧ z₂ ≤ 4 ∧ u z₁ = 0 ∧ u z₂ = 0
  · -- two zeros: the run through the five corners of the port can be slid
    obtain ⟨z₁, z₂, h12, h2, hz₁, hz₂⟩ := hz2
    obtain ⟨a, m, b, ha1, ha5, hba, ham, hza, hzb, hrunpos⟩ :=
      exists_run_of_two_zeros hper hupos h12 h2 hz₁ hz₂
    have hzl : x (w ((a : ZMod 10) - 1)).1 (w ((a : ZMod 10) - 1)).2 = 0 := by
      rw [hu, Nat.cast_pred ha1] at hza
      exact hza
    have hcast : ((a : ZMod 10) + m) = (b : ZMod 10) := by
      rw [← Nat.cast_add, ham, Nat.cast_add, ZMod.natCast_self, add_zero]
    have hpa : 0 < x (w (a : ZMod 10)).1 (w (a : ZMod 10)).2 := by
      have h := hrunpos 0 (by omega)
      rw [hu, add_zero] at h
      exact h
    have hrunQ : IsSlideRun (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) x
        (Q.vertexCorner p₂ j₂ p j (a : ZMod 10)) m := by
      rw [isSlideRun_vertexCorner_iff hc' hj₂.symm, ← hw]
      refine ⟨by omega, fun i hi => ?_, hzl, ?_, ?_, ?_⟩
      · have h := hrunpos i hi
        rw [hu, Nat.cast_add] at h
        exact h
      · rw [hcast, ← hu]
        exact hzb
      · -- the edge end at which the run starts carries a point
        have h1 : cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side
            (w ((a : ZMod 10) - 1)) = w (a : ZMod 10) := by
          rw [hw, cornerPerm_vertexCorner hc' hj₂.symm, sub_add_cancel]
        rw [cornerPerm_apply] at h1
        have h2 := (partner_spec (Q.not_isBoundarySide_side (w ((a : ZMod 10) - 1)).1
          ((w ((a : ZMod 10) - 1)).2 + 2))).2
        rw [h1] at h2
        have h3 := hx (w (a : ZMod 10)).1 (w (a : ZMod 10)).2
        have h4 := hx (w ((a : ZMod 10) - 1)).1 ((w ((a : ZMod 10) - 1)).2 + 2)
        rw [hside, h2] at h3
        rw [hside, h3, add_two_add_one, hzl] at h4
        have h5 : (x (w (a : ZMod 10)).1 (w (a : ZMod 10)).2 : ℤ) ≤
            x (w ((a : ZMod 10) - 1)).1 ((w ((a : ZMod 10) - 1)).2 + 2) := by
          have : (0 : ℤ) ≤ x (w (a : ZMod 10)).1 ((w (a : ZMod 10)).2 + 1) :=
            Int.natCast_nonneg _
          push_cast at h4
          linarith
        have h6 : x (w (a : ZMod 10)).1 (w (a : ZMod 10)).2 ≤
            x (w ((a : ZMod 10) - 1)).1 ((w ((a : ZMod 10) - 1)).2 + 2) := by
          exact_mod_cast h5
        exact lt_of_lt_of_le hpa h6
      · -- the strand enters and leaves through different arcs
        have e1 : w ((a : ZMod 10) + m) = Q.portCorner p₂ j₂ ⟨b, by omega⟩ := by
          rw [hcast]
          exact hw0 ⟨b, by omega⟩
        have e2 : w ((a : ZMod 10) - 1) = Q.portCorner p₂ j₂ ⟨a - 1, by omega⟩ := by
          rw [← Nat.cast_pred ha1]
          exact hw0 ⟨a - 1, by omega⟩
        rw [e1, e2]
        exact Q.portCorner_ne_of_lt p₂ j₂ (Fin.mk_lt_mk.2 (by omega))
    rw [← hw] at hrunQ
    have hrun : IsSlideRun (cornerPerm lam.sideLeTwo hb) x (w (a : ZMod 10)) m := by
      rw [hσ]
      exact hrunQ
    have hxcons : ∀ f l, x f l + x f (l + 1) = x (partner lam.side f l).1
        (partner lam.side f l).2 + x (partner lam.side f l).1 ((partner lam.side f l).2 + 1) :=
      fun f l => by
        have h1 := hx f l
        have h2 := hx (partner lam.side f l).1 (partner lam.side f l).2
        rw [(partner_spec (hb f l)).2] at h2
        exact_mod_cast h1.symm.trans h2
    obtain ⟨x', hsum⟩ := hrun.exists_cornerNumbers lam.sideLeTwo hb hxcons
    obtain ⟨C', k', hC', hx', hmc', hcl⟩ :=
      hC.exists_isSmoothMulticurve_of_isSlideStep o R A hST hb hx hmc
        ⟨w (a : ZMod 10), m, hrun, hsum⟩
    have hk' : ∀ f l, k' (lam.side f l) = k (lam.side f l) +
        slideShift (cornerPerm lam.sideLeTwo hb) (w (a : ZMod 10)) m (f, l) +
          slideShift (cornerPerm lam.sideLeTwo hb) (w (a : ZMod 10)) m
            (partner lam.side f l) := fun f l => by
      rw [hx', hx]
      exact_mod_cast hsum f l
    -- the loop at the vertex loses two points
    have hloop0 : k' (inl (Q.curve p₂ j₂)) = k (inl (Q.curve p₂ j₂)) - 2 := by
      have hpart : partner lam.side (p₂, inr j₂) 1 = ((p, inr j), 1) :=
        (eq_partner lam.sideLeTwo (f := (p₂, inr j₂)) (k := 1) (g := (p, inr j)) (j := 1)
          (fun h => hpp (congrArg (fun a : (P × (Bool ⊕ Fin 3)) × Fin 3 => a.1.1) h))
          (hs5.trans hs0.symm)).symm
      have h1 := hk' (p₂, inr j₂) 1
      rw [hs0, hpart, hσ, ← hw0', ← hw5', hw, slideShift_vertexCorner hc' hj₂.symm,
        slideShift_vertexCorner hc' hj₂.symm, val_zero_sub_natCast ha1 ha5,
        val_five_sub_natCast ha5, if_pos (by omega), if_pos (by omega)] at h1
      linarith
    -- the other loops keep their points
    have hloop : ∀ c, c ≠ Q.curve p₂ j₂ → k' (inl c) = k (inl c) := by
      intro c hc
      obtain ⟨q, i, -, hqi⟩ := Q.exists_curve_eq c false
      have hsq : lam.side (q, inr i) 1 = inl c := by
        rw [hside]
        simp [PantsPattern.side, hqi]
      have hv1 : Q.vert (w (a : ZMod 10)).1 (w (a : ZMod 10)).2 ≠ Q.vert (q, inr i) 1 := by
        rw [hvert]
        simp only [PantsPattern.vert]
        rw [if_neg (by decide), hqi]
        exact fun h => hc h.symm
      have hv2 : Q.vert (w (a : ZMod 10)).1 (w (a : ZMod 10)).2 ≠
          Q.vert (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ((q, inr i), 1 + 1)).1
            (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ((q, inr i), 1 + 1)).2 := by
        rw [hvert, Q.vert_cornerPerm]
        simp only [PantsPattern.vert]
        rw [if_neg (by decide), hqi]
        exact fun h => hc h.symm
      have h1 := hk' (q, inr i) 1
      rw [hsq, hσ, hside, Q.partner_eq_cornerPerm, slideShift_eq_zero_of_vert_ne hv1,
        slideShift_eq_zero_of_vert_ne hv2] at h1
      linarith
    refine ⟨C', k', hC', hmc', hcl, by rw [hloop0]; omega, fun c => ?_⟩
    by_cases hc : c = Q.curve p₂ j₂
    · rw [hc, hloop0]
      omega
    · rw [hloop c hc]
  · -- at most one zero
    have hnz : ∀ z : ℕ, z ≤ 4 → u z = 0 → ∀ n, n % 10 ≠ z → 0 < u n := by
      intro z hz4 hz0 n hn
      rw [hmod]
      rcases Nat.lt_or_ge (n % 10) 5 with h5 | h5
      · refine Nat.pos_of_ne_zero fun h0 => hz2 ?_
        rcases Nat.lt_or_gt_of_ne hn with hlt | hgt
        · exact ⟨n % 10, z, hlt, hz4, h0, hz0⟩
        · exact ⟨z, n % 10, hgt, by omega, hz0, h0⟩
      · exact hupos _ h5 (Nat.mod_lt _ (by norm_num))
    have hcycle : ∀ i i', (cornerPerm lam.sideLeTwo hb).SameCycle (w i) (w i') := fun i i' => by
      rw [hσ, Q.sameCycle_cornerPerm_iff, hvert, hvert]
    by_cases hz1 : ∃ z : ℕ, z ≤ 4 ∧ u z = 0
    · -- exactly one zero: the innermost strand is pulled across the vertex
      obtain ⟨z, hz4, hz0⟩ := hz1
      have hinv : (cornerPerm lam.sideLeTwo hb)⁻¹ (w ((z + 1 : ℕ) : ZMod 10)) =
          w (z : ZMod 10) := by
        rw [Equiv.Perm.inv_eq_iff_eq, hσ, hw, cornerPerm_vertexCorner hc' hj₂.symm,
          Nat.cast_succ]
      obtain ⟨C', k', hC', hle, hlt, hmc', hcl⟩ :=
        hC.exists_forall_sameCycle_lt o R A hST hb hx hmc (w ((z + 1 : ℕ) : ZMod 10))
        (by rw [hσ, hw, Q.minimalPeriod_cornerPerm]; norm_num)
        (by rw [hinv, ← hu]; exact hz0) (fun i hi => by
          rw [hσ, Q.minimalPeriod_cornerPerm] at hi
          rw [hσ, hw, cornerPerm_pow_vertexCorner hc' hj₂.symm, ← hw, ← Nat.cast_add, ← hu]
          exact hnz z hz4 hz0 _ (by omega))
      refine ⟨C', k', hC', hmc', hcl, ?_, fun c => hle (inl c)⟩
      have h1 := hlt (w 0) (hcycle _ _)
      rw [hw0', hs0] at h1
      exact h1
    · -- no zero: a curve around the vertex
      refine absurd hmc
        (hC.not_isSmoothMulticurve_of_forall_pos hST hb hx (w 0) fun q hq => ?_)
      rw [hσ, Q.sameCycle_cornerPerm_iff, hvert] at hq
      obtain ⟨i, hi⟩ := exists_vertexCorner_eq_of_vert_eq hc' hj₂.symm hq.symm
      rw [← hw] at hi
      rw [← hi, ← ZMod.natCast_zmod_val i, ← hu, hmod]
      rcases Nat.lt_or_ge (i.val % 10) 5 with h5 | h5
      · exact Nat.pos_of_ne_zero fun h0 => hz1 ⟨_, by omega, h0⟩
      · exact hupos _ h5 (Nat.mod_lt _ (by norm_num))

open PantsPattern in
/-- **A multicurve lift of least weight is taut at every port.**  Let `T` be a triangulation of
the oriented surface `S` without boundary by a pants pattern `Q` and `lam` its restriction to
the complement `U` of the vertices, a smooth ideal triangulation.  Let `C` be a subset of `U`
in normal position which is a smooth multicurve of `S` and has the least total number of points
on the pants curves among the subsets in normal position which are isotopic to it in `S`.  Then
at every port of every pair of pants some corner is cut off by no arc of `C`. -/
theorem IsNormalCurve.exists_portCorner_eq_zero_of_forall_le [Fintype Γ]
    {o : Manifold.Orientation (𝓡∂ 2) S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side) {C : Set U}
    {k : Γ ⊕ P × Fin 3 × Bool → ℤ} {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    (hC : lam.IsNormalCurve C k) (hx : ∀ f l, k (lam.side f l) = x f l + x f (l + 1))
    (hmc : IsSmoothMulticurve (Subtype.val '' C : Set S))
    (hmin : ∀ (C' : Set U) (k' : Γ ⊕ P × Fin 3 × Bool → ℤ), lam.IsNormalCurve C' k' →
      SmoothIsotopic (Subtype.val '' C : Set S) (Subtype.val '' C') →
      ∑ c, k (inl c) ≤ ∑ c, k' (inl c))
    (p : P) (j : Fin 3) :
    ∃ i : Fin 5, x (Q.portCorner p j i).1 (Q.portCorner p j i).2 = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨C₂, k₂, hC₂, hmc₂, hcl, hlt, hle⟩ :=
    hC.exists_curveClass_eq_lt_of_forall_pos o ℤ (-1) hST hQ hx hmc p j
      fun i => Nat.pos_of_ne_zero (hne i)
  exact absurd (hmin C₂ k₂ hC₂ (smoothIsotopic_of_curveClass_eq o ℤ (-1) hmc hmc₂ hcl))
    (not_le.2 (Finset.sum_lt_sum (fun c _ => hle c) ⟨Q.curve p j, Finset.mem_univ _, hlt⟩))

end Pants

end IdealTriangulation

end Surface
