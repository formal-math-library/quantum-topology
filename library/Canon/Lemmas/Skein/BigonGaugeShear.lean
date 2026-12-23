/-
The bigon embedded in a surface with its two edges possibly on one boundary edge: shears which
put the ends on the left edge above the ends on the right edge, and the linear map of stated
skein modules.
-/
import Canon.Lemmas.Skein.BigonTrianglePush
import Canon.Lemmas.Skein.EndGaugeBoundary
import Canon.Lemmas.Skein.FaceLiftPieces
import Canon.Lemmas.Skein.ShearEmbedding
import Canon.Lemmas.Skein.StatedEmbedding
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Skein.Bigon

/-!
# The gauge shear of the bigon into a surface

Let `j` be a smooth injective orientation-preserving map of the bigon `[0, 1] × ℝ` into an
oriented surface `S` which sends boundary points to boundary points.  The two edges of the bigon
may go into one boundary edge of `S`, for instance when the bigon is a neighbourhood of a
boundary puncture of `S` both of whose boundary rays lie on one boundary edge.  Then the image
of a stated tangle of the bigon is a stated tangle of `S` only if its ends over the left edge
and its ends over the right edge have different heights, and `j` does not induce a homomorphism
of stated skein algebras.

A *left gauge* of weight `c` is a smooth function on the bigon which is `c` on the left edge
and `0` on the right edge.  The shear `(z, h) ↦ (j z, h + g z)` by a left gauge of large weight
lifts the ends on the left edge above the ends on the right edge and keeps the order of the
ends on each edge, so it carries a stated tangle of the bigon to a stated tangle of `S`.  The
class of the image does not depend on the gauge, and the pictures of the defining relations go
to pictures of the same relations, for a gauge which is constant on the half-disc of the
picture.  This gives a linear map of stated skein modules.

## Main definitions and statements

* `Skein.Bigon.IsLeftGauge g c`, `Skein.Bigon.isLeftGauge_of_contDiff`,
  `Skein.Bigon.exists_isLeftGauge_const`: left gauges, and left gauges which are constant on the
  half-disc of a chart at a boundary point.
* `Skein.Bigon.IsLeftAbove B c`: the points of `B` over the left edge, raised by `c`, are
  higher than its points over the right edge.
* `Skein.Bigon.isotopicB_shear_of_isLeftGauge`: the class of the sheared tangle does not depend
  on the gauge.
* `Skein.Bigon.exists_linearMap_shear`: the linear map of stated skein modules, with its values
  on all stated tangles.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-! ### Left gauges -/

/-- The function `g` on the bigon is a *left gauge* of weight `c`: it is smooth, it is `c` on
the left edge, and it is `0` on the right edge. -/
structure IsLeftGauge (g : Icc (0 : ℝ) 1 × ℝ → ℝ) (c : ℝ) : Prop where
  contMDiff : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ g
  left : ∀ z : Icc (0 : ℝ) 1 × ℝ, (z.1 : ℝ) = 0 → g z = c
  right : ∀ z : Icc (0 : ℝ) 1 × ℝ, (z.1 : ℝ) = 1 → g z = 0

/-- A smooth function `φ` of the first coordinate with `φ 0 = 1` and `φ 1 = 0`, multiplied by
`c`, is a left gauge of weight `c`. -/
theorem isLeftGauge_of_contDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 1) (h1 : φ 1 = 0)
    (c : ℝ) : IsLeftGauge (fun z => c * φ (z.1 : ℝ)) c where
  contMDiff := contMDiff_const.mul
    (hφ.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_fst))
  left := fun z hz => by rw [hz, h0, mul_one]
  right := fun z hz => by rw [hz, h1, mul_zero]

/-- A left gauge takes the same value at two boundary points of the bigon on one edge. -/
theorem IsLeftGauge.eq_of_fst_eq {g : Icc (0 : ℝ) 1 × ℝ → ℝ} {c : ℝ} (hg : IsLeftGauge g c)
    {x y : Icc (0 : ℝ) 1 × ℝ}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (h : (y.1 : ℝ) = (x.1 : ℝ)) : g x = g y := by
  rcases (mem_boundary_strip_iff x).1 hx with h0 | h1
  · rw [hg.left x h0, hg.left y (h.trans h0)]
  · rw [hg.right x h1, hg.right y (h.trans h1)]

/-- The boundary points of the image of an orientation-preserving chart of the bigon at a
boundary point lie on the edge of the image of the origin. -/
theorem fst_eq_of_isOrientedHalfDisc {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ}
    (hψ : IsOrientedHalfDisc orientation ψ) {x : EuclideanHalfSpace 2}
    (hx : ψ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) :
    ((ψ x).1 : ℝ) = ((ψ 0).1 : ℝ) := by
  have h0b : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := (hψ.2.2.2 0).2 rfl
  have hx0 : x.1 0 = 0 := (hψ.2.2.2 x).1 hx
  have hc := hψ.connectedComponentIn_eq (x.1 1)
  rw [← eq_halfPlanePt_zero (x := x) hx0 rfl] at hc
  have hmem : ψ x ∈ connectedComponentIn
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (ψ 0) := by
    rw [← hc]
    exact mem_connectedComponentIn hx
  rw [connectedComponentIn_boundary_strip h0b] at hmem
  exact hmem

/-- **A left gauge which is constant on the half-disc of a chart at a boundary point.**  For
every orientation-preserving chart `ψ` of the bigon at a boundary point there is a left gauge of
weight `c` which is constant on the image of the standard half-disc: the image is compact and
does not meet the other edge. -/
theorem exists_isLeftGauge_const (c : ℝ) {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ}
    (hψ : IsOrientedHalfDisc orientation ψ) :
    ∃ (g : Icc (0 : ℝ) 1 × ℝ → ℝ) (c₀ : ℝ), IsLeftGauge g c ∧
      ∀ x ∈ standardHalfDisc, g (ψ x) = c₀ := by
  have h0b : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := (hψ.2.2.2 0).2 rfl
  have hcont : ContinuousOn (fun x : EuclideanHalfSpace 2 => ((ψ x).1 : ℝ)) standardHalfDisc :=
    (continuous_subtype_val.comp (continuous_fst.comp hψ.1.continuous)).continuousOn
  have hne : (standardHalfDisc : Set (EuclideanHalfSpace 2)).Nonempty :=
    ⟨0, fun k => by change |(0 : ℝ)| ≤ 3; norm_num⟩
  rcases (mem_boundary_strip_iff _).1 h0b with h0 | h1
  · -- the chart is at the left edge: the image stays away from the right edge
    obtain ⟨x₀, hx₀, hmax⟩ := TwoPunctures.isCompact_standardHalfDisc.exists_isMaxOn hne hcont
    set s₁ : ℝ := ((ψ x₀).1 : ℝ) with hs₁
    have hs₁0 : 0 ≤ s₁ := (ψ x₀).1.2.1
    have hs₁1 : s₁ < 1 := by
      refine lt_of_le_of_ne (ψ x₀).1.2.2 fun h => ?_
      have := fst_eq_of_isOrientedHalfDisc hψ ((mem_boundary_strip_iff _).2 (Or.inr h))
      rw [h0] at this
      rw [hs₁] at h
      linarith
    have hφ : ContDiff ℝ ∞ fun s : ℝ => 1 - Real.smoothTransition ((s - s₁) / (1 - s₁)) :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
    refine ⟨_, c, isLeftGauge_of_contDiff hφ ?_ ?_ c, fun x hx => ?_⟩
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]
    · rw [div_self (by linarith), Real.smoothTransition.one_of_one_le le_rfl, sub_self]
    · have hle : ((ψ x).1 : ℝ) ≤ s₁ := hmax hx
      show c * (1 - Real.smoothTransition ((((ψ x).1 : ℝ) - s₁) / (1 - s₁))) = c
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero, mul_one]
  · -- the chart is at the right edge: the image stays away from the left edge
    obtain ⟨x₀, hx₀, hmin⟩ := TwoPunctures.isCompact_standardHalfDisc.exists_isMinOn hne hcont
    set s₀ : ℝ := ((ψ x₀).1 : ℝ) with hs₀
    have hs₀1 : s₀ ≤ 1 := (ψ x₀).1.2.2
    have hs₀0 : 0 < s₀ := by
      refine lt_of_le_of_ne (ψ x₀).1.2.1 fun h => ?_
      have := fst_eq_of_isOrientedHalfDisc hψ ((mem_boundary_strip_iff _).2 (Or.inl h.symm))
      rw [h1] at this
      rw [hs₀] at h
      linarith
    have hφ : ContDiff ℝ ∞ fun s : ℝ => 1 - Real.smoothTransition (s / s₀) :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
    refine ⟨_, 0, isLeftGauge_of_contDiff hφ ?_ ?_ c, fun x hx => ?_⟩
    · rw [zero_div, Real.smoothTransition.zero_of_nonpos le_rfl, sub_zero]
    · rw [Real.smoothTransition.one_of_one_le ((one_le_div hs₀0).2 hs₀1), sub_self]
    · have hle : s₀ ≤ ((ψ x).1 : ℝ) := hmin hx
      show c * (1 - Real.smoothTransition (((ψ x).1 : ℝ) / s₀)) = 0
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hs₀0).2 hle), sub_self, mul_zero]

/-- The convex combinations of two left gauges are left gauges. -/
theorem IsLeftGauge.segment {g g' : Icc (0 : ℝ) 1 × ℝ → ℝ} {c c' : ℝ} (hg : IsLeftGauge g c)
    (hg' : IsLeftGauge g' c') (u : ℝ) :
    IsLeftGauge (fun z => (1 - u) * g z + u * g' z) ((1 - u) * c + u * c') where
  contMDiff := (contMDiff_const.mul hg.contMDiff).add (contMDiff_const.mul hg'.contMDiff)
  left := fun z hz => by rw [hg.left z hz, hg'.left z hz]
  right := fun z hz => by rw [hg.right z hz, hg'.right z hz]; ring

/-! ### Separated ends -/

/-- The points of the set `B` of the thickened bigon over the left edge, raised by `c`, are
higher than its points over the right edge. -/
def IsLeftAbove (B : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)) (c : ℝ) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, (p.1.1 : ℝ) = 0 → (q.1.1 : ℝ) = 1 → q.2 < p.2 + c

/-- A set of bounded heights has its left points above its right points after a lift. -/
theorem isLeftAbove_of_forall_abs_le {B : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} {M : ℝ}
    (h : ∀ p ∈ B, |p.2| ≤ M) : IsLeftAbove B (2 * M + 1) := fun p hp q hq _ _ => by
  have h1 := (abs_le.1 (h p hp)).1
  have h2 := (abs_le.1 (h q hq)).2
  linarith

/-- The margins after the lift by which the left points are above the right points form a
convex set. -/
theorem IsLeftAbove.segment {c c' : ℝ} {B : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)}
    (h : IsLeftAbove B c) (h' : IsLeftAbove B c') {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsLeftAbove B ((1 - u) * c + u * c') := by
  intro p hp q hq hp0 hq1
  have h1 := h p hp q hq hp0 hq1
  have h2 := h' p hp q hq hp0 hq1
  have e : p.2 + ((1 - u) * c + u * c') = (1 - u) * (p.2 + c) + u * (p.2 + c') := by ring
  have e' : q.2 = (1 - u) * q.2 + u * q.2 := by ring
  rw [e, e']
  rcases hu.1.eq_or_lt with rfl | hu0
  · simpa using h1
  · have h3 : (1 - u) * q.2 ≤ (1 - u) * (p.2 + c) :=
      mul_le_mul_of_nonneg_left h1.le (by linarith [hu.2])
    have h4 : u * q.2 < u * (p.2 + c') := mul_lt_mul_of_pos_left h2 hu0
    linarith

variable {L : Type*}

/-- A stated tangle all of whose ends are ends of a stated tangle with the left ends above the
right ends has its left ends above its right ends. -/
theorem IsLeftAbove.of_ends {c : ℝ} {T T' : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L} (h : IsLeftAbove T.1.1 c)
    (he : ∀ p, (∃ l, p ∈ T'.1.2 l) → ∃ l, p ∈ T.1.2 l) : IsLeftAbove T'.1.1 c := by
  have key : ∀ p ∈ T'.1.1,
      p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) → p ∈ T.1.1 := by
    intro p hp hb
    obtain ⟨l, hl⟩ := he p (T'.exists_mem_ends hp hb)
    exact (T.ends_subset_inter_boundary l hl).1
  intro p hp q hq hp0 hq1
  exact h p (key p hp ((mem_boundary_strip_iff _).2 (Or.inl hp0))) q
    (key q hq ((mem_boundary_strip_iff _).2 (Or.inr hq1))) hp0 hq1

/-- Every stated tangle of the bigon has its left ends above its right ends after some lift. -/
theorem exists_isLeftAbove (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) : ∃ c : ℝ, IsLeftAbove T.1.1 c := by
  obtain ⟨M, hM⟩ := T.isCompact.exists_bound_of_continuousOn
    (f := fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => p.2) continuous_snd.continuousOn
  exact ⟨2 * M + 1, isLeftAbove_of_forall_abs_le hM⟩

/-- The stages of a smooth deformation of boundary tangles of the bigon have their left ends
above their right ends after one lift: the heights of their points are bounded. -/
theorem exists_isLeftAbove_deformation {n m : ℕ}
    {c : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hsm : IsSmoothBandDeformation (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (c u) (a u)) :
    ∃ c₁ : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, IsLeftAbove (bandSystemSet (c u) (a u)) c₁ := by
  obtain ⟨M, hM⟩ := hsm.exists_forall_abs_snd_le hpar
  exact ⟨2 * M + 1, fun u hu => isLeftAbove_of_forall_abs_le (hM u hu)⟩

/-! ### Shears by left gauges -/

/-- **The shear by a left gauge keeps the ends of a tangle apart.**  Let `g` be a left gauge of
weight `c` and let the left boundary points of the bands `c₀`, `a₀` of a boundary tangle of the
bigon be above the right ones after a lift by `c`.  Then two boundary points of the bands which
have the same height after the shear by `g` are equal. -/
theorem IsLeftGauge.eq_of_shear_eq {g : Icc (0 : ℝ) 1 × ℝ → ℝ} {c : ℝ} (hg : IsLeftGauge g c)
    {n m : ℕ} {c₀ : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a₀ : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₀ a₀)
    (hs : IsLeftAbove (bandSystemSet c₀ a₀) c) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (hp : p ∈ bandSystemSet c₀ a₀) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) (hq : q ∈ bandSystemSet c₀ a₀)
    (hpb : p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (hqb : q.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (hh : p.2 + g p.1 = q.2 + g q.1) : p = q := by
  have same : (q.1.1 : ℝ) = (p.1.1 : ℝ) → p = q := by
    intro e
    have hgg := hg.eq_of_fst_eq hpb e
    rw [hgg] at hh
    refine hc.2.2.2 p hp q hq (TangleStack.mem_boundary_prod_real_iff.2 hpb)
      (TangleStack.mem_boundary_prod_real_iff.2 hqb) ?_ (add_right_cancel hh)
    rw [connectedComponentIn_boundary_strip hpb, connectedComponentIn_boundary_strip hqb, e]
  rcases (mem_boundary_strip_iff _).1 hpb with hp0 | hp1 <;>
    rcases (mem_boundary_strip_iff _).1 hqb with hq0 | hq1
  · exact same (hq0.trans hp0.symm)
  · exfalso
    have h1 := hs p hp q hq hp0 hq1
    rw [hg.left _ hp0, hg.right _ hq1] at hh
    linarith
  · exfalso
    have h1 := hs q hq p hp hq0 hp1
    rw [hg.right _ hp1, hg.left _ hq0] at hh
    linarith
  · exact same (hq1.trans hp1.symm)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o' : Manifold.Orientation I' S'} {P : Set (Icc (0 : ℝ) 1 × ℝ)} {P' : Set S'}
  {j : Icc (0 : ℝ) 1 × ℝ → S'}

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ S'] in
/-- A stated tangle of the bigon whose left ends are above its right ends after a lift by `c`
is shearable over every map of the bigon into a surface by every left gauge of weight `c`. -/
theorem IsLeftGauge.isShearable (j : Icc (0 : ℝ) 1 × ℝ → S') {g : Icc (0 : ℝ) 1 × ℝ → ℝ}
    {c : ℝ} (hg : IsLeftGauge g c)
    {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L}
    (hs : IsLeftAbove T.1.1 c) : T.IsShearable I' j g := by
  obtain ⟨n, m, c₀, a₀, σ, hc, hB, he⟩ := T.2
  have key : ∀ x : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (∃ l, x ∈ T.1.2 l) →
      x ∈ bandSystemSet c₀ a₀ ∧
        x.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
    intro x hx
    have h : x ∈ {p | ∃ l, p ∈ T.1.2 l} := hx
    rw [T.iUnion_ends_eq_inter_boundary] at h
    exact ⟨hB ▸ h.1, TangleStack.mem_boundary_prod_real_iff.1 h.2⟩
  intro p q hp hq _ hh
  exact hg.eq_of_shear_eq hc (hB ▸ hs) p (key p hp).1 q (key q hq).1 (key p hp).2 (key q hq).2 hh

/-- **The class of the sheared tangle does not depend on the gauge.**  Two left gauges after
whose lifts the left ends of a stated tangle of the bigon are above its right ends carry it to
isotopic stated tangles of the surface: the straight path between the two gauges is a path of
such gauges. -/
theorem isotopicB_shear_of_isLeftGauge (hj : IsMarkedEmbedding orientation o' P P' j)
    {g g' : Icc (0 : ℝ) 1 × ℝ → ℝ} {c c' : ℝ} (hg : IsLeftGauge g c) (hg' : IsLeftGauge g' c')
    {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L}
    (hs : IsLeftAbove T.1.1 c) (hs' : IsLeftAbove T.1.1 c') :
    (T.shear hj hg.contMDiff (hg.isShearable j hs)).IsotopicB
      (T.shear hj hg'.contMDiff (hg'.isShearable j hs')) := by
  obtain ⟨n, m, c₀, a₀, σ, hc, hB, he⟩ := T.2
  have hγ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × (Icc (0 : ℝ) 1 × ℝ) => (1 - p.1) * g p.2 + p.1 * g' p.2 :=
    ((contMDiff_const.sub contMDiff_fst).mul (hg.contMDiff.comp contMDiff_snd)).add
      (contMDiff_fst.mul (hg'.contMDiff.comp contMDiff_snd))
  have h01 : T.1 = (bandSystemSet c₀ a₀, bandEnds a₀ σ) := Prod.ext hB he
  refine StatedTangle.isotopicB_shear hj
    (γ := fun u z => (1 - u) * g z + u * g' z) hγ (g₀ := g) (g₁ := g') hg.contMDiff hg'.contMDiff
    (funext fun z => by simp) (funext fun z => by simp) (hg.isShearable j hs)
    (hg'.isShearable j hs') (c := fun _ => c₀) (a := fun _ => a₀) (σ := σ)
    (TangleStack.isSmoothBandDeformation_const hc.1) (fun _ _ => hc) h01 h01
    fun u hu p hp q hq hpb hqb _ hh => ?_
  exact (hg.segment hg' u).eq_of_shear_eq hc (hB ▸ hs.segment hs' hu) p hp q hq hpb hqb hh

/-! ### Isotopies -/

/-- **Isotopic tangles of the bigon have isotopic images in the surface**, under the shear by a
left gauge of large weight. -/
theorem exists_isotopicB_shear (hj : IsMarkedEmbedding orientation o' P P' j)
    {T T' : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L}
    (h : T.IsotopicB T') :
    ∃ (g : Icc (0 : ℝ) 1 × ℝ → ℝ) (c : ℝ) (hg : IsLeftGauge g c) (hs : IsLeftAbove T.1.1 c)
      (hs' : IsLeftAbove T'.1.1 c),
      (T.shear hj hg.contMDiff (hg.isShearable j hs)).IsotopicB
        (T'.shear hj hg.contMDiff (hg.isShearable j hs')) := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, h0, h1⟩ := h
  obtain ⟨c₁, hc₁⟩ := exists_isLeftAbove_deformation hsm hpar
  have hg : IsLeftGauge (fun z : Icc (0 : ℝ) 1 × ℝ => c₁ * (1 - (z.1 : ℝ))) c₁ :=
    isLeftGauge_of_contDiff (φ := fun s => 1 - s) (by fun_prop) (by norm_num) (by norm_num) c₁
  have hs : IsLeftAbove T.1.1 c₁ := by
    rw [congrArg Prod.fst h0]
    exact hc₁ 0 (left_mem_Icc.2 zero_le_one)
  have hs' : IsLeftAbove T'.1.1 c₁ := by
    rw [congrArg Prod.fst h1]
    exact hc₁ 1 (right_mem_Icc.2 zero_le_one)
  exact ⟨_, c₁, hg, hs, hs', StatedTangle.isotopicB_shear hj
    (γ := fun _ z => c₁ * (1 - (z.1 : ℝ))) (hg.contMDiff.comp contMDiff_snd) hg.contMDiff
    hg.contMDiff rfl rfl (hg.isShearable j hs) (hg.isShearable j hs') hsm hpar h0 h1
    fun u hu p hp q hq hpb hqb _ hh => hg.eq_of_shear_eq (hpar u hu) (hc₁ u hu) p hp q hq hpb hqb hh⟩

/-! ### The pictures of the boundary relations -/

omit [FiniteDimensional ℝ E'] in
/-- **Consecutive ends stay consecutive under the shear by a left gauge.**  Let `g` be a left
gauge of weight `c` with the constant value `c₀` on the half-disc of the chart `ψ` of the
bigon, let no point of `B` over the edge of the chart lie at a height between the two ends of a
picture in the chart, and let the boundary points of `B` and the two ends lie in a set `B'`
whose left points are above its right points after a lift by `c`.  Then in the surface no
point of the image of `B` lies between the images of the two ends: the points of `B` over the
other edge are all above or all below them. -/
theorem noEndBetween_shear (hj : IsMarkedEmbedding orientation o' P P' j)
    {g : Icc (0 : ℝ) 1 × ℝ → ℝ} {c c₀ : ℝ} (hg : IsLeftGauge g c)
    {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}
    (hψ : IsOrientedHalfDisc orientation ψ) (hconst : ∀ x ∈ standardHalfDisc, g (ψ x) = c₀)
    {B B' : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)}
    (hno : NoEndBetween ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) B (ψ 0) (Prod.map ψ f '' lowerEnd)
      (Prod.map ψ f '' upperEnd))
    (hs : IsLeftAbove B' c)
    (hBB' : ∀ p ∈ B, p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) → p ∈ B')
    (hV : Prod.map ψ f '' lowerEnd ⊆ B') (hU : Prod.map ψ f '' upperEnd ⊆ B') :
    NoEndBetween I' (shearMap j g '' B) (j (ψ 0))
      (Prod.map (j ∘ ψ) (fun t => f t + c₀) '' lowerEnd)
      (Prod.map (j ∘ ψ) (fun t => f t + c₀) '' upperEnd) := by
  rintro _ ⟨p, hp, rfl⟩ hpb - _ ⟨⟨x, t⟩, hxt, rfl⟩ _ ⟨⟨x', t'⟩, hxt', rfl⟩ hmem
  have hpM : p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    hj.mem_boundary_iff.1 hpb
  have h0b : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := (hψ.2.2.2 0).2 rfl
  have hxb : ψ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    (hψ.2.2.2 x).2 hxt.1
  have hxb' : ψ x' ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    (hψ.2.2.2 x').2 hxt'.1
  have hx1 := fst_eq_of_isOrientedHalfDisc hψ hxb
  have hx1' := fst_eq_of_isOrientedHalfDisc hψ hxb'
  have hgx : g (ψ x) = c₀ := hconst x (lowerEnd_subset_standardHalfBall hxt).1
  have hm1 : f t + c₀ ≤ p.2 + g p.1 := hmem.1
  have hm2 : p.2 + g p.1 ≤ f t' + c₀ := hmem.2
  by_cases hcc : (p.1.1 : ℝ) = ((ψ 0).1 : ℝ)
  · have hgp : g p.1 = c₀ := (hg.eq_of_fst_eq hxb (hcc.trans hx1.symm)).symm.trans hgx
    refine hno p hp hpM ?_ (ψ x, f t) ⟨(x, t), hxt, rfl⟩ (ψ x', f t') ⟨(x', t'), hxt', rfl⟩
      ⟨by linarith, by linarith⟩
    rw [connectedComponentIn_boundary_strip hpM, connectedComponentIn_boundary_strip h0b, hcc]
  · have hpe : p ∈ B' := hBB' p hp hpM
    have hxe : (ψ x, f t) ∈ B' := hV ⟨(x, t), hxt, rfl⟩
    have hxe' : (ψ x', f t') ∈ B' := hU ⟨(x', t'), hxt', rfl⟩
    rcases (mem_boundary_strip_iff _).1 hpM with hp0 | hp1 <;>
      rcases (mem_boundary_strip_iff _).1 h0b with h00 | h01
    · exact hcc (hp0.trans h00.symm)
    · have h1 : f t' < p.2 + c := hs p hpe (ψ x', f t') hxe' hp0 (hx1'.trans h01)
      rw [hg.left _ hp0] at hm2
      rw [hg.right _ (hx1.trans h01)] at hgx
      linarith
    · have h1 : p.2 < f t + c := hs (ψ x, f t) hxe p hpe (hx1.trans h00) hp1
      rw [hg.right _ hp1] at hm1
      rw [hg.left _ (hx1.trans h00)] at hgx
      linarith
    · exact hcc (hp1.trans h01.symm)

/-- **The image of a trivial arc at the boundary.**  If `T'` is the union of the stated tangle
`T` of the bigon with a trivial arc at the boundary, then under the shear by a suitable left
gauge the image of `T'` is the union of the image of `T` with a trivial arc at the boundary of
the surface, with the same states. -/
theorem exists_isTrivialArcUnion_shear (hj : IsMarkedEmbedding orientation o' P P' j) {μ ν : L}
    {T T' : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L}
    (hT : StatedTangle.IsTrivialArcUnion orientation μ ν T T') :
    ∃ (g : Icc (0 : ℝ) 1 × ℝ → ℝ) (c : ℝ) (hg : IsLeftGauge g c) (hs : IsLeftAbove T.1.1 c)
      (hs' : IsLeftAbove T'.1.1 c),
      StatedTangle.IsTrivialArcUnion o' μ ν
        (T.shear hj hg.contMDiff (hg.isShearable j hs))
        (T'.shear hj hg.contMDiff (hg.isShearable j hs')) := by
  obtain ⟨ψ, f, hψ, hf, hdisj, hno, hB, he⟩ := hT
  obtain ⟨c, hc⟩ := exists_isLeftAbove T'
  obtain ⟨g, c₀, hg, hconst⟩ := exists_isLeftGauge_const c hψ
  have hs : IsLeftAbove T.1.1 c := hc.of_ends fun p hp => by
    obtain ⟨l, hl⟩ := hp
    exact ⟨l, by rw [he]; exact Or.inl (Or.inl hl)⟩
  have hU : Prod.map ψ f '' upperEnd ⊆ T'.1.1 := fun q hq =>
    (T'.ends_subset_inter_boundary μ (by rw [he]; exact Or.inl (Or.inr ⟨hq, rfl⟩))).1
  have hV : Prod.map ψ f '' lowerEnd ⊆ T'.1.1 := fun q hq =>
    (T'.ends_subset_inter_boundary ν (by rw [he]; exact Or.inr ⟨hq, rfl⟩)).1
  exact ⟨g, c, hg, hs, hc, StatedTangle.isTrivialArcUnion_shear hj
    hg.contMDiff (hg.isShearable j hs) (hg.isShearable j hc) hψ hf hdisj hB he hconst
    (noEndBetween_shear hj hg hψ hconst hno hc (fun p hp _ => by rw [hB]; exact Or.inl hp) hV hU)⟩

/-- **The image of an exchange of states at the boundary.**  If three stated tangles of the
bigon are related by an exchange of states at the boundary, then under the shear by a suitable
left gauge their images are related by an exchange of states at the boundary of the surface,
with the same states. -/
theorem exists_isStateExchange_shear (hj : IsMarkedEmbedding orientation o' P P' j) {μ ν : L}
    {T₁ T₂ T₃ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L}
    (hT : StatedTangle.IsStateExchange orientation μ ν T₁ T₂ T₃) :
    ∃ (g : Icc (0 : ℝ) 1 × ℝ → ℝ) (c : ℝ) (hg : IsLeftGauge g c) (hs₁ : IsLeftAbove T₁.1.1 c)
      (hs₂ : IsLeftAbove T₂.1.1 c) (hs₃ : IsLeftAbove T₃.1.1 c),
      StatedTangle.IsStateExchange o' μ ν
        (T₁.shear hj hg.contMDiff (hg.isShearable j hs₁))
        (T₂.shear hj hg.contMDiff (hg.isShearable j hs₂))
        (T₃.shear hj hg.contMDiff (hg.isShearable j hs₃)) := by
  obtain ⟨ψ, f, hψ, hf, h1, h3, h13, h21, hno, he1, he2⟩ := hT
  obtain ⟨c, hc⟩ := exists_isLeftAbove T₁
  obtain ⟨g, c₀, hg, hconst⟩ := exists_isLeftGauge_const c hψ
  have h31 : ∀ p, (∃ l, p ∈ T₃.1.2 l) → ∃ l, p ∈ T₁.1.2 l := fun p hp => by
    obtain ⟨l, hl⟩ := hp
    exact ⟨l, by rw [he1]; exact Or.inl (Or.inl hl)⟩
  have hU : ∀ q ∈ Prod.map ψ f '' upperEnd, q ∈ T₁.1.2 μ := fun q hq => by
    rw [he1]
    exact Or.inl (Or.inr ⟨hq, rfl⟩)
  have hV : ∀ q ∈ Prod.map ψ f '' lowerEnd, q ∈ T₁.1.2 ν := fun q hq => by
    rw [he1]
    exact Or.inr ⟨hq, rfl⟩
  have hs₂ : IsLeftAbove T₂.1.1 c := hc.of_ends fun p hp => by
    obtain ⟨l, hl⟩ := hp
    rw [he2] at hl
    rcases hl with (hl | ⟨hl, -⟩) | ⟨hl, -⟩
    · exact h31 p ⟨l, hl⟩
    · exact ⟨μ, hU p hl⟩
    · exact ⟨ν, hV p hl⟩
  have hs₃ : IsLeftAbove T₃.1.1 c := hc.of_ends h31
  refine ⟨g, c, hg, hc, hs₂, hs₃, StatedTangle.isStateExchange_shear hj
    hg.contMDiff (hg.isShearable j hc) (hg.isShearable j hs₂) (hg.isShearable j hs₃) hψ hf h1 h3
    h13 h21 he1 he2 hconst
    (noEndBetween_shear hj hg hψ hconst hno hc (fun p hp hb => ?_)
      (fun q hq => (T₁.ends_subset_inter_boundary ν (hV q hq)).1)
      (fun q hq => (T₁.ends_subset_inter_boundary μ (hU q hq)).1))⟩
  obtain ⟨l, hl⟩ := h31 p (T₃.exists_mem_ends hp hb)
  exact (T₁.ends_subset_inter_boundary l hl).1

/-! ### The linear map -/

/-- Every stated tangle of the bigon has its left ends above its right ends after the lift by
the weight of some left gauge. -/
theorem exists_isLeftGauge_isLeftAbove (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) :
    ∃ (g : Icc (0 : ℝ) 1 × ℝ → ℝ) (c : ℝ), IsLeftGauge g c ∧ IsLeftAbove T.1.1 c := by
  obtain ⟨c, hc⟩ := exists_isLeftAbove T
  exact ⟨_, c, isLeftGauge_of_contDiff (φ := fun s => 1 - s) (by fun_prop) (by norm_num)
    (by norm_num) c, hc⟩

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The class in the stated skein module of the surface of the image of a stated tangle of the
bigon under the shear by a left gauge after whose lift the left ends of the tangle are above
its right ends.  It does not depend on the gauge (`Skein.Bigon.gaugeClass_eq`). -/
def gaugeClass (hj : IsMarkedEmbedding orientation o' P P' j)
    (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ) : StatedSkein o' R r :=
  StatedSkein.mk o' R r
    (T.shear hj (exists_isLeftGauge_isLeftAbove T).choose_spec.choose_spec.1.contMDiff
      ((exists_isLeftGauge_isLeftAbove T).choose_spec.choose_spec.1.isShearable j
        (exists_isLeftGauge_isLeftAbove T).choose_spec.choose_spec.2))

/-- The class of the sheared tangle, for any left gauge after whose lift the left ends of the
tangle are above its right ends. -/
theorem gaugeClass_eq (hj : IsMarkedEmbedding orientation o' P P' j)
    {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ}
    {g : Icc (0 : ℝ) 1 × ℝ → ℝ} {c : ℝ} (hg : IsLeftGauge g c) (hs : IsLeftAbove T.1.1 c) :
    gaugeClass R r hj T = StatedSkein.mk o' R r
      (T.shear hj hg.contMDiff (hg.isShearable j hs)) :=
  StatedSkein.mk_eq_of_isotopic
    (isotopicB_shear_of_isLeftGauge hj
      (exists_isLeftGauge_isLeftAbove T).choose_spec.choose_spec.1 hg
      (exists_isLeftGauge_isLeftAbove T).choose_spec.choose_spec.2 hs)

/-- **The shear by a left gauge on stated skein modules.**  Let `j` be a smooth injective
orientation-preserving map of the bigon into an oriented surface `S` which sends boundary points
to boundary points.  There is a linear map from the stated skein module of the bigon to the
stated skein module of `S` which sends the class of every stated tangle `T` to the class of its
image under the shear `(z, h) ↦ (j z, h + g z)`, for every left gauge `g` after the lift by
whose weight the ends of `T` on the left edge are above its ends on the right edge. -/
theorem exists_linearMap_shear (hj : IsMarkedEmbedding orientation o' P P' j) :
    ∃ G : StatedSkein orientation R r →ₗ[R] StatedSkein o' R r,
      ∀ (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ)
        (g : Icc (0 : ℝ) 1 × ℝ → ℝ) (c : ℝ) (hg : IsLeftGauge g c) (hs : IsLeftAbove T.1.1 c),
        G (StatedSkein.mk orientation R r T) = StatedSkein.mk o' R r
          (T.shear hj hg.contMDiff (hg.isShearable j hs)) := by
  refine (StatedSkein.exists_lift orientation R r (gaugeClass R r hj) ?_ ?_ ?_ ?_ ?_ ?_).imp
    fun G hG T g c hg hs => (hG T).trans (gaugeClass_eq R r hj hg hs)
  · intro T T' h
    obtain ⟨g, c, hg, hs, hs', hiso⟩ := exists_isotopicB_shear hj h
    rw [gaugeClass_eq R r hj hg hs, gaugeClass_eq R r hj hg hs']
    exact StatedSkein.mk_eq_of_isotopic hiso
  · intro Tp T0 Ti h
    obtain ⟨g, c, hg, hs⟩ := exists_isLeftGauge_isLeftAbove Tp
    have he0 : Tp.1.2 = T0.1.2 := h.choose_spec.2.2.2.2.2.2.2.1
    have hei : Tp.1.2 = Ti.1.2 := h.choose_spec.2.2.2.2.2.2.2.2
    have hs0 : IsLeftAbove T0.1.1 c := hs.of_ends fun p hp => by rwa [he0]
    have hsi : IsLeftAbove Ti.1.1 c := hs.of_ends fun p hp => by rwa [hei]
    rw [gaugeClass_eq R r hj hg hs, gaugeClass_eq R r hj hg hs0, gaugeClass_eq R r hj hg hsi]
    exact StatedSkein.mk_skein (h.shear hj hg.contMDiff (hg.isShearable j hs)
      (hg.isShearable j hs0) (hg.isShearable j hsi))
  · intro T T' h
    obtain ⟨g, c, hg, hs⟩ := exists_isLeftGauge_isLeftAbove T
    have he : T'.1.2 = T.1.2 := h.choose_spec.2.2.2
    have hs' : IsLeftAbove T'.1.1 c := hs.of_ends fun p hp => by rwa [← he]
    rw [gaugeClass_eq R r hj hg hs, gaugeClass_eq R r hj hg hs']
    exact StatedSkein.mk_loop (h.shear hj hg.contMDiff (hg.isShearable j hs)
      (hg.isShearable j hs'))
  · intro T T' h
    obtain ⟨g, c, hg, hs, hs', hT⟩ := exists_isTrivialArcUnion_shear hj h
    rw [gaugeClass_eq R r hj hg hs, gaugeClass_eq R r hj hg hs']
    exact StatedSkein.mk_trivialArc hT
  · intro T T' h
    rcases h with h | h
    · obtain ⟨g, c, hg, hs, hs', hT⟩ := exists_isTrivialArcUnion_shear hj h
      rw [gaugeClass_eq R r hj hg hs']
      exact StatedSkein.mk_trivialArc_eq_zero (Or.inl hT)
    · obtain ⟨g, c, hg, hs, hs', hT⟩ := exists_isTrivialArcUnion_shear hj h
      rw [gaugeClass_eq R r hj hg hs']
      exact StatedSkein.mk_trivialArc_eq_zero (Or.inr hT)
  · intro T₁ T₂ T₃ h
    obtain ⟨g, c, hg, hs₁, hs₂, hs₃, hT⟩ := exists_isStateExchange_shear hj h
    rw [gaugeClass_eq R r hj hg hs₁, gaugeClass_eq R r hj hg hs₂, gaugeClass_eq R r hj hg hs₃]
    exact StatedSkein.mk_stateExchange hT

end Bigon

end Skein
