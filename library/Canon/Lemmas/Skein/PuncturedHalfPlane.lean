/-
The half-plane without the origin and the standard arc around the origin as a stated tangle.
-/
import Canon.Skein.Stated
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The half-plane without the origin

The closed half-plane `{x₀ ≥ 0}` without the origin is a surface with boundary: a closed disc
without two points of its boundary, the origin and the point at infinity.  Its boundary consists
of the two open half-lines `x₀ = 0`, `x₁ > 0` and `x₀ = 0`, `x₁ < 0`, which arrive at the origin
from both sides, so the origin is a boundary puncture of it.  The arc of parabola
`4 x₀ = 1 - x₁²` joins the two half-lines around the origin.

The statements are written with the sets spelled out, so that they can be read against the
standard pictures of corner arcs without importing them.

## Main definitions and statements

* `Skein.puncturedHalfPlane`: the half-plane without the origin, as an open subset.
* `Skein.PuncturedHalfPlane.incl`: the identity of the half-plane, as a map into the half-plane
  without the origin; it is smooth away from the origin (`contMDiffOn_incl`), preserves the
  orientation (`preservesAt_incl`), is a closed embedding on a closed set without the origin
  (`isClosedEmbedding_incl`) and sends boundary points to boundary points (`mem_boundary_iff`).
* `Skein.PuncturedHalfPlane.image_ne_image_of_boundary_iff`: no continuous map of the half-plane
  to the half-plane without the origin that sends exactly the boundary line to the boundary has
  the arc of parabola around the origin as the image of the arc of parabola: the arc joins two
  different boundary edges.
* `Skein.cornerTangle μ ν`: the vertical ribbon over the arc of parabola, rising from height `0`
  to height `1`, as a stated tangle of the thickened half-plane without the origin.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-- The complement of the origin is open in the half-plane. -/
theorem isOpen_compl_zero : IsOpen ({0}ᶜ : Set (EuclideanHalfSpace 2)) :=
  haveI : T1Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  isOpen_compl_singleton

/-- The closed half-plane `{x₀ ≥ 0}` without the origin, as an open subset of the half-plane. -/
def puncturedHalfPlane : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨{0}ᶜ, isOpen_compl_zero⟩

namespace PuncturedHalfPlane

/-- A point of the half-plane lies in the half-plane without the origin when it is not the
origin. -/
theorem mem_iff (x : EuclideanHalfSpace 2) : x ∈ puncturedHalfPlane ↔ x ≠ 0 :=
  Iff.rfl

/-- The point `(a, b)` of the half-plane, for `a ≥ 0`. -/
def pt (a b : ℝ) (h : 0 ≤ a) : EuclideanHalfSpace 2 :=
  ⟨!₂[a, b], by simpa using h⟩

@[simp] theorem pt_val_zero (a b : ℝ) (h : 0 ≤ a) : (pt a b h).val 0 = a := by
  simp [pt]

@[simp] theorem pt_val_one (a b : ℝ) (h : 0 ≤ a) : (pt a b h).val 1 = b := by
  simp [pt]

/-- A point of the half-plane is determined by its two coordinates. -/
theorem ext_val {x y : EuclideanHalfSpace 2} (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1) :
    x = y := by
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- A point of the half-plane one of whose coordinates is not zero is not the origin. -/
theorem ne_zero_of_val {x : EuclideanHalfSpace 2} (h : x.val 0 ≠ 0 ∨ x.val 1 ≠ 0) : x ≠ 0 := by
  rintro rfl
  rcases h with h | h <;> exact h rfl

/-- A point of the half-plane other than the origin has a nonzero coordinate. -/
theorem val_ne_zero_of_ne {x : EuclideanHalfSpace 2} (h : x ≠ 0) : x.val 0 ≠ 0 ∨ x.val 1 ≠ 0 := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  exact h (ext_val hc.1 hc.2)

/-- The identity of the half-plane as a map to the half-plane without the origin.  The origin,
which has no image, is sent to the point `(1, 0)`. -/
def incl (x : EuclideanHalfSpace 2) : puncturedHalfPlane :=
  open Classical in
  if h : x = 0 then ⟨pt 1 0 zero_le_one, ne_zero_of_val (Or.inl (by simp))⟩ else ⟨x, h⟩

/-- Away from the origin the map `incl` is the identity. -/
theorem coe_incl {x : EuclideanHalfSpace 2} (h : x ≠ 0) : (incl x : EuclideanHalfSpace 2) = x := by
  simp [incl, h]

/-- A point of the half-plane without the origin is its own image. -/
theorem incl_coe (y : puncturedHalfPlane) : incl y = y := by
  have h : (y : EuclideanHalfSpace 2) ≠ 0 := y.2
  simp [incl, h]

/-- A map into the half-plane without the origin is smooth within a set at a point if it is so
as a map into the half-plane. -/
theorem contMDiffWithinAt_of_coe {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {f : N → puncturedHalfPlane} {s : Set N} {x : N}
    (h : ContMDiffWithinAt J (𝓡∂ 2) ∞ (fun y => (f y : EuclideanHalfSpace 2)) s x) :
    ContMDiffWithinAt J (𝓡∂ 2) ∞ f s x := by
  rw [contMDiffWithinAt_iff_target] at h ⊢
  exact ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 h.1, h.2⟩

/-- Away from the origin the map `incl` is smooth. -/
theorem contMDiffOn_incl : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ incl {0}ᶜ := by
  intro x hx
  refine contMDiffWithinAt_of_coe ?_
  have h : ContMDiffWithinAt (𝓡∂ 2) (𝓡∂ 2) ∞ (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2)
      {0}ᶜ x := contMDiffWithinAt_id
  exact h.congr (fun y hy => coe_incl hy) (coe_incl hx)

/-- Away from the origin the map `incl` preserves orientation, for an orientation of the
half-plane and its restriction to the half-plane without the origin. -/
theorem preservesAt_incl (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
    {x : EuclideanHalfSpace 2} (h : x ≠ 0) :
    o.PreservesAt (o.restrictOpens puncturedHalfPlane) incl x := by
  have hj := Manifold.Orientation.restrictOpens_preserves o puncturedHalfPlane (incl x)
  have hid : incl ∘ (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2) = id :=
    funext incl_coe
  have hψj : (o.restrictOpens puncturedHalfPlane).PreservesAt (o.restrictOpens puncturedHalfPlane)
      (incl ∘ (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2)) (incl x) := by
    rw [hid]
    exact Manifold.Orientation.preservesAt_id _ _
  have hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) incl ((incl x : puncturedHalfPlane) :
      EuclideanHalfSpace 2) := by
    rw [coe_incl h]
    exact ((contMDiffOn_incl x h).contMDiffAt (isOpen_compl_zero.mem_nhds h)).mdifferentiableAt
      (by simp)
  have key := Manifold.Orientation.PreservesAt.of_comp_right hj hψj hd
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  rwa [coe_incl h] at key

/-- A point of the half-plane without the origin lies on its boundary exactly when its first
coordinate vanishes: the boundary consists of the two open half-lines of the boundary line. -/
theorem mem_boundary_iff (y : puncturedHalfPlane) :
    y ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ (y : EuclideanHalfSpace 2).val 0 = 0 := by
  rw [← Manifold.mem_boundary_euclideanHalfSpace_iff]
  change (𝓡∂ 2).IsBoundaryPoint y ↔ (𝓡∂ 2).IsBoundaryPoint (y : EuclideanHalfSpace 2)
  rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
  rfl

/-- Away from the origin the map `incl` sends exactly the boundary points of the half-plane to
boundary points. -/
theorem incl_mem_boundary_iff {x : EuclideanHalfSpace 2} (h : x ≠ 0) :
    incl x ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ x.val 0 = 0 := by
  rw [mem_boundary_iff, coe_incl h]

/-- Restricted to a closed set of the half-plane without its origin, the map `incl` is a closed
embedding: a point of the set that tends to the origin leaves every compact part of the
half-plane without the origin. -/
theorem isClosedEmbedding_incl {D : Set (EuclideanHalfSpace 2)} (hD : IsClosed D) :
    Topology.IsClosedEmbedding ((D \ {0}).domRestrict incl) := by
  have hval : (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2) ∘
      (D \ {0}).domRestrict incl = Subtype.val := by
    funext x
    exact coe_incl x.2.2
  have hcont : Continuous ((D \ {0}).domRestrict incl) := by
    refine continuous_induced_rng.2 ?_
    rw [hval]
    exact continuous_subtype_val
  refine ⟨Topology.IsEmbedding.of_comp hcont continuous_subtype_val ?_, ?_⟩
  · rw [hval]
    exact Topology.IsEmbedding.subtypeVal
  · have hr : range ((D \ {0}).domRestrict incl) =
        (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2) ⁻¹' D := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        change (incl x : EuclideanHalfSpace 2) ∈ D
        rw [coe_incl x.2.2]
        exact x.2.1
      · intro hy
        exact ⟨⟨y, hy, y.2⟩, incl_coe y⟩
    rw [hr]
    exact hD.preimage continuous_subtype_val

/-- The point `(0, s)` of the boundary line of the half-plane. -/
def bd (s : ℝ) : EuclideanHalfSpace 2 :=
  pt 0 s le_rfl

/-- The point `(0, s)` depends continuously on `s`. -/
theorem continuous_bd : Continuous bd := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact continuous_id

/-- The second coordinate of a point of the half-plane depends continuously on the point. -/
theorem continuous_val_one : Continuous fun x : EuclideanHalfSpace 2 => x.val 1 :=
  (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val

/-- **The arc around the origin joins two different boundary edges.**  Let `ψ` be a continuous
map from the half-plane to the half-plane without the origin which sends exactly the points of
the boundary line to boundary points.  Then the image under `ψ` of the arc of parabola
`4 x₀ = 1 - x₁²` is not that arc: the arc of parabola ends on the two half-lines of the boundary,
which no path in the boundary joins. -/
theorem image_ne_image_of_boundary_iff {ψ : EuclideanHalfSpace 2 → puncturedHalfPlane}
    (hc : Continuous ψ)
    (hb : ∀ x, ψ x ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ x.val 0 = 0) :
    ψ '' {x | 4 * x.val 0 = 1 - x.val 1 ^ 2} ≠ incl '' {x | 4 * x.val 0 = 1 - x.val 1 ^ 2} := by
  intro he
  -- the second coordinate of `ψ` along the boundary line never vanishes
  have hg : Continuous fun s : ℝ => (ψ (bd s) : EuclideanHalfSpace 2).val 1 :=
    continuous_val_one.comp (continuous_subtype_val.comp (hc.comp continuous_bd))
  have hne : ∀ s : ℝ, (ψ (bd s) : EuclideanHalfSpace 2).val 1 ≠ 0 := by
    intro s h1
    have h0 : (ψ (bd s) : EuclideanHalfSpace 2).val 0 = 0 :=
      (mem_boundary_iff _).1 ((hb (bd s)).2 (by simp [bd]))
    exact (ψ (bd s)).2 (ext_val h0 h1)
  -- both end points of the arc are values of `ψ` on the boundary line
  have hend : ∀ b : ℝ, b ^ 2 = 1 → ∃ s : ℝ, (ψ (bd s) : EuclideanHalfSpace 2).val 1 = b := by
    intro b hb1
    have hp : pt 0 b le_rfl ≠ 0 := ne_zero_of_val (Or.inr (by
      rw [pt_val_one]
      rintro rfl
      norm_num at hb1))
    have hmem : incl (pt 0 b le_rfl) ∈ incl '' {x | 4 * x.val 0 = 1 - x.val 1 ^ 2} :=
      mem_image_of_mem _ (by
        change 4 * (pt 0 b le_rfl).val 0 = 1 - (pt 0 b le_rfl).val 1 ^ 2
        rw [pt_val_zero, pt_val_one, hb1]
        norm_num)
    rw [← he] at hmem
    obtain ⟨a, -, ha⟩ := hmem
    have ha0 : a.val 0 = 0 := by
      rw [← hb a, ha, incl_mem_boundary_iff hp, pt_val_zero]
    have hab : a = bd (a.val 1) := ext_val (by simp [bd, ha0]) (by simp [bd])
    refine ⟨a.val 1, ?_⟩
    rw [← hab, ha, coe_incl hp, pt_val_one]
  obtain ⟨s₁, h₁⟩ := hend 1 (by norm_num)
  obtain ⟨s₂, h₂⟩ := hend (-1) (by norm_num)
  -- a continuous function on the line with values `1` and `-1` vanishes somewhere
  have hpre : IsPreconnected (range fun s : ℝ => (ψ (bd s) : EuclideanHalfSpace 2).val 1) :=
    isPreconnected_range hg
  have h0 : (0 : ℝ) ∈ range fun s : ℝ => (ψ (bd s) : EuclideanHalfSpace 2).val 1 :=
    hpre.Icc_subset ⟨s₂, h₂⟩ ⟨s₁, h₁⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨s, hs⟩ := h0
  exact hne s hs

/-! ### The arc around the origin as a stated tangle -/

/-- The arc of parabola `t ↦ (t (1 - t), 2 t - 1)` does not pass through the origin. -/
theorem arch_ne_zero (t : ℝ) : arch (fun t => 2 * t - 1) t ≠ 0 := by
  by_cases ht : t = 1 / 2
  · refine ne_zero_of_val (Or.inl ?_)
    rw [arch_val_zero, ht]
    norm_num
  · refine ne_zero_of_val (Or.inr ?_)
    rw [arch_val_one]
    intro h
    exact ht (by linarith)

/-- The arc of parabola `t ↦ (t (1 - t), 2 t - 1)` as a curve of the half-plane without the
origin: it runs from the boundary point `(0, -1)` through the point `(1/4, 0)` to the boundary
point `(0, 1)`, counterclockwise around the origin. -/
def curve (t : ℝ) : puncturedHalfPlane :=
  ⟨arch (fun t => 2 * t - 1) t, arch_ne_zero t⟩

/-- The curve around the origin is the image of the arc of parabola. -/
theorem curve_eq (t : ℝ) : curve t = incl (arch (fun t => 2 * t - 1) t) :=
  (incl_coe (curve t)).symm

/-- The vertical band over the arc of parabola around the origin, with heights going from `0`
to `1` and half-width `1/4`, is a boundary tangle of the thickened half-plane without the
origin. -/
theorem isTangleParam_cornerArc :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand curve (fun t => t) (1 / 4)) := by
  have hg : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1 := by fun_prop
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ curve (Icc 0 1) := fun t ht =>
    contMDiffWithinAt_of_coe (contMDiffOn_arch hg t ht)
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      (curve t ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ t = 0 ∨ t = 1) := by
    intro t ht
    rw [mem_boundary_iff, ← Manifold.mem_boundary_euclideanHalfSpace_iff]
    exact arch_mem_boundary_iff _ ht
  refine isTangleParam_verticalArc _ hsm ?_ contDiffOn_id (by norm_num) ?_ hbd
    ((hbd 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
    ((hbd 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)) (fun _ => by norm_num)
  · intro t ht
    have hπ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ)
        (fun y : puncturedHalfPlane => (y : EuclideanHalfSpace 2).val 1) (curve t) :=
      (Manifold.mdifferentiableAt_halfSpace_coord 1 _).comp _
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    refine Manifold.mfderivWithin_ne_zero_of_comp (c := 2) hπ
      (hsm.mdifferentiableOn (by simp) t ht) (uniqueDiffOn_Icc zero_lt_one t ht) ?_ two_ne_zero
    have h1 : HasDerivAt (fun s : ℝ => 2 * s - 1) (2 * 1) t :=
      ((hasDerivAt_id t).const_mul 2).sub_const 1
    rw [mul_one] at h1
    exact h1.hasDerivWithinAt
  · intro t _ t' _ e
    have := congrArg (fun y : puncturedHalfPlane => (y : EuclideanHalfSpace 2).val 1) e
    simp only [curve, arch_val_one] at this
    linarith

end PuncturedHalfPlane

variable {L : Type*}

open PuncturedHalfPlane in
/-- The arc around the origin of the half-plane without the origin, as a stated tangle: the
vertical ribbon of half-width `1/4` over the arc of parabola `4 x₀ = 1 - x₁²`, with the label
`μ` on its end over the boundary point `(0, -1)`, at height `0`, and the label `ν` on its end
over the boundary point `(0, 1)`, at height `1`. -/
def cornerTangle (μ ν : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) L :=
  arcTangle isTangleParam_cornerArc μ ν

namespace PuncturedHalfPlane

/-- The bands of the arc around the origin: the image of the set of points over the parabola
`4 x₀ = 1 - x₁²` whose height differs from `(1 + x₁) / 2` by at most `1/4`. -/
theorem cornerTangle_bands (μ ν : L) :
    (cornerTangle μ ν).1.1 = Prod.map incl id ''
      {p | 4 * p.1.1 0 = 1 - p.1.1 1 ^ 2 ∧ |p.2 - (1 + p.1.1 1) / 2| ≤ 1 / 4} := by
  rw [cornerTangle, arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  ext p
  constructor
  · rintro ⟨t, ht, e, hp⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    refine ⟨(arch (fun t => 2 * t - 1) t, p.2), ⟨?_, ?_⟩, ?_⟩
    · change 4 * (arch (fun t => 2 * t - 1) t).val 0 =
        1 - (arch (fun t => 2 * t - 1) t).val 1 ^ 2
      rw [arch_val_zero, arch_val_one, max_eq_left h0]
      ring
    · change |p.2 - (1 + (arch (fun t => 2 * t - 1) t).val 1) / 2| ≤ 1 / 4
      rw [arch_val_one]
      have e2 : (1 + (2 * t - 1)) / 2 = t := by ring
      rw [e2]
      exact hp
    · exact Prod.ext ((curve_eq t).symm.trans e.symm) rfl
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    have hx : 0 ≤ q.1.1 0 := q.1.2
    have hb := abs_le_one_iff_mul_self_le_one.2 (by nlinarith : q.1.1 1 * q.1.1 1 ≤ 1)
    rw [abs_le] at hb
    have ht : (q.1.1 1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have h0 : 0 ≤ (q.1.1 1 + 1) / 2 * (1 - (q.1.1 1 + 1) / 2) :=
      mul_nonneg ht.1 (by linarith [ht.2])
    have hq : q.1 = arch (fun t => 2 * t - 1) ((q.1.1 1 + 1) / 2) := by
      refine ext_val ?_ ?_
      · rw [arch_val_zero, max_eq_left h0]
        linarith
      · rw [arch_val_one]
        ring
    refine ⟨(q.1.1 1 + 1) / 2, ht, ?_, ?_⟩
    · change incl q.1 = curve ((q.1.1 1 + 1) / 2)
      rw [curve_eq, ← hq]
    · have e2 : (q.1.1 1 + 1) / 2 = (1 + q.1.1 1) / 2 := by ring
      rw [e2]
      exact h2

/-- The ends of the arc around the origin: the image of the vertical segment of heights
`[-1/4, 1/4]` over the boundary point `(0, -1)` has the label `μ`, and the image of the vertical
segment of heights `[3/4, 5/4]` over the boundary point `(0, 1)` has the label `ν`. -/
theorem cornerTangle_ends (μ ν : L) :
    (cornerTangle μ ν).1.2 = addEnds (fun _ => ∅)
      (Prod.map incl id '' {p | p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2| ≤ 1 / 4})
      (Prod.map incl id '' {p | p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2 - 1| ≤ 1 / 4}) μ ν := by
  have a0 : (arch (fun t => 2 * t - 1) 0).val 0 = 0 := by
    rw [arch_val_zero]
    norm_num
  have a1 : (arch (fun t => 2 * t - 1) 0).val 1 = -1 := by
    rw [arch_val_one]
    norm_num
  have b0 : (arch (fun t => 2 * t - 1) 1).val 0 = 0 := by
    rw [arch_val_zero]
    norm_num
  have b1 : (arch (fun t => 2 * t - 1) 1).val 1 = 1 := by
    rw [arch_val_one]
    norm_num
  funext l
  ext p
  rw [cornerTangle, mem_arcTangle_ends]
  simp only [addEnds, mem_union, mem_empty_iff_false, false_or, mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
    · refine Or.inl ⟨⟨(arch (fun t => 2 * t - 1) 0, 0 + 1 / 4 * s), ⟨a0, a1, ?_⟩, ?_⟩, hl⟩
      · change |0 + 1 / 4 * s| ≤ 1 / 4
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2]
      · exact Prod.ext (curve_eq 0).symm rfl
    · refine Or.inr ⟨⟨(arch (fun t => 2 * t - 1) 1, 1 + 1 / 4 * s), ⟨b0, b1, ?_⟩, ?_⟩, hl⟩
      · change |1 + 1 / 4 * s - 1| ≤ 1 / 4
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2]
      · exact Prod.ext (curve_eq 1).symm rfl
  · rintro (⟨⟨q, ⟨h0, h1, h2⟩, rfl⟩, hl⟩ | ⟨⟨q, ⟨h0, h1, h2⟩, rfl⟩, hl⟩)
    · rw [abs_le] at h2
      refine ⟨4 * q.2, ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inl ⟨hl, ?_⟩⟩
      have hq : q.1 = arch (fun t => 2 * t - 1) 0 := ext_val (h0.trans a0.symm) (h1.trans a1.symm)
      refine Prod.ext ?_ ?_
      · change curve 0 = incl q.1
        rw [curve_eq, hq]
      · change 0 + 1 / 4 * (4 * q.2) = q.2
        ring
    · rw [abs_le] at h2
      refine ⟨4 * (q.2 - 1), ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inr ⟨hl, ?_⟩⟩
      have hq : q.1 = arch (fun t => 2 * t - 1) 1 := ext_val (h0.trans b0.symm) (h1.trans b1.symm)
      refine Prod.ext ?_ ?_
      · change curve 1 = incl q.1
        rw [curve_eq, hq]
      · change 1 + 1 / 4 * (4 * (q.2 - 1)) = q.2
        ring

end PuncturedHalfPlane

end Skein
