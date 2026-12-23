/-
Near the bottom and the top of the cube, a ribbon diagram between centred boundaries is upright
with a flat framing; its tangles are vertical and flat near the bottom and the top of the box.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.AgreeAbove
import Canon.Lemmas.RibbonGraph.TangleBridge.Stack
import Canon.Lemmas.RibbonGraph.StackLaws
import Canon.Lemmas.Tangle.LevelStraighten

/-!
# Upright collars of a ribbon diagram between centred boundaries

* `RibbonGraphB.Diagram.exists_forall_abs_sub_level_le`: the points of the ribbons of a diagram
  whose heights are close to the height of a face of the cube lie near a free base of their
  ribbon on that face.
* `RibbonGraphB.Diagram.exists_upright_of_isCentred`: near a face of the cube over a centred
  boundary, the ribbons of a diagram lie in the plane `x = 1 / 2`, have vertical velocities and
  the framing vector `(1, 0, 0)`.
* `RibbonGraphB.Diagram.exists_upright_collar`: a diagram between centred boundaries has a
  collar with this property at the bottom and at the top;
  `RibbonGraphB.Diagram.exists_flat_collar_top` is the statement on the framing at the top.
* `RibbonGraphB.Diagram.isVerticalAt_tangleVia`, `RibbonGraphB.Diagram.isFlatAt_tangleVia`: the
  tangles of a diagram without coupons between centred boundaries are vertical, with the
  framing `(0, -1, 0)`, near the bottom and near the top of their box; the forms
  `isVerticalAt_tangleVia_zero`, `isVerticalAt_tangleVia_height`, `isFlatAt_tangleVia_zero`,
  `isFlatAt_tangleVia_height` and those for `RibbonGraphB.Diagram.tangle` name the two heights.
-/

open CategoryTheory MonoidalCategory Set Filter Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The points of the ribbons of a diagram near a face of the cube lie near the free bases on
that face: for every `η > 0` there is a `δ > 0` such that a parameter of `[0, 1]` at which a
ribbon has a height within `δ` of the height of the face is closer than `η` to a free base of
this ribbon that lies on the face. -/
theorem exists_forall_abs_sub_level_le (E : Diagram A B) {η : ℝ} (hη : 0 < η) (face : Bool) :
    ∃ δ > 0, ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, |(E.strand r t).2.2 - level face| ≤ δ →
      ∃ e, E.graph.IsFree (r, e) ∧ (E.strand r (level e)).2.2 = level face ∧
        |t - level e| < η := by
  -- the parameters far from the free bases on the face
  let far : Fin E.graph.ribbons → Set ℝ := fun r =>
    Icc (0 : ℝ) 1 ∩ ⋂ e : Bool, {s | E.graph.IsFree (r, e) →
      (E.strand r (level e)).2.2 = level face → η ≤ |s - level e|}
  have hfar : ∀ r, IsCompact (far r) := by
    intro r
    refine isCompact_Icc.inter_right (isClosed_iInter fun e => ?_)
    by_cases h : E.graph.IsFree (r, e) ∧ (E.strand r (level e)).2.2 = level face
    · have : {s : ℝ | E.graph.IsFree (r, e) → (E.strand r (level e)).2.2 = level face →
          η ≤ |s - level e|} = {s : ℝ | η ≤ |s - level e|} := by
        ext s
        exact ⟨fun hs => hs h.1 h.2, fun hs _ _ => hs⟩
      rw [this]
      exact isClosed_le continuous_const (continuous_id.sub continuous_const).abs
    · have : {s : ℝ | E.graph.IsFree (r, e) → (E.strand r (level e)).2.2 = level face →
          η ≤ |s - level e|} = univ := by
        ext s
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact fun h1 h2 => absurd ⟨h1, h2⟩ h
      rw [this]
      exact isClosed_univ
  have hK : IsCompact (⋃ r, E.strand r '' far r) :=
    isCompact_iUnion fun r => (hfar r).image (E.strand_contDiff r).continuous
  have hlevel : level face = 0 ∨ level face = 1 := by
    cases face <;> simp [level]
  have hKpos : ∀ p ∈ ⋃ r, E.strand r '' far r, 0 < |p.2.2 - level face| := by
    intro p hp
    obtain ⟨r, hr⟩ := mem_iUnion.1 hp
    obtain ⟨s, hs, rfl⟩ := hr
    refine abs_pos.2 (sub_ne_zero.2 fun hh => ?_)
    by_cases hfree : ∀ e, E.graph.IsFree (r, e) → s ≠ level e
    · have hc := (E.strand_mem_openCube r s hs.1 hfree).2
      rcases hlevel with h0 | h1
      · rw [hh, h0] at hc
        exact lt_irrefl _ hc.1
      · rw [hh, h1] at hc
        exact lt_irrefl _ hc.2
    · push Not at hfree
      obtain ⟨e, he, rfl⟩ := hfree
      have := mem_iInter.1 hs.2 e he hh
      rw [sub_self, abs_zero] at this
      linarith
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := exists_pos_lt_of_isCompact hK
    ((continuous_snd.snd.sub continuous_const).abs) hKpos
  refine ⟨δ₀, hδ₀, fun r t ht hle => ?_⟩
  have hnotfar : t ∉ far r := fun hf =>
    absurd (hδ₀' _ (mem_iUnion.2 ⟨r, mem_image_of_mem _ hf⟩)) (not_lt.2 hle)
  by_contra hcon
  push Not at hcon
  exact hnotfar ⟨ht, mem_iInter.2 fun e h1 h2 => hcon e h1 h2⟩

/-- **Near a face over a centred boundary a diagram is upright.** Let the bottom, respectively
the top, of a diagram be centred. Then for some `δ > 0` every point of a ribbon at a height
within `δ` of the height of the bottom, respectively the top, face lies in the plane
`x = 1 / 2`, and the ribbon has a vertical velocity and the framing vector `(1, 0, 0)` there. -/
theorem exists_upright_of_isCentred (E : Diagram A B) (face : Bool)
    (hc : (if face then B else A).IsCentred) :
    ∃ δ > 0, ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, |(E.strand r t).2.2 - level face| ≤ δ →
      (E.strand r t).1 = 1 / 2 ∧ (deriv (E.strand r) t).1 = 0 ∧
        (deriv (E.strand r) t).2.1 = 0 ∧ E.framing r t = (1, 0, 0) := by
  obtain ⟨η₁, hη₁, -, hzone⟩ := E.exists_vertical_zone
  obtain ⟨η₂, hη₂, hzone'⟩ := E.exists_vertical_zone_deriv
  obtain ⟨δ, hδ, hnear⟩ := E.exists_forall_abs_sub_level_le (lt_min hη₁ hη₂) face
  refine ⟨δ, hδ, fun r t ht hle => ?_⟩
  obtain ⟨e, hfree, hhe, hte⟩ := hnear r t ht hle
  obtain ⟨top, a, ha, -, -, hend, hzn⟩ := hzone (r, e) hfree
  obtain ⟨top', a', -, hzn'⟩ := hzone' (r, e) hfree
  have htopface : top = face := by
    have h1 : level top = level face := by
      rw [← hhe]
      exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hend).symm
    cases top <;> cases face <;> simp [level] at h1 ⊢
  subst htopface
  have hca : a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0) := hc a ha
  obtain ⟨h1, -, h3⟩ := hzn t ht (lt_of_lt_of_le hte (min_le_left _ _))
  obtain ⟨h4, h5, -⟩ := hzn' t ht (lt_of_lt_of_le hte (min_le_right _ _))
  refine ⟨by rw [h1, hca.1], h4, h5, ?_⟩
  rw [h3, hca.2]

/-- **A diagram between centred boundaries has an upright collar.** There is a collar of the
diagram such that every point of a ribbon at a height of the bottom part or of the top part of
the collar lies in the plane `x = 1 / 2`, and the ribbon has a vertical velocity and the framing
vector `(1, 0, 0)` there. -/
theorem exists_upright_collar (E : Diagram A B) (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ δ, E.IsCollar δ ∧ ∀ r, ∀ t ∈ Icc (0 : ℝ) 1,
      ((E.strand r t).2.2 ≤ δ ∨ 1 - δ ≤ (E.strand r t).2.2) →
        (E.strand r t).1 = 1 / 2 ∧ (deriv (E.strand r) t).1 = 0 ∧
          (deriv (E.strand r) t).2.1 = 0 ∧ E.framing r t = (1, 0, 0) := by
  obtain ⟨δ₁, hδ₁⟩ := E.exists_isCollar
  obtain ⟨δb, hδb, hbot⟩ := E.exists_upright_of_isCentred false hA
  obtain ⟨δt, hδt, htop⟩ := E.exists_upright_of_isCentred true hB
  refine ⟨min δ₁ (min δb δt), hδ₁.mono (lt_min hδ₁.pos (lt_min hδb hδt)) (min_le_left _ _),
    fun r t ht hle => ?_⟩
  have hheight : (E.strand r t).2.2 ∈ Icc (0 : ℝ) 1 :=
    (E.mem_openSquare_and_mem_Icc_of_mem_support (E.strand_mem_support r ht)).2
  rcases hle with hle | hle
  · refine hbot r t ht ?_
    have h0 : level false = 0 := by simp [level]
    rw [h0, sub_zero, abs_of_nonneg hheight.1]
    exact hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  · refine htop r t ht ?_
    have h1 : level true = 1 := by simp [level]
    rw [h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hheight.2)]
    have := (min_le_right δ₁ (min δb δt)).trans (min_le_right δb δt)
    linarith

/-- A diagram over a centred top has a collar in which the framing is flat at the top: above
the height `1 - δ` the framing vector of every point of a ribbon is the first coordinate
direction. -/
theorem exists_flat_collar_top (E : Diagram A B) (hB : B.IsCentred) :
    ∃ δ, E.IsCollar δ ∧ ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, 1 - δ ≤ (E.strand r t).2.2 →
      E.framing r t = (1, 0, 0) := by
  obtain ⟨δ₁, hδ₁⟩ := E.exists_isCollar
  obtain ⟨δt, hδt, htop⟩ := E.exists_upright_of_isCentred true hB
  refine ⟨min δ₁ δt, hδ₁.mono (lt_min hδ₁.pos hδt) (min_le_left _ _), fun r t ht hle => ?_⟩
  have hheight : (E.strand r t).2.2 ∈ Icc (0 : ℝ) 1 :=
    (E.mem_openSquare_and_mem_Icc_of_mem_support (E.strand_mem_support r ht)).2
  refine (htop r t ht ?_).2.2.2
  have h1 : level true = 1 := by simp [level]
  rw [h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hheight.2)]
  have := min_le_right δ₁ δt
  linarith

/-- The ribbons of a diagram are its ribbons. -/
theorem hasStrands_self (E : Diagram A B) : E.HasStrands E.graph E.strand E.framing :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩

variable {n c : ℕ}

/-- **The tangles of a diagram between centred boundaries are vertical near the bottom and near
the top.** Near the heights `0` and `1` a tangle of a diagram without coupons between centred
boundaries lies in the plane `y = 0` and has vertical velocities. -/
theorem isVerticalAt_tangleVia (E : Diagram A B) (h0 : E.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) (ea : Fin n ≃ {r : Fin E.graph.ribbons // E.graph.annular r = false})
    (ec : Fin c ≃ {r : Fin E.graph.ribbons // E.graph.annular r = true}) (top : Bool) :
    (E.tangleVia h0 hA hB ea ec).toTangleB.IsVerticalAt (level top) := by
  obtain ⟨δ, hδ, hup⟩ := E.exists_upright_collar hA hB
  refine ⟨δ, hδ.pos, fun j hj hlt => ?_⟩
  obtain ⟨r, s, hs, a, -, rfl⟩ := (E.hasStrands_self.mem_orientedCarrier_tangleVia h0 hA hB
    ea ec).1 ((E.tangleVia h0 hA hB ea ec).toTangleB.jets_subset_orientedCarrier hj)
  have hh : (E.strand r s).2.2 ≤ δ ∨ 1 - δ ≤ (E.strand r s).2.2 := by
    have hlt' : |(E.strand r s).2.2 - level top| < δ := hlt
    rw [abs_lt] at hlt'
    cases top
    · left
      have h0' : level false = 0 := by simp [level]
      rw [h0'] at hlt'
      linarith [hlt'.2]
    · right
      have h1' : level true = 1 := by simp [level]
      rw [h1'] at hlt'
      linarith [hlt'.1]
  obtain ⟨h1, h2, h3, -⟩ := hup r s hs hh
  refine ⟨?_, ?_, ?_⟩
  · show 1 / 2 - (E.strand r s).1 = 0
    rw [h1, sub_self]
  · show (-toBoxL ((a * outward (E.graph.dir r)) • deriv (E.strand r) s)).1 = 0
    simp [h3]
  · show (-toBoxL ((a * outward (E.graph.dir r)) • deriv (E.strand r) s)).2.1 = 0
    simp [h2]

/-- **The tangles of a diagram between centred boundaries are flat near the bottom and near the
top.** Near the heights `0` and `1` the framing vectors of a tangle of a diagram without coupons
between centred boundaries are `(0, -1, 0)`. -/
theorem isFlatAt_tangleVia (E : Diagram A B) (h0 : E.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) (ea : Fin n ≃ {r : Fin E.graph.ribbons // E.graph.annular r = false})
    (ec : Fin c ≃ {r : Fin E.graph.ribbons // E.graph.annular r = true}) (top : Bool) :
    (E.tangleVia h0 hA hB ea ec).IsFlatAt (level top) := by
  obtain ⟨δ, hδ, hup⟩ := E.exists_upright_collar hA hB
  refine ⟨δ, hδ.pos, fun q hq hlt => ?_⟩
  obtain ⟨r, s, hs, rfl⟩ := (E.hasStrands_self.mem_framing_tangleVia h0 hA hB ea ec).1 hq
  have hh : (E.strand r s).2.2 ≤ δ ∨ 1 - δ ≤ (E.strand r s).2.2 := by
    have hlt' : |(E.strand r s).2.2 - level top| < δ := hlt
    rw [abs_lt] at hlt'
    cases top
    · left
      have h0' : level false = 0 := by simp [level]
      rw [h0'] at hlt'
      linarith [hlt'.2]
    · right
      have h1' : level true = 1 := by simp [level]
      rw [h1'] at hlt'
      linarith [hlt'.1]
  obtain ⟨-, -, -, h4⟩ := hup r s hs hh
  show toBoxL (E.framing r s) = (0, -1, 0)
  rw [h4]
  simp

/-- A tangle of a diagram without coupons between centred boundaries is vertical near the
bottom of its box. -/
theorem isVerticalAt_tangleVia_zero (E : Diagram A B) (h0 : E.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred)
    (ea : Fin n ≃ {r : Fin E.graph.ribbons // E.graph.annular r = false})
    (ec : Fin c ≃ {r : Fin E.graph.ribbons // E.graph.annular r = true}) :
    (E.tangleVia h0 hA hB ea ec).toTangleB.IsVerticalAt 0 := by
  have h := E.isVerticalAt_tangleVia h0 hA hB ea ec false
  rwa [show level false = 0 by simp [level]] at h

/-- A tangle of a diagram without coupons between centred boundaries is vertical near the top
of its box. -/
theorem isVerticalAt_tangleVia_height (E : Diagram A B) (h0 : E.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred)
    (ea : Fin n ≃ {r : Fin E.graph.ribbons // E.graph.annular r = false})
    (ec : Fin c ≃ {r : Fin E.graph.ribbons // E.graph.annular r = true}) :
    (E.tangleVia h0 hA hB ea ec).toTangleB.IsVerticalAt (E.tangleVia h0 hA hB ea ec).height := by
  have h := E.isVerticalAt_tangleVia h0 hA hB ea ec true
  rwa [show level true = 1 by simp [level]] at h

/-- The framing of a tangle of a diagram without coupons between centred boundaries is
`(0, -1, 0)` near the bottom of its box. -/
theorem isFlatAt_tangleVia_zero (E : Diagram A B) (h0 : E.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred)
    (ea : Fin n ≃ {r : Fin E.graph.ribbons // E.graph.annular r = false})
    (ec : Fin c ≃ {r : Fin E.graph.ribbons // E.graph.annular r = true}) :
    (E.tangleVia h0 hA hB ea ec).IsFlatAt 0 := by
  have h := E.isFlatAt_tangleVia h0 hA hB ea ec false
  rwa [show level false = 0 by simp [level]] at h

/-- The framing of a tangle of a diagram without coupons between centred boundaries is
`(0, -1, 0)` near the top of its box. -/
theorem isFlatAt_tangleVia_height (E : Diagram A B) (h0 : E.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred)
    (ea : Fin n ≃ {r : Fin E.graph.ribbons // E.graph.annular r = false})
    (ec : Fin c ≃ {r : Fin E.graph.ribbons // E.graph.annular r = true}) :
    (E.tangleVia h0 hA hB ea ec).IsFlatAt (E.tangleVia h0 hA hB ea ec).height := by
  have h := E.isFlatAt_tangleVia h0 hA hB ea ec true
  rwa [show level true = 1 by simp [level]] at h

/-- The tangle of a diagram without coupons between centred boundaries is vertical near the
bottom of its box. -/
theorem isVerticalAt_tangle_zero (E : Diagram A B) (h0 : E.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) : (E.tangle h0 hA hB).toTangleB.IsVerticalAt 0 :=
  E.isVerticalAt_tangleVia_zero h0 hA hB _ _

/-- The tangle of a diagram without coupons between centred boundaries is vertical near the top
of its box. -/
theorem isVerticalAt_tangle_height (E : Diagram A B) (h0 : E.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    (E.tangle h0 hA hB).toTangleB.IsVerticalAt (E.tangle h0 hA hB).height :=
  E.isVerticalAt_tangleVia_height h0 hA hB _ _

/-- The framing of the tangle of a diagram without coupons between centred boundaries is
`(0, -1, 0)` near the top of its box. -/
theorem isFlatAt_tangle_height (E : Diagram A B) (h0 : E.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    (E.tangle h0 hA hB).IsFlatAt (E.tangle h0 hA hB).height :=
  E.isFlatAt_tangleVia_height h0 hA hB _ _

end Diagram

end RibbonGraphB

end
