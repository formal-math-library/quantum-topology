/-
Stacks of ribbon diagrams without coupons and products of their framed tangles.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Ends
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.Tangle.FramedGluing
import Canon.Lemmas.Tangle.FramedStraighten
import Canon.Lemmas.Tangle.FramedXShear
import Canon.Lemmas.Tangle.ProductFreeIsotopy

/-!
# Diagrams without coupons as framed tangles: stacks

The tangles of a stack of two ribbon diagrams without coupons between centred boundaries are the
products of the tangles of the two diagrams, after a rescaling of the box of height `2`; so the
class of the stack is a composite of the classes of the two diagrams.

* `RibbonGraphB.Diagram.exists_isTangle_hasStraightEnds`: a diagram has a tangle with straight
  ends and with the framing `(0, -1, 0)` near the ends, the kind of tangle that can be stacked.
* `RibbonGraphB.Diagram.IsTangle.mem_orientedCarrier_face_iff`: the tangent vectors of a tangle
  of a diagram at the points of the bottom and of the top.
* `RibbonGraphB.Diagram.IsStack.isComp_tangleClass`: the class of a stack is a composite.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- A differentiable curve of space whose first two coordinates are constant near a parameter of
`[0, 1]`, for the parameters of `[0, 1]`, has a vertical velocity there. -/
theorem deriv_vertical_of_eventually {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) {s x y : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : ∀ᶠ u in 𝓝[Icc 0 1] s, (γ u).1 = x ∧ (γ u).2.1 = y) :
    (deriv γ s).1 = 0 ∧ (deriv γ s).2.1 = 0 := by
  have hd := (hγ s).hasDerivAt.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s := uniqueDiffOn_Icc_zero_one s hs
  have h1 : HasDerivWithinAt (fun u => ((γ u).1, (γ u).2.1))
      ((deriv γ s).1, (deriv γ s).2.1) (Icc 0 1) s :=
    (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt (x := γ s)).comp_hasDerivWithinAt s hd
  have h2 : HasDerivWithinAt (fun u => ((γ u).1, (γ u).2.1)) 0 (Icc 0 1) s := by
    refine (hasDerivWithinAt_const s (Icc 0 1) (x, y)).congr_of_eventuallyEq
      (h.mono fun u hu => Prod.ext hu.1 hu.2) ?_
    have := h.self_of_nhdsWithin hs
    exact Prod.ext this.1 this.2
  have h3 := hu.eq_deriv _ h1 h2
  exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- Near its free bases a ribbon of a diagram is vertical: for some positive `η`, at the
parameters of `[0, 1]` closer than `η` to a free base, the velocity of the ribbon is vertical
and the framing vector is that of the point at which the ribbon ends. -/
theorem exists_vertical_zone_deriv (D : Diagram A B) :
    ∃ η > 0, ∀ b : Fin D.graph.ribbons × Bool, D.graph.IsFree b →
      ∃ top : Bool, ∃ a ∈ (if top then B else A).pts, ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| < η →
        (deriv (D.strand b.1) s).1 = 0 ∧ (deriv (D.strand b.1) s).2.1 = 0 ∧
          D.framing b.1 s = (a.2.1.1, a.2.1.2, 0) := by
  obtain ⟨η, hη, -, hz⟩ := D.exists_vertical_zone
  refine ⟨η, hη, fun b hb => ?_⟩
  obtain ⟨top, a, ha, -, -, -, h⟩ := hz b hb
  refine ⟨top, a, ha, fun s hs hs' => ?_⟩
  have hev : ∀ᶠ u in 𝓝[Icc 0 1] s, (D.strand b.1 u).1 = a.1.1 ∧ (D.strand b.1 u).2.1 = a.1.2 := by
    have hopen : IsOpen {u : ℝ | |u - level b.2| < η} :=
      isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
    have hnear : ∀ᶠ u in 𝓝 s, |u - level b.2| < η := hopen.mem_nhds hs'
    refine eventually_nhdsWithin_iff.2 (hnear.mono fun u hu hmem => ?_)
    exact ⟨(h u hmem hu).1, (h u hmem hu).2.1⟩
  have hv := deriv_vertical_of_eventually ((D.strand_contDiff b.1).differentiable (by simp)) hs hev
  exact ⟨hv.1, hv.2, (h s hs hs').2.2⟩

/-- Near its two ends, a ribbon that is not an annulus of a diagram without coupons between
centred boundaries, run against its direction and rotated, has a vertical velocity and the
framing vector `(0, -1, 0)`. -/
theorem exists_course_vertical (D : Diagram A B) (h0 : D.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) {r : Fin D.graph.ribbons} (hr : D.graph.annular r = false) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 ε ∪ Icc (1 - ε) 1,
      ((deriv (D.course r) t).1 = 0 ∧ (deriv (D.course r) t).2.1 = 0) ∧
        D.courseFrame r t = (0, -1, 0) := by
  obtain ⟨η, hη, hz⟩ := D.exists_vertical_zone_deriv
  have key : ∀ (e : Bool) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      |dirParam (!D.graph.dir r) t - level e| < η →
      ((deriv (D.course r) t).1 = 0 ∧ (deriv (D.course r) t).2.1 = 0) ∧
        D.courseFrame r t = (0, -1, 0) := by
    intro e t ht hlt
    obtain ⟨top, a, ha, h⟩ := hz (r, e) (D.isFree_of_coupons_eq_zero h0 hr e)
    obtain ⟨h1, h2, h3⟩ := h _ (dirParam_mem_Icc ht) hlt
    have hc : a.2.1 = (1, 0) := by
      cases top
      · exact (hA a ha).2
      · exact (hB a ha).2
    refine ⟨?_, ?_⟩
    · rw [deriv_course]
      simp [h1, h2]
    · rw [courseFrame, h3, hc]
      simp
  refine ⟨min (η / 2) (1 / 2), lt_min (half_pos hη) (by norm_num), ?_⟩
  rintro t (ht | ht)
  · have h1 := ht.2.trans (min_le_left _ _)
    have h2 := ht.2.trans (min_le_right _ _)
    refine key (D.graph.dir r) t ⟨ht.1, by linarith⟩ ?_
    have e : level (D.graph.dir r) = dirParam (!D.graph.dir r) 0 := by
      rw [dirParam_zero, Bool.not_not]
    rw [e, abs_dirParam_sub, sub_zero, abs_of_nonneg ht.1]
    linarith
  · have h1 : 1 - η / 2 ≤ t := le_trans (by linarith [min_le_left (η / 2) (1 / 2 : ℝ)]) ht.1
    have h2 : 1 - 1 / 2 ≤ t := le_trans (by linarith [min_le_right (η / 2) (1 / 2 : ℝ)]) ht.1
    refine key (!D.graph.dir r) t ⟨by linarith, ht.2⟩ ?_
    have e : level (!D.graph.dir r) = dirParam (!D.graph.dir r) 1 := by
      rw [dirParam_one]
    rw [e, abs_dirParam_sub, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    linarith

/-- The arcs of a tangle of a diagram without coupons between centred boundaries are vertical
near their end points. -/
theorem hasVerticalEnds_tangleVia (D : Diagram A B) (h0 : D.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) {n c : ℕ}
    (ea : Fin n ≃ {r : Fin D.graph.ribbons // D.graph.annular r = false})
    (ec : Fin c ≃ {r : Fin D.graph.ribbons // D.graph.annular r = true}) :
    (D.tangleVia h0 hA hB ea ec).toTangleB.HasVerticalEnds := fun i => by
  obtain ⟨ε, hε, h⟩ := D.exists_course_vertical h0 hA hB (ea i).2
  exact ⟨ε, hε, fun t ht => (h t ht).1⟩

/-- The framing of a tangle of a diagram without coupons between centred boundaries is
`(0, -1, 0)` near the end points of its arcs. -/
theorem hasBlackboardEnds_tangleVia (D : Diagram A B) (h0 : D.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) {n c : ℕ}
    (ea : Fin n ≃ {r : Fin D.graph.ribbons // D.graph.annular r = false})
    (ec : Fin c ≃ {r : Fin D.graph.ribbons // D.graph.annular r = true}) :
    (D.tangleVia h0 hA hB ea ec).HasBlackboardEnds := fun i => by
  obtain ⟨ε, hε, h⟩ := D.exists_course_vertical h0 hA hB (ea i).2
  exact ⟨ε, hε, fun t ht => (h t ht).2⟩

/-- A reparametrisation of a tangle of a diagram is a tangle of the diagram. -/
theorem IsTangle.of_isReparam {D : Diagram A B} {a c : ℕ} {T T' : FramedTangleB a c}
    (hT : D.IsTangle T) (h : T.IsReparam T') : D.IsTangle T' :=
  ⟨h.toTangleB.width_eq.symm.trans hT.1, h.toTangleB.height_eq.symm.trans hT.2.1,
    h.toTangleB.orientedCarrier_eq.trans hT.2.2.1, fun q hq =>
      hT.2.2.2 q (h.framing_eq ▸ hq)⟩

/-- **A tangle that can be stacked.** A diagram without coupons between centred boundaries has
a tangle with straight ends whose framing is `(0, -1, 0)` near the end points of its arcs. -/
theorem exists_isTangle_hasStraightEnds (D : Diagram A B) (h0 : D.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ T : FramedTangleB D.graph.numArcs D.graph.numCircles, D.IsTangle T ∧
      T.toTangleB.HasStraightEnds ∧ T.HasBlackboardEnds := by
  obtain ⟨T', hre, hs, -, hb, -⟩ := (D.tangle h0 hA hB).exists_isReparam_hasStraightEnds
    (D.hasVerticalEnds_tangleVia h0 hA hB _ _) (D.hasBlackboardEnds_tangleVia h0 hA hB _ _)
  exact ⟨T', (D.isTangle_tangle h0 hA hB).of_isReparam hre, hs, hb⟩

/-- **The tangent vectors of a tangle at the points of the boundaries.** A tangle of a diagram
passes through the point `(x, 0, 0)` of the bottom face, or `(x, 0, 1)` of the top face, with
the tangent vector `v` exactly when `(1 / 2, x)` is the position of a point of the bottom, or of
the top, and `v` is vertical, directed downwards for a point of direction `+` and upwards for a
point of direction `-`. -/
theorem IsTangle.mem_orientedCarrier_face_iff {D : Diagram A B} {a c : ℕ}
    {T : FramedTangleB a c} (hT : D.IsTangle T) (top : Bool) (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, level top), v) ∈ T.toTangleB.orientedCarrier ↔
      ∃ p ∈ (if top then B else A).pts, p.1 = (1 / 2, x) ∧
        ∃ k > 0, v = (0, 0, -(k * outward p.2.2.2)) := by
  obtain ⟨δ, hδ, -, hin, hout, -⟩ := D.exists_collar_abs
  rw [hT.2.2.1]
  constructor
  · rintro ⟨z, hz, e⟩
    have e1 : toBox z.1 = (x, 0, level top) := congrArg Prod.fst e
    have e2 : -toBoxL z.2.1 = v := congrArg Prod.snd e
    have hh : z.1.2.2 = level top := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e1
    obtain ⟨p, hp, t, ht, k, hk, y, hy, w, rfl⟩ := hin top z hz (by
      rw [hh, sub_self, abs_zero]
      exact hδ.le)
    refine ⟨p, hp, ?_, k, hk, ?_⟩
    · simp only [toBox, Prod.mk.injEq] at e1
      exact Prod.ext (by linarith [e1.2.1]) e1.1
    · rw [← e2]
      simp
  · rintro ⟨p, hp, hpx, k, hk, rfl⟩
    refine ⟨((p.1.1, p.1.2, level top), (0, 0, k * outward p.2.2.2),
      (1 * p.2.1.1, 1 * p.2.1.2, 0), p.2.2.1),
      hout top _ ⟨p, hp, level top, level_mem_Icc top, k, hk, 1, one_pos, 0, rfl⟩ (by
        simp only [sub_self, abs_zero]
        exact hδ.le), ?_⟩
    have h1 : p.1.1 = 1 / 2 := congrArg Prod.fst hpx
    have h2 : p.1.2 = x := congrArg Prod.snd hpx
    simp [toBox, h1, h2]

/-- A stack of two diagrams without coupons has no coupons. -/
theorem IsStack.coupons_eq_zero {E : Boundary C} {F : Diagram A B} {G : Diagram B E}
    {H : Diagram A E} (hS : F.IsStack G H) (hF : F.graph.coupons = 0)
    (hG : G.graph.coupons = 0) : H.graph.coupons = 0 := by
  rw [coupons_eq_zero_iff_figure] at hF hG ⊢
  rw [hS.2, Figure.map_squeeze, Figure.map_squeeze]
  simp only [hF, hG, image_empty, union_empty]

/-- The rescaling of the box of height `2` onto the box of height `1`, with its derivative. -/
def halve (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  ((q.1.1, q.1.2.1, 1 / 2 * q.1.2.2), (q.2.1, q.2.2.1, 1 / 2 * q.2.2.2))

/-- The rule by which a rescaling of a framed tangle moves points and vectors, for the
rescaling of the box of height `2` onto the box of height `1`. -/
theorem rescale_rule_eq_halve :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      (((fun x : ℝ => x) q.1.1, q.1.2.1, (fun z : ℝ => 1 / 2 * z) q.1.2.2),
        (deriv (fun x : ℝ => x) q.1.1 * q.2.1, q.2.2.1,
          deriv (fun z : ℝ => 1 / 2 * z) q.1.2.2 * q.2.2.2))) = halve := by
  funext q
  have h1 : deriv (fun x : ℝ => x) q.1.1 = 1 := deriv_id _
  have h2 : deriv (fun z : ℝ => 1 / 2 * z) q.1.2.2 = 1 / 2 := by
    simp
  rw [h1, h2, one_mul]
  rfl

/-- Halving the box carries a rotated point and vector to the rotated images of the point and
the vector under the retraction of the cube onto its lower half. -/
theorem halve_toBox (p v : ℝ × ℝ × ℝ) :
    halve (toBox p, toBoxL v) = (toBox (squeeze false p), toBoxL (squeezeL v)) := by
  simp only [halve, toBox, toBoxL_apply, squeeze, squeezeL_apply, level, Bool.false_eq_true,
    if_false, zero_add, Prod.mk.injEq, true_and]
  exact ⟨by ring, by ring⟩

/-- Halving the box carries a rotated point moved up by `1`, and a rotated vector, to the
rotated images of the point and the vector under the retraction of the cube onto its upper
half. -/
theorem halve_toBox_add (p v : ℝ × ℝ × ℝ) :
    halve (toBox p + (0, 0, 1), toBoxL v) = (toBox (squeeze true p), toBoxL (squeezeL v)) := by
  simp only [halve, toBox, toBoxL_apply, squeeze, squeezeL_apply, level, if_true, Prod.mk_add_mk,
    add_zero, Prod.mk.injEq, true_and]
  exact ⟨by ring, by ring⟩

/-- **The product of the tangles of two diagrams is a tangle of their stack**, after the
rescaling of the box of height `2` onto the box of height `1`: if `T₁` is a tangle of the upper
diagram `G`, `T₂` a tangle of the lower diagram `F`, and `P` is `T₁` put on top of `T₂`, then
the rescaled `P` is a tangle of every stack of `F` below `G`. -/
theorem IsStack.isTangle_rescale {E : Boundary C} {F : Diagram A B} {G : Diagram B E}
    {H : Diagram A E} (hS : F.IsStack G H) {a₁ c₁ a₂ c₂ a c : ℕ} {T₁ : FramedTangleB a₁ c₁}
    {T₂ : FramedTangleB a₂ c₂} {P : FramedTangleB a c} (h₁ : G.IsTangle T₁)
    (h₂ : F.IsTangle T₂) (hP : T₁.IsProduct T₂ P) :
    H.IsTangle (P.rescale (fun x => x) (fun z => 1 / 2 * z) TangleB.isIncrDiffeo_id
      (FramedTangleB.isIncrDiffeo_const_mul (by norm_num)) rfl (mul_zero _)) := by
  have hfig : H.figure.1 =
      (fun z => (squeeze false z.1, squeezeL z.2.1, squeezeL z.2.2.1, z.2.2.2)) '' F.figure.1 ∪
      (fun z => (squeeze true z.1, squeezeL z.2.1, squeezeL z.2.2.1, z.2.2.2)) '' G.figure.1 := by
    rw [hS.1, Figure.map_squeeze, Figure.map_squeeze]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show P.width = 1
    rw [hP.1.2.1, h₂.1]
  · show 1 / 2 * P.height = 1
    rw [hP.1.2.2.1, h₁.2.1, h₂.2.1]
    norm_num
  · show (P.toTangleB.rescale (fun x => x) (fun z => 1 / 2 * z) TangleB.isIncrDiffeo_id
      (FramedTangleB.isIncrDiffeo_const_mul (by norm_num)) rfl (mul_zero _)).orientedCarrier = _
    rw [TangleB.orientedCarrier_rescale, rescale_rule_eq_halve, hP.1.2.2.2.2, h₁.2.2.1, h₂.2.2.1,
      h₂.2.1, hfig]
    simp only [image_union, image_image]
    congr 1
    · refine image_congr fun z _ => ?_
      rw [← map_neg, halve_toBox, map_neg, map_neg]
    · refine image_congr fun z _ => ?_
      rw [← map_neg, halve_toBox_add, map_neg, map_neg]
  · intro q hq
    rw [FramedTangleB.framing_rescale, rescale_rule_eq_halve, hP.2, h₂.2.1] at hq
    obtain ⟨q₀, hq₀ | ⟨q₁, hq₁, rfl⟩, rfl⟩ := hq
    · obtain ⟨z, hz, rfl⟩ := h₂.2.2.2 q₀ hq₀
      refine ⟨(squeeze false z.1, squeezeL z.2.1, squeezeL z.2.2.1, z.2.2.2), ?_, halve_toBox _ _⟩
      rw [hfig]
      exact Or.inl ⟨z, hz, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := h₁.2.2.2 q₁ hq₁
      refine ⟨(squeeze true z.1, squeezeL z.2.1, squeezeL z.2.2.1, z.2.2.2), ?_,
        halve_toBox_add _ _⟩
      rw [hfig]
      exact Or.inr ⟨z, hz, rfl⟩

/-- **The class of a stack is a composite.** If the diagram `H` is a stack of the diagram `F`
below the diagram `G`, all without coupons and between centred boundaries, then the class of
the tangles of `H` is a composite of the class of `F` followed by the class of `G`. -/
theorem IsStack.isComp_tangleClass {E : Boundary C} {F : Diagram A B} {G : Diagram B E}
    {H : Diagram A E} (hS : F.IsStack G H) (hF : F.graph.coupons = 0)
    (hG : G.graph.coupons = 0) (hH : H.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) (hE : E.IsCentred) :
    (F.tangleClass hF hA hB).IsComp (G.tangleClass hG hB hE) (H.tangleClass hH hA hE) := by
  obtain ⟨T₂, h₂, hs₂, hb₂⟩ := F.exists_isTangle_hasStraightEnds hF hA hB
  obtain ⟨T₁, h₁, hs₁, hb₁⟩ := G.exists_isTangle_hasStraightEnds hG hB hE
  have hends : ∀ x v, ((x, 0, 0), v) ∈ T₁.toTangleB.orientedCarrier ↔
      ((x, 0, T₂.height), v) ∈ T₂.toTangleB.orientedCarrier := by
    intro x v
    have e1 := h₁.mem_orientedCarrier_face_iff false x v
    have e2 := h₂.mem_orientedCarrier_face_iff true x v
    rw [h₂.2.1]
    exact e1.trans e2.symm
  obtain ⟨m, n, P, -, -, hP⟩ :=
    FramedTangleB.exists_isProduct (h₁.1.trans h₂.1.symm) hends hs₁ hs₂ hb₁ hb₂
  have hU := hS.isTangle_rescale h₁ h₂ hP
  have hcl : (H.tangleClass hH hA hE).IsClassOf P :=
    (hU.isClassOf hH hA hE).of_freeEndIsotopic
      (P.isotopic_rescale _ _ _ _).symm.freeEndIsotopic
  exact ⟨_, _, _, _, _, _, T₂, T₁, P, h₂.isClassOf hF hA hB, h₁.isClassOf hG hB hE, hcl, hP⟩

end Diagram

end RibbonGraphB

end
