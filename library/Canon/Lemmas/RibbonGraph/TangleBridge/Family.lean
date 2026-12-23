/-
Smooth families of ribbon diagrams without coupons give fixed-end isotopic framed tangles.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Isotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Diagrams without coupons as framed tangles: smooth families

A family of ribbon diagrams without coupons, with one graph, one bottom and one top, whose
ribbons and framings depend smoothly on the parameter, has fixed-end isotopic tangles. The end
points cannot move, because they lie over the finitely many points of the bottom and of the top.

* `RibbonGraphB.Diagram.IsTangle.exists_endPoint_eq`: the end points of a tangle of a diagram
  are the rotated points of its bottom and of its top.
* `RibbonGraphB.Diagram.fixedEndIsotopic_of_isSmoothFamily`: a smooth family of framed tangles
  that are tangles of diagrams with one bottom and one top is a fixed-end isotopy.
* `RibbonGraphB.Diagram.HasStrands`: a diagram with a given graph, given curves and given
  framings.
* `RibbonGraphB.Diagram.IsTangle.fixedEndIsotopic_of_hasStrands`: diagrams without coupons whose
  curves and framings are two members of a smooth family have fixed-end isotopic tangles.
* `RibbonGraphB.Diagram.IsTangle.freeEndIsotopic_of_hasStrands`: the same when the bottom and
  the top move with the parameter, for isotopy with free ends.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Transport along an equality of ribbon graphs keeps the direction of a ribbon. -/
theorem dir_cast {Γ' Γ : RibbonGraphB} (h : Γ' = Γ) (r : Fin Γ.ribbons) :
    Γ'.dir (Fin.cast (congrArg RibbonGraphB.ribbons h.symm) r) = Γ.dir r := by
  subst h
  rfl

/-- Transport along an equality of ribbon graphs keeps the annuli. -/
theorem annular_cast {Γ' Γ : RibbonGraphB} (h : Γ' = Γ) (r : Fin Γ.ribbons) :
    Γ'.annular (Fin.cast (congrArg RibbonGraphB.ribbons h.symm) r) = Γ.annular r := by
  subst h
  rfl

/-- Transport of the annuli, or of the ribbons that are not annuli, along an equality of ribbon
graphs. -/
def ribbonsCongr {Γ' Γ : RibbonGraphB} (h : Γ' = Γ) (b : Bool) :
    {r : Fin Γ.ribbons // Γ.annular r = b} ≃ {r : Fin Γ'.ribbons // Γ'.annular r = b} :=
  Equiv.subtypeEquiv (finCongr (congrArg RibbonGraphB.ribbons h.symm)) fun r => by
    rw [finCongr_apply, annular_cast h r]

namespace Diagram

variable {A B : Boundary C}

/-- Every end point of a tangle of a diagram is the rotated position of a point of the bottom or
of the top of the diagram, on its face of the cube. -/
theorem IsTangle.exists_endPoint_eq {D : Diagram A B} {a c : ℕ} {T : FramedTangleB a c}
    (hT : D.IsTangle T) (e : Fin a × Bool) :
    ∃ top, ∃ p ∈ (if top then B else A).pts,
      T.endPoint e = toBox (p.1.1, p.1.2, level top) := by
  have hmem : T.endPoint e ∈ T.carrier := by
    obtain ⟨i, b⟩ := e
    cases b
    · exact T.toTangleB.arc_mem_carrier i (left_mem_Icc.2 zero_le_one)
    · exact T.toTangleB.arc_mem_carrier i (right_mem_Icc.2 zero_le_one)
  obtain ⟨z, hz, hzp⟩ := hT.exists_of_mem_carrier hmem
  rcases D.mem_openCube_or_of_mem_figure hz with h | ⟨top, p, hp, h⟩
  · exfalso
    have h1 := toBox_mem_openBox h
    rw [hzp] at h1
    obtain ⟨-, -, -, h2⟩ := T.toTangleB.endPoint_mem_endLines e
    rw [hT.2.1] at h2
    rcases h2 with h2 | h2
    · exact absurd h1.2.2.2.2.1 (by rw [h2]; exact lt_irrefl _)
    · exact absurd h1.2.2.2.2.2 (by rw [h2]; exact lt_irrefl _)
  · exact ⟨top, p, hp, by rw [← hzp, h]⟩

/-- In a smooth family of framed tangles that are tangles of ribbon diagrams with one bottom and
one top, the end points do not move. -/
theorem hasFixedEnds_of_isTangle {E : ℝ → Diagram A B} {a c : ℕ} {F : ℝ → FramedTangleB a c}
    (hF : FramedTangleB.IsSmoothFamily F) (h : ∀ s, (E s).IsTangle (F s)) :
    TangleB.HasFixedEnds fun s => (F s).toTangleB := by
  have key : ∀ (i : Fin a) (b : Bool) (s : ℝ),
      (F s).endPoint (i, b) = (F 0).endPoint (i, b) := by
    intro i b s
    have hc : Continuous fun s => (F s).endPoint (i, b) :=
      (hF.1.2.2.1 i).continuous.comp (continuous_id.prodMk continuous_const)
    exact isPreconnected_univ.constant_of_mapsTo (Boundary.finite_endPoints A B).isDiscrete
      hc.continuousOn (fun s _ => (h s).exists_endPoint_eq (i, b)) (mem_univ s) (mem_univ 0)
  exact fun s i => ⟨key i false s, key i true s⟩

/-- **A smooth family of tangles of diagrams is a fixed-end isotopy.** If the framed tangles
`F s` form a smooth family and every `F s` is a tangle of a ribbon diagram from `A` to `B`, then
`F 0` and `F 1` are fixed-end isotopic. -/
theorem fixedEndIsotopic_of_isSmoothFamily {E : ℝ → Diagram A B} {a c : ℕ}
    {F : ℝ → FramedTangleB a c} (hF : FramedTangleB.IsSmoothFamily F)
    (h : ∀ s, (E s).IsTangle (F s)) : (F 0).FixedEndIsotopic (F 1) :=
  ⟨F, hF, hasFixedEnds_of_isTangle hF h, FramedTangleB.IsReparam.refl _,
    FramedTangleB.IsReparam.refl _⟩

/-- `D.HasStrands Γ γ ν`: the ribbon diagram `D` has the graph `Γ`, its ribbons are the curves
`γ r` and their framings are the vector fields `ν r`. -/
def HasStrands (D : Diagram A B) (Γ : RibbonGraphB) (γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) :
    Prop :=
  ∃ h : D.graph = Γ, ∀ r t,
    D.strand (Fin.cast (congrArg RibbonGraphB.ribbons h.symm) r) t = γ r t ∧
      D.framing (Fin.cast (congrArg RibbonGraphB.ribbons h.symm) r) t = ν r t

namespace HasStrands

variable {D : Diagram A B} {Γ : RibbonGraphB} {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ}

/-- The ribbon of the diagram that is the curve `γ r`. -/
def ribbon (h : D.HasStrands Γ γ ν) (r : Fin Γ.ribbons) : Fin D.graph.ribbons :=
  Fin.cast (congrArg RibbonGraphB.ribbons h.1.symm) r

/-- Every ribbon of the diagram is one of the given curves. -/
theorem exists_ribbon_eq (h : D.HasStrands Γ γ ν) (r : Fin D.graph.ribbons) :
    ∃ r', h.ribbon r' = r :=
  ⟨Fin.cast (congrArg RibbonGraphB.ribbons h.1) r, rfl⟩

/-- The ribbons of the diagram are the given curves. -/
theorem strand_ribbon (h : D.HasStrands Γ γ ν) (r : Fin Γ.ribbons) :
    D.strand (h.ribbon r) = γ r :=
  funext fun t => (h.2 r t).1

/-- The framings of the diagram are the given vector fields. -/
theorem framing_ribbon (h : D.HasStrands Γ γ ν) (r : Fin Γ.ribbons) :
    D.framing (h.ribbon r) = ν r :=
  funext fun t => (h.2 r t).2

/-- The directions of the ribbons of the diagram are those of the given graph. -/
theorem dir_ribbon (h : D.HasStrands Γ γ ν) (r : Fin Γ.ribbons) :
    D.graph.dir (h.ribbon r) = Γ.dir r :=
  dir_cast h.1 r

/-- The ribbons run against their directions are the given curves run against their
directions. -/
theorem course_ribbon (h : D.HasStrands Γ γ ν) (r : Fin Γ.ribbons) (t : ℝ) :
    D.course (h.ribbon r) t = toBox (γ r (dirParam (!Γ.dir r) t)) := by
  rw [course, h.strand_ribbon, h.dir_ribbon]

/-- The framings along the ribbons run against their directions are the given vector fields. -/
theorem courseFrame_ribbon (h : D.HasStrands Γ γ ν) (r : Fin Γ.ribbons) (t : ℝ) :
    D.courseFrame (h.ribbon r) t = toBoxL (ν r (dirParam (!Γ.dir r) t)) := by
  rw [courseFrame, h.framing_ribbon, h.dir_ribbon]

/-- The points of the ribbons of a diagram with their tangent and framing vectors are
determined by the graph, the curves and the framings. -/
theorem image_figure (h : D.HasStrands Γ γ ν) :
    (fun z => (z.1, z.2.1, z.2.2.1)) '' D.figure.1 =
      {w | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        w = (γ r s, (a * outward (Γ.dir r)) • deriv (γ r) s,
          b • ν r s + c • deriv (γ r) s)} := by
  ext w
  constructor
  · rintro ⟨z, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    obtain ⟨r', rfl⟩ := h.exists_ribbon_eq r
    refine ⟨r', s, hs, a, ha, b, hb, c, ?_⟩
    simp only [h.strand_ribbon, h.framing_ribbon, h.dir_ribbon]
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨h.ribbon r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
    simp only [h.strand_ribbon, h.framing_ribbon, h.dir_ribbon]

end HasStrands

/-- Two diagrams with one graph, the same curves and the same framings have the same tangles,
whatever their bottoms and tops. -/
theorem IsTangle.of_hasStrands {A' B' : Boundary C} {D : Diagram A B} {D' : Diagram A' B'}
    {Γ : RibbonGraphB} {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} (hD : D.HasStrands Γ γ ν)
    (hD' : D'.HasStrands Γ γ ν) {a c : ℕ} {T : FramedTangleB a c} (hT : D.IsTangle T) :
    D'.IsTangle T := by
  have e := hD.image_figure.trans hD'.image_figure.symm
  have e1 : (fun z => (toBox z.1, -toBoxL z.2.1)) '' D.figure.1 =
      (fun z => (toBox z.1, -toBoxL z.2.1)) '' D'.figure.1 := by
    have := congrArg (fun S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) =>
      (fun w => (toBox w.1, -toBoxL w.2.1)) '' S) e
    simpa only [image_image] using this
  refine ⟨hT.1, hT.2.1, hT.2.2.1.trans e1, fun q hq => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hT.2.2.2 q hq
  have hz' : (z.1, z.2.1, z.2.2.1) ∈ (fun z => (z.1, z.2.1, z.2.2.1)) '' D'.figure.1 :=
    e ▸ mem_image_of_mem _ hz
  obtain ⟨z', hz', e2⟩ := hz'
  refine ⟨z', hz', ?_⟩
  rw [← (Prod.mk.inj e2).1, ← (Prod.mk.inj (Prod.mk.inj e2).2).2]

/-- **Smooth families of diagrams without coupons give smooth families of framed tangles.** Let
`Γ` be a ribbon graph without coupons, and let the curves `γ r (s, ·)` and the vector fields
`ν r (s, ·)` be jointly smooth for the parameter `s` in an open interval. Suppose that for every
`s` in the interval some ribbon diagram between the centred boundaries `A s` and `B s` has the
graph `Γ`, these curves as ribbons and these vector fields as framings. Then for any two
parameters `s` and `s'` of the interval there is a smooth family of framed tangles, each a
tangle of a diagram of the family, that starts at a tangle of the diagrams of the parameter `s`
and ends at a tangle of the diagrams of the parameter `s'`. -/
theorem exists_isSmoothFamily_of_hasStrands {Γ : RibbonGraphB} (h0 : Γ.coupons = 0) {a b : ℝ}
    {A B : ℝ → Boundary C} (hA : ∀ s ∈ Ioo a b, (A s).IsCentred)
    (hB : ∀ s ∈ Ioo a b, (B s).IsCentred) {γ ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ r, ContDiffOn ℝ ∞ (γ r) (Ioo a b ×ˢ univ))
    (hν : ∀ r, ContDiffOn ℝ ∞ (ν r) (Ioo a b ×ˢ univ))
    (hE : ∀ s ∈ Ioo a b, ∃ D : Diagram (A s) (B s),
      D.HasStrands Γ (fun r t => γ r (s, t)) fun r t => ν r (s, t))
    {s s' : ℝ} (hs : s ∈ Ioo a b) (hs' : s' ∈ Ioo a b) :
    ∃ F : ℝ → FramedTangleB Γ.numArcs Γ.numCircles, FramedTangleB.IsSmoothFamily F ∧
      (∀ u, ∃ x ∈ Ioo a b, ∃ D : Diagram (A x) (B x), D.IsTangle (F u)) ∧
      (∀ D : Diagram (A s) (B s),
        D.HasStrands Γ (fun r t => γ r (s, t)) (fun r t => ν r (s, t)) → D.IsTangle (F 0)) ∧
      ∀ D : Diagram (A s') (B s'),
        D.HasStrands Γ (fun r t => γ r (s', t)) (fun r t => ν r (s', t)) → D.IsTangle (F 1) := by
  -- the parameter runs from `s` to `s'` and stays in the interval
  obtain ⟨par, hpar⟩ : ∃ par : ℝ → ℝ, par = fun u => s + Real.smoothTransition u * (s' - s) :=
    ⟨_, rfl⟩
  have hparmem : ∀ u, par u ∈ Ioo a b := by
    intro u
    have h1 := Real.smoothTransition.nonneg u
    have h2 := Real.smoothTransition.le_one u
    rw [hpar]
    show s + Real.smoothTransition u * (s' - s) ∈ Ioo a b
    rcases le_total s s' with h3 | h3
    · have h4 := mul_nonneg h1 (sub_nonneg.2 h3)
      have h5 := mul_le_of_le_one_left (sub_nonneg.2 h3) h2
      exact ⟨by linarith [hs.1], by linarith [hs'.2]⟩
    · have h4 := mul_nonneg h1 (sub_nonneg.2 h3)
      have h5 := mul_le_of_le_one_left (sub_nonneg.2 h3) h2
      exact ⟨by linarith [hs'.1], by linarith [hs.2]⟩
  have hparsm : ContDiff ℝ ∞ par := by
    rw [hpar]
    exact contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hp0 : par 0 = s := by simp [hpar, Real.smoothTransition.zero]
  have hp1 : par 1 = s' := by simp [hpar, Real.smoothTransition.one]
  have hE' : ∀ u, ∃ D : Diagram (A (par u)) (B (par u)),
      D.HasStrands Γ (fun r t => γ r (par u, t)) fun r t => ν r (par u, t) :=
    fun u => hE _ (hparmem u)
  choose G hG using hE'
  have hG' : ∀ u x, par u = x →
      (G u).HasStrands Γ (fun r t => γ r (x, t)) fun r t => ν r (x, t) := by
    rintro u x rfl
    exact hG u
  have h0' : ∀ u, (G u).graph.coupons = 0 := fun u => by
    rw [(hG u).1]
    exact h0
  obtain ⟨F, hF⟩ : ∃ F : ℝ → FramedTangleB Γ.numArcs Γ.numCircles, F = fun u =>
      (G u).tangleVia (h0' u) (hA _ (hparmem u)) (hB _ (hparmem u))
        (Γ.arcEquiv.trans (ribbonsCongr (hG u).1 false))
        (Γ.circleEquiv.trans (ribbonsCongr (hG u).1 true)) := ⟨_, rfl⟩
  have hFt : ∀ u, (G u).IsTangle (F u) := fun u => by
    rw [hF]
    exact (G u).isTangle_tangleVia _ _ _ _ _
  have hsmooth : ∀ d : Bool, ContDiff ℝ ∞ (fun p : ℝ × ℝ => (par p.1, dirParam d p.2)) :=
    fun d => (hparsm.comp contDiff_fst).prodMk ((contDiff_dirParam d).comp contDiff_snd)
  refine ⟨F, ⟨⟨fun u => ?_, fun u => ?_, fun i => ?_, fun j => ?_⟩, fun i => ?_, fun j => ?_⟩,
    fun u => ⟨par u, hparmem u, G u, hFt u⟩,
    fun D hD => IsTangle.of_hasStrands (hG' 0 s hp0) hD (hFt 0),
    fun D hD => IsTangle.of_hasStrands (hG' 1 s' hp1) hD (hFt 1)⟩
  · rw [hF]
    rfl
  · rw [hF]
    rfl
  · have e : (fun p : ℝ × ℝ => (F p.1).arc i p.2) = fun p =>
        toBox (γ (Γ.arcEquiv i).1 (par p.1, dirParam (!Γ.dir (Γ.arcEquiv i).1) p.2)) := by
      funext p
      rw [hF]
      exact (hG p.1).course_ribbon (Γ.arcEquiv i).1 p.2
    rw [e]
    exact contDiff_toBox.comp ((hγ _).comp_contDiff (hsmooth _)
      fun p => ⟨hparmem p.1, mem_univ _⟩)
  · have e : (fun p : ℝ × ℝ => (F p.1).circle j p.2) = fun p =>
        toBox (γ (Γ.circleEquiv j).1 (par p.1, dirParam (!Γ.dir (Γ.circleEquiv j).1) p.2)) := by
      funext p
      rw [hF]
      exact (hG p.1).course_ribbon (Γ.circleEquiv j).1 p.2
    rw [e]
    exact contDiff_toBox.comp ((hγ _).comp_contDiff (hsmooth _)
      fun p => ⟨hparmem p.1, mem_univ _⟩)
  · have e : (fun p : ℝ × ℝ => (F p.1).arcFrame i p.2) = fun p =>
        toBoxL (ν (Γ.arcEquiv i).1 (par p.1, dirParam (!Γ.dir (Γ.arcEquiv i).1) p.2)) := by
      funext p
      rw [hF]
      exact (hG p.1).courseFrame_ribbon (Γ.arcEquiv i).1 p.2
    rw [e]
    exact toBoxL.contDiff.comp ((hν _).comp_contDiff (hsmooth _)
      fun p => ⟨hparmem p.1, mem_univ _⟩)
  · have e : (fun p : ℝ × ℝ => (F p.1).circleFrame j p.2) = fun p =>
        toBoxL (ν (Γ.circleEquiv j).1 (par p.1, dirParam (!Γ.dir (Γ.circleEquiv j).1) p.2)) := by
      funext p
      rw [hF]
      exact (hG p.1).courseFrame_ribbon (Γ.circleEquiv j).1 p.2
    rw [e]
    exact toBoxL.contDiff.comp ((hν _).comp_contDiff (hsmooth _)
      fun p => ⟨hparmem p.1, mem_univ _⟩)

/-- **Smooth families of diagrams without coupons have fixed-end isotopic tangles.** Let `Γ` be
a ribbon graph without coupons, and let the curves `γ r (s, ·)` and the vector fields
`ν r (s, ·)` be jointly smooth for the parameter `s` in an open interval. If for every `s` in
the interval some ribbon diagram between the centred boundaries `A` and `B` has the graph `Γ`,
these curves as ribbons and these vector fields as framings, then the tangles of the diagrams of
any two parameters of the interval are fixed-end isotopic. -/
theorem IsTangle.fixedEndIsotopic_of_hasStrands {Γ : RibbonGraphB} (h0 : Γ.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) {a b : ℝ} {γ ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ r, ContDiffOn ℝ ∞ (γ r) (Ioo a b ×ˢ univ))
    (hν : ∀ r, ContDiffOn ℝ ∞ (ν r) (Ioo a b ×ˢ univ))
    (hE : ∀ s ∈ Ioo a b, ∃ D : Diagram A B,
      D.HasStrands Γ (fun r t => γ r (s, t)) fun r t => ν r (s, t))
    {s s' : ℝ} (hs : s ∈ Ioo a b) (hs' : s' ∈ Ioo a b) {D D' : Diagram A B}
    (hD : D.HasStrands Γ (fun r t => γ r (s, t)) fun r t => ν r (s, t))
    (hD' : D'.HasStrands Γ (fun r t => γ r (s', t)) fun r t => ν r (s', t))
    {n c : ℕ} {T T' : FramedTangleB n c} (hT : D.IsTangle T) (hT' : D'.IsTangle T') :
    T.FixedEndIsotopic T' := by
  obtain ⟨F, hsm, hFt, hF0, hF1⟩ := exists_isSmoothFamily_of_hasStrands h0
    (A := fun _ => A) (B := fun _ => B) (fun _ _ => hA) (fun _ _ => hB) hγ hν hE hs hs'
  choose x hx G hG using hFt
  have hiso := fixedEndIsotopic_of_isSmoothFamily hsm hG
  have hT0 := hF0 D hD
  have hT1 := hF1 D' hD'
  obtain ⟨rfl, rfl⟩ := hT.components_eq hT0
  exact (hT.fixedEndIsotopic hT0).trans (hiso.trans (hT1.fixedEndIsotopic hT'))

/-- **Smooth families of diagrams without coupons with moving ends have tangles that are
isotopic with free ends.** Let `Γ` be a ribbon graph without coupons, and let the curves
`γ r (s, ·)` and the vector fields `ν r (s, ·)` be jointly smooth for the parameter `s` in an
open interval. If for every `s` in the interval some ribbon diagram between the centred
boundaries `A s` and `B s` has the graph `Γ`, these curves as ribbons and these vector fields as
framings, then the tangles of the diagrams of any two parameters of the interval are isotopic
with free ends. -/
theorem IsTangle.freeEndIsotopic_of_hasStrands {Γ : RibbonGraphB} (h0 : Γ.coupons = 0)
    {a b : ℝ} {A B : ℝ → Boundary C} (hA : ∀ s ∈ Ioo a b, (A s).IsCentred)
    (hB : ∀ s ∈ Ioo a b, (B s).IsCentred) {γ ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ r, ContDiffOn ℝ ∞ (γ r) (Ioo a b ×ˢ univ))
    (hν : ∀ r, ContDiffOn ℝ ∞ (ν r) (Ioo a b ×ˢ univ))
    (hE : ∀ s ∈ Ioo a b, ∃ D : Diagram (A s) (B s),
      D.HasStrands Γ (fun r t => γ r (s, t)) fun r t => ν r (s, t))
    {s s' : ℝ} (hs : s ∈ Ioo a b) (hs' : s' ∈ Ioo a b) {D : Diagram (A s) (B s)}
    {D' : Diagram (A s') (B s')}
    (hD : D.HasStrands Γ (fun r t => γ r (s, t)) fun r t => ν r (s, t))
    (hD' : D'.HasStrands Γ (fun r t => γ r (s', t)) fun r t => ν r (s', t))
    {n c : ℕ} {T T' : FramedTangleB n c} (hT : D.IsTangle T) (hT' : D'.IsTangle T') :
    T.FreeEndIsotopic T' := by
  obtain ⟨F, hsm, -, hF0, hF1⟩ :=
    exists_isSmoothFamily_of_hasStrands h0 hA hB hγ hν hE hs hs'
  have hT0 := hF0 D hD
  have hT1 := hF1 D' hD'
  obtain ⟨rfl, rfl⟩ := hT.components_eq hT0
  have hfree : (F 0).FreeEndIsotopic (F 1) :=
    ⟨F 0, FramedTangleB.IsRescaling.refl _, F, hsm, FramedTangleB.IsReparam.refl _,
      FramedTangleB.IsReparam.refl _⟩
  exact ((hT.fixedEndIsotopic hT0).isotopic.freeEndIsotopic.trans hfree).trans
    (hT1.fixedEndIsotopic hT').isotopic.freeEndIsotopic

end Diagram

end RibbonGraphB

end
