/-
A ribbon with injective planar projection and blackboard framing is isotopic to a straight slide.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PlanarArcFamily
import Canon.Lemmas.RibbonGraph.MovingPoints
import Canon.Lemmas.RibbonGraph.Straighten
import Canon.Lemmas.RibbonGraph.StrandIsotopy
import Canon.Lemmas.RibbonGraph.CurveCalculus

/-!
# The planar arc lemma

A ribbon diagram without coupons that consists of one ribbon running from a point of the bottom
face to a point of the top face of the same depth, whose projection `(x, y, t) ↦ (y, t)` is an
injective immersion and whose framing is, up to the velocity, a positive multiple of the depth
direction `(1, 0, 0)`, is isomorphic to the diagram swept out by one point that slides in the
plane of that depth from the bottom point to the top point: however the ribbon meanders, it is
not knotted and its framing has no full turn.

* `RibbonGraphB.Diagram.IsPlanarStrand`: the hypothesis.
* `RibbonGraphB.Diagram.IsPlanarStrand.exists_isomorphic_slide`: the lemma.

The isotopy is read off the family of `Canon.Lemmas.RibbonGraph.EvalLaws.PlanarArcFamily` by
`RibbonGraphB.Diagram.exists_isotopic_of_curves`.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The diagram `D` has no coupon and one ribbon `r`, not an annulus, which runs from the
bottom face to the top face and ends at the depth at which it starts; its projection
`(x, y, t) ↦ (y, t)` is injective with non-zero velocity, and its framing is a positive multiple
of the depth direction `(1, 0, 0)` up to a multiple of the velocity. -/
structure Diagram.IsPlanarStrand (D : Diagram A B) (r : Fin D.graph.ribbons) : Prop where
  ribbons : D.graph.ribbons = 1
  coupons : D.graph.coupons = 0
  annular : D.graph.annular r = false
  bot : (D.strand r 0).2.2 = 0
  top : (D.strand r 1).2.2 = 1
  depth : (D.strand r 0).1 = (D.strand r 1).1
  inj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    (D.strand r s).2 = (D.strand r s').2 → s = s'
  imm : ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2 ≠ 0
  framing : ∀ s ∈ Icc (0 : ℝ) 1, ∃ b > (0 : ℝ), ∃ c : ℝ,
    D.framing r s = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv (D.strand r) s

namespace Diagram.IsPlanarStrand

variable {D : Diagram A B} {r : Fin D.graph.ribbons}

/-- The hypothesis of the planar arc lemma does not depend on the parametrisation of the
ribbon. -/
theorem reparam (h : D.IsPlanarStrand r) (Q : D.Reparam) :
    Diagram.IsPlanarStrand Q.diagram r := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 : Q.strand r 0 = D.strand r 0 := by rw [Q.strand_eq r 0 h0, Q.φ_zero]
  have e1 : Q.strand r 1 = D.strand r 1 := by rw [Q.strand_eq r 1 h1, Q.φ_one]
  refine ⟨h.ribbons, h.coupons, h.annular, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (Q.strand r 0).2.2 = 0
    rw [e0]
    exact h.bot
  · show (Q.strand r 1).2.2 = 1
    rw [e1]
    exact h.top
  · show (Q.strand r 0).1 = (Q.strand r 1).1
    rw [e0, e1]
    exact h.depth
  · intro s hs s' hs' e
    change (Q.strand r s).2 = (Q.strand r s').2 at e
    rw [Q.strand_eq r s hs, Q.strand_eq r s' hs'] at e
    exact (Q.bijOn r).injOn hs hs'
      (h.inj _ ((Q.bijOn r).mapsTo hs) _ ((Q.bijOn r).mapsTo hs') e)
  · intro s hs
    obtain ⟨c, hc, hd⟩ := Q.deriv_eq r s hs
    show (deriv (Q.strand r) s).2 ≠ 0
    rw [hd]
    intro e
    rw [Prod.smul_snd] at e
    rcases smul_eq_zero.1 e with e' | e'
    · exact hc.ne' e'
    · exact h.imm _ ((Q.bijOn r).mapsTo hs) e'
  · intro s hs
    obtain ⟨c, hc, hd⟩ := Q.deriv_eq r s hs
    obtain ⟨b, hb, c', hf⟩ := h.framing _ ((Q.bijOn r).mapsTo hs)
    refine ⟨b, hb, c' / c, ?_⟩
    show Q.framing r s = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (c' / c) • deriv (Q.strand r) s
    rw [Q.framing_eq r s hs, hf, hd, smul_smul, div_mul_cancel₀ _ hc.ne']

/-- Both ends of the ribbon of a planar strand are free. -/
theorem isFree (h : D.IsPlanarStrand r) (e : Bool) : D.graph.IsFree (r, e) :=
  ⟨h.annular, fun c => (Fin.cast h.coupons c).elim0⟩

/-- The ribbon of a planar strand is the only ribbon of its diagram. -/
theorem eq_ribbon (h : D.IsPlanarStrand r) (r' : Fin D.graph.ribbons) : r' = r := by
  have : Subsingleton (Fin D.graph.ribbons) := by
    rw [h.ribbons]
    infer_instance
  exact Subsingleton.elim _ _

/-- The bottom end of a planar strand with straight ends: it stands on a point of the bottom,
and near the parameter `0`, also before it, the ribbon is the vertical line through that point
at unit speed with constant framing. -/
theorem exists_bot (h : D.IsPlanarStrand r) (hs : D.IsStraight) :
    ∃ a ∈ A.pts, D.colouring.ribbon r = a.2.2.1 ∧ a.2.2.2 = D.graph.dir r ∧
      ∃ ε > 0, ∀ σ, |σ| < ε →
        D.strand r σ = (a.1.1, a.1.2, σ) ∧ D.framing r σ = (a.2.1.1, a.2.1.2, 0) := by
  obtain ⟨top, a, ha, hcol, hdir, hse⟩ := hs (r, false) (h.isFree false)
  have h0 := hse.self_of_nhds
  have htop : top = false := by
    have e := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0.1
    simp only [fromEnd_zero, mul_zero, add_zero] at e
    have e' : level top = 0 := by
      rw [← e]
      exact h.bot
    cases top
    · rfl
    · simp [level] at e'
  subst htop
  refine ⟨a, ha, hcol, ?_, ?_⟩
  · rw [hdir]
    simp only [RibbonGraphB.upward]
    cases D.graph.dir r <;> rfl
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hse
    refine ⟨ε, hε, fun σ hσ => ?_⟩
    have h1 := hball (y := -σ) (by simpa [Real.dist_eq] using hσ)
    have e1 : fromEnd false (-σ) = σ := by simp [fromEnd, level, outward]
    have e2 : level false + outward false * -σ = σ := by simp [level, outward]
    rw [e1, e2] at h1
    exact h1

/-- The top end of a planar strand with straight ends. -/
theorem exists_top (h : D.IsPlanarStrand r) (hs : D.IsStraight) :
    ∃ b ∈ B.pts, D.colouring.ribbon r = b.2.2.1 ∧ b.2.2.2 = D.graph.dir r ∧
      ∃ ε > 0, ∀ σ, |σ - 1| < ε →
        D.strand r σ = (b.1.1, b.1.2, σ) ∧ D.framing r σ = (b.2.1.1, b.2.1.2, 0) := by
  obtain ⟨top, b, hb, hcol, hdir, hse⟩ := hs (r, true) (h.isFree true)
  have h0 := hse.self_of_nhds
  have htop : top = true := by
    have e := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0.1
    simp only [fromEnd_zero, mul_zero, add_zero] at e
    have e' : level top = 1 := by
      rw [← e]
      simpa [level] using h.top
    cases top
    · simp [level] at e'
    · rfl
  subst htop
  refine ⟨b, hb, hcol, ?_, ?_⟩
  · rw [hdir]
    simp only [RibbonGraphB.upward]
    cases D.graph.dir r <;> rfl
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hse
    refine ⟨ε, hε, fun σ hσ => ?_⟩
    have h1 := hball (y := σ - 1) (by simpa [Real.dist_eq] using hσ)
    have e1 : fromEnd true (σ - 1) = σ := by simp [fromEnd, level, outward]
    have e2 : level true + outward true * (σ - 1) = σ := by simp [level, outward]
    rw [e1, e2] at h1
    exact h1

end Diagram.IsPlanarStrand

/-- One point that slides in the plane of depth `x₀` from `(x₀, yP)` to `(x₀, yQ)`, framed by
positive multiples of the depth direction. -/
def PlanarArc.slide (C : Type u) {x₀ yP yQ vP vQ δ : ℝ} (hx : x₀ ∈ Ioo (0 : ℝ) 1)
    (hP : yP ∈ Ioo (0 : ℝ) 1) (hQ : yQ ∈ Ioo (0 : ℝ) 1) (hvP : 0 < vP) (hvQ : 0 < vQ)
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (X : C) (d : Bool) : MovingPoints Unit C where
  pos _ t := (x₀, PlanarArc.slideY yP yQ δ t)
  frame _ t := (PlanarArc.slideY vP vQ δ t, 0)
  colour _ := X
  dir _ := d
  pos_contDiff _ := contDiff_const.prodMk (PlanarArc.contDiff_slideY yP yQ δ)
  frame_contDiff _ := (PlanarArc.contDiff_slideY vP vQ δ).prodMk contDiff_const
  pos_mem _ t := ⟨hx, PlanarArc.slideY_mem hP hQ δ t⟩
  frame_ne_zero _ t := by
    intro e
    exact (PlanarArc.slideY_pos hvP hvQ δ t).ne' (congrArg Prod.fst e)
  pos_injective _ _ _ _ := rfl
  const_near := by
    refine ⟨δ, hδ, fun _ t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · simp only [PlanarArc.slideY_of_le hδ' ht, PlanarArc.slideY_of_le hδ' hδ.le, and_self]
    · simp only [PlanarArc.slideY_of_ge hδ' ht,
        PlanarArc.slideY_of_ge hδ' (show 1 - δ ≤ 1 by linarith), and_self]

namespace Diagram.IsPlanarStrand

variable {D : Diagram A B} {r : Fin D.graph.ribbons}

open PlanarArc in
/-- **The planar arc lemma**, for a diagram with straight ends. -/
theorem exists_isomorphic_slide_of_isStraight (h : D.IsPlanarStrand r) (hs : D.IsStraight) :
    ∃ (W : MovingPoints Unit C) (E : Diagram A B), E.figure = W.figure ∧
      (∀ t, (W.pos () t).1 = (D.strand r 0).1) ∧
      (∀ t, 0 < (W.frame () t).1 ∧ (W.frame () t).2 = 0) ∧ E.Isomorphic D := by
  obtain ⟨a, ha, hacol, hadir, ε₁, hε₁, hbot⟩ := h.exists_bot hs
  obtain ⟨b, hb, hbcol, hbdir, ε₂, hε₂, htop⟩ := h.exists_top hs
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ > 0, δ ≤ ε₁ ∧ δ ≤ ε₂ ∧ δ < 1 / 2 :=
    ⟨min (min ε₁ ε₂) (1 / 4), lt_min (lt_min hε₁ hε₂) (by norm_num),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hb0 := hbot 0 (by simpa using hε₁)
  have ht1 := htop 1 (by simpa using hε₂)
  have hx : a.1.1 = b.1.1 := by
    have := h.depth
    rw [hb0.1, ht1.1] at this
    exact this
  -- the arc
  have hP : IsPlanarArc (D.strand r) a.1.1 a.1.2 b.1.2 δ :=
    { contDiff := D.strand_contDiff r
      δ_pos := hδ
      δ_lt := hδ3
      x₀_mem := (A.mem_openSquare a ha).1
      yP_mem := (A.mem_openSquare a ha).2
      yQ_mem := (B.mem_openSquare b hb).2
      bot := fun σ hσ => (hbot σ (lt_of_lt_of_le hσ hδ1)).1
      top := fun σ hσ => by
        rw [hx]
        exact (htop σ (lt_of_lt_of_le hσ hδ2)).1
      inj := h.inj
      imm := h.imm
      mem := fun σ hσ => D.strand_mem_openCube r σ ⟨hσ.1.le, hσ.2.le⟩ (fun e _ he => by
        cases e
        · exact hσ.1.ne' (by simpa [level] using he)
        · exact hσ.2.ne (by simpa [level] using he)) }
  have hκ := kap_pos hP
  -- the framing vectors of the two points
  have hva : 0 < a.2.1.1 ∧ a.2.1.2 = 0 := by
    obtain ⟨b₀, hb₀, c₀, hf⟩ := h.framing 0 ⟨le_rfl, zero_le_one⟩
    rw [hb0.2, deriv_bot hP (by simpa using hδ)] at hf
    have e1 := congrArg Prod.fst hf
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hf
    simp at e1 e2
    exact ⟨by rw [e1]; exact hb₀, e2⟩
  have hvb : 0 < b.2.1.1 ∧ b.2.1.2 = 0 := by
    obtain ⟨b₀, hb₀, c₀, hf⟩ := h.framing 1 ⟨zero_le_one, le_rfl⟩
    rw [ht1.2, deriv_top hP (by simpa using hδ)] at hf
    have e1 := congrArg Prod.fst hf
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hf
    simp at e1 e2
    exact ⟨by rw [e1]; exact hb₀, e2⟩
  -- the slide
  obtain ⟨W, hW⟩ : ∃ W : MovingPoints Unit C, W = slide C hP.x₀_mem hP.yP_mem hP.yQ_mem hva.1
      hvb.1 hδ hδ3 (D.colouring.ribbon r) (D.graph.dir r) := ⟨_, rfl⟩
  have hApts : A.pts = {a} := by
    ext a'
    constructor
    · intro ha'
      obtain ⟨⟨r', e⟩, -, he⟩ := D.boundary_covered false a' ha'
      obtain rfl := h.eq_ribbon r'
      cases e
      · have he' : D.strand r' 0 = (a'.1.1, a'.1.2, 0) := by simpa [level] using he
        have e1 := he'.symm.trans hb0.1
        exact A.position_injective a' ha' a ha
          (Prod.ext (Prod.mk.inj e1).1 (Prod.mk.inj (Prod.mk.inj e1).2).1)
      · exfalso
        have he' : D.strand r' 1 = (a'.1.1, a'.1.2, 0) := by simpa [level] using he
        have := h.top
        rw [he'] at this
        norm_num at this
    · rintro rfl
      exact ha
  have hBpts : B.pts = {b} := by
    ext b'
    constructor
    · intro hb'
      obtain ⟨⟨r', e⟩, -, he⟩ := D.boundary_covered true b' hb'
      obtain rfl := h.eq_ribbon r'
      cases e
      · exfalso
        have he' : D.strand r' 0 = (b'.1.1, b'.1.2, 1) := by simpa [level] using he
        have := h.bot
        rw [he'] at this
        norm_num at this
      · have he' : D.strand r' 1 = (b'.1.1, b'.1.2, 1) := by simpa [level] using he
        have e1 := he'.symm.trans ht1.1
        exact B.position_injective b' hb' b hb
          (Prod.ext (Prod.mk.inj e1).1 (Prod.mk.inj (Prod.mk.inj e1).2).1)
    · rintro rfl
      exact hb
  have hA : A.pts = (W.boundary 0).pts := by
    rw [hApts, hW]
    simp only [MovingPoints.boundary, slide, Set.range_unique]
    rw [slideY_of_le hδ3 hδ.le, slideY_of_le hδ3 hδ.le]
    congr 1
    refine Prod.ext rfl (Prod.ext (Prod.ext rfl hva.2) (Prod.ext hacol.symm hadir))
  have hB : B.pts = (W.boundary 1).pts := by
    rw [hBpts, hW]
    simp only [MovingPoints.boundary, slide, Set.range_unique]
    rw [slideY_of_ge hδ3 (show 1 - δ ≤ 1 by linarith),
      slideY_of_ge hδ3 (show 1 - δ ≤ 1 by linarith)]
    congr 1
    refine Prod.ext (Prod.ext hx.symm rfl) (Prod.ext (Prod.ext rfl hvb.2)
      (Prod.ext hbcol.symm hbdir))
  obtain ⟨E, hE⟩ := W.exists_diagram A B hA hB
  -- the start of the family is the slide
  have hcurve : W.curve () = famCurve (D.strand r) a.1.1 a.1.2 b.1.2 δ 0 := by
    rw [famCurve_zero, hW]
    rfl
  have hvel : ∀ s, W.velocity () s =
      deriv (famCurve (D.strand r) a.1.1 a.1.2 b.1.2 δ 0) s := fun s => by
    rw [← W.deriv_curve, hcurve]
  have hφ : ∀ s, 0 < slideY a.2.1.1 b.2.1.1 δ s := slideY_pos hva.1 hvb.1 δ
  have hnorm : ∀ s, W.normal () s = (slideY a.2.1.1 b.2.1.1 δ s / kap a.1.1) •
      famFrame (D.strand r) a.1.1 a.1.2 b.1.2 δ 0 s := fun s => by
    rw [famFrame_zero, hW]
    simp only [MovingPoints.normal, slide, Prod.smul_mk, smul_eq_mul, mul_zero]
    rw [div_mul_cancel₀ _ hκ.ne']
  have hD : E.figure = ⨆ _ : Unit, curveFigure (famCurve (D.strand r) a.1.1 a.1.2 b.1.2 δ 0)
      (famFrame (D.strand r) a.1.1 a.1.2 b.1.2 δ 0) (outward (D.graph.dir r))
      (D.colouring.ribbon r) := by
    rw [hE, iSup_const]
    have hcol : ∀ i, W.colour i = D.colouring.ribbon r := fun i => by rw [hW]; rfl
    have hdir : ∀ i, W.dir i = D.graph.dir r := fun i => by rw [hW]; rfl
    refine Prod.ext (Set.ext fun z => ?_) rfl
    constructor
    · rintro ⟨i, s, hs, x, hx', y, hy, c, rfl⟩
      refine ⟨s, hs, x, hx', y * (slideY a.2.1.1 b.2.1.1 δ s / kap a.1.1),
        mul_pos hy (div_pos (hφ s) hκ), c, ?_⟩
      rw [hcol, hdir, hvel, hnorm, smul_smul, hcurve]
    · rintro ⟨s, hs, x, hx', y, hy, c, rfl⟩
      refine ⟨(), s, hs, x, hx', y * (kap a.1.1 / slideY a.2.1.1 b.2.1.1 δ s),
        mul_pos hy (div_pos hκ (hφ s)), c, ?_⟩
      rw [hcol, hdir, hvel, hnorm, smul_smul, hcurve, mul_assoc,
        div_mul_div_cancel₀ (hφ s).ne', div_self hκ.ne', mul_one]
  obtain ⟨D', hD', hiso⟩ := E.exists_isotopic_of_curves (ι := Unit)
    (fun _ => outward (D.graph.dir r)) (fun _ => outward_ne_zero _)
    (fun _ => D.colouring.ribbon r)
    (fun _ => famCurve (D.strand r) a.1.1 a.1.2 b.1.2 δ)
    (fun _ => famFrame (D.strand r) a.1.1 a.1.2 b.1.2 δ)
    (fun _ => contDiff_famCurve hP) (fun _ => contDiff_famFrame hP) hD
    (fun _ τ => by rw [famCurve_zero]; rfl) (fun _ => (kap a.1.1, 0, 0)) (fun _ => rfl)
    (fun _ τ => famFrame_zero _ _ _ _ _ τ)
    ⟨δ / 4, by positivity, fun _ u τ hτ => fam_of_le_or_ge hP u hτ⟩
    (fun u _ i j τ hτ τ' hτ' e => ⟨Subsingleton.elim _ _, famCurve_injective hP u hτ hτ' e⟩)
    (fun u _ _ τ hτ => linearIndependent_fam hP u hτ)
    (fun u _ _ τ hτ => famCurve_mem_openCube hP u hτ)
  -- the end of the family is the diagram
  have hfig : D.figure = D'.figure := by
    rw [hD', iSup_const]
    have hd1 : Differentiable ℝ (famCurve (D.strand r) a.1.1 a.1.2 b.1.2 δ 1) :=
      ((contDiff_famCurve hP).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hd2 : Differentiable ℝ (D.strand r) := (D.strand_contDiff r).differentiable (by simp)
    have e1 : curveFigure (famCurve (D.strand r) a.1.1 a.1.2 b.1.2 δ 1)
        (famFrame (D.strand r) a.1.1 a.1.2 b.1.2 δ 1) (outward (D.graph.dir r))
        (D.colouring.ribbon r) = curveFigure (D.strand r) (fun _ => (kap a.1.1, 0, 0))
        (outward (D.graph.dir r)) (D.colouring.ribbon r) :=
      curveFigureOn_congr zero_lt_one hd1 hd2
        (fun s hs => famCurve_one hP (by linarith [hs.1]) (by linarith [hs.2]))
        (fun s _ => famFrame_one _ _ _ _ _ s) _ _
    rw [e1]
    have hempty : IsEmpty (Fin D.graph.coupons) := by
      rw [h.coupons]
      infer_instance
    have hκe : (kap a.1.1, (0 : ℝ), (0 : ℝ)) = kap a.1.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
      simp
    refine Prod.ext (Set.ext fun z => ?_) (Set.range_eq_empty _)
    constructor
    · rintro ⟨r', s, hs, x, hx', y, hy, c, rfl⟩
      obtain rfl := h.eq_ribbon r'
      obtain ⟨b₀, hb₀, c₀, hf⟩ := h.framing s hs
      refine ⟨s, hs, x, hx', y * b₀ / kap a.1.1, div_pos (mul_pos hy hb₀) hκ, y * c₀ + c, ?_⟩
      rw [hf, hκe]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      simp only
      match_scalars <;> field_simp
    · rintro ⟨s, hs, x, hx', y, hy, c, rfl⟩
      obtain ⟨b₀, hb₀, c₀, hf⟩ := h.framing s hs
      refine ⟨r, s, hs, x, hx', y * kap a.1.1 / b₀, div_pos (mul_pos hy hκ) hb₀,
        c - y * kap a.1.1 / b₀ * c₀, ?_⟩
      rw [hf, hκe]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      simp only
      match_scalars <;> field_simp
      ring
  refine ⟨W, E, hE, fun t => ?_, fun t => ?_, ?_⟩
  · rw [hb0.1, hW]
    rfl
  · rw [hW]
    exact ⟨hφ t, rfl⟩
  · exact (Relation.EqvGen.rel _ _ (.inl hiso)).trans _ _ _
      (Relation.EqvGen.rel _ _ (Diagram.isotopic_of_figure_eq hfig))

/-- **The planar arc lemma.** A ribbon diagram without coupons that consists of one ribbon from
a point of the bottom face to a point of the top face of the same depth, with injective immersed
projection `(x, y, t) ↦ (y, t)` and framing a positive multiple of the depth direction up to the
velocity, is isomorphic to a diagram swept out by one point that slides in the plane of that
depth, framed by positive multiples of the depth direction. -/
theorem exists_isomorphic_slide (h : D.IsPlanarStrand r) :
    ∃ (W : MovingPoints Unit C) (E : Diagram A B), E.figure = W.figure ∧
      (∀ t, (W.pos () t).1 = (D.strand r 0).1) ∧
      (∀ t, 0 < (W.frame () t).1 ∧ (W.frame () t).2 = 0) ∧ E.Isomorphic D := by
  obtain ⟨Q₁, hQ₁, -⟩ := D.exists_reparam_straight false
  obtain ⟨Q₂, hQ₂, hQ₂'⟩ := Q₁.diagram.exists_reparam_straight true
  have hs : Q₂.diagram.IsStraight := by
    rintro ⟨r', e⟩ hb
    obtain ⟨top, a, ha, hcol, hdir, hv⟩ := D.free_end (r', e) hb
    refine ⟨top, a, ha, hcol, hdir, ?_⟩
    cases e
    · exact (hQ₁ r' hb top a.1 a.2.1 hv).congr (hQ₂' r')
    · exact hQ₂ r' hb top a.1 a.2.1 (Q₁.vertical (r', true) hb top a.1 a.2.1 hv)
  have h2 : Diagram.IsPlanarStrand Q₂.diagram r := (h.reparam Q₁).reparam Q₂
  obtain ⟨W, E, hE, hpos, hfr, hiso⟩ := h2.exists_isomorphic_slide_of_isStraight hs
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have e1 : Q₁.strand r 0 = D.strand r 0 :=
    (Q₁.strand_eq r 0 h0).trans (congrArg (D.strand r) (Q₁.φ_zero r))
  have e2 : Q₂.strand r 0 = Q₁.strand r 0 :=
    (Q₂.strand_eq r 0 h0).trans (congrArg (Q₁.strand r) (Q₂.φ_zero r))
  have e0 : Q₂.diagram.strand r 0 = D.strand r 0 := e2.trans e1
  refine ⟨W, E, hE, fun t => by rw [hpos t, e0], hfr, hiso.trans _ _ _ ?_⟩
  exact Relation.EqvGen.rel _ _
    (Diagram.isotopic_of_figure_eq (Q₂.figure_diagram.trans Q₁.figure_diagram).symm)

end Diagram.IsPlanarStrand

end RibbonGraphB

end
