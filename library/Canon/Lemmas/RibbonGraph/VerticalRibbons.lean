/-
The diagrams of vertical ribbons are those whose ribbons are fixed in position and framing.
-/
import Canon.RibbonGraph.Stack
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Diagrams of vertical ribbons

The identity of an object of the category of ribbon diagrams is the diagram of one ribbon for each
point, fixed in its position in the square and in its framing.  The condition
`RibbonGraphB.Diagram.IsVertical`, which compares figures, says just this.

## Main results

* `RibbonGraphB.Diagram.isVertical_iff_fixed`: a diagram consists of vertical ribbons exactly if it
  has no coupons and its ribbons are fixed in position and framing.
-/

open CategoryTheory MonoidalCategory Set
open scoped Topology ContDiff

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A : Boundary C} {E : Diagram A A} {r : Fin E.graph.ribbons}

/-- A ribbon that is fixed in the coordinates of the square moves vertically at all times. -/
private theorem deriv_strand {p : ℝ × ℝ}
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).1 = p.1 ∧ (E.strand r s).2.1 = p.2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (E.strand r) s = (0, 0, deriv (fun t => (E.strand r t).2.2) s) ∧
      deriv (fun t => (E.strand r t).2.2) s ≠ 0 := by
  have hd : HasDerivAt (E.strand r) (deriv (E.strand r) s) s :=
    ((E.strand_contDiff r).differentiable (by simp) s).hasDerivAt
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s := uniqueDiffOn_Icc zero_lt_one s hs
  have h1 : HasDerivAt (fun t => (E.strand r t).1) (deriv (E.strand r) s).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hd
  have h2 : HasDerivAt (fun t => (E.strand r t).2.1) (deriv (E.strand r) s).2.1 s :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hd
  have h3 : HasDerivAt (fun t => (E.strand r t).2.2) (deriv (E.strand r) s).2.2 s :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hd
  have h1' : (deriv (E.strand r) s).1 = 0 := hu.eq_deriv _ h1.hasDerivWithinAt
    ((hasDerivWithinAt_const s (Icc (0 : ℝ) 1) p.1).congr (fun t ht => (hp t ht).1) (hp s hs).1)
  have h2' : (deriv (E.strand r) s).2.1 = 0 := hu.eq_deriv _ h2.hasDerivWithinAt
    ((hasDerivWithinAt_const s (Icc (0 : ℝ) 1) p.2).congr (fun t ht => (hp t ht).2) (hp s hs).2)
  have he : deriv (E.strand r) s = (0, 0, deriv (fun t => (E.strand r t).2.2) s) := by
    rw [h3.deriv]
    exact Prod.ext h1' (Prod.ext h2' rfl)
  refine ⟨he, fun h0 => ?_⟩
  have hi := (E.framing_independent r s hs).ne_zero 0
  simp only [Matrix.cons_val_zero] at hi
  exact hi (by rw [he, h0]; rfl)

/-- A ribbon that is fixed in the coordinates of the square runs once through all heights, upwards
or downwards, over a point of the boundary. -/
private theorem height_fixed (hE : E.graph.coupons = 0) {p : ℝ × ℝ}
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).1 = p.1 ∧ (E.strand r s).2.1 = p.2) :
    ∃ (up : Bool) (a : A.pts), p = a.1.1 ∧ E.colouring.ribbon r = a.1.2.2.1 ∧
      a.1.2.2.2 = (E.graph.dir r == up) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < outward up * deriv (fun t => (E.strand r t).2.2) s) ∧
      (fun t => (E.strand r t).2.2) '' Icc 0 1 = Icc 0 1 := by
  set h : ℝ → ℝ := fun t => (E.strand r t).2.2 with hh
  have hc : ContDiff ℝ ∞ h := contDiff_snd.comp (contDiff_snd.comp (E.strand_contDiff r))
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : deriv h s ≠ 0 := (deriv_strand hp hs).2
  -- it is no annulus
  have hann : E.graph.annular r = false := by
    by_contra ha
    rw [Bool.not_eq_false] at ha
    have h01 : h 0 = h 1 := by
      have := (E.annular_periodic r ha).1 0
      rw [zero_add] at this
      simp only [hh, this]
    obtain ⟨c, hc1, hc2⟩ := exists_deriv_eq_zero zero_lt_one hc.continuous.continuousOn h01
    exact hd c ⟨hc1.1.le, hc1.2.le⟩ hc2
  -- its ends are points of the boundary
  have hend (e : Bool) := E.free_end (r, e) ⟨hann, fun c => (Fin.cast hE c).elim0⟩
  obtain ⟨t₀, a₀, ha₀, hcol, hdir, hv₀, -, -⟩ := hend false
  obtain ⟨t₁, a₁, ha₁, -, -, hv₁, -, -⟩ := hend true
  have h0 : h 0 = level t₀ := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hv₀
  have h1 : h 1 = level t₁ := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hv₁
  have hA (t : Bool) : (if t then A else A) = A := by cases t <;> rfl
  rw [hA] at ha₀ ha₁
  have hp₀ : p = a₀.1 := by
    have := hp 0 ⟨le_rfl, zero_le_one⟩
    refine Prod.ext ?_ ?_
    · rw [← this.1]; exact congrArg Prod.fst hv₀
    · rw [← this.2]; exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hv₀
  have hmem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt h (deriv h s) (Icc 0 1) s :=
    (hc.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
  have hmo : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hml : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain hn | hn := hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc (0 : ℝ) 1)
    (fun s hs => hmem hs) hd
  · have hm : StrictAntiOn h (Icc 0 1) := strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      hc.continuous.continuousOn fun s hs => hn s (interior_subset hs)
    have hlt := hm hmo hml zero_lt_one
    rw [h0, h1] at hlt
    have ht : t₀ = true ∧ t₁ = false := by
      revert hlt
      cases t₀ <;> cases t₁ <;> simp [level]
    obtain ⟨rfl, rfl⟩ := ht
    refine ⟨false, ⟨a₀, ha₀⟩, hp₀, hcol, ?_, fun s hs => ?_, ?_⟩
    · rw [hdir]
      cases hr : E.graph.dir r <;> simp [RibbonGraphB.upward, hr]
    · have := hn s hs
      simp only [outward, Bool.false_eq_true, if_false]
      linarith
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨s, hs, rfl⟩
        have e1 := hm.antitoneOn hmo hs hs.1
        have e2 := hm.antitoneOn hs hml hs.2
        rw [h0] at e1
        rw [h1] at e2
        exact ⟨by simpa [level] using e2, by simpa [level] using e1⟩
      · have := intermediate_value_Icc' zero_le_one hc.continuous.continuousOn
        rwa [h0, h1] at this
  · have hm : StrictMonoOn h (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      hc.continuous.continuousOn fun s hs => hn s (interior_subset hs)
    have hlt := hm hmo hml zero_lt_one
    rw [h0, h1] at hlt
    have ht : t₀ = false ∧ t₁ = true := by
      revert hlt
      cases t₀ <;> cases t₁ <;> simp [level]
    obtain ⟨rfl, rfl⟩ := ht
    refine ⟨true, ⟨a₀, ha₀⟩, hp₀, hcol, ?_, fun s hs => ?_, ?_⟩
    · rw [hdir]
      cases hr : E.graph.dir r <;> simp [RibbonGraphB.upward, hr]
    · have := hn s hs
      simp only [outward, if_true]
      linarith
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨s, hs, rfl⟩
        have e1 := hm.monotoneOn hmo hs hs.1
        have e2 := hm.monotoneOn hs hml hs.2
        rw [h0] at e1
        rw [h1] at e2
        exact ⟨by simpa [level] using e1, by simpa [level] using e2⟩
      · have := intermediate_value_Icc zero_le_one hc.continuous.continuousOn
        rwa [h0, h1] at this

/-- A diagram `E` from a boundary `A` to itself consists of vertical ribbons
(`RibbonGraphB.Diagram.IsVertical`) **exactly if** it has no coupons and consists of one ribbon for
each point of `A`, which is fixed in the coordinates of the square and in its framing: at every
parameter `s` the ribbon lies over the position of its point, and the part of its framing vector in
the square is a positive multiple of the framing of the point.  The colour and the direction of the
ribbon are those of the point in any diagram. -/
theorem isVertical_iff_fixed (E : Diagram A A) : E.IsVertical ↔
    E.graph.coupons = 0 ∧ ∃ e : Fin E.graph.ribbons ≃ A.pts, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      ((E.strand r s).1, (E.strand r s).2.1) = (e r).1.1 ∧
        ∃ b > (0 : ℝ), ((E.framing r s).1, (E.framing r s).2.1) = b • (e r).1.2.1 := by
  constructor
  · intro h
    have hE : E.graph.coupons = 0 := by
      have h2 : range (fun c => (unitSquare.domRestrict (E.plaque c),
          Arrow.mk (E.colouring.coupon c))) = ∅ := congrArg Prod.snd h
      rw [range_eq_empty_iff] at h2
      by_contra h0
      exact h2.false ⟨0, Nat.pos_of_ne_zero h0⟩
    have h1 : E.strandFigure = A.cylinder.1 := congrArg Prod.fst h
    have hpt (r) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ∃ a ∈ A.pts, (E.strand r s).1 = a.1.1 ∧
        (E.strand r s).2.1 = a.1.2 ∧ ∃ b > (0 : ℝ),
          ((E.framing r s).1, (E.framing r s).2.1) = b • a.2.1 := by
      have hz : (E.strand r s, ((1 : ℝ) * outward (E.graph.dir r)) • deriv (E.strand r) s,
          (1 : ℝ) • E.framing r s + (0 : ℝ) • deriv (E.strand r) s, E.colouring.ribbon r) ∈
          E.strandFigure := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
      rw [h1] at hz
      obtain ⟨a, ha, t, -, x, -, y, hy, w, hz⟩ := hz
      have e1 := congrArg Prod.fst hz
      have e2 := congrArg (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => z.2.2.1) hz
      simp only [one_smul, zero_smul, add_zero] at e1 e2
      refine ⟨a, ha, by rw [e1], by rw [e1], y, hy, ?_⟩
      rw [e2]
      rfl
    have hfix (r) : ∃ a ∈ A.pts, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).1 = a.1.1 ∧
        (E.strand r s).2.1 = a.1.2 := by
      have hT : (Prod.fst '' A.pts).Finite := A.finite.image _
      have hc : Continuous fun s => ((E.strand r s).1, (E.strand r s).2.1) := by
        have := (E.strand_contDiff r).continuous
        fun_prop
      obtain ⟨a₀, ha₀, -⟩ := hpt r 0 ⟨le_rfl, zero_le_one⟩
      obtain ⟨p, ⟨a, ha, rfl⟩, hp⟩ := isPreconnected_Icc.eqOn_const_of_mapsTo
        (T := Prod.fst '' A.pts) hT.isDiscrete hc.continuousOn (fun s hs => by
          obtain ⟨a, ha, e1, e2, -⟩ := hpt r s hs
          exact ⟨a, ha, Prod.ext e1.symm e2.symm⟩) ⟨_, a₀, ha₀, rfl⟩
      exact ⟨a, ha, fun s hs => ⟨congrArg Prod.fst (hp hs), congrArg Prod.snd (hp hs)⟩⟩
    choose f hf hfs using hfix
    have hinj : Function.Injective fun r => (⟨f r, hf r⟩ : A.pts) := by
      intro r r' hr
      have hr' : f r = f r' := congrArg Subtype.val hr
      obtain ⟨-, -, -, -, -, -, i1⟩ := height_fixed hE (hfs r)
      obtain ⟨-, -, -, -, -, -, i2⟩ := height_fixed hE (hfs r')
      have hm : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      obtain ⟨s, hs, e⟩ := i1.symm ▸ hm
      obtain ⟨s', hs', e'⟩ := i2.symm ▸ hm
      refine (E.strand_injective r r' s s' hs hs' (Prod.ext ?_ (Prod.ext ?_ (e.trans e'.symm)))).1
      · rw [(hfs r s hs).1, (hfs r' s' hs').1, hr']
      · rw [(hfs r s hs).2, (hfs r' s' hs').2, hr']
    have hsur : Function.Surjective fun r => (⟨f r, hf r⟩ : A.pts) := by
      rintro ⟨a, ha⟩
      obtain ⟨⟨r, e⟩, -, he⟩ := E.boundary_covered false a ha
      refine ⟨r, Subtype.ext (A.position_injective _ (hf r) _ ha (Prod.ext ?_ ?_))⟩
      · rw [← (hfs r (level e) (by cases e <;> simp [level])).1, he]
      · rw [← (hfs r (level e) (by cases e <;> simp [level])).2, he]
    refine ⟨hE, Equiv.ofBijective _ ⟨hinj, hsur⟩, fun r s hs => ⟨Prod.ext (hfs r s hs).1
      (hfs r s hs).2, ?_⟩⟩
    obtain ⟨a, ha, e1, e2, b, hb, h3⟩ := hpt r s hs
    have : a = f r := A.position_injective _ ha _ (hf r) (Prod.ext (e1.symm.trans (hfs r s hs).1)
      (e2.symm.trans (hfs r s hs).2))
    subst this
    exact ⟨b, hb, h3⟩
  · rintro ⟨hE, e, he⟩
    have hfs (r) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (E.strand r s).1 = (e r).1.1.1 ∧
        (E.strand r s).2.1 = (e r).1.1.2 :=
      ⟨congrArg Prod.fst (he r s hs).1, congrArg Prod.snd (he r s hs).1⟩
    have hin (r) : ∃ up : Bool, E.colouring.ribbon r = (e r).1.2.2.1 ∧
        (e r).1.2.2.2 = (E.graph.dir r == up) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, 0 < outward up * deriv (fun t => (E.strand r t).2.2) s) ∧
        (fun t => (E.strand r t).2.2) '' Icc 0 1 = Icc 0 1 := by
      obtain ⟨up, a, h1, h2, h3, h4, h5⟩ := height_fixed hE (hfs r)
      have : a = e r := Subtype.ext (A.position_injective _ a.2 _ (e r).2 h1.symm)
      subst this
      exact ⟨up, h2, h3, h4, h5⟩
    refine Prod.ext ?_ ?_
    · ext z
      constructor
      · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
        obtain ⟨up, h2, h3, h4, h5⟩ := hin r
        obtain ⟨-, y, hy, h6⟩ := he r s hs
        refine ⟨(e r).1, (e r).2, (E.strand r s).2.2, h5 ▸ ⟨s, hs, rfl⟩,
          a * (outward up * deriv (fun t => (E.strand r t).2.2) s), mul_pos ha (h4 s hs), b * y,
          mul_pos hb hy, b * (E.framing r s).2.2 + c * deriv (fun t => (E.strand r t).2.2) s, ?_⟩
        have e1 := congrArg Prod.fst h6
        have e2 := congrArg Prod.snd h6
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
        refine Prod.ext (Prod.ext (hfs r s hs).1 (Prod.ext (hfs r s hs).2 rfl)) (Prod.ext ?_
          (Prod.ext ?_ h2))
        · dsimp only
          rw [(deriv_strand (hfs r) hs).1, h3]
          refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
          cases E.graph.dir r <;> cases up <;> simp [outward]
        · dsimp only
          rw [(deriv_strand (hfs r) hs).1]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp [e1, mul_assoc]
          · simp [e2, mul_assoc]
          · simp
      · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
        obtain ⟨r, hr⟩ := e.surjective ⟨a, ha⟩
        obtain rfl : (e r).1 = a := congrArg Subtype.val hr
        obtain ⟨up, h2, h3, h4, h5⟩ := hin r
        obtain ⟨s, hs, rfl⟩ := h5.symm ▸ ht
        obtain ⟨-, b, hb, h6⟩ := he r s hs
        set h' := deriv (fun t => (E.strand r t).2.2) s with hh'
        have hpos := h4 s hs
        have hne : h' ≠ 0 := (deriv_strand (hfs r) hs).2
        refine ⟨r, s, hs, x / (outward up * h'), div_pos hx hpos, y / b, div_pos hy hb,
          (w - y / b * (E.framing r s).2.2) / h', ?_⟩
        have e1 := congrArg Prod.fst h6
        have e2 := congrArg Prod.snd h6
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
        refine Prod.ext (Prod.ext (hfs r s hs).1.symm (Prod.ext (hfs r s hs).2.symm rfl))
          (Prod.ext ?_ (Prod.ext ?_ h2.symm))
        · dsimp only
          rw [(deriv_strand (hfs r) hs).1, ← hh', h3]
          refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
          cases E.graph.dir r <;> cases up <;> simp [outward] <;> field_simp
        · dsimp only
          rw [(deriv_strand (hfs r) hs).1, ← hh']
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero, e1]
            field_simp
          · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
              mul_zero, add_zero, e2]
            field_simp
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            field_simp
            ring
    · change range (fun c => (unitSquare.domRestrict (E.plaque c),
        Arrow.mk (E.colouring.coupon c))) = ∅
      exact range_eq_empty_iff.2 ⟨fun c => (Fin.cast hE c).elim0⟩

end Diagram

end RibbonGraphB
