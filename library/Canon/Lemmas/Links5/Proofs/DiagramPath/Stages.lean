import Canon.Lemmas.Links5.Proofs.DiagramPath.Valid

/-!
# The stages of a path of diagrams

The circles, arcs and squares of a path of ribbon diagrams over the plane, seen in space, are a
family of framed curves and squares that is embedded at each time.

## Main definitions

* `Links5.DiagramPath.pathFamily`: the circles, the arcs continued by straight lines, the squares.

## Main statements

* `Links5.DiagramPath.isEmbedded_pathFamily`
* `Links5.DiagramPath.isAttachedBy`
-/

noncomputable section

open CategoryTheory Set Filter Topology Function
open scoped Manifold ContDiff

namespace Links5.DiagramPath

universe u v

open Canon Canon.Skein Canon.Skein.RibbonLevel

variable {V : Type u} {X Y : SkeinObject V (𝓡 2) Plane} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] {T U : SkeinDiagram X Y} (P : Canon.Skein.RibbonLevel.DiagramPath T)

/-- Families over the unit interval are continued continuously. -/
theorem continuous_edge {E : Type*} [TopologicalSpace E] {f : ℝ → ℝ → E}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 1)) :
    Continuous fun z : ℝ × ℝ => f z.1 (clamp z.2) :=
  hf.comp_continuous (continuous_fst.prodMk (continuous_clamp.comp continuous_snd))
    fun z => ⟨trivial, clamp_mem z.2⟩

/-- The circles, the arcs continued by straight lines, and the squares of a path of diagrams. -/
def pathFamily :
    Family ℝ (Fin T.graph.numLoops ⊕ Fin T.graph.numEdges) (Fin T.graph.numCoupons) Point where
  curve := Sum.elim (fun i s t => (P.loop i s t).1) fun i s t =>
    ((P.edge i).curve s (clamp t)).1 + (t - clamp t) • (P.edge i).velocity s (clamp t)
  velocity := Sum.elim P.loopVelocity fun i s t => (P.edge i).velocity s (clamp t)
  framing := Sum.elim (fun i s t => (P.loop i s t).2) fun i s t => ((P.edge i).curve s (clamp t)).2
  square := P.square
  squareDeriv := P.squareDeriv
  hasDerivAt_curve := by
    rintro (i | i) s t
    · exact P.hasDerivAt_loop i s t
    · exact hasDerivAt_continued ((P.edge i).hasDerivWithinAt s) t
  hasFDerivAt_square := P.hasFDerivAt_square
  continuous_curve := by
    rintro (i | i)
    · exact (P.continuous_loop i).fst
    · exact (continuous_edge (P.edge i).continuous_curve).fst.add
        ((continuous_snd.sub (continuous_clamp.comp continuous_snd)).smul
          (continuous_edge (P.edge i).continuous_velocity))
  continuous_velocity := by
    rintro (i | i)
    · exact P.continuous_loopVelocity i
    · exact continuous_edge (P.edge i).continuous_velocity
  continuous_framing := by
    rintro (i | i)
    · exact (P.continuous_loop i).snd
    · exact (continuous_edge (P.edge i).continuous_curve).snd
  continuous_square := P.continuous_square
  continuous_squareDeriv := P.continuous_squareDeriv

/-- On the unit interval the continued arcs are the given ones. -/
theorem curve_inr (i : Fin T.graph.numEdges) (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (pathFamily P).curve (.inr i) s t = ((P.edge i).curve s t).1 := by
  show ((P.edge i).curve s (clamp t)).1 + (t - clamp t) • (P.edge i).velocity s (clamp t) = _
  rw [clamp_of_mem ht, sub_self, zero_smul, add_zero]

/-- On the unit interval the velocities of the continued arcs are the given ones. -/
theorem velocity_inr (i : Fin T.graph.numEdges) (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (pathFamily P).velocity (.inr i) s t = (P.edge i).velocity s t :=
  congrArg ((P.edge i).velocity s) (clamp_of_mem ht)

/-- On the unit interval the framings of the continued arcs are the given ones. -/
theorem framing_inr (i : Fin T.graph.numEdges) (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (pathFamily P).framing (.inr i) s t = ((P.edge i).curve s t).2 :=
  congrArg (fun u => ((P.edge i).curve s u).2) (clamp_of_mem ht)

/-- Every stage of a path is embedded. -/
theorem isEmbedded_pathFamily (s : ℝ) :
    (pathFamily P).IsEmbedded (fun i => i.isLeft = true) (Meets T) s := by
  obtain ⟨U, hU⟩ := P.isDiagram s
  refine ⟨?_, fun c q hq => hU.injective_squareDeriv hq (P.hasFDerivAt_square c s q), ?_,
    fun c d q hq q' hq' => hU.square_injective hq hq', ?_⟩
  · rintro (i | i) t ht
    · have := hU.independent_loop i t
      rwa [(P.hasDerivAt_loop i s t).deriv] at this
    · have := hU.independent_edge i ht
      rwa [(P.edge i).derivWithin_eq s ht, ← velocity_inr P i s ht, ← framing_inr P i s ht] at this
  · have hred : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ u ∈ Sum.elim (fun _ => Ico (0 : ℝ) 1) (fun _ => Icc (0 : ℝ) 1) i,
          (pathFamily P).curve i s t =
            (Sum.elim (fun i => P.loop i s u) (fun i => (P.edge i).curve s u) i).1 ∧
          (t = u ∨ i.isLeft = true ∧ t = 1 ∧ u = 0) := by
      rintro (i | i) t ht
      · rcases ht.2.eq_or_lt with rfl | h1
        · exact ⟨0, ⟨le_rfl, one_pos⟩, congrArg Prod.fst (by simpa using hU.loop_periodic i 0),
            .inr ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨t, ⟨ht.1, h1⟩, rfl, .inl rfl⟩
      · exact ⟨t, ht, curve_inr P i s ht, .inl rfl⟩
    intro i j t ht t' ht' e
    obtain ⟨u, hu, e1, h1⟩ := hred i t ht
    obtain ⟨u', hu', e2, h2⟩ := hred j t' ht'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj
      (hU.injOn (x₁ := (i, u)) hu (x₂ := (j, u')) hu' (e1.symm.trans (e.trans e2)))
    refine ⟨rfl, ?_⟩
    rcases h1 with rfl | ⟨hi, rfl, rfl⟩ <;> rcases h2 with rfl | ⟨hj, rfl, h2⟩
    · exact .inl rfl
    · exact .inr ⟨hj, by simp [h2]⟩
    · exact .inr ⟨hi, by simp⟩
    · exact .inl rfl
  · rintro (i | i) c t ht q hq e
    · exact hU.loop_ne_square i t c hq e
    · rw [curve_inr P i s ht] at e
      have hb : ∀ b : Fin 2, t = ((b : ℕ) : ℝ) → Meets T (.inr i) c t q := fun b hb => by
        subst hb
        rw [P.curve_end_eq s i b] at e
        rcases hs : diagramStop T (i, b) with ⟨d, p⟩ | y <;> rw [hs] at e
        · obtain ⟨rfl, rfl⟩ := hU.square_injective ((T.graph.label d).portPoint_mem p) hq e
          exact ⟨b, p, hs, rfl, rfl⟩
        · have h1 := hU.square_height c hq
          have e' : (objectData (X := X) (Y := Y) y).1 = P.square c s q := e
          rw [← e', objectData_eq] at h1
          rcases y with j | j <;> simp at h1
      rcases ht.1.eq_or_lt with h0 | h0
      · exact hb 0 (by simp [← h0])
      rcases ht.2.eq_or_lt with h1 | h1
      · exact hb 1 (by simp [h1])
      · exact absurd e (hU.edge_ne_square i ⟨h0, h1⟩ c hq)

/-- At its places the arcs of a stage leave at right angles and are framed along the sides. -/
theorem isAttachedBy {i : Fin T.graph.numEdges} {b : Fin 2} {p : Σ c, (T.graph.label c).Port}
    (hp : diagramStop T (i, b) = .inl p) (s : ℝ) :
    IsAttachedBy p.2 (P.squareDeriv p.1 s ((T.graph.label p.1).portPoint p.2))
      ((P.edge i).velocity s ((b : ℕ) : ℝ)) ((P.edge i).curve s ((b : ℕ) : ℝ)).2 := by
  have h := P.leavesAt s i b
  have hd := (diagramStop_spec T (i, b)).2.1
  rw [hp] at h hd
  obtain ⟨k, e, hk, he, hx, hv⟩ := h _ (P.hasFDerivAt_square p.1 s _)
  obtain ⟨c, p⟩ := p
  generalize P.squareDeriv c s ((T.graph.label c).portPoint p) = D at hx hv ⊢
  have hsgn : 0 < (if ((T.graph.label c).portEnd p).2 then (1 : ℝ) else -1) *
      ((if b = 1 then -1 else 1) * if p.isRight then 1 / 2 else -1 / 2) := by
    rcases p with j | j <;>
      simp only [stopArrives, Sum.elim_inl, CouponLabel.arrives, Sum.elim_inr] at hd <;>
      simp only [CouponLabel.portEnd, Sum.elim_inl, Sum.elim_inr] <;>
      fin_cases b <;> simp_all <;> norm_num
  refine ⟨k * ((if b = 1 then -1 else 1) * if p.isRight then 1 / 2 else -1 / 2), e, ?_, ?_, ?_, ?_⟩
  · have := mul_pos hk hsgn
    split_ifs at this ⊢ <;> linarith
  · have := mul_pos (mul_pos hk hsgn) he
    unfold frameSign at this
    split_ifs at this ⊢ <;> nlinarith
  · have h2 : ((if b = 1 then (-1 : ℝ) else 1) * if b = 1 then (-1 : ℝ) else 1) = 1 := by
      split_ifs <;> norm_num
    have := congrArg ((if b = 1 then (-1 : ℝ) else 1) • ·) hv
    simp only [smul_smul, h2, one_smul] at this
    rw [this, ← map_smul, ← map_smul]
    refine congrArg D (Prod.ext (by simp only [Prod.smul_fst, smul_zero]) ?_)
    simp only [Prod.smul_snd, smul_eq_mul]
    ring
  · rw [hx, ← map_smul]
    simp

end Links5.DiagramPath
