/-
Cutting a ribbon of a smooth family of diagrams along sheared squares, and the constancy along
families of invariants that survive the erasure of a mark.
-/
import Canon.Lemmas.Analysis.ImmersionOpen
import Canon.Lemmas.RibbonGraph.EvalLaws.CutFamily
import Canon.Lemmas.RibbonGraph.EvalLaws.IsotopyChain
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponExists

/-!
# Sheared cuts of a smooth family, and invariance along families

Every ribbon of a smooth family of diagrams can be cut, near every time, by a smooth family of
cuts: the sheared squares of the curve of the ribbon at the parameter `1 / 2`, with one vector,
one sign and the same sizes at all times near the given one. The squares are small, so that
they stay away from the coupons, from the other ribbons and from the rest of the ribbon, and
the arc of each cut is a chord of its square.

Hence a function of ribbon diagrams that is constant along the smooth families without annuli, and
does not change when a mark is erased, is constant along every smooth family: cut the annuli one
after the other.

## Main statements

* `RibbonGraphB.Diagram.Family.exists_cuts`: a smooth family of cuts of a ribbon near a time,
  whose arcs are chords.
* `RibbonGraphB.Diagram.Family.apply_eq_of_isErasure`: constancy along all families.
-/

open CategoryTheory MonoidalCategory Set Filter Function
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- A cut of a diagram is determined by its data. -/
theorem Cut.eq_of_data_eq {D : Diagram A B} {x x' : D.Cut} (hr : x.r = x'.r)
    (hlo : x.lo = x'.lo) (hhi : x.hi = x'.hi) (hup : x.up = x'.up)
    (hsq : x.square = x'.square) (hxin : x.xin = x'.xin) (hxout : x.xout = x'.xout) :
    x = x' := by
  cases x
  cases x'
  simp only at hr hlo hhi hup hsq hxin hxout
  subst hr hlo hhi hup hsq hxin hxout
  rfl

namespace Family

variable {I : Set ℝ}

/-- **Sheared cuts of a smooth family.** Every ribbon of a smooth family of diagrams over an
open set of times has, on an interval around every time, a smooth family of cuts whose arcs are
chords of their squares. -/
theorem exists_cuts (F : Family A B I) (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (r : Fin F.graph.ribbons) :
    ∃ ε > 0, ∃ hε : Ioo (t₀ - ε) (t₀ + ε) ⊆ I, ∃ K : (F.restrict hε).Cuts, K.r = r ∧
      ∀ (t : ℝ) (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)), (K.cutAt t ht).IsChord := by
  have hopen : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hopen' : IsOpen (I ×ˢ (univ : Set (ℝ × ℝ))) := hI.prod isOpen_univ
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hsqc : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have hcubeo : IsOpen openCube :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage
      (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))).inter
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.2))
  obtain ⟨V, hV, ς, hς, ρ, hρ, hρ₀, hU⟩ := exists_shearedSquare_family hI
    (F.strand_contDiffOn r) (F.framing_contDiffOn r).continuousOn ht₀ (1 / 2)
    ((F.diagram t₀ ht₀).framing_independent r (1 / 2) hhalf) (ρ₀ := 1 / 4) (by norm_num)
  set p₀ : ℝ × ℝ × ℝ := F.strand r (t₀, 1 / 2) with hp₀
  -- the parameters of the ribbons away from the window
  set S : Fin F.graph.ribbons → Set ℝ := fun r' =>
    if r' = r then Icc (0 : ℝ) 1 ∩ {s | ρ ≤ |s - 1 / 2|} else Icc (0 : ℝ) 1 with hS
  have hSr : S r = Icc (0 : ℝ) 1 ∩ {s | ρ ≤ |s - 1 / 2|} := if_pos rfl
  have hSne : ∀ r', r' ≠ r → S r' = Icc (0 : ℝ) 1 := fun r' h => if_neg h
  have hScomp : ∀ r', IsCompact (S r') := by
    intro r'
    by_cases hr' : r' = r
    · rw [hr', hSr]
      exact isCompact_Icc.inter_right
        (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
    · rw [hSne r' hr']
      exact isCompact_Icc
  have hSsub : ∀ r', S r' ⊆ Icc (0 : ℝ) 1 := by
    intro r'
    by_cases hr' : r' = r
    · rw [hr', hSr]
      exact inter_subset_left
    · rw [hSne r' hr']
  have hcontS : ∀ (r' : Fin F.graph.ribbons) (s : ℝ),
      ContinuousAt (uncurry fun t s => F.strand r' (t, s)) (t₀, s) := fun r' s =>
    (F.strand_contDiffOn r').continuousOn.continuousAt (hopen.mem_nhds ⟨ht₀, mem_univ _⟩)
  have hcontP : ∀ (c : Fin F.graph.coupons) (q : ℝ × ℝ),
      ContinuousAt (uncurry fun t q => F.plaque c (t, q)) (t₀, q) := fun c q =>
    (F.plaque_contDiffOn c).continuousOn.continuousAt (hopen'.mem_nhds ⟨ht₀, mem_univ _⟩)
  -- at the time `t₀` the point of the ribbon is off the coupons and the rest of the ribbons
  have hcube₀ : p₀ ∈ openCube := by
    refine (F.diagram t₀ ht₀).strand_mem_openCube r (1 / 2) hhalf fun e _ h => ?_
    cases e <;> simp [level] at h
  have hpl₀ : ∀ c, p₀ ∉ (fun q => F.plaque c (t₀, q)) '' unitSquare := by
    rintro c ⟨q, hq, hqp⟩
    obtain ⟨e, top, -, hs, -⟩ := (F.diagram t₀ ht₀).strand_plaque r c (1 / 2) q hhalf hq hqp.symm
    cases e <;> simp [level] at hs
  have hst₀ : ∀ r', p₀ ∉ (fun s => F.strand r' (t₀, s)) '' S r' := by
    rintro r' ⟨s, hs, hsp⟩
    have hinj := (F.diagram t₀ ht₀).strand_injective r' r s (1 / 2) (hSsub r' hs) hhalf hsp
    obtain rfl := hinj.1
    rw [hSr] at hs
    rcases hinj.2 with h | ⟨-, h⟩
    · have h2 : ρ ≤ |s - 1 / 2| := hs.2
      rw [h, sub_self, abs_zero] at h2
      linarith
    · have h2 : |s - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
      linarith
  -- a closed ball around the point that is off them
  obtain ⟨η, hη, hηcube, hηpl, hηst⟩ : ∃ η > 0, Metric.closedBall p₀ η ⊆ openCube ∧
      (∀ c, Disjoint ((fun q => F.plaque c (t₀, q)) '' unitSquare) (Metric.closedBall p₀ η)) ∧
      ∀ r', Disjoint ((fun s => F.strand r' (t₀, s)) '' S r') (Metric.closedBall p₀ η) := by
    have hclP : ∀ c, IsClosed ((fun q => F.plaque c (t₀, q)) '' unitSquare) := fun c =>
      (hsqc.image_of_continuousOn fun q _ =>
        ((hcontP c q).comp (Continuous.prodMk_right t₀).continuousAt).continuousWithinAt).isClosed
    have hclS : ∀ r', IsClosed ((fun s => F.strand r' (t₀, s)) '' S r') := fun r' =>
      ((hScomp r').image_of_continuousOn fun s _ =>
        ((hcontS r' s).comp (Continuous.prodMk_right t₀).continuousAt).continuousWithinAt).isClosed
    have hO : IsOpen (openCube ∩ ((⋃ c, (fun q => F.plaque c (t₀, q)) '' unitSquare) ∪
        ⋃ r', (fun s => F.strand r' (t₀, s)) '' S r')ᶜ) :=
      hcubeo.inter ((isClosed_iUnion_of_finite hclP).union
        (isClosed_iUnion_of_finite hclS)).isOpen_compl
    have hmem : p₀ ∈ openCube ∩ ((⋃ c, (fun q => F.plaque c (t₀, q)) '' unitSquare) ∪
        ⋃ r', (fun s => F.strand r' (t₀, s)) '' S r')ᶜ := by
      refine ⟨hcube₀, ?_⟩
      rintro (h | h)
      · obtain ⟨c, hc⟩ := mem_iUnion.1 h
        exact hpl₀ c hc
      · obtain ⟨r', hr'⟩ := mem_iUnion.1 h
        exact hst₀ r' hr'
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO p₀ hmem
    have hsub : Metric.closedBall p₀ (δ / 2) ⊆ _ :=
      (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
    refine ⟨δ / 2, half_pos hδ, fun p hp => (hsub hp).1, fun c => ?_, fun r' => ?_⟩
    · exact disjoint_left.2 fun p hp hp' => (hsub hp').2 (Or.inl (mem_iUnion.2 ⟨c, hp⟩))
    · exact disjoint_left.2 fun p hp hp' => (hsub hp').2 (Or.inr (mem_iUnion.2 ⟨r', hp⟩))
  -- the coupons and the rest of the ribbons stay off the ball near the time `t₀`
  have hev : ∀ᶠ t in 𝓝 t₀,
      (∀ c, Disjoint ((fun q => F.plaque c (t, q)) '' unitSquare) (Metric.closedBall p₀ η)) ∧
      ∀ r', Disjoint ((fun s => F.strand r' (t, s)) '' S r') (Metric.closedBall p₀ η) := by
    refine (eventually_all.2 fun c => ?_).and (eventually_all.2 fun r' => ?_)
    · exact ImmersionOpen.eventually_disjoint_image (K := fun t q => F.plaque c (t, q))
        hsqc Metric.isClosed_closedBall (fun q _ => hcontP c q) (hηpl c)
    · exact ImmersionOpen.eventually_disjoint_image (K := fun t s => F.strand r' (t, s))
        (hScomp r') Metric.isClosed_closedBall (fun s _ => hcontS r' s) (hηst r')
  obtain ⟨ε₂, hε₂, hε₂'⟩ := Metric.eventually_nhds_iff.1 hev
  -- the sheared squares inside the ball
  obtain ⟨a, b, ha, haρ, hb, ε₁, hε₁, hε₁I, hsq⟩ :=
    hU (Metric.ball p₀ η) Metric.isOpen_ball (Metric.mem_ball_self hη)
  have hεI : Ioo (t₀ - min ε₁ ε₂) (t₀ + min ε₁ ε₂) ⊆ I := fun t ht =>
    hε₁I ⟨by linarith [ht.1, min_le_left ε₁ ε₂], by linarith [ht.2, min_le_left ε₁ ε₂]⟩
  -- the cut at every time
  have hx : ∀ (t : ℝ) (ht : t ∈ Ioo (t₀ - min ε₁ ε₂) (t₀ + min ε₁ ε₂)),
      ∃ x : ((F.restrict hεI).diagram t ht).Cut, x.r = r ∧ x.lo = 1 / 2 - a / 4 ∧
        x.hi = 1 / 2 + a / 4 ∧ x.up = true ∧
        x.square = shearedSquare (fun s => F.strand r (t, s)) V (1 / 2) a b ς ∧
        x.xin = 1 / 2 - ς / 4 ∧ x.xout = 1 / 2 + ς / 4 ∧ x.IsChord := by
    intro t ht
    have ht₁ : t ∈ Ioo (t₀ - ε₁) (t₀ + ε₁) :=
      ⟨by linarith [ht.1, min_le_left ε₁ ε₂], by linarith [ht.2, min_le_left ε₁ ε₂]⟩
    have ht₂ : dist t t₀ < ε₂ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, min_le_right ε₁ ε₂], by linarith [ht.2, min_le_right ε₁ ε₂]⟩
    obtain ⟨hmemU, hinj, himm, hiff, hfr, -⟩ := hsq t ht₁
    obtain ⟨hdpl, hdst⟩ := hε₂' ht₂
    have hcl : ∀ q ∈ unitSquare, shearedSquare (fun s => F.strand r (t, s)) V (1 / 2) a b ς q ∈
        Metric.closedBall p₀ η := fun q hq => Metric.ball_subset_closedBall (hmemU q hq)
    refine exists_cut_shearedSquare ((F.restrict hεI).diagram t ht) r hV hς ha haρ hb
      (by linarith) (by linarith) hinj himm hiff hfr (fun q hq => hηcube (hcl q hq))
      (fun q hq c q' hq' h => ?_) fun q hq r' s hs h => ?_
    · have h' : shearedSquare (fun s => F.strand r (t, s)) V (1 / 2) a b ς q =
          F.plaque c (t, q') := h
      have hmem := hcl q hq
      rw [h'] at hmem
      exact disjoint_left.1 (hdpl c) ⟨q', hq', rfl⟩ hmem
    · have h' : F.strand r' (t, s) =
          shearedSquare (fun s => F.strand r (t, s)) V (1 / 2) a b ς q := h
      have hmem := hcl q hq
      rw [← h'] at hmem
      have hns : s ∉ S r' := fun hs' => disjoint_left.1 (hdst r') ⟨s, hs', rfl⟩ hmem
      by_cases hr' : r' = r
      · refine ⟨hr', ?_⟩
        rw [hr', hSr] at hns
        by_contra hcon
        exact hns ⟨hs, (not_le.1 hcon).le⟩
      · rw [hSne r' hr'] at hns
        exact absurd hs hns
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, hεI, ?_⟩
  set K : (F.restrict hεI).Cuts :=
    { r := r
      lo := 1 / 2 - a / 4
      hi := 1 / 2 + a / 4
      up := true
      square := fun z => shearedSquare (fun s => F.strand r (z.1, s)) V (1 / 2) a b ς z.2
      xin := 1 / 2 - ς / 4
      xout := 1 / 2 + ς / 4
      square_contDiffOn :=
        (contDiffOn_shearedSquare_family (F.strand_contDiffOn r) V (1 / 2) a b ς).mono
          (prod_mono hεI subset_rfl)
      exists_cut := fun t ht => by
        obtain ⟨x, h1, h2, h3, h4, h5, h6, h7, -⟩ := hx t ht
        exact ⟨x, h1, h2, h3, h4, h5, h6, h7⟩ } with hK
  refine ⟨K, rfl, fun t ht => ?_⟩
  obtain ⟨x, h1, h2, h3, h4, h5, h6, h7, hch⟩ := hx t ht
  have hxe : K.cutAt t ht = x :=
    Cut.eq_of_data_eq h1.symm h2.symm h3.symm h4.symm h5.symm h6.symm h7.symm
  rw [hxe]
  exact hch

/-- **Constancy along families, from the erasure of marks.** An invariant that takes the same
value on a diagram with a mark and on the diagram with that mark erased, and is constant along
the families without annuli over open intervals, is constant along all families over open
intervals. -/
theorem apply_eq_of_isErasure {X : Type*} (ev : Diagram A B → X)
    (hfree : ∀ (I : Set ℝ) (F : Family A B I), IsOpen I → I.OrdConnected →
      (∀ r, F.graph.annular r = false) →
        ∀ (t t' : ℝ) (ht : t ∈ I) (ht' : t' ∈ I), ev (F.diagram t ht) = ev (F.diagram t' ht'))
    (herase : ∀ (W Y : Diagram A B) (c : Fin W.graph.coupons) (x₀ x₁ : ℝ),
      W.IsErasure c x₀ x₁ Y → ev W = ev Y)
    {I : Set ℝ} (F : Family A B I) (hI : IsOpen I) (hc : I.OrdConnected) {t t' : ℝ} (ht : t ∈ I)
    (ht' : t' ∈ I) : ev (F.diagram t ht) = ev (F.diagram t' ht') := by
  refine Family.apply_eq_of_forall_cut ev hfree (fun I F hI t₀ ht₀ hpos => ?_) F hI hc ht ht'
  obtain ⟨⟨r, hr⟩⟩ : Nonempty {r : Fin F.graph.ribbons // F.graph.annular r = true} :=
    Fintype.card_pos_iff.1 hpos
  obtain ⟨ε, hε, hεI, K, hKr, hchord⟩ := F.exists_cuts hI ht₀ r
  have ht₀' : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  refine ⟨ε, hε, hεI, K.family ht₀', K.numCircles_family_lt ht₀' (hKr ▸ hr), fun t ht => ?_⟩
  obtain ⟨c, x₀, x₁, h⟩ := K.exists_isErasure ht₀' t ht (hchord t ht)
  rw [herase _ _ c x₀ x₁ h, F.restrict_diagram]

end Family

end Diagram

end RibbonGraphB
