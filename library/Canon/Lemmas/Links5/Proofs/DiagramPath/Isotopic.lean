import Canon.Lemmas.Links5.Proofs.DiagramPath.Interpolation

/-!
# Paths of diagrams are isotopies

A continuous path of ribbon diagrams over the plane, seen in space, joins isotopic diagrams, so that
two diagrams are isotopic if and only if a path leads from one to the other.

## Main statements

* `Links5.DiagramPath.exists_endsAt_iff`
-/

noncomputable section

open CategoryTheory Set Filter Topology Function
open scoped Manifold ContDiff

namespace Links5.DiagramPath

universe u v

open Canon Canon.Skein Canon.Skein.RibbonLevel

variable {V : Type u} {X Y : SkeinObject V (𝓡 2) Plane} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] {T U : SkeinDiagram X Y} (P : Canon.Skein.RibbonLevel.DiagramPath T)

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Interpolations of two arcs that are vertical at a face are vertical there. -/
theorem IsUprightAt.interpolate {e e' f : ℝ → Point × Point} {v v' : ℝ → Point} {b : Fin 2}
    {y : Fin X.size ⊕ Fin Y.size} (h : IsUprightAt e v b y) (h' : IsUprightAt e' v' b y)
    (hd : HasDerivWithinAt (fun u => (e u).1) (v ((b : ℕ) : ℝ)) (Icc 0 1) ((b : ℕ) : ℝ))
    (hd' : HasDerivWithinAt (fun u => (e' u).1) (v' ((b : ℕ) : ℝ)) (Icc 0 1) ((b : ℕ) : ℝ))
    {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (hf : ∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ), f t = (1 - l) • e t + l • e' t) :
    IsUprightAt f (derivWithin (fun u => (f u).1) (Icc 0 1)) b y where
  apply_end := by
    rw [hf.self_of_nhdsWithin (arcEnd_mem_Icc b), h.apply_end, h'.apply_end]
    module
  vertical := by
    filter_upwards [hf, h.vertical, h'.vertical] with t ht ⟨g, hg⟩ ⟨g', hg'⟩
    refine ⟨(1 - l) * g + l * g', ?_⟩
    rw [ht, hg, hg']
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst]
      module
    · simp only [Prod.snd_add, Prod.smul_snd]
      module
  leaves := by
    have h1 := ((hd.const_smul (1 - l)).add (hd'.const_smul l)).congr_of_eventuallyEq
      (hf.mono fun t ht => congrArg Prod.fst ht)
      (congrArg Prod.fst (hf.self_of_nhdsWithin (arcEnd_mem_Icc b)))
    rw [h1.derivWithin (uniqueDiffOn_Icc one_pos _ (arcEnd_mem_Icc b))]
    have := convex_Ioi (0 : ℝ) h.leaves h'.leaves (sub_nonneg.2 hl.2) hl.1 (sub_add_cancel _ _)
    simp only [mem_Ioi, smul_eq_mul] at this
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith

section Smooth

variable {loop : Fin T.graph.numLoops → ℝ → Point × Point}
  {edge : Fin T.graph.numEdges → ℝ → Point × Point}
  {square : Fin T.graph.numCoupons → ℝ × ℝ → Point}

/-- The curves of a diagram seen in space are smooth, and so are its squares up to their values
outside of the unit square. -/
theorem smooth_of_fits (h : Fits T U loop edge square) :
    (∀ i, ContDiff ℝ ∞ (loop i)) ∧ (∀ i, ContDiffOn ℝ ∞ (edge i) (Icc 0 1)) ∧
      ∃ K : Fin T.graph.numCoupons → ℝ × ℝ → Point, (∀ c, ContDiff ℝ ∞ (K c)) ∧
        ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, K c q = square c q := by
  obtain ⟨eL, eE, eC, -, -, -, h4, h5, h6⟩ := h
  refine ⟨fun i => ?_, fun i => ?_, fun c => (cubeTangle U).coupon (eC c),
    fun c => contMDiff_iff_contDiff.1 ((cubeTangle U).smooth_coupon (eC c)), h6⟩
  · rw [← funext (h4 i)]
    exact contDiffOn_univ.1 (contDiffOn_of_framed
      ((cubeTangle U).isFramedLinkBand.smooth (eL i)).contMDiffOn)
  · exact (contDiffOn_of_framed (e := fun t => spaceData ((cubeTangle U).edge (eE i) t))
      ((cubeTangle U).smooth_edge (eE i))).congr fun t ht => (h5 i t ht).symm

end Smooth

section Blend

variable (s₀ s : ℝ)

/-- The arcs of the blends with their framings. -/
def blendedEdge (i : Fin T.graph.numEdges) (l t : ℝ) : Point × Point :=
  (1 - l) • (P.edge i).curve s₀ t + l • (P.edge i).curve s t - (l * (1 - l)) • ∑ b,
    (ramp b t • endTwist P s₀ (0, 1) (pathFamily P).velocity (.inr i) b s,
      cut b t • endTwist P s₀ (1, 0) (pathFamily P).framing (.inr i) b s)

/-- The arcs of the blends on the unit interval. -/
theorem blendedEdge_eq (i : Fin T.graph.numEdges) (l : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    blendedEdge P s₀ s i l t =
      ((blended P s₀).curve (.inr i) (s, l) t, (blended P s₀).framing (.inr i) (s, l) t) := by
  simp only [blended, Family.blend, curve_inr P i _ ht, framing_inr P i _ ht, blendedEdge]
  refine Prod.ext ?_ ?_
  · simp
  · simp

/-- The blends of arcs are smooth. -/
theorem contDiffOn_blendedEdge (i : Fin T.graph.numEdges) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => blendedEdge P s₀ s i (g z.1) z.2) (univ ×ˢ Icc 0 1) := by
  obtain ⟨U, hU⟩ := P.isDiagram s₀
  obtain ⟨U', hU'⟩ := P.isDiagram s
  have h : ∀ {e : ℝ → Point × Point}, ContDiffOn ℝ ∞ e (Icc 0 1) →
      ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => e z.2) (univ ×ˢ Icc 0 1) := fun he =>
    he.comp contDiff_snd.contDiffOn fun z hz => hz.2
  have hg' : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => g z.1) (univ ×ˢ Icc 0 1) :=
    (hg.comp contDiff_fst).contDiffOn
  exact (((contDiffOn_const.sub hg').smul (h ((smooth_of_fits hU).2.1 i))).add
    (hg'.smul (h ((smooth_of_fits hU').2.1 i)))).sub ((hg'.mul (contDiffOn_const.sub hg')).smul
      (ContDiffOn.sum fun b _ => h ((((contDiff_ramp b).smul contDiff_const).prodMk
        ((contDiff_cut b).smul contDiff_const)).contDiffOn)))

variable {s₀ s} {K K' : Fin T.graph.numCoupons → ℝ × ℝ → Point}

/-- Embedded blends are ribbon graphs with the stops of the diagram. -/
theorem isMember_blended {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (he : (blended P s₀).IsEmbedded (fun i => i.isLeft = true) (Meets T) (s, l))
    (hh : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (blended P s₀).curve (.inr i) (s, l) t 1 ∈ Ioo (-1 : ℝ) 1)
    (hK : ∀ c, ContDiff ℝ ∞ (K c)) (hK' : ∀ c, ContDiff ℝ ∞ (K' c))
    (eK : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, K c q = P.square c s₀ q)
    (eK' : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, K' c q = P.square c s q) :
    IsMember T (fun i t => (1 - l) • P.loop i s₀ t + l • P.loop i s t)
      (fun i => blendedEdge P s₀ s i l) fun c q => (1 - l) • K c q + l • K' c q := by
  obtain ⟨U, hU⟩ := P.isDiagram s₀
  obtain ⟨U', hU'⟩ := P.isDiagram s
  have hc : ∀ {x y : ℝ}, x ∈ Ioo (-1 : ℝ) 1 → y ∈ Ioo (-1 : ℝ) 1 →
      (1 - l) * x + l * y ∈ Ioo (-1 : ℝ) 1 := fun hx hy =>
    convex_Ioo (-1 : ℝ) 1 hx hy (sub_nonneg.2 hl.2) hl.1 (sub_add_cancel _ _)
  have eC : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      (1 - l) • K c q + l • K' c q = (blended P s₀).square c (s, l) q := fun c q hq => by
    rw [eK c q hq, eK' c q hq]
    rfl
  refine ⟨isValid_of_isEmbedded he ?_ ?_ ?_ ?_ ?_ ?_ eC ?_, fun i t => ?_, fun i t ht => ?_,
    fun c q hq => ?_, fun i b p hp => ?_, fun i b y hy => ?_⟩
  · intro i
    have h1 : ContDiff ℝ ∞ (P.loop i s₀) := (smooth_of_fits hU).1 i
    have h2 : ContDiff ℝ ∞ (P.loop i s) := (smooth_of_fits hU').1 i
    exact (h1.const_smul (1 - l)).add (h2.const_smul l)
  · intro i
    have h1 : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t) := contDiff_const.prodMk contDiff_id
    have h2 := contDiffOn_blendedEdge P s₀ s i (g := fun _ => l) contDiff_const
    generalize blendedEdge P s₀ s i = f at h2 ⊢
    exact h2.comp h1.contDiffOn fun t ht => ⟨trivial, ht⟩
  · exact fun c => ((hK c).const_smul _).add ((hK' c).const_smul _)
  · exact fun i t => by simp only [hU.loop_periodic i t, hU'.loop_periodic i t]
  · exact fun i t => by simp [blended, Family.blend, endTwist, pathFamily, Prod.ext_iff]
  · exact fun i t ht => blendedEdge_eq P s₀ s i l ht
  · exact fun i b p hp => ⟨curve_blended_eq_square P hp _, isAttachedBy_blended P hp hl⟩
  · exact hc (hU.loop_height i t) (hU'.loop_height i t)
  · rw [blendedEdge_eq P s₀ s i l (Ioo_subset_Icc_self ht)]
    exact hh i t ht
  · simp only [eK c q hq, eK' c q hq]
    exact hc (hU.square_height c hq) (hU'.square_height c hq)
  · rw [blendedEdge_eq P s₀ s i l (arcEnd_mem_Icc b),
      eC _ _ ((T.graph.label p.1).portPoint_mem p.2)]
    exact curve_blended_eq_square P hp _
  · have hend : ∀ s, ((P.edge i).curve s ((b : ℕ) : ℝ)).1 = stopPoint T (P.square · s) (.inr y) :=
      fun s => by rw [P.curve_end_eq, hy]
    refine (isUprightAt_of_fits hU (hend s₀) fun t => (P.edge i).hasDerivWithinAt s₀ t).interpolate
      (isUprightAt_of_fits hU' (hend s) fun t => (P.edge i).hasDerivWithinAt s t)
      ((P.edge i).hasDerivWithinAt s₀ _ (arcEnd_mem_Icc b))
      ((P.edge i).hasDerivWithinAt s _ (arcEnd_mem_Icc b)) hl ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_blended_eq P (s₀ := s₀) hy), self_mem_nhdsWithin]
      with t ht htI
    rw [blendedEdge_eq P s₀ s i l htI, (ht _).1, (ht _).2]
    simp only [curve_inr P i _ htI, framing_inr P i _ htI]
    rfl

end Blend

/-- **The stages near a stage are isotopic to it.** -/
theorem eventually_isIsotopic (s₀ : ℝ) : ∀ᶠ s in 𝓝 s₀, ∀ U U' : SkeinDiagram X Y,
    Fits T U (P.loop · s₀) (fun i => (P.edge i).curve s₀) (P.square · s₀) →
    Fits T U' (P.loop · s) (fun i => (P.edge i).curve s) (P.square · s) → U.IsIsotopic U' := by
  filter_upwards [eventually_isEmbedded_blended P s₀,
    eventually_all.2 (eventually_height_blended P s₀)] with s he hh U U' hU hU'
  obtain ⟨hL, -, K, hK, eK⟩ := smooth_of_fits hU
  obtain ⟨hL', -, K', hK', eK'⟩ := smooth_of_fits hU'
  have hg : ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.smoothTransition z.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hg' : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => Real.smoothTransition z.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hm : ∀ τ : ℝ, IsMember T
      (fun i t => (1 - Real.smoothTransition τ) • P.loop i s₀ t +
        Real.smoothTransition τ • P.loop i s t)
      (fun i => blendedEdge P s₀ s i (Real.smoothTransition τ))
      fun c q => (1 - Real.smoothTransition τ) • K c q + Real.smoothTransition τ • K' c q :=
    fun τ =>
      have hl := ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
      isMember_blended P hl (he _ hl) (fun i => hh i _ hl) hK hK' eK eK'
  have h := isIsotopic_diagram
    (loop := fun i z => (1 - Real.smoothTransition z.1) • P.loop i s₀ z.2 +
      Real.smoothTransition z.1 • P.loop i s z.2)
    (edge := fun i z => blendedEdge P s₀ s i (Real.smoothTransition z.1) z.2)
    (square := fun c z => (1 - Real.smoothTransition z.1) • K c z.2 +
      Real.smoothTransition z.1 • K' c z.2)
    (fun i => ((contDiff_const.sub hg).smul ((hL i).comp contDiff_snd)).add
      (hg.smul ((hL' i).comp contDiff_snd)))
    (fun i => contDiffOn_blendedEdge P s₀ s i Real.smoothTransition.contDiff)
    (fun c => ((contDiff_const.sub hg').smul ((hK c).comp contDiff_snd)).add
      (hg'.smul ((hK' c).comp contDiff_snd))) hm
  have h0 := isIsotopic_of_fits (hU.congr (fun i t => by simp) (fun i t _ => by simp [blendedEdge])
    fun c q hq => by simp [eK c q hq]) (hm 0)
  have h1 := isIsotopic_of_fits (hU'.congr (fun i t => by simp) (fun i t _ => by simp [blendedEdge])
    fun c q hq => by simp [eK' c q hq]) (hm 1)
  exact .trans _ _ _ (.symm _ _ h0) (.trans _ _ _ h h1)

/-- **The two ends of a path of diagrams are isotopic.** -/
theorem isIsotopic_of_endsAt (h : P.EndsAt U) : T.IsIsotopic U := by
  refine PreconnectedSpace.induction₂' (α := ℝ)
    (fun s s' => ∀ U U' : SkeinDiagram X Y,
      Fits T U (P.loop · s) (fun i => (P.edge i).curve s) (P.square · s) →
      Fits T U' (P.loop · s') (fun i => (P.edge i).curve s') (P.square · s') → U.IsIsotopic U')
    (fun s => ?_) ⟨fun s₁ s₂ s₃ h₁ h₂ U U' hU hU' => ?_⟩ 0 1 T U
    (fits_self.congr (fun i t => (P.loop_zero i t).symm)
      (fun i t ht => (P.edge_zero i t ht).symm) fun c q hq => (P.square_zero c q hq).symm) h
  · exact (eventually_isIsotopic P s).mono fun s' h =>
      ⟨h, fun U U' hU hU' => .symm _ _ (h U' U hU' hU)⟩
  · obtain ⟨W, hW⟩ := P.isDiagram s₂
    exact .trans _ _ _ (h₁ U W hU hW) (h₂ W U' hW hU')

/-- **Diagrams are isotopic if and only if a path leads from one to the other.** -/
theorem exists_endsAt_iff : (∃ P : Canon.Skein.RibbonLevel.DiagramPath T, P.EndsAt U) ↔
    T.IsIsotopic U :=
  ⟨fun ⟨P, h⟩ => isIsotopic_of_endsAt P h, exists_diagramPath⟩

end Links5.DiagramPath
