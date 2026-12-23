import Canon.Lemmas.Links3.Proofs.Skein.MarkedCores.ArcBands
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.CoreTangle

/-!
# Framed links of a marked surface

A framed link of a marked surface `(F, B)` consists of disjoint framed loops and arcs of the
thickened surface.  The arcs end over marked points, with framing along the boundary there, and each
of them is isotopic, with its ends fixed, to an arc with framing parallel to the surface.  The
official links of `(F, B)`, unions of annuli and rectangles, are the thickenings of these framed
links.

## Main definitions and results

* `Published3.Links.MarkedCores.IsFramedMarkedLink`: framed links of a marked surface.
* `Published3.Links.MarkedCores.IsFramedMarkedLink.exists_isMarkedLinkParam`: every framed link
  which leaves the boundary transversally is the core of a system of bands.
* `Published3.Links.MarkedCores.exists_isFramedMarkedLink`: every system of bands has a framed link
  as its core.
-/

open Set Filter Function Canon Canon.Skein Skein.MarkedBridge
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.MarkedCores

open Published3.Links.Tangles

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The framed points along the core of an annulus. -/
private theorem tangentMap_core (g : ℝ × ℝ → F × ℝ) (t κ : ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℝ) thickeningModel g ⟨(t, 0), ((0 : ℝ), κ)⟩ =
      ⟨g (t, 0), κ • loopAcross g (t, 0)⟩ :=
  _root_.Skein.MarkedBridge.framedPoint_ext rfl ((loop_apply g (t, 0) (0, κ)).trans
    ((congrArg (· + _) (zero_smul ℝ _)).trans (zero_add _)))

/-- The framed points along the core of a rectangle. -/
private theorem tangentMapWithin_core (g : ℝ × ℝ → F × ℝ) (t κ : ℝ) :
    tangentMapWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g Skein.bandRect ⟨(t, 0), ((0 : ℝ), κ)⟩ =
      ⟨g (t, 0), κ • bandAcross g (t, 0)⟩ :=
  _root_.Skein.MarkedBridge.framedPoint_ext rfl ((band_apply g (t, 0) (0, κ)).trans
    ((congrArg (· + _) (zero_smul ℝ _)).trans (zero_add _)))

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The framed loops and arcs form a *framed link of the marked surface* `(F, B)`: they are disjoint
and embedded, the loops in the interior; the arcs end over marked points, with framing along the
boundary there, and they are untwisted. -/
structure IsFramedMarkedLink (B : Set F) {n m : ℕ} (loop : Fin n → ℝ → FramedPoint F)
    (arc : Fin m → ℝ → FramedPoint F) : Prop where
  loops : IsFramedLinkBand loop
  loop_interior : ∀ i t, (𝓡∂ 2).IsInteriorPoint (loop i t).proj.1
  arcs : ∀ j, IsFramedArc (arc j)
  arcs_disjoint : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (arc i s).proj = (arc j t).proj → i = j
  disjoint : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, (loop i s).proj ≠ (arc j t).proj
  end_mem : ∀ j b, (arc j (endTime b)).proj.1 ∈ B
  end_tangent : ∀ j b, (arc j (endTime b)).vector.1 0 = 0 ∧ (arc j (endTime b)).vector.2 = 0
  untwisted : ∀ j, IsUntwistedArc (arc j)

variable {B : Set F} {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- **Framed links of a marked surface have thickenings.** -/
theorem IsFramedMarkedLink.exists_isMarkedLinkParam [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (hB : B.Finite) (h : IsFramedMarkedLink B loop arc)
    (htr : ∀ j b, (arcVelocity (fun u => (arc j u).proj) (endTime b)).1 0 ≠ 0) :
    ∃ (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ),
      Skein.IsMarkedLinkParam (𝓡∂ 2) B c a ∧ IsAlong loop arc c a := by
  have hb : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hbt : ∀ {t : ℝ}, t = 0 ∨ t = 1 → ∃ b, endTime b = t := by
    rintro t (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  -- the annuli
  obtain ⟨c, a₀, hc, hl⟩ := IsFramedTangle.exists_isAlong (X := (∅ : Set F)) (loop := loop)
    (arc := (Fin.elim0 : Fin 0 → ℝ → FramedPoint F))
    { loops := h.loops
      smooth := fun i => i.elim0
      injective := fun i => i.elim0
      disjoint := fun _ j => j.elim0
      loop_interior := h.loop_interior
      arc_interior := fun i => i.elim0
      end_boundary := fun i => i.elim0
      end_mem := fun i => i.elim0
      transverse := fun i => i.elim0
      independent := fun i => i.elim0
      vertical := fun i => i.elim0
      end_height := fun p => p.1.elim0 }
  -- the rectangles
  choose G hG hG0 hGv hGb using fun j => (h.arcs j).exists_germ o (htr j) (h.end_tangent j)
  have hGs : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (G j) Skein.bandRect := fun j =>
    (hG j).mono (prod_mono_right (subset_univ _))
  have hvel : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      bandVel (G j) (t, 0) = arcVelocity (fun u => (arc j u).proj) t := fun j t ht => by
    simpa [levelLine] using (arcVelocity_of_line (hGs j) (e := 0) (fun _ => h0)
      (γ := fun u => (arc j u).proj) (fun u _ => by simpa [levelLine] using (hG0 j u).symm) ht).symm
  have hacr : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, bandAcross (G j) (t, 0) = (arc j t).vector :=
    fun j t ht => by
      have h1 := mfderivWithin_strip_apply (G := G j) ht
        ((hG j _ ⟨ht, mem_univ _⟩).mdifferentiableWithinAt (by simp)) (0, 1)
      rw [zero_smul, one_smul, zero_add, hGv j t ht] at h1
      exact (DFunLike.congr_fun (Skein.KRel.mfderivWithin_bandRect_eq_strip (G j) t) _).trans h1
  have hgerm : IsRectangleGerm G :=
    { smooth := hGs
      boundary := fun j p hp he => by
        obtain ⟨b, hb⟩ := hbt he
        have h1 := (hGb j b p.2).1
        rw [hb] at h1
        exact Skein.TangleStack.mem_boundary_prod_real_iff.2 h1
      independent := fun j t ht => by
        rw [hvel j t ht, hacr j t ht]
        exact (h.arcs j).independent t ht
      interior := fun j t ht => by
        rw [hG0, ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
          (h.arcs j).boundary_iff t (Ioo_subset_Icc_self ht), not_or]
        exact ⟨ht.1.ne', ht.2.ne⟩
      transverse := fun j b => by
        rw [hvel j _ (hb b)]
        exact htr j b
      injective := fun i j s hs t ht e => by
        rw [hG0, hG0] at e
        obtain rfl := h.arcs_disjoint i j s hs t ht e
        exact ⟨rfl, (h.arcs i).injOn hs ht e⟩ }
  have hd : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, c i (s, 0) ≠ G j (t, 0) := fun i j s t ht e => by
    rw [hl.loop_core, hG0] at e
    exact h.disjoint i j s t ht e
  -- near the end of an arc its end is the only marked point
  have hends : ∀ q : Fin m × Bool, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      (G q.1 (endTime q.2, r * s)).1 ∈ B →
        (G q.1 (endTime q.2, r * s)).1 = (arc q.1 (endTime q.2)).proj.1 := fun q => by
    have hcont : Continuous fun s : ℝ => (G q.1 (endTime q.2, s)).1 :=
      continuous_fst.comp ((hG q.1).continuousOn.comp_continuous (by fun_prop)
        fun s => ⟨hb q.2, mem_univ s⟩)
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ),
        (G q.1 (endTime q.2, s)).1 ∈ (B \ {(arc q.1 (endTime q.2)).proj.1})ᶜ :=
      hcont.continuousAt.eventually_mem
        ((hB.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp [hG0]))
    obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 h1
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hε)]
      with r hr hrε s hs hmem
    have hr0 : 0 < r := hr
    by_contra hne
    refine H ?_ ⟨hmem, hne⟩
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hr0]
    exact (mul_le_of_le_one_right hr0.le (abs_le.2 hs)).trans_lt hrε
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ≤ 1 / 2 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr using hr
  obtain ⟨r, ⟨hsys, hend⟩, hr, hr2⟩ :=
    (((hgerm.exists_pos_forall_isBandSystem hc.1.1 hd).and (eventually_all.2 hends)).and
      hsmall).exists
  have happ : ∀ j p, Skein.thinBand r G j p = G j (p.1, r * p.2) := fun j p =>
    Skein.thinBand_apply r G j p.1 p.2
  have hheight : ∀ j, ∀ p ∈ Skein.bandRect, ∀ q ∈ Skein.bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 →
      (Skein.thinBand r G j p).2 = (Skein.thinBand r G j q).2 := fun j p _ q _ hpq he => by
    obtain ⟨b, hb⟩ := hbt he
    rw [happ, happ, ← hpq, ← hb, (hGb j b _).2, (hGb j b _).2]
  have hacr' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      bandAcross (Skein.thinBand r G j) (t, 0) = r • (arc j t).vector := fun j t ht => by
    have h1 := bandAcross_thinArc hr hr2 (e := 0) (by simp) (p := (t, 0)) ⟨ht, h0⟩ (hGs j)
    rw [mul_zero] at h1
    exact h1.trans (by rw [show Skein.widthAffine 0 r (t, 0) = (t, 0) by simp, hacr j t ht])
  refine ⟨Skein.thinBand r c, Skein.thinBand r G, ⟨hsys, hheight, fun j t ht => ?_, fun j => ?_⟩,
    fun i t => ?_, fun j t ht => ?_⟩
  · obtain ⟨b, rfl⟩ := hbt ht
    refine ⟨(endTime b, 0), ⟨⟨hb b, h0⟩, rfl, ?_⟩, ?_⟩
    · rw [happ, mul_zero, hG0]
      exact h.end_mem j b
    · rintro ⟨t, s⟩ ⟨hp, rfl, hs⟩
      rw [happ] at hs
      refine (hsys.2.2.2.1 j j _ hp _ ⟨hb b, h0⟩ ?_).2
      rw [happ, happ]
      refine Prod.ext ?_ ((hGb j b _).2.trans (hGb j b _).2.symm)
      rw [hend (j, b) s hp.2 hs, mul_zero, hG0]
  · refine isUntwistedBand_of_isUntwistedArc o ⟨hsys.2.1 j, hsys.2.2.1 j,
      fun p hp q hq e => (hsys.2.2.2.1 j j p hp q hq e).2, hsys.2.2.2.2.1 j⟩ (hheight j) (e := 0)
      (fun _ => h0) (fun b => ⟨r⁻¹, inv_pos.2 hr, ?_⟩) (h.untwisted j)
    have hlev : levelLine ((0 : Bool → ℝ) false) ((0 : Bool → ℝ) true) (endTime b) = 0 := by
      simp [levelLine]
    rw [framedLine, hlev, hacr' j _ (hb b), happ, mul_zero, hG0]
    exact _root_.Skein.MarkedBridge.framedPoint_ext rfl (inv_smul_smul₀ hr.ne' _).symm
  · obtain ⟨κ, hκ, e⟩ := hl.loop i t
    refine ⟨κ * r⁻¹, mul_pos hκ (inv_pos.2 hr), ?_⟩
    rw [tangentMap_core, (loopVel_loopAcross_thinBand (hc.1.1.1 i) r t).2, smul_smul,
      inv_mul_cancel_right₀ hr.ne', Skein.thinBand_apply, mul_zero, ← e, tangentMap_core]
  · refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
    rw [tangentMapWithin_core, hacr' j t ht, inv_smul_smul₀ hr.ne', happ, mul_zero, hG0]
    rfl

/-- **The core of a system of bands is a framed link of the marked surface.**  It consists of the
middle lines of the annuli and of lines of levels of the rectangles, which end at the marked
points. -/
theorem exists_isFramedMarkedLink (h : Skein.IsMarkedLinkParam (𝓡∂ 2) B c a) :
    ∃ e : Fin m → Bool → ℝ, (∀ j b, e j b ∈ Icc (-1 : ℝ) 1) ∧
      IsFramedMarkedLink B (fun i t => crossFrame 1 fun s => c i (t, s))
        fun j => framedLine (a j) (e j) := by
  obtain ⟨hsys, hheight, huniq, hunt⟩ := h
  have hbt : ∀ b, endTime b = 0 ∨ endTime b = 1 := fun b => by cases b <;> simp [endTime]
  have hrect : ∀ j, IsRectBand (𝓡∂ 2) (a j) := fun j => ⟨hsys.2.1 j, hsys.2.2.1 j,
    fun p hp q hq e => (hsys.2.2.2.1 j j p hp q hq e).2, hsys.2.2.2.2.1 j⟩
  choose P hP _ using fun j b => huniq j (endTime b) (hbt b)
  have he : ∀ j b, (P j b).2 ∈ Icc (-1 : ℝ) 1 := fun j b => (hP j b).1.2
  have hend : ∀ j b, (endTime b, levelLine (P j false).2 (P j true).2 (endTime b)) = P j b :=
    fun j b => by
      rw [levelLine_endTime (e := fun b => (P j b).2)]
      exact Prod.ext (hP j b).2.1.symm rfl
  refine ⟨fun j b => (P j b).2, he, isFramedLinkBand_core hsys.1.isBandGerm one_ne_zero,
    fun i t => ?_, fun j => isFramedArc_framedLine (hrect j) (he j), fun i j s hs t ht e => ?_,
    fun i j s t ht e => ?_, fun j b => ?_, fun j b => ?_,
    fun j => isUntwistedArc_framedLine (hrect j) (he j) (hunt j)⟩
  · exact Skein.Height.mem_interior_prod_real_iff.1 (hsys.1.2.2.2.2 i t 0 (by simp))
  · exact (hsys.2.2.2.1 i j _ ⟨hs, levelLine_mem (he i) hs⟩ _ ⟨ht, levelLine_mem (he j) ht⟩ e).1
  · exact disjoint_left.1 hsys.2.2.2.2.2 ⟨i, s, 0, by simp, rfl⟩
      (mem_iUnion.2 ⟨j, _, ⟨ht, levelLine_mem (he j) ht⟩, e.symm⟩)
  · rw [framedLine, hend]
    exact (hP j b).2.2
  · rw [framedLine, hend]
    exact bandAcross_end (hrect j) (hheight j) (hP j b).1 ((hP j b).2.1 ▸ hbt b)

end Published3.Links.MarkedCores
