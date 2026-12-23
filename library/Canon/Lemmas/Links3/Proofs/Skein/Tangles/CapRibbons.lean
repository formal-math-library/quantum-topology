import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EndExchange
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Caps
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Ribbons

/-!
# Caps thicken to trivial arcs at the boundary

The thin ribbons along a framed tangle with a cap in a column at the boundary are those along the
rest of the tangle and a thin cap of bands, which is isotopic to the standard trivial arc of a
smaller chart.

## Main results

* `Published3.Links.Tangles.exists_isTrivialArcUnion`
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The points of a stated tangle form a compact set. -/
theorem isCompact_image_support (α : Canon.Skein.StatedTangle F) :
    IsCompact (Bundle.TotalSpace.proj '' α.support) := by
  have hc : Continuous (Bundle.TotalSpace.proj : FramedPoint F → F × ℝ) :=
    FiberBundle.continuous_proj _ _
  refine IsCompact.image ?_ hc
  refine (isCompact_iUnion fun i => ?_).union (isCompact_iUnion fun j =>
    isCompact_Icc.image_of_continuousOn (α.isTangleBand.smooth j).continuousOn)
  exact (α.isTangleBand.loops.periodic i).compact_of_continuous one_ne_zero
    (α.isTangleBand.loops.smooth i).continuous

variable [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F} {χ ψ : EuclideanHalfSpace 2 → F}
  {c ρ : ℝ} {β α : Canon.Skein.StatedTangle F}

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] in
/-- The half-disc of the smaller chart lies in the middle of the column. -/
theorem exists_halfPlanePoint_eq (hψ : ∀ x y, 0 ≤ x →
      ψ (Skein.halfPlanePt x y) = χ (Skein.halfPlanePt (1 / 4 * x) (0 + 1 / 4 * y)))
    (x : EuclideanHalfSpace 2) (h : ℝ) :
    ψ x = χ (halfPlanePoint !₂[1 / 4 * x.1 0, 1 / 4 * x.1 1, h]) := by
  have e := hψ (x.1 0) (x.1 1) x.2
  rw [Export.halfPlanePt_coords, zero_add] at e
  exact e

/-- **A cap thickens to a trivial arc at the boundary.** -/
theorem exists_isTrivialArcUnion {μ ν : ℤˣ} (h : IsCapExtension o.toOther μ ν β α) :
    ∃ T T' : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ, Represents β T ∧ Represents α T' ∧
      Skein.StatedTangle.IsTrivialArcUnion o μ ν T T' := by
  obtain ⟨χ, c, ρ, hχ, ⟨hρ, -, -, hfree⟩, hgap, hα, hαe⟩ := h
  obtain ⟨ψ, hψ', hψχ⟩ := Export.exists_affineChart hχ 0 (ε := 1 / 4) (s := 1 / 4) (by norm_num)
    (by norm_num)
  have hψ := Export.isOrientedHalfDisc_of_isPositiveHalfPlaneChart hψ'
  have hψx := exists_halfPlanePoint_eq hψχ
  set J := Icc (c - ρ / 2) (c + ρ / 2) with hJ
  -- the rest of the tangle does not meet the room of the cap
  have hroom : Disjoint (Bundle.TotalSpace.proj '' β.support) (capRoom ψ J) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨hz1 | hz1, hz2⟩
    · obtain ⟨x, hx, e⟩ := hz1
      refine hfree.notMem_of_mem_left (mem_image_of_mem _ hz)
        ⟨!₂[1 / 4 * x.1 0, 1 / 4 * x.1 1, (z.proj.2 - c) / ρ], ⟨?_, fun i => ?_⟩,
          Prod.ext ((hψx x _).symm.trans e) ?_⟩
      · exact mul_nonneg (by norm_num) x.2
      · have h4 : ∀ j, |1 / 4 * x.1 j| < 1 := fun j => by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          linarith [hx j]
        fin_cases i
        · exact h4 0
        · exact h4 1
        · show |(z.proj.2 - c) / ρ| < 1
          rw [abs_div, abs_of_pos hρ, div_lt_one hρ, abs_lt]
          constructor <;> linarith [hz2.1, hz2.2]
      · show c + ρ * ((z.proj.2 - c) / ρ) = z.proj.2
        field_simp
        ring
    · have h0 : ψ 0 = χ (halfPlanePoint 0) := (hψx 0 0).trans (congrArg (χ ∘ halfPlanePoint)
        (PiLp.ext fun i => by
          fin_cases i
          exacts [mul_zero _, mul_zero _, rfl]))
      have h1 : c - ρ / 2 ≤ FramedPoint.height z := hz2.1
      have h2 : FramedPoint.height z ≤ c + ρ / 2 := hz2.2
      exact hgap z hz (h0 ▸ hz1) ⟨by linarith, by linarith⟩
  -- thin ribbons
  obtain ⟨C₀, hC₀, s₀⟩ := exists_isCompact_support α
  obtain ⟨w, E, hE, hw⟩ := exists_isFlowOut hC₀
  have wα : ∀ p ∈ α.support, w p.proj.1 = 1 := fun p hp => hw _ (s₀ p hp)
  have wβ : ∀ p ∈ β.support, w p.proj.1 = 1 := fun p hp => wα p (hα.symm.subset (.inl hp))
  obtain ⟨r, ⟨T, hT, eT⟩, ⟨T', hT', eT'⟩, hdisj, hr⟩ :=
    ((hE.eventually_isThickening β wβ).and ((hE.eventually_isThickening α wα).and
      ((hE.eventually_disjoint_ribbon β wβ (isCompact_image_support β).isClosed.isOpen_compl
        (isClosed_capRoom hψ.1.continuous isClosed_Icc) hroom.subset_compl_left).and
        (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))))).exists
  obtain ⟨n, m, c', a, σ, hp, hB, he⟩ := T.2
  have hd : Disjoint (Skein.bandSystemSet c' a) (capRoom ψ J) := by
    rw [← hB, eT]
    refine hdisj.mono_left (ribbon_mono E r ?_)
    exact fun p hp => ⟨hp, fun h => h (mem_image_of_mem _ hp)⟩
  -- the two caps
  set Z : ℝ × ℝ → ℝ := fun p => c + ρ * (1 / 4 * Real.cos (Real.pi * p.1) + r * p.2) with hZ
  have h₁ : IsCapArc J (fun t => 2 * Real.sin (Real.pi * t))
      (fun t => -(2 * Real.cos (Real.pi * t))) Z := by
    have hZs : ContDiff ℝ ∞ Z := by fun_prop
    have hZd : ∀ t s : ℝ, HasDerivAt (fun s => Z (t, s)) (ρ * r) s := fun t s => by
      have h2 := (((hasDerivAt_id' s).const_mul r).const_add
        (1 / 4 * Real.cos (Real.pi * t))).const_mul ρ |>.const_add c
      exact h2.congr_deriv (by ring)
    have hrs : ∀ s ∈ Icc (-1 : ℝ) 1, -(1 / 8) ≤ r * s ∧ r * s ≤ 1 / 8 := fun s hs => by
      constructor <;> nlinarith [hs.1, hs.2, hr.1, hr.2]
    refine isCapArc_halfCircle two_pos hZs (fun p hp => ?_)
      (fun p _ => fderiv_height_pos hZs (hZd p.1 p.2) (mul_pos hρ hr.1)) fun s hs s' hs' => ?_
    · have h2 := abs_le.1 (Real.abs_cos_le_one (Real.pi * p.1))
      obtain ⟨h3, h4⟩ := hrs p.2 hp.2
      constructor <;> simp only [hZ] <;> nlinarith
    · obtain ⟨h3, h4⟩ := hrs s hs
      obtain ⟨h5, h6⟩ := hrs s' hs'
      simp only [hZ, mul_one, mul_zero, Real.cos_pi, Real.cos_zero]
      nlinarith
  set f : ℝ → ℝ := fun h => c + ρ * ((h - 1 / 2) / 8) with hf'
  have hf : Skein.IsHeightChange f := ⟨by fun_prop, fun h => by
    have h2 := ((((hasDerivAt_id' h).sub_const (1 / 2)).div_const 8).const_mul ρ).const_add c
    rw [h2.deriv]
    positivity⟩
  have hfJ : ∀ h ∈ Icc (-3 : ℝ) 3, f h ∈ J := fun h hh => by
    constructor <;> simp only [hf'] <;> nlinarith [hh.1, hh.2]
  have h₀ := (isCapArc_returnArc hf).mono (J' := J) (Icc_subset_Icc
    (hfJ _ (by norm_num)).1 (hfJ _ (by norm_num)).2)
  set τ : Fin 1 → Bool → ℤˣ := fun _ b => bif b then ν else μ with hτ
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have iso := h₁.isotopicB h₀ hψ (convex_Icc _ _)
    (Skein.TangleStack.isSmoothBandDeformation_const hp.1) (fun _ _ => hp) (fun _ _ => hd) σ τ i0 i1
  -- the ribbons along the cap
  set b := capBand (ψ ∘ Skein.halfDiscCompress) (fun t => 2 * Real.sin (Real.pi * t))
    (fun t => -(2 * Real.cos (Real.pi * t))) Z with hb
  set P : ℝ → FramedPoint F := fun t => ⟨column (χ ∘ halfPlanePoint) c ρ (capPoint t),
    ((0 : EuclideanSpace ℝ (Fin 2)), ρ)⟩ with hP
  have hα' : α.support = β.support ∪ P '' Icc 0 1 := by
    rw [hα, columnPiece, ← image_capPoint, image_image]
  have hfollow : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, follow E (scale (r * s) (P t)) = b (t, s) :=
    fun t ht s => by
      have h2 := abs_le.1 (Real.abs_cos_le_one (Real.pi * t))
      have h3 := Real.sin_le_one (Real.pi * t)
      have h4 := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
        (mul_le_of_le_one_right Real.pi_pos.le ht.2)
      have h5 : 0 ≤ 2 * Real.sin (Real.pi * t) := by linarith
      refine (hE.follow_vertical _ _ _).trans (Prod.ext ?_ ?_)
      · refine Eq.trans ?_ ((hψχ _ (-(2 * Real.cos (Real.pi * t))) h5).symm.trans
          (congrArg ψ (Skein.halfDiscCompress_of_abs_le fun k => ?_).symm))
        · exact congrArg₂ (fun u v => χ (Skein.halfPlanePt u v))
            (show 1 / 2 * Real.sin (Real.pi * t) = 1 / 4 * (2 * Real.sin (Real.pi * t)) by ring)
            (show -(1 / 2 * Real.cos (Real.pi * t)) =
              0 + 1 / 4 * -(2 * Real.cos (Real.pi * t)) by ring)
        · fin_cases k
          · refine (congrArg abs (planeCoords_zero h5)).trans_le ?_
            rw [abs_of_nonneg h5]
            linarith
          · refine (congrArg abs (planeCoords_one h5)).trans_le (abs_le.2 ?_)
            constructor <;> linarith
      · show c + ρ * (1 / 4 * Real.cos (Real.pi * t)) + r * s * ρ = Z (t, s)
        simp only [hZ]
        ring
  have hribbon : ribbon E r (P '' Icc 0 1) = b '' Skein.bandRect := by
    ext y
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, s, hs, rfl⟩
      exact ⟨(t, s), ⟨ht, hs⟩, (hfollow t ht s).symm⟩
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      exact ⟨_, ⟨t, ht, rfl⟩, s, hs, hfollow t ht s⟩
  have hends : ∀ l, ribbonEnds E r α.support α.statedEnds l =
      ribbonEnds E r β.support β.statedEnds l ∪ Skein.bandEnds (fun _ : Fin 1 => b) τ l :=
    fun l => by
      have hmiss : ∀ z ∈ β.support, ∀ t ∈ Icc (0 : ℝ) 1, z.proj ≠ (P t).proj := fun z hz t ht e =>
        hfree.notMem_of_mem_left (mem_image_of_mem _ hz)
          ⟨capPoint t, (image_capPoint.subset ⟨t, ht, rfl⟩).2, e.symm⟩
      have hPα : ∀ t ∈ Icc (0 : ℝ) 1, P t ∈ α.support := fun t ht =>
        hα'.symm.subset (.inr ⟨t, ht, rfl⟩)
      rw [columnEnds, image_pair, ← capPoint_zero, ← capPoint_one] at hαe
      have hset : {p ∈ α.support | (p.proj, l) ∈ α.statedEnds} =
          {p ∈ β.support | (p.proj, l) ∈ β.statedEnds} ∪
            {p | (μ = l ∧ P 0 = p) ∨ (ν = l ∧ P 1 = p)} := by
        ext p
        constructor
        · rintro ⟨hp, hl⟩
          rcases hαe.subset hl with hl | hl | hl
          · rcases hα'.subset hp with h | ⟨t, ht, rfl⟩
            · exact .inl ⟨h, hl⟩
            · obtain ⟨i, hi⟩ := hl
              exact absurd (congrArg Prod.fst hi)
                (hmiss _ (β.toTangle.endPoint_mem_support i) t ht)
          · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hl
            exact .inr (.inl ⟨e2.symm, eq_of_mem_support (hPα 0 i0) hp e1.symm⟩)
          · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hl
            exact .inr (.inr ⟨e2.symm, eq_of_mem_support (hPα 1 i1) hp e1.symm⟩)
        · rintro (⟨hp, hl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [⟨hα'.symm.subset (.inl hp), hαe.symm.subset (.inl hl)⟩,
            ⟨hPα 0 i0, hαe.symm.subset (.inr (.inl rfl))⟩,
            ⟨hPα 1 i1, hαe.symm.subset (.inr (.inr rfl))⟩]
      rw [ribbonEnds, hset, ribbon_union]
      refine congrArg (ribbonEnds E r β.support β.statedEnds l ∪ ·) ?_
      ext y
      rw [Skein.mem_bandEnds_fin_one]
      constructor
      · rintro ⟨_, ⟨hl, rfl⟩ | ⟨hl, rfl⟩, s, hs, rfl⟩
        exacts [⟨s, hs, .inl ⟨hl, (hfollow 0 i0 s).symm⟩⟩,
          ⟨s, hs, .inr ⟨hl, (hfollow 1 i1 s).symm⟩⟩]
      · rintro ⟨s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
        exacts [⟨_, .inl ⟨hl, rfl⟩, s, hs, hfollow 0 i0 s⟩,
          ⟨_, .inr ⟨hl, rfl⟩, s, hs, hfollow 1 i1 s⟩]
  have e₁ : Skein.StatedTangle.ofParam (h₁.isTangleParam_append hψ hp hd) (Fin.append σ τ) =
      T' := by
    refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
    · refine (Skein.TangleStack.bandSystemSet_append _ _ _ _).trans ?_
      rw [Skein.bandSystemSet_fin_zero_one, ← hB, eT, eT', hα', ribbon_union, hribbon]
    · refine (Skein.TangleStack.bandEnds_append _ _ _ _ l).trans ?_
      rw [← he, eT, eT']
      exact (hends l).symm
  rw [e₁] at iso
  have e₀ := ofParam_append_returnArc hψ h₀ hp hd σ μ ν
  refine ⟨T, _, hT.represents, hT'.represents.congr (Quot.sound iso), ψ, f, hψ, hf, ?_, ?_,
    (congrArg Prod.fst e₀).trans (by rw [hB]), (congrArg Prod.snd e₀).trans (by rw [he])⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨⟨x, h⟩, ⟨hx, hh⟩, rfl⟩ hxT
    exact hd.notMem_of_mem_left (hB ▸ hxT) ⟨.inl ⟨x, hx, rfl⟩, hfJ h hh⟩
  · rintro p hpT hpb hpc _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hh
    have h1 := abs_le.1 hq.2.2
    have h2 := abs_le.1 hq'.2.2
    exact hd.notMem_of_mem_left (hB ▸ hpT) ⟨.inr (hpc ▸ mem_connectedComponentIn hpb),
      (hfJ q.2 ⟨by linarith, by linarith⟩).1.trans hh.1,
      hh.2.trans (hfJ q'.2 ⟨by linarith, by linarith⟩).2⟩

end Published3.Links.Tangles
