import Canon.Other.Proofs.Lemmas.Analysis.SeamMatching
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Lift
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.TriangleHalf

/-!
# The smooth quadrilateral of two adjacent faces

Two faces with a common edge are straightened along it as half discs, matched along the diameter
and glued to a smooth chart of their open quadrilateral, continuous up to the boundary.

## Main results

* `Canon.IdealTriangulation.exists_isSmoothQuad`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- The closed lower half of the unit disc in coordinates. -/
def seamLower : Set (ℝ × ℝ) := seamClosedDisc ∩ {p | p.2 ≤ 0}

/-- The open upper half disc is dense in the closed one. -/
lemma seamUpper_subset_closure : seamUpper ⊆ closure seamUpperInterior := by
  intro p hp
  have hd : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp.1
  have hy : 0 ≤ p.2 := hp.2
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (f := fun t : ℝ => ((1 - t) * p.1, (1 - t) * p.2 + t / 2)) ?_ ?_
  · have h : Continuous fun t : ℝ => ((1 - t) * p.1, (1 - t) * p.2 + t / 2) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hy1 : p.2 ≤ 1 := by nlinarith
    refine ⟨show ((1 - t) * p.1) ^ 2 + ((1 - t) * p.2 + t / 2) ^ 2 < 1 from ?_,
      show (0 : ℝ) < (1 - t) * p.2 + t / 2 by nlinarith [ht.1, ht.2]⟩
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg (1 - t)),
      mul_le_mul_of_nonneg_left hy1 (mul_nonneg ht.1.le (sub_nonneg.2 ht.2.le)), ht.1, ht.2]

/-- A triangle half lands in the triangle. -/
lemma IsTriangleHalf.mapsTo {k : Fin 3} {L : ℝ × ℝ → EuclideanPlane} (hL : IsTriangleHalf k L) :
    MapsTo L seamUpper stdTriangle := fun p hp => by
  have h := (hL.continuousOn p hp).mono
    (show seamUpperInterior ⊆ seamUpper from fun r hr =>
      ⟨show r.1 ^ 2 + r.2 ^ 2 ≤ 1 from le_of_lt hr.1, show (0 : ℝ) ≤ r.2 from le_of_lt hr.2⟩)
  exact isCompact_stdTriangle.isClosed.closure_subset_iff.2
    (fun z hz => stdTriangleInterior_subset hz)
    (h.mem_closure (seamUpper_subset_closure hp) hL.bijOn.mapsTo)

/-- A disc shift keeps the closed upper half disc. -/
lemma IsDiscShift.mapsTo_seamUpper {h : ℝ × ℝ → ℝ × ℝ} (hh : IsDiscShift h) :
    MapsTo h seamUpper seamUpper := by
  rintro ⟨X, Y⟩ hp
  by_cases hd : (X, Y) ∈ seamDisc
  · refine ⟨show (h (X, Y)).1 ^ 2 + (h (X, Y)).2 ^ 2 ≤ 1 from le_of_lt (hh.bijOn.mapsTo hd), ?_⟩
    rcases (show (0 : ℝ) ≤ Y from hp.2).eq_or_lt with rfl | hY
    · exact (hh.snd_axis X).ge
    · exact (hh.pos _ hY).le
  · rw [hh.eq_self _ hd]
    exact hp

/-- A disc shift followed by the half turn takes the closed lower half disc to the upper one. -/
lemma IsDiscShift.mapsTo_neg_seamLower {h : ℝ × ℝ → ℝ × ℝ} (hh : IsDiscShift h) :
    MapsTo (fun p => -h p) seamLower seamUpper := by
  rintro ⟨X, Y⟩ hp
  by_cases hd : (X, Y) ∈ seamDisc
  · have h1 : (h (X, Y)).1 ^ 2 + (h (X, Y)).2 ^ 2 < 1 := hh.bijOn.mapsTo hd
    refine ⟨show (-h (X, Y)).1 ^ 2 + (-h (X, Y)).2 ^ 2 ≤ 1 by simpa using h1.le, ?_⟩
    show 0 ≤ (-h (X, Y)).2
    rw [Prod.snd_neg, neg_nonneg]
    rcases (show Y ≤ 0 from hp.2).eq_or_lt with rfl | hY
    · exact (hh.snd_axis X).le
    · exact (hh.neg _ hY).le
  · show -h (X, Y) ∈ seamUpper
    rw [hh.eq_self _ hd]
    exact ⟨show (-X) ^ 2 + (-Y) ^ 2 ≤ 1 by simpa using (show X ^ 2 + Y ^ 2 ≤ 1 from hp.1),
      show 0 ≤ -Y from neg_nonneg.2 hp.2⟩

/-- Linear combinations with positive determinant keep a frame positive. -/
lemma MarkedSurface.IsPositiveFrame.comp_det {S : MarkedSurface} {x : S.carrier}
    {u v : EuclideanSpace ℝ (Fin 2)} (h : IsPositiveFrame x u v) {a b c d : ℝ}
    (hd : 0 < a * d - b * c) : IsPositiveFrame x (a • u + b • v) (c • u + d • v) := by
  obtain ⟨k, -, hiff⟩ := exists_isPositiveFrame_iff x
  rw [hiff] at h ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_pos h hd]

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A face after a positive map into the open triangle is smooth and positive. -/
lemma face_comp_smooth_positive (f : Fin T.numFaces) {A : ℝ × ℝ → EuclideanPlane} {p : ℝ × ℝ}
    (hA : ContDiffAt ℝ ∞ A p) (hz : A p ∈ stdTriangleInterior)
    (hd : 0 < fderiv ℝ A p (1, 0) 0 * fderiv ℝ A p (0, 1) 1 -
      fderiv ℝ A p (0, 1) 0 * fderiv ℝ A p (1, 0) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (T.face f ∘ A) p ∧
      MarkedSurface.IsPositiveFrame (T.face f (A p))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (T.face f ∘ A) p (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (T.face f ∘ A) p (0, 1)) := by
  have hF := (T.face_contMDiffOn f).contMDiffAt
    (SmoothDisc.isOpen_stdTriangleInterior.mem_nhds hz)
  refine ⟨hF.comp p hA.contMDiffAt, ?_⟩
  set D : EuclideanPlane →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (T.face f) (A p)
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (T.face f ∘ A) p (D.comp (fderiv ℝ A p)) :=
    (hF.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hA.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have hexp : ∀ v, D v =
      v 0 • D (EuclideanSpace.single 0 1) + v 1 • D (EuclideanSpace.single 1 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hc.mfderiv]
  show MarkedSurface.IsPositiveFrame _ (D (fderiv ℝ A p (1, 0))) (D (fderiv ℝ A p (0, 1)))
  rw [hexp (fderiv ℝ A p (1, 0)), hexp (fderiv ℝ A p (0, 1))]
  exact MarkedSurface.IsPositiveFrame.comp_det (T.face_positive f (A p) hz) (by linarith)

/-- A band after a positive map is smooth and positive. -/
lemma band_comp_smooth_positive {r : Fin T.numFaces × Fin 3} (B : T.SideBand r)
    {A : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hA : ContDiffAt ℝ ∞ A p) (hd : 0 < (fderiv ℝ A p).det) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (B.toFun ∘ A) p ∧
      MarkedSurface.IsPositiveFrame (B.toFun (A p))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (B.toFun ∘ A) p (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (B.toFun ∘ A) p (0, 1)) := by
  refine ⟨(B.contMDiff (A p)).comp p hA.contMDiffAt, ?_⟩
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) B.toFun (A p)
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (B.toFun ∘ A) p (D.comp (fderiv ℝ A p)) :=
    ((B.contMDiff (A p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hA.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have hexp : ∀ v, D v = v.1 • D (1, 0) + v.2 • D (0, 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [hc.mfderiv]
  show MarkedSurface.IsPositiveFrame _ (D (fderiv ℝ A p (1, 0))) (D (fderiv ℝ A p (0, 1)))
  rw [hexp (fderiv ℝ A p (1, 0)), hexp (fderiv ℝ A p (0, 1))]
  rw [det_prod_eq] at hd
  exact MarkedSurface.IsPositiveFrame.comp_det (B.isPositiveFrame (A p)) (by linarith)

/-- The Jacobian in coordinates of a map into the plane after one of `ℝ × ℝ`. -/
lemma det_comp_coord (D : ℝ × ℝ →L[ℝ] EuclideanPlane) (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    D.comp E (1, 0) 0 * D.comp E (0, 1) 1 - D.comp E (0, 1) 0 * D.comp E (1, 0) 1 =
      (D (1, 0) 0 * D (0, 1) 1 - D (0, 1) 0 * D (1, 0) 1) * E.det := by
  have hexp : ∀ v, D v = v.1 • D (1, 0) + v.2 • D (0, 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  simp only [ContinuousLinearMap.comp_apply, hexp (E (1, 0)), hexp (E (0, 1)), PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, det_prod_eq E]
  ring

/-- The lift of a band along a side, straightened: a triangle half with its coordinate. -/
lemma exists_bandHalf {r : Fin T.numFaces × Fin 3} (B : T.SideBand r) :
    ∃ L, IsTriangleHalf r.2 L ∧ ∃ (O : Set (ℝ × ℝ)) (Ψ : ℝ × ℝ → ℝ × ℝ) (g : ℝ → ℝ),
      IsOpen O ∧ O ⊆ seamDisc ∧ (∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O) ∧ ContDiffOn ℝ ∞ Ψ O ∧
      (∀ X ∈ Ioo (-1 : ℝ) 1, Ψ (X, 0) = (g X, 0)) ∧ BijOn g (Ioo (-1) 1) univ ∧
      (∀ X ∈ Ioo (-1 : ℝ) 1, 0 < (fderiv ℝ Ψ (X, 0) (1, 0)).1) ∧
      (∀ X ∈ Ioo (-1 : ℝ) 1, 0 < (fderiv ℝ Ψ (X, 0) (0, 1)).2) ∧
      ∀ p ∈ O, 0 ≤ p.2 → T.face r.1 (L p) = B.toFun (Ψ p) := by
  obtain ⟨θ, -, -, hθr, hθ⟩ := B.toHalfBand.exists_lift_line
  have haxis : ∀ l : Filter ℝ, Tendsto (fun s : ℝ => ((s, 0) : ℝ × ℝ)) l (l ×ˢ 𝓟 (Ici (0 : ℝ))) :=
    fun l => tendsto_id.prodMk (tendsto_principal.2 (Eventually.of_forall fun _ => le_refl (0 : ℝ)))
  obtain ⟨L, hL, O, Ψ, g, hO, hOd, hOs, hΨ, hg, hgb, hu, hs, he⟩ :=
    exists_triangleHalf r.2 B.toHalfBand.continuousOn_lift B.toHalfBand.injOn_lift
      (fun z hz => (B.toHalfBand.lift_mem_sector hz).1)
      ⟨fun s _ => B.toHalfBand.lift_mem_side s, fun s _ t _ h =>
        congrArg Prod.fst (B.toHalfBand.injOn_lift (show (0 : ℝ) ≤ 0 from le_rfl)
          (show (0 : ℝ) ≤ 0 from le_rfl) h), fun z hz => by
        obtain ⟨u, hu, rfl⟩ := (sidePath_image r.2).superset hz
        obtain ⟨s, rfl⟩ := hθr.ge hu
        exact ⟨s, mem_univ s, hθ s⟩⟩
      (B.toHalfBand.tendsto_lift.1.comp (haxis atBot))
      (B.toHalfBand.tendsto_lift.2.comp (haxis atTop))
      fun z hz => B.toHalfBand.contDiffAt_lift hz
  refine ⟨L, hL, O, Ψ, g, hO, hOd, hOs, hΨ, hg, hgb, hu, hs, fun p hp hp2 => ?_⟩
  obtain ⟨h0, hl⟩ := he p hp hp2
  exact hl ▸ B.toHalfBand.face_lift h0

/-- **Two adjacent faces have a smooth quadrilateral chart.** -/
theorem exists_isSmoothQuad {f₁ f₂ : Fin T.numFaces} {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂)
    (h : T.side f₁ k₁ = T.side f₂ k₂) : ∃ Φ, T.IsSmoothQuad f₁ k₁ f₂ k₂ Φ := by
  classical
  have hpq : (f₁, k₁) ≠ (f₂, k₂) := fun e => hne (congrArg Prod.fst e)
  obtain ⟨B, -⟩ := T.exists_sideBand (p := (f₁, k₁)) (T.edge_isInterior_of_side_eq hpq h)
    isOpen_univ (subset_univ _)
  set B' := B.reverse (q := (f₂, k₂)) hpq.symm h.symm
  obtain ⟨L₁, hL₁, O₁, Ψ₁, g₁, hO₁, -, hO₁s, hΨ₁, hg₁, hg₁b, hu₁, hs₁, he₁⟩ := T.exists_bandHalf B
  obtain ⟨L₂, hL₂, O₂', Ψ₂', g₂', hO₂', -, hO₂s, hΨ₂', hg₂', hg₂b, hu₂, hs₂, he₂⟩ :=
    T.exists_bandHalf B'
  -- the second coordinate seen from below
  set Ψ₂ : ℝ × ℝ → ℝ × ℝ := fun p => -Ψ₂' (-p)
  set O₂ : Set (ℝ × ℝ) := (fun p => -p) ⁻¹' O₂'
  have hnegI : ∀ X ∈ Ioo (-1 : ℝ) 1, -X ∈ Ioo (-1 : ℝ) 1 := fun X hX =>
    ⟨neg_lt_neg hX.2, by linarith [hX.1]⟩
  have hΨ₂d : ∀ X ∈ Ioo (-1 : ℝ) 1, fderiv ℝ Ψ₂ (X, 0) = fderiv ℝ Ψ₂' (-X, 0) := fun X hX => by
    have hd : HasFDerivAt Ψ₂' (fderiv ℝ Ψ₂' (-X, 0)) (-(X, 0)) := by
      simpa using ((hΨ₂'.contDiffAt (hO₂'.mem_nhds (hO₂s _ (hnegI X hX)))).differentiableAt
        (by simp)).hasFDerivAt
    refine HasFDerivAt.fderiv (((hd.comp (X, (0 : ℝ)) (hasFDerivAt_id _).neg).neg).congr_fderiv ?_)
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  obtain ⟨h₁, h₂, hh₁, hh₂, O, hO, hOd, hOs, hOm₁, hOm₂, hOe⟩ :=
    exists_seam_matching hO₁ (hO₂'.preimage continuous_neg) hΨ₁ (Ψ₂ := Ψ₂)
      (hΨ₂'.comp contDiff_neg.contDiffOn fun p hp => hp).neg hO₁s
      (fun X hX => show -((X, (0 : ℝ)) : ℝ × ℝ) ∈ O₂' by simpa using hO₂s _ (hnegI X hX))
      (g₂ := fun X => -g₂' (-X)) hg₁
      (fun X hX => by simp [Ψ₂, hg₂' _ (hnegI X hX)]) hg₁b
      ⟨fun _ _ => mem_univ _, fun X hX Y hY e => neg_injective
        (hg₂b.injOn (hnegI X hX) (hnegI Y hY) (neg_injective e)), fun s _ => by
        obtain ⟨X, hX, e⟩ := hg₂b.surjOn (mem_univ (-s))
        exact ⟨-X, hnegI X hX, by simp [e]⟩⟩
      hu₁ (fun X hX => hΨ₂d X hX ▸ hu₂ _ (hnegI X hX)) hs₁
      fun X hX => hΨ₂d X hX ▸ hs₂ _ (hnegI X hX)
  set up : ℝ × ℝ → S.carrier := fun p => T.face f₁ (L₁ (h₁ p)) with hup_def
  set dn : ℝ × ℝ → S.carrier := fun p => T.face f₂ (L₂ (-h₂ p)) with hdn_def
  set Φ : ℝ × ℝ → S.carrier := fun p => if 0 ≤ p.2 then up p else dn p with hΦ_def
  have hupc : ContinuousOn up seamUpper := (T.face_continuousOn f₁).comp
    (hL₁.continuousOn.comp hh₁.continuous.continuousOn hh₁.mapsTo_seamUpper)
    (hL₁.mapsTo.comp hh₁.mapsTo_seamUpper)
  have hdnc : ContinuousOn dn seamLower := (T.face_continuousOn f₂).comp
    (hL₂.continuousOn.comp hh₂.continuous.neg.continuousOn hh₂.mapsTo_neg_seamLower)
    (hL₂.mapsTo.comp hh₂.mapsTo_neg_seamLower)
  have hupB : ∀ p ∈ O, 0 ≤ p.2 → up p = B.toFun (Ψ₁ (h₁ p)) := fun p hp h0 => by
    refine he₁ _ (hOm₁ hp) ?_
    rcases h0.eq_or_lt with h' | h'
    · rw [show p = (p.1, 0) from Prod.ext rfl h'.symm]
      exact (hh₁.snd_axis _).ge
    · exact (hh₁.pos p h').le
  have hdnB : ∀ p ∈ O, p.2 ≤ 0 → dn p = B.toFun (Ψ₁ (h₁ p)) := fun p hp h0 => by
    rw [hOe p hp]
    refine (he₂ _ (hOm₂ hp) ?_).trans ?_
    · show 0 ≤ (-h₂ p).2
      rw [Prod.snd_neg, neg_nonneg]
      rcases h0.eq_or_lt with h' | h'
      · rw [show p = (p.1, 0) from Prod.ext rfl h']
        exact (hh₂.snd_axis _).le
      · exact (hh₂.neg p h').le
    · rfl
  -- the two halves agree on the closed diameter
  have hagree : ∀ X ∈ Icc (-1 : ℝ) 1, up (X, 0) = dn (X, 0) := by
    have hline : ∀ X ∈ Icc (-1 : ℝ) 1, ((X, 0) : ℝ × ℝ) ∈ seamUpper ∧
        ((X, 0) : ℝ × ℝ) ∈ seamLower := fun X hX => by
      have : X ^ 2 + (0 : ℝ) ^ 2 ≤ 1 := by nlinarith [hX.1, hX.2]
      exact ⟨⟨this, le_refl (0 : ℝ)⟩, ⟨this, le_refl (0 : ℝ)⟩⟩
    exact EqOn.of_subset_closure (f := fun X => up (X, 0)) (g := fun X => dn (X, 0))
      (s := Ioo (-1 : ℝ) 1)
      (fun X hX => (hupB _ (hOs X hX) le_rfl).trans (hdnB _ (hOs X hX) le_rfl).symm)
      (hupc.comp (Continuous.prodMk_left 0).continuousOn fun X hX => (hline X hX).1)
      (hdnc.comp (Continuous.prodMk_left 0).continuousOn fun X hX => (hline X hX).2)
      Ioo_subset_Icc_self (closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)).ge
  have habs : ∀ p ∈ seamClosedDisc, p.2 = 0 → p.1 ∈ Icc (-1 : ℝ) 1 := fun p hp h0 => by
    have : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
    constructor <;> nlinarith
  have hΦup : EqOn Φ up seamUpper := fun p hp => if_pos hp.2
  have hΦdn : EqOn Φ dn seamLower := fun p hp => by
    rcases (show p.2 ≤ 0 from hp.2).eq_or_lt with h' | h'
    · have := hagree p.1 (habs p hp.1 h')
      rw [show ((p.1, 0) : ℝ × ℝ) = p from Prod.ext rfl h'.symm] at this
      rw [hΦ_def, ← this]
      exact if_pos h'.ge
    · exact if_neg (not_le.2 h')
  have hcont : ContinuousOn Φ seamClosedDisc := by
    have hC : IsClosed seamClosedDisc := isClosed_le (by fun_prop) continuous_const
    have hu : seamClosedDisc = seamUpper ∪ seamLower := by
      ext p
      exact ⟨fun hp => (le_total 0 p.2).imp (fun h => ⟨hp, h⟩) fun h => ⟨hp, h⟩,
        fun hp => hp.elim And.left And.left⟩
    rw [hu]
    exact (hupc.congr hΦup).union_of_isClosed (hdnc.congr hΦdn)
      (hC.inter (isClosed_le continuous_const continuous_snd))
      (hC.inter (isClosed_le continuous_snd continuous_const))
  have hI : ∀ p ∈ seamDisc, p.2 = 0 → p.1 ∈ Ioo (-1 : ℝ) 1 := fun p hp h0 => by
    have : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
    constructor <;> nlinarith
  -- the three parts of the open disc
  have hcase₁ : ∀ p ∈ seamDisc, 0 < p.2 → h₁ p ∈ seamUpperInterior :=
    fun p hp h' => hh₁.bijOn_pos.mapsTo ⟨hp, h'⟩
  have hcase₂ : ∀ p ∈ seamDisc, p.2 < 0 → -h₂ p ∈ seamUpperInterior := fun p hp h' => by
    obtain ⟨hd, hn⟩ := hh₂.bijOn_neg.mapsTo ⟨hp, h'⟩
    exact ⟨show (-h₂ p).1 ^ 2 + (-h₂ p).2 ^ 2 < 1 by simpa [seamDisc] using hd,
      show 0 < (-h₂ p).2 by simpa using hn⟩
  have hcase₀ : ∀ p ∈ seamDisc, p.2 = 0 → (h₁ p).1 ∈ Ioo (-1 : ℝ) 1 ∧ (h₁ p).2 = 0 := by
    intro p hp h'
    have h2 : (h₁ p).2 = 0 := by
      rw [show p = (p.1, 0) from Prod.ext rfl h']
      exact hh₁.snd_axis _
    exact ⟨hI _ (hh₁.bijOn.mapsTo hp) h2, h2⟩
  have hreg : ∀ p ∈ seamDisc, (0 < p.2 → Φ p ∈ T.openFace f₁) ∧ (p.2 < 0 → Φ p ∈ T.openFace f₂) ∧
      (p.2 = 0 → Φ p ∈ (T.edge (T.side f₁ k₁)).inner) := fun p hp => by
    refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
    · rw [show Φ p = up p from if_pos h'.le]
      exact mem_image_of_mem _ (hL₁.bijOn.mapsTo (hcase₁ p hp h'))
    · rw [show Φ p = dn p from if_neg (not_le.2 h')]
      exact mem_image_of_mem _ (hL₂.bijOn.mapsTo (hcase₂ p hp h'))
    · obtain ⟨hX, hY⟩ := hcase₀ p hp h'
      rw [hΦ_def]
      simp only [h', le_refl, if_true, hup_def]
      rw [show h₁ p = ((h₁ p).1, 0) from Prod.ext rfl hY]
      exact (T.face_side f₁ k₁).mapsTo (hL₁.seam.mapsTo hX)
  have hinj : InjOn Φ seamDisc := by
    intro p hp r hr e
    have hd12 := T.face_disjoint hne
    have hde : ∀ f, Disjoint (T.edge (T.side f₁ k₁)).inner (T.openFace f) := fun f =>
      T.edge_face_disjoint _ f
    rcases lt_trichotomy p.2 0 with a | a | a <;> rcases lt_trichotomy r.2 0 with b | b | b
    · simp only [hΦ_def, if_neg (not_le.2 a), if_neg (not_le.2 b), hdn_def] at e
      have := hL₂.bijOn.injOn (hcase₂ p hp a) (hcase₂ r hr b) (T.face_injOn f₂
        (hL₂.bijOn.mapsTo (hcase₂ p hp a)) (hL₂.bijOn.mapsTo (hcase₂ r hr b)) e)
      exact hh₂.bijOn.injOn hp hr (neg_injective this)
    · exact absurd ((hreg p hp).2.1 a) ((hde f₂).notMem_of_mem_left (e ▸ (hreg r hr).2.2 b))
    · exact absurd ((hreg p hp).2.1 a) (hd12.notMem_of_mem_left (e ▸ (hreg r hr).1 b))
    · exact absurd ((hreg r hr).2.1 b) ((hde f₂).notMem_of_mem_left (e ▸ (hreg p hp).2.2 a))
    · obtain ⟨hX, hY⟩ := hcase₀ p hp a
      obtain ⟨hX', hY'⟩ := hcase₀ r hr b
      simp only [hΦ_def, a, b, le_refl, if_true, hup_def] at e
      rw [show h₁ p = ((h₁ p).1, 0) from Prod.ext rfl hY,
        show h₁ r = ((h₁ r).1, 0) from Prod.ext rfl hY'] at e
      have := hL₁.seam.injOn hX hX' ((T.face_side f₁ k₁).injOn (hL₁.seam.mapsTo hX)
        (hL₁.seam.mapsTo hX') e)
      exact hh₁.bijOn.injOn hp hr (Prod.ext this (hY.trans hY'.symm))
    · exact absurd ((hreg r hr).1 b) ((hde f₁).notMem_of_mem_left (e ▸ (hreg p hp).2.2 a))
    · exact absurd ((hreg r hr).2.1 b) (hd12.notMem_of_mem_left (e ▸ (hreg p hp).1 a))
    · exact absurd ((hreg p hp).1 a) ((hde f₁).notMem_of_mem_left (e ▸ (hreg r hr).2.2 b))
    · simp only [hΦ_def, if_pos a.le, if_pos b.le, hup_def] at e
      exact hh₁.bijOn.injOn hp hr (hL₁.bijOn.injOn (hcase₁ p hp a) (hcase₁ r hr b)
        (T.face_injOn f₁ (hL₁.bijOn.mapsTo (hcase₁ p hp a)) (hL₁.bijOn.mapsTo (hcase₁ r hr b)) e))
  have himage : Φ '' seamDisc =
      T.openFace f₁ ∪ T.openFace f₂ ∪ (T.edge (T.side f₁ k₁)).inner := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      rcases lt_trichotomy p.2 0 with a | a | a
      exacts [.inl (.inr ((hreg p hp).2.1 a)), .inr ((hreg p hp).2.2 a),
        .inl (.inl ((hreg p hp).1 a))]
    · rintro x ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | hx)
      · obtain ⟨w, hw, rfl⟩ := hL₁.bijOn.surjOn hz
        obtain ⟨p, hp, rfl⟩ := hh₁.bijOn_pos.surjOn hw
        exact ⟨p, hp.1, if_pos (le_of_lt hp.2)⟩
      · obtain ⟨w, hw, rfl⟩ := hL₂.bijOn.surjOn hz
        obtain ⟨p, hp, hpw⟩ := hh₂.bijOn_neg.surjOn (show -w ∈ seamDisc ∩ {r | r.2 < 0} from
          ⟨show (-w).1 ^ 2 + (-w).2 ^ 2 < 1 by simpa [seamDisc] using hw.1,
            show (-w).2 < 0 by simpa using hw.2⟩)
        refine ⟨p, hp.1, (if_neg (not_le.2 hp.2)).trans ?_⟩
        simp only [hdn_def, hpw, neg_neg]
      · obtain ⟨z, hz, rfl⟩ := (T.face_side f₁ k₁).surjOn hx
        obtain ⟨X, hX, rfl⟩ := hL₁.seam.surjOn hz
        obtain ⟨p, hp, hpe⟩ := hh₁.bijOn.surjOn (show ((X, 0) : ℝ × ℝ) ∈ seamDisc from
          show X ^ 2 + (0 : ℝ) ^ 2 < 1 by nlinarith [hX.1, hX.2])
        have h0 : p.2 = 0 := by
          by_contra hh
          rcases lt_or_gt_of_ne hh with a | a
          · exact (show (h₁ p).2 < 0 from hh₁.neg p a).ne (by rw [hpe])
          · exact (show 0 < (h₁ p).2 from hh₁.pos p a).ne' (by rw [hpe])
        refine ⟨p, hp, (if_pos h0.ge).trans ?_⟩
        simp only [hup_def, hpe]
  have hequator : BijOn Φ seamEquator (T.edge (T.side f₁ k₁)).inner := by
    have hsub : seamEquator ⊆ seamDisc := fun p ⟨h₀, h₁, h₂⟩ => show p.1 ^ 2 + p.2 ^ 2 < 1 by
      rw [h₀]; nlinarith
    refine ⟨fun p hp => (hreg p (hsub hp)).2.2 hp.1, hinj.mono hsub, fun x hx => ?_⟩
    obtain ⟨p, hp, rfl⟩ := himage.superset (.inr hx)
    refine ⟨p, ⟨?_, hI p hp ?_⟩, rfl⟩
    all_goals
      rcases lt_trichotomy p.2 0 with a | a | a
      · exact absurd ((hreg p hp).2.1 a) ((T.edge_face_disjoint _ f₂).notMem_of_mem_left hx)
      · exact a
      · exact absurd ((hreg p hp).1 a) ((T.edge_face_disjoint _ f₁).notMem_of_mem_left hx)
  -- smoothness
  have hsp : ∀ p ∈ seamDisc, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ p ∧
      MarkedSurface.IsPositiveFrame (Φ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ p (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ p (0, 1)) := by
    intro p hp
    have transfer : ∀ G : ℝ × ℝ → S.carrier, Φ =ᶠ[𝓝 p] G →
        (ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ G p ∧
          MarkedSurface.IsPositiveFrame (G p) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G p (1, 0))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G p (0, 1))) →
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ p ∧
          MarkedSurface.IsPositiveFrame (Φ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ p (1, 0))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ p (0, 1)) := by
      rintro G heq ⟨hG, hGp⟩
      refine ⟨hG.congr_of_eventuallyEq heq, ?_⟩
      rw [heq.mfderiv_eq, heq.eq_of_nhds]
      exact hGp
    rcases lt_trichotomy p.2 0 with a | a | a
    · refine transfer _ (eventually_of_mem ((isOpen_lt continuous_snd continuous_const).mem_nhds a)
        fun r hr => if_neg (not_le.2 hr)) (T.face_comp_smooth_positive f₂ ?_ ?_ ?_)
      · exact (hL₂.contDiffAt _ (hcase₂ p hp a)).comp p
          (hh₂.contDiffOn.contDiffAt (isOpen_seamDisc.mem_nhds hp)).neg
      · exact hL₂.bijOn.mapsTo (hcase₂ p hp a)
      · have hd := (hh₂.contDiffOn.contDiffAt (isOpen_seamDisc.mem_nhds hp)).differentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        rw [show fderiv ℝ (fun r => L₂ (-h₂ r)) p =
            (fderiv ℝ L₂ (-h₂ p)).comp (-fderiv ℝ h₂ p) from
          (((hL₂.contDiffAt _ (hcase₂ p hp a)).differentiableAt (by simp)).hasFDerivAt.comp p
            hd.hasFDerivAt.neg).fderiv, det_comp_coord]
        refine mul_pos (hL₂.det_pos _ (hcase₂ p hp a)) ?_
        rw [det_prod_eq]
        simp only [neg_apply, Prod.fst_neg, Prod.snd_neg, neg_mul_neg]
        exact det_prod_eq (fderiv ℝ h₂ p) ▸ hh₂.det_pos p hp
    · have hpO : p ∈ O := by
        rw [show p = (p.1, 0) from Prod.ext rfl a]
        exact hOs _ (hI p hp a)
      obtain ⟨hX, hY⟩ := hcase₀ p hp a
      have hh₁p : ContDiffAt ℝ ∞ h₁ p := hh₁.contDiffOn.contDiffAt (isOpen_seamDisc.mem_nhds hp)
      have hΨp : ContDiffAt ℝ ∞ Ψ₁ (h₁ p) := hΨ₁.contDiffAt (hO₁.mem_nhds (hOm₁ hpO))
      refine transfer _ (eventually_of_mem (hO.mem_nhds hpO) fun r hr => ?_)
        (T.band_comp_smooth_positive B (hΨp.comp p hh₁p) ?_)
      · rcases le_total 0 r.2 with b | b
        · exact (hΦup ⟨show r.1 ^ 2 + r.2 ^ 2 ≤ 1 from le_of_lt (hOd hr), b⟩).trans (hupB r hr b)
        · exact (hΦdn ⟨show r.1 ^ 2 + r.2 ^ 2 ≤ 1 from le_of_lt (hOd hr), b⟩).trans (hdnB r hr b)
      · rw [fderiv_comp p (hΨp.differentiableAt (by simp)) (hh₁p.differentiableAt (by simp)),
          ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
        refine mul_pos ?_ (hh₁.det_pos p hp)
        show 0 < (fderiv ℝ Ψ₁ (h₁ p)).det
        rw [show h₁ p = ((h₁ p).1, 0) from Prod.ext rfl hY, det_prod_eq,
          (deriv_eq_fderiv_fst ((hΨ₁.contDiffAt (hO₁.mem_nhds (hO₁s _ hX))).differentiableAt
            (by simp)) (eventually_of_mem (isOpen_Ioo.mem_nhds hX) hg₁)).2, mul_zero, sub_zero]
        exact mul_pos (hu₁ _ hX) (hs₁ _ hX)
    · refine transfer _ (eventually_of_mem ((isOpen_lt continuous_const continuous_snd).mem_nhds a)
        fun r hr => if_pos (le_of_lt hr)) (T.face_comp_smooth_positive f₁ ?_ ?_ ?_)
      · exact (hL₁.contDiffAt _ (hcase₁ p hp a)).comp p
          (hh₁.contDiffOn.contDiffAt (isOpen_seamDisc.mem_nhds hp))
      · exact hL₁.bijOn.mapsTo (hcase₁ p hp a)
      · rw [show fderiv ℝ (fun r => L₁ (h₁ r)) p = (fderiv ℝ L₁ (h₁ p)).comp (fderiv ℝ h₁ p) from
          (((hL₁.contDiffAt _ (hcase₁ p hp a)).differentiableAt (by simp)).hasFDerivAt.comp p
            ((hh₁.contDiffOn.contDiffAt (isOpen_seamDisc.mem_nhds hp)).differentiableAt
              (by simp)).hasFDerivAt).fderiv, det_comp_coord]
        exact mul_pos (hL₁.det_pos _ (hcase₁ p hp a)) (hh₁.det_pos p hp)
  -- the boundary
  have hoff : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 → p ∉ seamDisc := fun p hp hd =>
    (show p.1 ^ 2 + p.2 ^ 2 < 1 from hd).ne hp
  have hupArc : ∀ a : ℝ, ∀ p ∈ quarterArc a 1, T.face f₁ (L₁ p) = Φ p := fun a p hp => by
    rw [hΦ_def]
    simp only [if_pos (show 0 ≤ p.2 by linarith [hp.2.1]), hup_def, hh₁.eq_self p (hoff p hp.2.2)]
  have hdnArc : ∀ a : ℝ, ∀ p ∈ quarterArc a (-1), T.face f₂ (L₂ (-p)) = Φ p := fun a p hp => by
    rw [hΦ_def]
    simp only [if_neg (show ¬0 ≤ p.2 by linarith [hp.2.1]), hdn_def,
      hh₂.eq_self p (hoff p hp.2.2)]
  have hneg : ∀ a : ℝ, BijOn (fun p : ℝ × ℝ => -p) (quarterArc a (-1)) (quarterArc (-a) 1) :=
    fun a => by
      refine ⟨fun p ⟨h1, h2, h3⟩ => ⟨?_, ?_, ?_⟩, neg_injective.injOn,
        fun p ⟨h1, h2, h3⟩ => ⟨-p, ⟨?_, ?_, ?_⟩, neg_neg p⟩⟩
      all_goals simp only [Prod.fst_neg, Prod.snd_neg, neg_sq, neg_mul, mul_neg, one_mul,
        neg_neg] at *
      all_goals linarith
  have hlift : ∀ {k : Fin 3} {L : ℝ × ℝ → EuclideanPlane} {c : ℝ → ℝ × ℝ}, IsTriangleHalf k L →
      Continuous c → MapsTo c (Ioo 0 1) seamUpper → c 1 = (0, 1) →
      Tendsto (fun y => L (c y)) (𝓝[<] 1) (𝓝 (stdTriangleVertex (k + 2))) := by
    intro k L c hL hc hm h1
    rw [← hL.top, ← h1]
    exact (hL.continuousOn _ (h1 ▸ (⟨show (0 : ℝ) ^ 2 + 1 ^ 2 ≤ 1 by norm_num,
      show (0 : ℝ) ≤ 1 from zero_le_one⟩ : ((0, 1) : ℝ × ℝ) ∈ seamUpper))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto 1).mono_left nhdsWithin_le_nhds,
        eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hm⟩)
  have hpt : ∀ y : ℝ, y ∈ Ioo (-1 : ℝ) 1 → ((0, y) : ℝ × ℝ) ∈ seamDisc := fun y hy =>
    show (0 : ℝ) ^ 2 + y ^ 2 < 1 by nlinarith [hy.1, hy.2]
  refine ⟨Φ, hcont, hinj, fun p hp => (hsp p hp).1.contMDiffWithinAt, fun p hp => (hsp p hp).2,
    himage, hequator, ((T.face_side f₁ _).comp hL₁.northEast).congr (hupArc 1),
    ((T.face_side f₁ _).comp hL₁.northWest).congr (hupArc (-1)),
    ((T.face_side f₂ _).comp (hL₂.northEast.comp (by simpa using hneg (-1)))).congr (hdnArc (-1)),
    ((T.face_side f₂ _).comp (hL₂.northWest.comp (hneg 1))).congr (hdnArc 1), ?_, ?_, ?_, ?_⟩
  · rw [hΦ_def]
    simp only [zero_le_one, if_true, hup_def, hh₁.eq_self ((0, 1) : ℝ × ℝ) (hoff _ (by norm_num)),
      hL₁.top]
  · rw [hΦ_def]
    simp only [show ¬(0 : ℝ) ≤ -1 by norm_num, if_false, hdn_def,
      hh₂.eq_self ((0, -1) : ℝ × ℝ) (hoff _ (by norm_num))]
    simp [hL₂.top]
  · refine ⟨fun y => L₁ (h₁ (0, y)), fun y hy => ?_, hlift hL₁
      (hh₁.continuous.comp (Continuous.prodMk_right 0)) (fun y hy => hh₁.mapsTo_seamUpper
        ⟨show (0 : ℝ) ^ 2 + y ^ 2 ≤ 1 by nlinarith [hy.1, hy.2], hy.1.le⟩)
      (hh₁.eq_self _ (hoff _ (by norm_num)))⟩
    exact ⟨hL₁.bijOn.mapsTo (hcase₁ _ (hpt y ⟨by linarith [hy.1], hy.2⟩) hy.1),
      (if_pos (c := 0 ≤ ((0, y) : ℝ × ℝ).2) hy.1.le).symm⟩
  · refine ⟨fun y => L₂ (-h₂ (0, y)), fun y hy => ?_, ?_⟩
    · exact ⟨hL₂.bijOn.mapsTo (hcase₂ _ (hpt y ⟨hy.1, by linarith [hy.2]⟩) hy.2),
        (if_neg (c := 0 ≤ ((0, y) : ℝ × ℝ).2) (not_le.2 hy.2)).symm⟩
    · have h := hlift hL₂ (c := fun y => -h₂ (0, -y))
        ((hh₂.continuous.comp ((Continuous.prodMk_right 0).comp continuous_neg)).neg)
        (fun y hy => hh₂.mapsTo_neg_seamLower
          ⟨show (0 : ℝ) ^ 2 + (-y) ^ 2 ≤ 1 by nlinarith [hy.1, hy.2],
            show -y ≤ 0 by linarith [hy.1]⟩)
        (show -h₂ (0, -1) = (0, 1) by
          rw [hh₂.eq_self _ (hoff _ (by norm_num))]
          simp)
      have hmap : Tendsto (fun y : ℝ => -y) (𝓝[>] (-1)) (𝓝[<] 1) := by
        refine tendsto_nhdsWithin_iff.2 ⟨by simpa using
          ((continuous_neg.tendsto (-1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ)))),
          eventually_of_mem self_mem_nhdsWithin fun y hy => ?_⟩
        show -y < 1
        linarith [show -1 < y from hy]
      simpa [comp_def] using h.comp hmap

end IdealTriangulation

end Canon
