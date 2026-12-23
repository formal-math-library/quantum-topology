import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabPiece
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStrands
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabTopBraidMotion

/-!
# An exchange on top of a straight band, cut below the exchange

Below the exchange a straight band with its top ends exchanged is the band. The part below the
level where the exchange begins, stretched, has the framed points of the band with its levels
changed, as above it there are only standard lines. The part above, stretched, consists of the
strands of the exchange.

## Main results

* `Canon.IsStraightBand.eventually_pieces_topBraid`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

namespace IsStraightBand

/-- A band that above a level consists of standard lines has, cut above that level and stretched,
the framed points of a homotopic band. -/
theorem exists_isSlabPiece_of_lines (h : IsStraightBand e γ W) {c η : ℝ} (hc : c < 1)
    (hη : 1 - η < c) (h0 : 0 < 1 - η) (hline : IsLineLevel m (slabFramedPoints γ W) 1 η) :
    ∃ γ' W', IsSlabPiece 0 c (slabFramedPoints γ W) e γ' W' ∧
      SlabHomotopic e (γ, W) (γ', W') := by
  set a₀ := 1 - η with ha₀
  have hc0 : 0 < c := h0.trans hη
  have hac : a₀ / c < 1 := (div_lt_one hc0).2 hη
  obtain ⟨φ, hφ, hlow, -⟩ := exists_isLevelReparam_ends (p := c⁻¹) (r := 1) (a := a₀) (b := 1)
    h0.le (hη.trans hc) le_rfl (inv_pos.2 hc0) one_pos (by
      rw [inv_mul_eq_div]; linarith)
  obtain ⟨γ', W', hb, hom, hpts⟩ := h.toIsSlabBand.exists_levelPoint hφ
  refine ⟨γ', W', ⟨hb, ?_⟩, hom⟩
  have hI : ∀ x ∈ slabFramedPoints γ W, x.1 2 ∈ Icc (0 : ℝ) 1 := fun x hx => by
    obtain ⟨d, t, ht, rfl⟩ := mem_slabFramedPoints.1 hx
    exact h.apply_two_mem_Icc d ht
  have hs : ∀ z, levelStretch 0 c z = z / c := fun z => by simp [levelStretch_eq]
  have hsame : ∀ x ∈ slabFramedPoints γ W, x.1 2 ≤ a₀ →
      levelPoint φ x = levelPoint (levelStretch 0 c) x := fun x hx hz => by
    obtain ⟨e1, e2⟩ := hlow _ ⟨(hI x hx).1, hz⟩
    simp [levelPoint, hs, e1, e2, deriv_levelStretch, inv_mul_eq_div]
  have hbelow : ∀ x ∈ slabFramedPoints γ W, a₀ < x.1 2 →
      ∃ j : Fin m, x = linePoint j (x.1 2) := fun x hx hz =>
    hline.eq_line x hx (abs_le.2 ⟨by linarith, by linarith [(hI x hx).2]⟩)
  have ha : φ a₀ = a₀ / c := by rw [(hlow a₀ ⟨h0.le, le_rfl⟩).1, inv_mul_eq_div]
  rw [hpts]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases le_or_gt (x.1 2) a₀ with hz | hz
    · rw [hsame x hx hz]
      exact mem_slabPiece hx ⟨(hI x hx).1, hz.trans hη.le⟩
    · obtain ⟨j, hj⟩ := hbelow x hx hz
      have hu : φ (x.1 2) ∈ Icc (a₀ / c) 1 := by
        rw [← ha, ← hφ.map_one]
        have hm := hφ.strictMonoOn.monotoneOn
        exact ⟨hm ⟨h0.le, (hη.trans hc).le⟩ (hI x hx) hz.le,
          hm (hI x hx) ⟨zero_le_one, le_rfl⟩ (hI x hx).2⟩
      have hlo : a₀ ≤ c * φ (x.1 2) := by
        have := mul_le_mul_of_nonneg_left hu.1 hc0.le
        rwa [mul_div_cancel₀ _ hc0.ne'] at this
      have hhi : c * φ (x.1 2) ≤ c := mul_le_of_le_one_right hc0.le hu.2
      have hmem : linePoint j (c * φ (x.1 2)) ∈ slabFramedPoints γ W :=
        hline.line_mem j _ ⟨h0.le.trans hlo, hhi.trans hc.le⟩
          (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [hj, levelPoint_linePoint]
      convert mem_slabPiece (p := 0) (q := c) hmem
        (by simpa using ⟨h0.le.trans hlo, hhi⟩) using 1
      rw [levelPoint_linePoint, hs, mul_div_cancel_left₀ _ hc0.ne']
  · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
    rcases le_or_gt (x.1 2) a₀ with hz' | hz'
    · exact ⟨x, hx, hsame x hx hz'⟩
    · obtain ⟨j, hj⟩ := hbelow x hx hz'
      obtain ⟨z, hz'', hφz⟩ := intermediate_value_Icc (hη.trans hc).le
        hφ.contDiff.continuous.continuousOn (show x.1 2 / c ∈ Icc (φ a₀) (φ 1) from
          ⟨ha ▸ (div_le_div_iff_of_pos_right hc0).2 hz'.le,
            hφ.map_one.symm ▸ (div_le_one hc0).2 hz.2⟩)
      refine ⟨_, hline.line_mem j z ⟨h0.le.trans hz''.1, hz''.2⟩
        (abs_le.2 ⟨by linarith [hz''.1], by linarith [hz''.2]⟩), ?_⟩
      rw [levelPoint_linePoint, hφz]
      conv_rhs => rw [hj, levelPoint_linePoint, hs]

/-- For thin exchanges on top of a straight band the part below the exchange has the framed points
of the band itself and the part above those of the strands, both stretched. -/
theorem eventually_pieces_topBraid (h : IsStraightBand e γ W) (π : Equiv.Perm (Fin m))
    (flag : Fin a × Fin 2 → Bool) (hex : IsExchange π fun j => flag (e.symm (.inr j))) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ K in atTop,
      let e' := e.trans ((Equiv.refl _).sumCongr π)
      let T := fun p => tangleBoundaryPoint (e' p) 0
      let A := topBraidCurve e η T (pushSigns K flag) γ
      let AW := topBraidField e η T (pushSigns K flag) γ W
      η < 1 ∧ IsStraightBand e' A AW ∧
        IsSlabPiece (1 - η) 1 (slabFramedPoints A AW) (permEnds π)
          (strandCurve (braidStrandX π) (braidStrandY K fun j => flag (e.symm (.inr j))))
          (fun _ _ => sightVector) ∧
        ∃ γ₀ W₀, IsSlabPiece 0 (1 - η) (slabFramedPoints A AW) e γ₀ W₀ ∧
          SlabHomotopic e (γ, W) (γ₀, W₀) := by
  set σ := fun j => flag (e.symm (.inr j))
  set e' := e.trans ((Equiv.refl _).sumCongr π)
  set T : Fin a × Fin 2 → ℝ := fun p => tangleBoundaryPoint (e' p) 0
  obtain ⟨η₀, hη₀, hwin⟩ := h.straight
  have hX : ∀ p : Fin a × Fin 2,
      γ (.inl p.1) ((p.2 : ℕ) : ℝ) 0 = tangleBoundaryPoint (e p) 0 := fun p => by
    rw [(hwin p.1 p.2 _ (by simpa using hη₀)).1]
    simp [endLine]
  have hright : ∀ p, (e' p).isRight = (e p).isRight := fun p => by
    simp only [e', Equiv.trans_apply]
    rcases e p with j | j <;> rfl
  have hnum : IsEndNumbering (fun p => (e p).isRight)
      (fun p => if (e p).isRight then T p else tangleBoundaryPoint (e p) 0) e' := by
    refine ⟨hright, fun j k hjk => ?_, fun j k hjk => ?_⟩ <;>
      simpa [T, e', tangleBoundaryPoint] using hjk
  have hmono : ∀ j k, j < k → flag (e.symm (.inr j)) = flag (e.symm (.inr k)) →
      T (e.symm (.inr j)) < T (e.symm (.inr k)) := fun j k hjk hf => by
    have hle : π j < π k := by
      rcases lt_trichotomy (π j) (π k) with hlt | heq | hgt
      · exact hlt
      · exact absurd (π.injective heq) hjk.ne
      · obtain ⟨h1, h2⟩ := hex j k hjk hgt
        exact Bool.noConfusion (h1.symm.trans (hf.trans h2))
    show tangleBoundaryPoint (e' _) 0 < tangleBoundaryPoint (e' _) 0
    simpa [e', tangleBoundaryPoint] using hle
  have hdouble : Tendsto (fun η : ℝ => 2 * η) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul continuous_id).tendsto' _ _ (mul_zero _)),
      eventually_mem_nhdsWithin.mono fun η (hη : (0 : ℝ) < η) =>
        mem_Ioi.2 (mul_pos two_pos hη)⟩
  filter_upwards [(SlabHomotopic.refl (p := (γ, W)) h.toIsSlabBand).eventually_topBraid hnum hmono,
    hdouble.eventually h.eventually_isLineLevel,
    Ioo_mem_nhdsGT (lt_min hη₀ (show (0 : ℝ) < 1 / 4 by norm_num))]
    with η hη hline hηI
  obtain ⟨hη1, hη2⟩ := lt_min_iff.1 hηI.2
  replace hline := hline.2
  filter_upwards [hη, eventually_gt_atTop (0 : ℝ)] with K ⟨hz, _⟩ hK
  set S := pushSigns K flag
  set A := topBraidCurve e η T S γ
  set AW := topBraidField e η T S γ W
  have hband : IsStraightBand e' A AW := h.topBraid hz hright fun p => by
    simp only [e', Equiv.trans_apply]
    rcases hp : e p with j | j <;> simp [T, e', hp, tangleBoundaryPoint]
  have hlev : ∀ d t, A d t 2 = γ d t 2 := fun d t => by
    rcases d with i | i <;> simp [A, topBraidCurve, endShear]
  -- below the exchange nothing moves
  have hlow : ∀ d, ∀ t, γ d t 2 ≤ 1 - η → (A d t, AW d t) = (γ d t, W d t) := by
    intro d t hle
    rcases d with i | i
    · obtain ⟨h1, h2⟩ := endShear_eq_zero hz.pos (shearData e T S γ i t).1
        (shearData e T S γ i t).2 (z := γ (.inl i) t 2) (by linarith [hz.pos])
      simp [A, AW, topBraidCurve, topBraidField, h1, h2]
    · rfl
  -- above it the top ends run along the sheared lines
  set X : Fin m → ℝ → E × E := fun j z =>
    (!₂[braidStrandX π j ((z - (1 - η)) / η), braidStrandY K σ j ((z - (1 - η)) / η), z],
      sightVector) with hXdef
  have hkey : ∀ j : Fin m, ∀ z ∈ Icc (1 - η) 1, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1,
      (γ (.inl i) t, W (.inl i) t) = linePoint j z ∧ (A (.inl i) t, AW (.inl i) t) = X j z := by
    intro j z hz'
    obtain ⟨⟨i, b⟩, hp⟩ : ∃ p, e.symm (.inr j) = p := ⟨_, rfl⟩
    have hep : e (i, b) = .inr j := by rw [← hp, e.apply_symm_apply]
    have hs : slabEndParam b (endTimeAt b (1 - z)) = 1 - z := slabEndParam_endTimeAt b _
    have habs : |endTimeAt b (1 - z) - ((b : ℕ) : ℝ)| < η₀ := by
      rw [endTimeAt, add_sub_cancel_left, abs_mul,
        show |endDir b| = 1 by fin_cases b <;> norm_num [endDir], one_mul, abs_lt]
      constructor <;> linarith [hz'.1, hz'.2]
    obtain ⟨hγ, hW⟩ := hwin i b _ habs
    rw [hs, hep] at hγ
    have hline' : (γ (.inl i) (endTimeAt b (1 - z)), W (.inl i) (endTimeAt b (1 - z))) =
        linePoint j z := by
      refine Prod.ext ?_ hW
      rw [hγ]
      ext r
      fin_cases r <;> simp [endLine, linePoint, tangleBoundaryPoint, faceSign]
    refine ⟨i, endTimeAt b (1 - z),
      endTimeAt_mem_Icc ⟨by linarith [hz'.2], by linarith [hz'.1]⟩,
      hline', ?_⟩
    have hsd : shearData e T S γ i (endTimeAt b (1 - z)) =
        (((π j : ℕ) : ℝ) - (j : ℕ), if σ j then -K else K) := by
      rw [shearData_eq (b := b) (by rw [hs]; linarith [hz'.1]), if_pos (by simp [hep]), hX (i, b)]
      simp [T, e', S, σ, pushSigns, hep, hp, tangleBoundaryPoint]
    have h1 : γ (.inl i) (endTimeAt b (1 - z)) = (linePoint j z).1 := congrArg Prod.fst hline'
    have h2 : W (.inl i) (endTimeAt b (1 - z)) = sightVector := hW
    have hP : braidProfile η z = braidProfile 1 ((z - (1 - η)) / η) := by simp [braidProfile]
    have hB : braidBump η z = braidBump 1 ((z - (1 - η)) / η) := by simp [braidBump]
    simp only [A, AW, topBraidCurve, topBraidField, hsd, h1, h2, hXdef]
    refine Prod.ext ?_ (by simp [sightVector])
    ext r
    fin_cases r <;>
      simp [linePoint, endShear, braidStrandX, braidStrandY, hP, hB, add_assoc]
  have hcover : ∀ d, ∀ t ∈ slabTimes d, 1 - η ≤ γ d t 2 →
      ∃ j : Fin m, (A d t, AW d t) = X j (γ d t 2) := by
    intro d t ht hge
    have hle := (h.apply_two_mem_Icc d ht).2
    obtain ⟨j, hj⟩ := hline.eq_line (γ d t, W d t) (mem_slabFramedPoints.2 ⟨d, t, ht, rfl⟩)
      (abs_le.2 ⟨by show _ ≤ γ d t 2 - 1; linarith [hz.pos], by
        show γ d t 2 - 1 ≤ _; linarith [hz.pos]⟩)
    obtain ⟨i, s, hs, h1, h2⟩ := hkey j _ ⟨hge, hle⟩
    obtain ⟨rfl, hts⟩ := h.eq_imp d (.inl i) t ht s hs (congrArg Prod.fst (hj.trans h1.symm))
    rcases hts with rfl | ⟨⟨i', hi'⟩, -⟩
    · exact ⟨j, h2⟩
    · exact absurd hi' (by simp)
  have hstretch : ∀ j u, levelPoint (levelStretch (1 - η) 1) (X j ((1 - η) + η * u)) =
      (strandCurve (braidStrandX π) (braidStrandY K σ) (.inl j) u, sightVector) := fun j u => by
    refine Prod.ext ?_ ?_ <;> ext r <;> fin_cases r <;>
      simp [levelPoint, hXdef, strandCurve, sightVector, levelStretch_eq, hz.pos.ne']
  refine ⟨by linarith, hband, ⟨(hex.isPushedStrands hK).isStraightBand.toIsSlabBand, ?_⟩, ?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨d, u, hu, rfl⟩ := mem_slabFramedPoints.1 hy
      rcases d with j | j
      swap
      · exact j.elim0
      have hI : (1 - η) + η * u ∈ Icc (1 - η) 1 := by
        have hu' : u ∈ Icc (0 : ℝ) 1 := hu
        constructor <;> nlinarith [hu'.1, hu'.2, hz.pos]
      obtain ⟨i, t, ht, -, h2⟩ := hkey j _ hI
      rw [← hstretch j u, ← h2]
      refine mem_slabPiece (mem_slabFramedPoints.2 ⟨.inl i, t, ht, rfl⟩) ?_
      rw [h2]
      simpa [hXdef] using hI
    · rintro ⟨_, ⟨hx, hzx⟩, rfl⟩
      obtain ⟨d, t, ht, rfl⟩ := mem_slabFramedPoints.1 hx
      have hzx' : γ d t 2 ∈ Icc (1 - η) 1 := hlev d t ▸ hzx
      obtain ⟨j, hj⟩ := hcover d t ht hzx'.1
      have hγu : (1 - η) + η * ((γ d t 2 - (1 - η)) / η) = γ d t 2 := by
        field_simp [hz.pos.ne']; ring
      rw [hj, ← hγu, hstretch]
      refine mem_slabFramedPoints.2 ⟨.inl j, _, ⟨?_, ?_⟩, rfl⟩
      · exact div_nonneg (by linarith [hzx'.1]) hz.pos.le
      · rw [div_le_one hz.pos]; linarith [hzx'.2]
  · obtain ⟨γ₀, W₀, hp, hom⟩ := h.exists_isSlabPiece_of_lines (c := 1 - η) (η := 2 * η)
      (by linarith [hz.pos]) (by linarith [hz.pos]) (by linarith) hline
    refine ⟨γ₀, W₀, ⟨hp.band, hp.framedPoints_eq.trans ?_⟩, hom⟩
    ext y
    constructor
    · rintro ⟨_, ⟨hx, hzx⟩, rfl⟩
      obtain ⟨d, t, ht, rfl⟩ := mem_slabFramedPoints.1 hx
      rw [← hlow d t hzx.2]
      exact mem_slabPiece (mem_slabFramedPoints.2 ⟨d, t, ht, rfl⟩) (by
        show A d t 2 ∈ _; rw [hlev]; exact hzx)
    · rintro ⟨_, ⟨hx, hzx⟩, rfl⟩
      obtain ⟨d, t, ht, rfl⟩ := mem_slabFramedPoints.1 hx
      have hzx' : γ d t 2 ∈ Icc 0 (1 - η) := hlev d t ▸ hzx
      rw [hlow d t hzx'.2]
      exact mem_slabPiece (mem_slabFramedPoints.2 ⟨d, t, ht, rfl⟩) hzx'

end IsStraightBand

end Canon
