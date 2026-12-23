/-
The relative Kauffman skein module of the cylinder: the straight link of the framed points.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Layers
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Monotone

/-!
# The straight link of the framed points

For framed points that can be stacked, the chords from the framed points on the line `y = 1` to
their mirror images form a relative link, which is straight near its ends.  It is the unit of
the stacking product.

## Main results

* `Skein.RelKauffmanCylinder.IsStackPts.eq_one_of_zero`: a framed point lies on one of the two
  lines.
* `Skein.RelKauffmanCylinder.injective_fderivWithin_chordRect`: rectangles along chords are
  immersed.
* `Skein.RelKauffmanCylinder.isStraightLink_straightSet`: the straight link is a straight link.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

variable {k : ℕ} {ξ : Fin k → ℝ → E3}

/-- A framed point whose centre lies on the line `x = 0`, `y = 1` lies on this line. -/
theorem IsStackPts.eq_one_of_zero (hξ : IsStackPts ξ) {i : Fin k} (h : ξ i 0 1 = 1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : ξ i t 1 = 1 := by
  rcases hξ.eq_one_or i ht with h1 | h1
  · exact h1
  · exfalso
    have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hc : ContinuousOn (fun τ => ξ i τ 1) (Icc (-1 : ℝ) 1) :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn
        (contMDiffOn_iff_contDiffOn.1 (hξ.framed.1 i)).continuousOn
    have hsub : uIcc 0 t ⊆ Icc (-1 : ℝ) 1 := uIcc_subset_Icc h00 ht
    have hiv := intermediate_value_uIcc (hc.mono hsub)
    have h0 : (0 : ℝ) ∈ uIcc (ξ i 0 1) (ξ i t 1) := by
      rw [h, h1]
      exact ⟨by simp, by simp⟩
    obtain ⟨τ, hτ, hτ0⟩ := hiv h0
    rcases hξ.eq_one_or i (hsub hτ) with h2 | h2 <;> simp only [h2] at hτ0 <;> norm_num at hτ0

/-- **Rectangles along chords are immersed.**  Let `ζ` be a smooth arc on the line `x = 0`,
`y = 1` with nowhere vanishing velocity and `φ` a function with positive derivative.  The map
sending `(s, t)` to the point `ζ (-t)` moved by `φ s` in the negative direction of the second
coordinate axis has injective differential at every point of the rectangle. -/
theorem injective_fderivWithin_chordRect {ζ : ℝ → E3} (hζ : ContDiffOn ℝ ∞ ζ (Icc (-1 : ℝ) 1))
    (hζ' : ∀ τ ∈ Icc (-1 : ℝ) 1, derivWithin ζ (Icc (-1) 1) τ ≠ 0)
    (hone : ∀ τ ∈ Icc (-1 : ℝ) 1, ζ τ 1 = 1) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ w, 0 < deriv φ w) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (fderivWithin ℝ
      (fun q : ℝ × ℝ => ζ (-q.2) - φ q.1 • (EuclideanSpace.single 1 1 : E3))
      (Icc 0 1 ×ˢ Icc (-1) 1) p) := by
  set F : ℝ × ℝ → E3 := fun q => ζ (-q.2) - φ q.1 • (EuclideanSpace.single 1 1 : E3) with hF
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
    (uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_Icc (by norm_num))) p hp
  have hFs : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (hζ.comp contDiff_snd.neg.contDiffOn fun q hq => hneg _ hq.2).sub
      ((hφ.comp contDiff_fst).smul contDiff_const).contDiffOn
  have hFd : DifferentiableWithinAt ℝ F (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
    hFs.differentiableOn (by simp) p hp
  have hF1 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F q 1 = 1 - φ q.1 := fun q hq => by
    simp [hF, hone _ (hneg _ hq.2)]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  -- the first component vanishes: the level
  have hR : HasFDerivAt (fun x : E3 => x 1) (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)
      (F p) := (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  have hlev : HasFDerivWithinAt (fun q : ℝ × ℝ => 1 - φ q.1)
      ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).comp
        (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
    (hR.comp_hasFDerivWithinAt p hFd.hasFDerivWithinAt).congr (fun q hq => (hF1 q hq).symm)
      (hF1 p hp).symm
  have hlev' : HasFDerivAt (fun q : ℝ × ℝ => 1 - φ q.1)
      ((-deriv φ p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => φ q.1)
        ((deriv φ p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hφ.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
    have h3 := h2.const_sub 1
    rwa [← neg_smul] at h3
  have hv1 : v.1 = 0 := by
    have h2 := DFunLike.congr_fun (hud.eq hlev hlev'.hasFDerivWithinAt) v
    rw [ContinuousLinearMap.comp_apply, hv] at h2
    have h3 : -deriv φ p.1 * v.1 = 0 := by simpa using h2.symm
    exact (mul_eq_zero.1 h3).resolve_left (neg_ne_zero.2 (hφ' _).ne')
  -- the second component vanishes: the velocity of the arc
  have hline : HasDerivWithinAt (fun τ : ℝ => F (p.1, τ))
      (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p (0, 1)) (Icc (-1) 1) p.2 := by
    have h2 : HasDerivWithinAt (fun τ : ℝ => (p.1, τ)) ((0 : ℝ), (1 : ℝ)) (Icc (-1) 1) p.2 :=
      (hasDerivWithinAt_const p.2 _ p.1).prodMk (hasDerivWithinAt_id p.2 _)
    have h3 : MapsTo (fun τ : ℝ => ((p.1, τ) : ℝ × ℝ)) (Icc (-1 : ℝ) 1)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun τ hτ => ⟨hp.1, hτ⟩
    exact hFd.hasFDerivWithinAt.comp_hasDerivWithinAt p.2 h2 h3
  have hdζ : DifferentiableWithinAt ℝ ζ (Icc (-1) 1) (-p.2) :=
    hζ.differentiableOn (by simp) _ (hneg _ hp.2)
  have hvel : HasDerivWithinAt (fun τ : ℝ => F (p.1, τ))
      ((-1 : ℝ) • derivWithin ζ (Icc (-1) 1) (-p.2)) (Icc (-1) 1) p.2 := by
    have h3 : HasDerivWithinAt (fun τ : ℝ => -τ) (-1) (Icc (-1) 1) p.2 :=
      (hasDerivWithinAt_id p.2 (Icc (-1 : ℝ) 1)).neg
    have h4 : HasDerivWithinAt (fun τ : ℝ => ζ (-τ))
        ((-1 : ℝ) • derivWithin ζ (Icc (-1) 1) (-p.2)) (Icc (-1) 1) p.2 :=
      hdζ.hasDerivWithinAt.scomp p.2 h3 fun τ hτ => hneg τ hτ
    exact h4.sub_const (φ p.1 • (EuclideanSpace.single 1 1 : E3))
  have hud2 : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) p.2 :=
    uniqueDiffOn_Icc (by norm_num) p.2 hp.2
  have h5 := hud2.eq_deriv _ hline hvel
  have hv' : v = v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext
    · simpa using hv1
    · simp
  rw [hv', map_smul, h5] at hv
  have hv2 : v.2 = 0 :=
    (smul_eq_zero.1 hv).resolve_right (smul_ne_zero (by norm_num) (hζ' _ (hneg _ hp.2)))
  exact Prod.ext hv1 hv2

/-- **The straight link is a straight link.**  For framed points that can be stacked, the chords
over the framed points form a relative link of the cylinder, with one rectangle from each framed
point on the line `y = 1` to its mirror image, which runs along the chord at unit speed to the
depth `1 / 4` at both ends. -/
theorem isStraightLink_straightSet (hξ : IsStackPts ξ) :
    IsStraightLink ξ (1 / 4) (straightSet ξ) := by
  classical
  obtain ⟨φ, hφ, hφ', hφ0, hφ1⟩ := exists_smooth_interp (m₁ := 1) (m₂ := 1) (q₁ := 0) (q₂ := 1)
    (a := 1 / 4) (b := 3 / 4) one_pos one_pos (by norm_num) (by norm_num)
  have hmono : StrictMono φ := strictMono_of_deriv_pos hφ'
  have hφz : φ 0 = 0 := by
    rw [hφ0 0 (by norm_num)]
    ring
  have hφo : φ 1 = 2 := by
    rw [hφ1 1 (by norm_num)]
    ring
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  -- the framed points on the line `y = 1`
  set m : ℕ := Fintype.card {i : Fin k // ξ i 0 1 = 1} with hm
  set en : Fin m ≃ {i : Fin k // ξ i 0 1 = 1} := (Fintype.equivFin _).symm with hen
  set a : Fin m → ℝ × ℝ → E3 := fun j p =>
    ξ (en j).1 (-p.2) - φ p.1 • (EuclideanSpace.single 1 1 : E3) with ha
  -- the rectangles in coordinates
  have hcoord : ∀ j s, ∀ t ∈ Icc (-1 : ℝ) 1,
      a j (s, t) = !₂[0, 1 - φ s, ξ (en j).1 (-t) 2] := by
    intro j s t ht
    ext l
    fin_cases l
    · simp [ha, hξ.line _ _ (hneg t ht)]
    · simp [ha, hξ.eq_one_of_zero (en j).2 (hneg t ht)]
    · simp [ha]
  have hsq : ∀ j s, ∀ t ∈ Icc (-1 : ℝ) 1, a j (s, t) = chordPoint (φ s) (ξ (en j).1 (-t)) := by
    intro j s t ht
    rw [hcoord j s t ht, chordPoint_eq_of_line hξ _ (hneg t ht),
      hξ.eq_one_of_zero (en j).2 (hneg t ht), mul_one]
  -- the mirror images
  choose σ hσ using hξ.mirror
  have hend1 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (1, t) = ξ (σ (en j).1) t := fun j t ht => by
    rw [hsq j 1 t ht, hφo, hσ _ t ht]
  have hend0 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ (en j).1 (-t) := fun j t ht => by
    simp [ha, hφz]
  have hφI : ∀ s ∈ Icc (0 : ℝ) 1, φ s ∈ Icc (0 : ℝ) 2 := fun s hs =>
    ⟨hφz ▸ hmono.monotone hs.1, hφo ▸ hmono.monotone hs.2⟩
  have hsmooth : ∀ j, ContDiffOn ℝ ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    intro j
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ξ (en j).1 (-p.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      (contMDiffOn_iff_contDiffOn.1 (hξ.framed.1 (en j).1)).comp
        contDiff_snd.neg.contDiffOn fun p hp => hneg _ hp.2
    exact h1.sub ((hφ.comp contDiff_fst).smul contDiff_const).contDiffOn
  refine ⟨0, m, fun i => i.elim0, a, ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun j => (hsmooth j).contMDiffOn,
    fun j p hp => ?_, fun j j' p hp p' hp' e => ?_, fun i => i.elim0, fun j p hp => ?_,
    fun j => ⟨(en j).1, σ (en j).1, fun t ht => ⟨hend0 j t ht, hend1 j t ht⟩⟩, fun i => ?_⟩,
    fun j s hs t ht => ⟨?_, ?_⟩, ?_⟩
  · -- the rectangles are immersed
    rw [mfderivWithin_eq_fderivWithin]
    refine injective_fderivWithin_chordRect (contMDiffOn_iff_contDiffOn.1 (hξ.framed.1 (en j).1))
      (fun τ hτ h0 => ?_) (fun τ hτ => hξ.eq_one_of_zero (en j).2 hτ) hφ hφ' hp
    have h1 : fderivWithin ℝ (ξ (en j).1) (Icc (-1) 1) τ ≠ 0 := by
      have h2 := hξ.framed.2.1 (en j).1 τ hτ
      rwa [mfderivWithin_eq_fderivWithin] at h2
    refine h1 (ContinuousLinearMap.ext_ring ?_)
    rw [fderivWithin_derivWithin, h0]
    simp
  · -- the rectangles are embedded and pairwise disjoint
    rw [hcoord j p.1 p.2 hp.2, hcoord j' p'.1 p'.2 hp'.2] at e
    have e1 : 1 - φ p.1 = 1 - φ p'.1 := by
      have := congrArg (fun r : E3 => r 1) e
      simpa using this
    have hs : p.1 = p'.1 := hmono.injective (by linarith)
    have e2 : ξ (en j).1 (-p.2) = ξ (en j').1 (-p'.2) := by
      have h1 := hsq j 0 p.2 hp.2
      have h2 := hsq j' 0 p'.2 hp'.2
      rw [hφz] at h1 h2
      have h3 : a j (0, p.2) = a j' (0, p'.2) := by
        rw [hcoord j 0 p.2 hp.2, hcoord j' 0 p'.2 hp'.2]
        have := congrArg (fun r : E3 => r 2) e
        simp only [hφz] at this ⊢
        ext l
        fin_cases l
        · simp
        · simp
        · simpa using this
      rw [hend0 j p.2 hp.2, hend0 j' p'.2 hp'.2] at h3
      exact h3
    obtain ⟨hi, ht⟩ := hξ.framed.2.2.1 _ _ _ (hneg _ hp.2) _ (hneg _ hp'.2) e2
    exact ⟨en.injective (Subtype.ext hi), Prod.ext hs (neg_injective ht)⟩
  · -- the rectangles lie in the cylinder and meet its boundary in their ends
    have hlid := hξ.lid (en j).1 (-p.2) (hneg _ hp.2)
    have hφp := hφI p.1 hp.1
    have hc := hcoord j p.1 p.2 hp.2
    have c0 : a j p 0 = 0 := by rw [show a j p = a j (p.1, p.2) from rfl, hc]; simp
    have c1 : a j p 1 = 1 - φ p.1 := by rw [show a j p = a j (p.1, p.2) from rfl, hc]; simp
    have c2 : a j p 2 = ξ (en j).1 (-p.2) 2 := by
      rw [show a j p = a j (p.1, p.2) from rfl, hc]; simp
    refine ⟨⟨by rw [c0, c1]; nlinarith [hφp.1, hφp.2], by rw [c2]; exact hlid.1.le,
      by rw [c2]; exact hlid.2.le⟩, fun h => ?_, fun h => ?_⟩
    · by_contra hcon
      rw [not_or] at hcon
      have h0 : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hcon.1)
      have h1 : p.1 < 1 := lt_of_le_of_ne hp.1.2 hcon.2
      have hφ0' : 0 < φ p.1 := hφz ▸ hmono h0
      have hφ1' : φ p.1 < 2 := hφo ▸ hmono h1
      refine notMem_regionBoundary_of_mem_interior (mem_interior_cyl_of_lt ?_ ?_ ?_) h
      · rw [c0, c1]
        nlinarith
      · rw [c2]
        exact hlid.1
      · rw [c2]
        exact hlid.2
    · rcases h with h | h
      · have : a j p = ξ (en j).1 (-p.2) := by
          rw [show a j p = a j (p.1, p.2) from rfl, h, hend0 j p.2 hp.2]
        rw [this]
        exact hξ.framed.2.2.2 _ _ (hneg _ hp.2)
      · have : a j p = ξ (σ (en j).1) p.2 := by
          rw [show a j p = a j (p.1, p.2) from rfl, h, hend1 j p.2 hp.2]
        rw [this]
        exact hξ.framed.2.2.2 _ _ hp.2
  · -- every framed point is an end
    rcases hξ.eq_one_or i h00 with h | h
    · refine ⟨en.symm ⟨i, h⟩, Or.inl ?_⟩
      rw [hend0 _ 0 h00, Equiv.apply_symm_apply, neg_zero]
    · have hm1 := hσ i 0 h00
      rw [neg_zero] at hm1
      have htop : ξ (σ i) 0 1 = 1 := by
        rw [hm1, (chordPoint_apply 2 (ξ i 0)).2.1, h]
        norm_num
      refine ⟨en.symm ⟨σ i, htop⟩, Or.inr ?_⟩
      rw [hsq _ 1 0 h00, Equiv.apply_symm_apply, hφo, neg_zero, hm1]
      ext l
      fin_cases l
      · simp [chordPoint]
      · simp [chordPoint]
        ring
      · simp [chordPoint]
  · -- straight at the end `s = 0`
    rw [hsq j s t ht, hend0 j t ht, hφ0 s (by linarith [hs.2])]
    ring_nf
  · -- straight at the end `s = 1`
    rw [hsq j (1 - s) t ht, hsq j 1 t ht, hφ1 (1 - s) (by linarith [hs.2]), hφo]
    ext l
    fin_cases l
    · simp [chordPoint]
    · simp [chordPoint]
      ring
    · simp [chordPoint]
  · -- the set swept out
    rw [straightSet_eq_lineSet hξ]
    have hb : bandSet (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ × ℝ → E3) = ∅ := by
      ext x
      simp [bandSet]
    rw [hb, empty_union]
    ext x
    constructor
    · rintro ⟨hx0, hx1, i, t, ht, hx2⟩
      -- the framed point on the line `y = 1` at the height of `x`
      obtain ⟨i₁, t₁, ht₁, htop, hz⟩ : ∃ i₁, ∃ t₁ ∈ Icc (-1 : ℝ) 1,
          ξ i₁ 0 1 = 1 ∧ ξ i₁ t₁ 2 = x 2 := by
        rcases hξ.eq_one_or i h00 with h | h
        · exact ⟨i, t, ht, h, hx2.symm⟩
        · have hm1 := hσ i 0 h00
          rw [neg_zero] at hm1
          have htop : ξ (σ i) 0 1 = 1 := by
            rw [hm1, (chordPoint_apply 2 (ξ i 0)).2.1, h]
            norm_num
          refine ⟨σ i, -t, hneg t ht, htop, ?_⟩
          rw [hσ i (-t) (hneg t ht), neg_neg, (chordPoint_apply 2 (ξ i t)).2.2, hx2]
      have hc : ContinuousOn φ (Icc (0 : ℝ) 1) := hφ.continuous.continuousOn
      have hiv := intermediate_value_Icc zero_le_one hc
      rw [hφz, hφo] at hiv
      obtain ⟨s, hs, hsx⟩ := hiv (show 1 - x 1 ∈ Icc (0 : ℝ) 2 from
        ⟨by linarith [hx1.2], by linarith [hx1.1]⟩)
      refine ⟨en.symm ⟨i₁, htop⟩, s, -t₁, hs.1, hs.2, by rw [abs_neg]; exact abs_le.2 ht₁, ?_⟩
      rw [hcoord _ s (-t₁) (hneg t₁ ht₁), Equiv.apply_symm_apply, neg_neg, hsx]
      ext l
      fin_cases l
      · simpa using hx0.symm
      · simp
      · simpa using hz
    · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
      have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
      have hφs := hφI s ⟨hs0, hs1⟩
      rw [hcoord j s t ht']
      exact ⟨by simp, ⟨by simp; linarith [hφs.2], by simp; linarith [hφs.1]⟩,
        (en j).1, -t, hneg t ht', by simp⟩

end RelKauffmanCylinder

end Skein
