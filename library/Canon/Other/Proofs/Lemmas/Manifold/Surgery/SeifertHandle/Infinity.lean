import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.Foldings

/-!
# The handle far out

Far out in the plane the drawn-in coordinates are those of the plain chart, so near the puncture
the identification of the complements is the identity of the coordinates.

## Main results

* `Canon.SeifertHandle.exteriorHomeomorph_endCoord`
-/

noncomputable section

open Set

namespace Canon.SeifertHandle

theorem far_cases {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (h : 8 ≤ max p.1 p.2.1) :
    3 ≤ |(toHalfFun p).1| ∨ 1 ≤ |(toHalfFun p).2.2| ∨ (toHalfFun p).2.1 ≤ -1 ∨
      2 ≤ (toHalfFun p).2.1 := by
  obtain ⟨u, v, φ⟩ := p
  obtain ⟨hu, hv, hφ0, hφ1⟩ := hp
  simp only at h hu hv hφ0 hφ1
  rcases le_or_gt 3 |u - v| with hw | hw
  · exact Or.inl hw
  obtain ⟨hw0, hw1⟩ := abs_lt.1 hw
  have hm : 5 ≤ min u v := by
    rcases max_cases u v with ⟨e, -⟩ | ⟨e, -⟩ <;> exact le_min (by linarith) (by linarith)
  show _ ∨ 1 ≤ |(1 - |2 * φ - 1|) * min u v| ∨ 1 / 2 + (2 * φ - 1) * (1 / 2 + min u v) ≤ -1 ∨
    2 ≤ 1 / 2 + (2 * φ - 1) * (1 / 2 + min u v)
  rcases le_total (|2 * φ - 1|) (1 / 2) with hj | hj
  · exact Or.inr (Or.inl ((by nlinarith : (1 : ℝ) ≤ _).trans (le_abs_self _)))
  · rcases le_abs.1 hj with hj | hj
    · exact Or.inr (Or.inr (Or.inr (by nlinarith)))
    · exact Or.inr (Or.inr (Or.inl (by nlinarith)))

theorem firstMap_eq_toHalfFun {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (h : 8 ≤ max p.1 p.2.1) :
    firstMap p = toHalfFun p := by
  have hc := far_cases hp h
  have hE := ellipseChartFun_eq_toHalfFun hc
  have hN : (21 / 20 : ℝ) < ellipseSize p.1 p.2.2 ∨ 1 / 10 ≤ p.2.1 := by
    rcases le_max_iff.1 h with h' | h'
    · exact Or.inl (by linarith [(abs_le.1 (le_ellipseSize (u := p.1) (φ := p.2.2)).1).2])
    · exact Or.inr (by linarith)
  have ht : p ∉ diamondTube := fun ht => by
    have h1 : |ellipseSize p.1 p.2.2 - 1| + p.2.1 ≤ 1 / 20 := ht
    have h2 : 0 ≤ p.2.1 := hp.2.1
    rcases hN with h' | h'
    · linarith [le_abs_self (ellipseSize p.1 p.2.2 - 1)]
    · linarith [abs_nonneg (ellipseSize p.1 p.2.2 - 1)]
  have hd : pushDown (tubeProfile p.1 p.2.2) p.2.1 = p.2.1 := by
    rcases hN with h' | h'
    · rw [tubeProfile, max_eq_left (by linarith [le_abs_self (ellipseSize p.1 p.2.2 - 1)]),
        pushDown_zero]
    · rw [pushDown, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith [(tubeProfile_mem p.1 p.2.2).2]))]
      ring
  rw [firstMap, if_neg ht, outerMap, hd]
  simp only [Prod.mk.eta, hE]
  have hτ : 0 ≤ (toHalfFun p).2.2 := toHalfFun_mem hp
  set q := toHalfFun p
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show pushUp (tentProfile q.1 q.2.1) q.2.2 = q.2.2
  by_cases hX : 1 ≤ |bandAcross q.1|
  · rw [tentProfile, max_eq_left (by linarith), zero_mul, mul_zero, pushUp_zero]
  obtain ⟨hX0, hX1⟩ := abs_lt.1 (not_le.1 hX)
  simp only [bandAcross] at hX0 hX1
  have hb : bandHeight q.1 ≤ 1 := max_le (by linarith) (by norm_num)
  have hpos := bandHeight_pos q.1
  have hG : ∀ _ : 1 / 2 ≤ |q.2.1 / bandHeight q.1 - 1 / 2|, tentProfile q.1 q.2.1 = 0 :=
    fun h0 => by rw [tentProfile, max_eq_left (b := 1 / 2 - _) (by linarith), mul_zero, mul_zero]
  rcases hc with hc | hc | hc | hc
  · exfalso
    rcases le_abs.1 hc with hc | hc <;> linarith
  · rw [pushUp, max_eq_left (by linarith [abs_of_nonneg hτ])]; ring
  · rw [hG (le_abs.2 (Or.inr (by
      linarith [div_nonpos_of_nonpos_of_nonneg (show q.2.1 ≤ 0 by linarith) hpos.le]))),
      pushUp_zero]
  · rw [hG (le_abs.2 (Or.inl (by
      linarith [(one_le_div hpos).2 (show bandHeight q.1 ≤ q.2.1 by linarith)]))), pushUp_zero]

theorem sourceMap_eq_toHalfFun {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (h : 8 ≤ max p.1 p.2.1) :
    sourceMap p = toHalfFun p := by
  have hE := ellipseChartFun_eq_toHalfFun (far_cases hp h)
  have h' : 8 ≤ max (boxExchange p).1 (boxExchange p).2.1 := by
    show 8 ≤ max p.2.1 p.1
    rwa [max_comm]
  have hE' := ellipseChartFun_eq_toHalfFun (far_cases (boxExchange_mem hp) h')
  by_cases hs : 0 ≤ (ellipseChartFun p).1
  · rw [sourceMap, if_pos hs, firstMap_eq_toHalfFun hp h]
  · rw [sourceMap, if_neg hs, firstMap_eq_toHalfFun (boxExchange_mem hp) h', ← hE',
      ellipseChartFun_boxExchange, halfExchange_halfExchange, hE]

theorem notMem_arcs_of_far {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (h : 8 ≤ max p.1 p.2.1) :
    p ∈ sourceDomain := by
  refine ⟨hp, ?_⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rw [h1] at h
    have := (abs_le.1 (le_ellipseSize (u := p.1) (φ := p.2.2)).1).2
    rcases le_max_iff.1 h with h | h <;> linarith
  · simp only [boxExchange] at h1 h2
    rw [h1] at h
    have := (abs_le.1 (le_ellipseSize (u := p.2.1) (φ := 1 - p.2.2)).1).2
    rcases le_max_iff.1 h with h | h <;> linarith

theorem coe_domainHomeomorph_of_far {k : ℝ × ℝ × ℝ} (hk : k ∈ squareBox)
    (h : 8 ≤ max (toQuadrantFun k).1 (toQuadrantFun k).2.1) :
    (domainHomeomorph ⟨toQuadrantFun k, notMem_arcs_of_far (toQuadrantFun_mem hk) h⟩ :
      ℝ × ℝ × ℝ) = k := by
  rw [coe_domainHomeomorph]
  show targetInv (sourceMap (toQuadrantFun k)) = k
  rw [sourceMap_eq_toHalfFun (toQuadrantFun_mem hk) h]
  conv_lhs => rw [← interpolation_eq_self (far_cases (toQuadrantFun_mem hk) h)]
  exact targetInv_targetMap hk

/-- Near the puncture the identification is the identity of the coordinates. -/
theorem exteriorHomeomorph_endCoord {p : ℂ} (hp : p ≠ 0) (hs : ‖p‖ < 1 / 100) (ζ : Circle) :
    ∃ (h : (endCoord p, ζ) ∈ curvesᶜ)
      (h' : (Circle.exp (Real.pi * p.re), Circle.exp (Real.pi * p.im)) ≠ (1 : Circle × Circle)),
      (exteriorHomeomorph ⟨_, h⟩ : Product) = (⟨_, h'⟩, ζ) := by
  have ha : |p.re| < 1 / 100 := (Complex.abs_re_le_norm p).trans_lt hs
  have hb : |p.im| < 1 / 100 := (Complex.abs_im_le_norm p).trans_lt hs
  have hm : 0 < max |p.re| |p.im| := by
    by_contra hc
    obtain ⟨h1, h2⟩ := max_le_iff.1 (not_lt.1 hc)
    exact hp (Complex.ext (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 h2))
  set k : ℝ × ℝ × ℝ := (|p.re|, |p.im|, halfAngle ζ) with hk
  have hkm : k ∈ squareBox := ⟨⟨abs_nonneg _, by show |p.re| ≤ 1; linarith⟩,
    ⟨abs_nonneg _, by show |p.im| ≤ 1; linarith⟩, hm, halfAngle_mem _⟩
  have hfar : 8 ≤ max (toQuadrantFun k).1 (toQuadrantFun k).2.1 := by
    show 8 ≤ max (|p.re| * (1 - |p.im|) / max |p.re| |p.im| ^ 2)
      (|p.im| * (1 - |p.re|) / max |p.re| |p.im| ^ 2)
    have hM : max |p.re| |p.im| < 1 / 100 := max_lt ha hb
    rcases max_cases |p.re| |p.im| with ⟨e, -⟩ | ⟨e, -⟩
    · refine le_max_of_le_left ((le_div_iff₀ (pow_pos hm 2)).2 ?_)
      rw [e] at hm hM ⊢; nlinarith
    · refine le_max_of_le_right ((le_div_iff₀ (pow_pos hm 2)).2 ?_)
      rw [e] at hm hM ⊢; nlinarith
  obtain ⟨σ, h0, h1, h2⟩ := exists_signs p.re p.im (ζ : ℂ).im
  have hx : planeSheet σ (toQuadrantFun k) = (endCoord p, ζ) := by
    have e0 := signed_abs h0
    have e1 := signed_abs h1
    refine Prod.ext (Complex.ext ?_ ?_) (arcPoint_halfAngle h2)
    · show signed (σ 0) (|p.re| * (1 - |p.im|) / max |p.re| |p.im| ^ 2) =
        p.re * (1 - |p.im|) / max |p.re| |p.im| ^ 2
      conv_rhs => rw [← e0]
      cases σ 0 <;> simp [signed, neg_div]
    · show signed (σ 1) (|p.im| * (1 - |p.re|) / max |p.re| |p.im| ^ 2) =
        p.im * (1 - |p.re|) / max |p.re| |p.im| ^ 2
      conv_rhs => rw [← e1]
      cases σ 1 <;> simp [signed, neg_div]
  have hy : productSheet σ ⟨k, hkm⟩ = (⟨(Circle.exp (Real.pi * p.re), Circle.exp (Real.pi * p.im)),
      by
        have h := arcPoint_pair_ne_one (σ := σ) hkm
        rw [show arcPoint (σ 0) k.1 = Circle.exp (Real.pi * p.re) by
            rw [arcPoint, hk]; congr 1; conv_rhs => rw [← signed_abs h0]
            cases σ 0 <;> simp [signed],
          show arcPoint (σ 1) k.2.1 = Circle.exp (Real.pi * p.im) by
            rw [arcPoint, hk]; congr 1; conv_rhs => rw [← signed_abs h1]
            cases σ 1 <;> simp [signed]] at h
        exact h⟩, ζ) := by
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (arcPoint_halfAngle h2)
    · show arcPoint (σ 0) |p.re| = Circle.exp (Real.pi * p.re)
      rw [arcPoint]; congr 1; conv_rhs => rw [← signed_abs h0]
      cases σ 0 <;> simp [signed]
    · show arcPoint (σ 1) |p.im| = Circle.exp (Real.pi * p.im)
      rw [arcPoint]; congr 1; conv_rhs => rw [← signed_abs h1]
      cases σ 1 <;> simp [signed]
  set K : sourceDomain := ⟨toQuadrantFun k, notMem_arcs_of_far (toQuadrantFun_mem hkm) hfar⟩
  have hmem : (endCoord p, ζ) ∈ curvesᶜ := hx ▸ (planeFolding.sheet σ K).2
  refine ⟨hmem, ?_, ?_⟩
  · exact ((congrArg (fun q : Product => (q.1 : Circle × Circle)) hy).symm.trans_ne
      (arcPoint_pair_ne_one hkm) :)
  · rw [show (⟨(endCoord p, ζ), hmem⟩ : ↥curvesᶜ) = planeFolding.sheet σ K from Subtype.ext hx.symm,
      exteriorHomeomorph_sheet]
    refine Eq.trans ?_ hy
    show productSheet σ _ = productSheet σ _
    congr 1
    exact Subtype.ext (coe_domainHomeomorph_of_far hkm hfar)

end Canon.SeifertHandle

end
