import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.BetaPush
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Bands
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerGraph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# A chart along an arc across a region

Two boxes at the edge of a region, centred on two closed sets which do not meet in them, are
joined: the first is moved by an isotopy of the region and of a small square at the second centre,
which avoids the outer half of that square, until it meets the second set; the first hit above the
axis is straightened. This gives a chart onto the plane in which the two sets are `y = 0` and
`y = 1`, reached from the side of the region.

## Main results

* `Canon.Floer.Heegaard.exists_segmentChart`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

/-- A connected set less a closed set, which within it lies in an open set, stays connected if
the part of the open set in it does. -/
theorem isPreconnected_diff {X : Type*} [TopologicalSpace X] {R L K : Set X}
    (hR : IsPreconnected R) (hL : IsOpen L) (hK : IsClosed K) (hKL : K ∩ R ⊆ L)
    (hLK : IsPreconnected ((L ∩ R) \ K)) : IsPreconnected (R \ K) := by
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → R \ K ⊆ u ∪ v → (R \ K) ∩ (u ∩ v) = ∅ →
      ((R \ K) ∩ u).Nonempty → ((R \ K) ∩ v).Nonempty → ¬ (L ∩ R) \ K ⊆ u := by
    intro u v hu hv hcov hd ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩ hsub
    have hcov' : R ⊆ (u ∪ L) ∪ (v \ K) := fun z hz => by
      by_cases hzK : z ∈ K
      · exact Or.inl (Or.inr (hKL ⟨hzK, hz⟩))
      · exact (hcov ⟨hz, hzK⟩).imp Or.inl fun h => ⟨h, hzK⟩
    obtain ⟨z, hzR, hzu, hzv, hzK⟩ := hR (u ∪ L) (v \ K) (hu.union hL) (hv.sdiff hK) hcov'
      ⟨a, ha.1, Or.inl hau⟩ ⟨b, hb.1, hbv, hb.2⟩
    rcases hzu with h | h
    · exact (hd.subset ⟨⟨hzR, hzK⟩, h, hzv⟩ : z ∈ (∅ : Set X)).elim
    · exact (hd.subset ⟨⟨hzR, hzK⟩, hsub ⟨⟨h, hzR⟩, hzK⟩, hzv⟩ : z ∈ (∅ : Set X)).elim
  intro u v hu hv hcov hun hvn
  by_contra hd
  rw [not_nonempty_iff_eq_empty] at hd
  have hsub : (L ∩ R) \ K ⊆ R \ K := fun z hz => ⟨hz.1.2, hz.2⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hLK u v hu hv (hsub.trans hcov)
    (subset_empty_iff.1 (hd ▸ inter_subset_inter_left _ hsub)) with h | h
  · exact key u v hu hv hcov hd hun hvn h
  · exact key v u hv hu (union_comm u v ▸ hcov) (inter_comm u v ▸ hd) hvn hun h

end Canon


namespace Canon.Floer.Heegaard

open Examples (E2)
open Nice

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : ManifoldOrientation (𝓡 2) S}

/-- A closed set `B` at a centred box on the boundary of the open connected set `R` is joined to a
closed set `A` at another by a chart onto the plane in which they are `y = 0` and `y = 1`, with
the strip between them in `R`, entered at either end from the upper half of the box. -/
theorem exists_segmentChart [T2Space S] {A B Z R : Set S} (hA : IsClosed A) (hRo : IsOpen R)
    (hRc : IsPreconnected R) (hR : R ⊆ (A ∪ B ∪ Z)ᶜ)
    (hRcomp : ∀ T : Set S, IsPreconnected T → T ⊆ (A ∪ B ∪ Z)ᶜ → (T ∩ R).Nonempty → T ⊆ R)
    {ε' : ℝ} {cq : OpenPartialHomeomorph S E2} (hε' : 0 < ε') (hcqp : IsPositiveChart o cq)
    (hcqt : cq.target = {w | |w 0| < ε' ∧ |w 1| < ε'})
    (hcqc : ∀ z ∈ cq.source, (z ∈ A ↔ cq z 1 = 0) ∧ z ∉ B ∧ z ∉ Z)
    (hcqR : ∀ z ∈ cq.source, 0 < cq z 1 → z ∈ R)
    {ε : ℝ} {cp : OpenPartialHomeomorph S E2} (hε : 0 < ε) (hcpp : IsPositiveChart o cp)
    (hcpt : cp.target = {w | |w 0| < ε ∧ |w 1| < ε})
    (hcpc : ∀ z ∈ cp.source, (z ∈ B ↔ cp z 1 = 0) ∧ z ∉ A ∧ z ∉ Z)
    (hcpR : ∀ z ∈ cp.source, 0 < cp z 1 → z ∈ R)
    (hcpK : ∀ z ∈ cp.source,
      z ∉ cq.symm '' {w | |w 0| ≤ ε' / 2 ∧ -(ε' / 2) ≤ w 1 ∧ w 1 ≤ 0}) :
    ∃ (c : OpenPartialHomeomorph S E2) (x₀ x₁ : ℝ), IsPositiveChart o c ∧ c.target = univ ∧
      (∀ z ∈ c.source, z ∉ Z ∧ (z ∈ A ↔ c z 1 = 1) ∧ (z ∈ B ↔ c z 1 = 0)) ∧
      (∀ v : E2, v 1 ∈ Ioo 0 1 → c.symm v ∈ R) ∧ |x₀| < ε ∧ |x₁| < ε' ∧
      c.symm !₂[0, 0] = cp.symm !₂[x₀, 0] ∧ c.symm !₂[0, 1] = cq.symm !₂[x₁, 0] ∧
      (∀ᶠ w in 𝓝[>] 0, cp.symm !₂[x₀, w] ∈ c.source ∧ 0 < c (cp.symm !₂[x₀, w]) 1) ∧
      ∀ᶠ w in 𝓝[>] 0, cq.symm !₂[x₁, w] ∈ c.source ∧ c (cq.symm !₂[x₁, w]) 1 < 1 := by
  have hlc := ChartedSpace.locallyConnectedSpace E2 S
  -- the square at the second set and its lower half removed from the region
  set a := ε' / 2 with ha
  set Klow : Set E2 := {w | |w 0| ≤ a ∧ -a ≤ w 1 ∧ w 1 ≤ 0}
  set Vbox : Set E2 := {w | |w 0| < a ∧ |w 1| < a}
  have hmemt : ∀ w : E2, |w 0| < ε' → |w 1| < ε' → w ∈ cq.target := fun w h0 h1 => by
    rw [hcqt]; exact ⟨h0, h1⟩
  have hKt : Klow ⊆ cq.target := fun w ⟨h0, h1, h2⟩ =>
    hmemt w (by linarith) (by rw [abs_lt]; constructor <;> linarith)
  have hVt : Vbox ⊆ cq.target := fun w ⟨h0, h1⟩ => hmemt w (by linarith) (by linarith)
  have hVo : IsOpen Vbox :=
    (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)
  have hconv : ∀ I J : Set ℝ, Convex ℝ I → Convex ℝ J →
      Convex ℝ {w : E2 | w 0 ∈ I ∧ w 1 ∈ J} := fun I J hI hJ =>
    (hI.linear_preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).toLinearMap).inter
      (hJ.linear_preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap)
  have himg : ∀ {T : Set E2}, T ⊆ cq.target → Convex ℝ T → IsPreconnected (cq.symm '' T) :=
    fun hT hc => hc.isPreconnected.image _ (cq.continuousOn_symm.mono hT)
  set K := cq.symm '' Klow
  set V := cq.symm '' Vbox
  have hKc : IsCompact K := by
    refine IsCompact.image_of_continuousOn (isCompact_of_isClosed_isBounded ?_
      ((isBounded_closedBall (x := (0 : E2)) (r := 2 * a)).subset fun w hw => ?_))
      (cq.continuousOn_symm.mono hKt)
    · exact (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
        ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
          (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const))
    · obtain ⟨h0, h1, h2⟩ := hw
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sqrt_le_left (by linarith), Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos h2]
      nlinarith [abs_nonneg (w 0), sq_abs (w 0)]
  have hKsrc : K ⊆ cq.source := fun z ⟨w, hw, e⟩ => e ▸ cq.map_target (hKt hw)
  have hVsrc : V ⊆ cq.source := fun z ⟨w, hw, e⟩ => e ▸ cq.map_target (hVt hw)
  have hKmem : ∀ {z}, z ∈ cq.source → (z ∈ K ↔ cq z ∈ Klow) := fun {z} hz =>
    ⟨fun ⟨w, hw, e⟩ => by rwa [← e, cq.right_inv (hKt hw)], fun h => ⟨_, h, cq.left_inv hz⟩⟩
  have hVmem : ∀ {z}, z ∈ cq.source → (z ∈ V ↔ cq z ∈ Vbox) := fun {z} hz =>
    ⟨fun ⟨w, hw, e⟩ => by rwa [← e, cq.right_inv (hVt hw)], fun h => ⟨_, h, cq.left_inv hz⟩⟩
  have hVopen : IsOpen V := cq.isOpen_image_symm_of_subset_target hVo hVt
  have hVc : IsPreconnected V := himg hVt (by
    rw [show Vbox = {w : E2 | w 0 ∈ Ioo (-a) a ∧ w 1 ∈ Ioo (-a) a} by
      ext w; simp [Vbox, abs_lt]]
    exact hconv _ _ (convex_Ioo _ _) (convex_Ioo _ _))
  -- the region less the lower half is connected
  set Llow : Set E2 := {w | w 0 ∈ Ioo (-ε') ε' ∧ w 1 ∈ Ioo (-ε') 0}
  have hLt : Llow ⊆ cq.target := fun w ⟨h0, h1⟩ => hmemt w (abs_lt.2 h0)
    (abs_lt.2 ⟨h1.1, by linarith [h1.2]⟩)
  have hLcompl : cq.symm '' Llow ⊆ (A ∪ B ∪ Z)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hcqc _ (cq.map_target (hLt hw))
    rw [cq.right_inv (hLt hw)] at h1
    exact fun h => h.elim (fun h => h.elim (fun h => hw.2.2.ne (h1.1 h)) h2) h3
  have hKR : K ∩ R ⊆ cq.symm '' Llow := by
    rintro _ ⟨⟨w, hw, rfl⟩, hR'⟩
    obtain ⟨h1, -⟩ := hcqc _ (cq.map_target (hKt hw))
    rw [cq.right_inv (hKt hw)] at h1
    obtain ⟨h0, hl, hr⟩ := hw
    have hne : w 1 ≠ 0 := fun h =>
      hR hR' (Or.inl (Or.inl (h1.2 h)))
    exact ⟨w, ⟨abs_lt.1 (by linarith), by linarith, lt_of_le_of_ne hr hne⟩, rfl⟩
  have hRK : IsPreconnected (R \ K) := by
    refine isPreconnected_diff hRc (cq.isOpen_image_symm_of_subset_target ?_ hLt) hKc.isClosed
      hKR ?_
    · exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
    by_cases hne : (cq.symm '' Llow ∩ R).Nonempty
    · obtain ⟨z, hzL, hzR⟩ := hne
      rw [inter_eq_left.2 (hRcomp _
        (himg hLt (hconv _ _ (convex_Ioo _ _) (convex_Ioo _ _))) hLcompl ⟨z, hzL, hzR⟩)]
      have e : cq.symm '' Llow \ K = cq.symm '' {w | w 0 ∈ Ioo (-ε') (-a) ∧ w 1 ∈ Ioo (-ε') 0} ∪
          cq.symm '' {w | w 0 ∈ Ioo (-ε') ε' ∧ w 1 ∈ Ioo (-ε') (-a)} ∪
          cq.symm '' {w | w 0 ∈ Ioo a ε' ∧ w 1 ∈ Ioo (-ε') 0} := by
        ext y
        constructor
        · rintro ⟨⟨w, ⟨h0, h1⟩, rfl⟩, hy⟩
          by_cases c1 : w 0 < -a
          · exact Or.inl (Or.inl ⟨w, ⟨⟨h0.1, c1⟩, h1⟩, rfl⟩)
          by_cases c2 : a < w 0
          · exact Or.inr ⟨w, ⟨⟨c2, h0.2⟩, h1⟩, rfl⟩
          · refine Or.inl (Or.inr ⟨w, ⟨h0, h1.1, lt_of_not_ge fun h => hy ⟨w, ?_, rfl⟩⟩, rfl⟩)
            exact ⟨abs_le.2 ⟨not_lt.1 c1, not_lt.1 c2⟩, h, h1.2.le⟩
        · have hne : ∀ w ∈ Llow, ¬ (|w 0| ≤ a ∧ -a ≤ w 1) → cq.symm w ∈ cq.symm '' Llow \ K :=
            fun w hw hn => ⟨⟨w, hw, rfl⟩, fun h => hn
              (let h' := (hKmem (cq.map_target (hLt hw))).1 h
               by rw [cq.right_inv (hLt hw)] at h'; exact ⟨h'.1, h'.2.1⟩)⟩
          rintro ((⟨w, ⟨h0, h1⟩, rfl⟩ | ⟨w, ⟨h0, h1⟩, rfl⟩) | ⟨w, ⟨h0, h1⟩, rfl⟩)
          · exact hne w ⟨⟨h0.1, by linarith [h0.2]⟩, h1⟩ fun h => by
              linarith [(abs_le.1 h.1).1, h0.2]
          · exact hne w ⟨h0, h1.1, by linarith [h1.2]⟩ fun h => by linarith [h.2, h1.2]
          · exact hne w ⟨⟨by linarith [h0.1], h0.2⟩, h1⟩ fun h => by
              linarith [(abs_le.1 h.1).2, h0.1]
      have hpc : ∀ p q r s : ℝ, -ε' ≤ p → q ≤ ε' → -ε' ≤ r → s ≤ 0 →
          IsPreconnected (cq.symm '' {w | w 0 ∈ Ioo p q ∧ w 1 ∈ Ioo r s}) :=
        fun p q r s hp hq hr hs => himg (fun w ⟨h0, h1⟩ => hLt
          ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, by linarith [h1.1], by linarith [h1.2]⟩)
          (hconv _ _ (convex_Ioo _ _) (convex_Ioo _ _))
      rw [e]
      refine IsPreconnected.union' ?_ (IsPreconnected.union' ?_
        (hpc _ _ _ _ le_rfl (by linarith) le_rfl le_rfl)
        (hpc _ _ _ _ le_rfl le_rfl le_rfl (by linarith)))
        (hpc _ _ _ _ (by linarith) le_rfl le_rfl le_rfl)
      · refine ⟨cq.symm !₂[3 * ε' / 4, -(3 * ε' / 4)], Or.inr ⟨_, ?_, rfl⟩, ⟨_, ?_, rfl⟩⟩ <;>
          simp [ha] <;> constructor <;> constructor <;> linarith
      · refine ⟨cq.symm !₂[-(3 * ε' / 4), -(3 * ε' / 4)], ⟨_, ?_, rfl⟩, ⟨_, ?_, rfl⟩⟩ <;>
          simp [ha] <;> constructor <;> constructor <;> linarith
    · rw [not_nonempty_iff_eq_empty.1 hne, empty_sdiff]
      exact isPreconnected_empty
  -- the set in which the box is moved
  set U₀ := (R \ K) ∪ V
  have hU₀o : IsOpen U₀ := (hRo.sdiff hKc.isClosed).union hVopen
  have htop : cq.symm !₂[0, a / 2] ∈ (R \ K) ∩ V := by
    have hm : (!₂[0, a / 2] : E2) ∈ Vbox := ⟨by simp; linarith, by
      simp; rw [abs_of_pos (by linarith)]; linarith⟩
    refine ⟨⟨hcqR _ (cq.map_target (hVt hm)) ?_, fun h => ?_⟩, ⟨_, hm, rfl⟩⟩
    · rw [cq.right_inv (hVt hm)]; simp; linarith
    · have := ((hKmem (cq.map_target (hVt hm))).1 h).2.2
      rw [cq.right_inv (hVt hm)] at this
      simp at this; linarith
  have hU₀c : IsPreconnected U₀ := hRK.union' ⟨_, htop⟩ hVc
  have hU₀B : ∀ {z}, z ∈ U₀ → z ∉ B ∧ z ∉ Z := fun {z} hz => by
    rcases hz with h | h
    · exact ⟨fun h' => hR h.1 (Or.inl (Or.inr h')), fun h' => hR h.1 (Or.inr h')⟩
    · exact (hcqc z (hVsrc h)).2
  -- the box at the first set, and the isotopy
  have hcm : ∀ w : E2, |w 0| < ε → |w 1| < ε → w ∈ cp.target := fun w h0 h1 => by
    rw [hcpt]; exact ⟨h0, h1⟩
  have hym : (!₂[0, ε / 2] : E2) ∈ cp.target :=
    hcm _ (by simpa using hε) (show |ε / 2| < ε by rw [abs_of_pos (half_pos hε)]; linarith)
  have hy : cp.symm !₂[0, ε / 2] ∈ U₀ := by
    refine Or.inl ⟨hcpR _ (cp.map_target hym) ?_, hcpK _ (cp.map_target hym)⟩
    rw [cp.right_inv hym]; simpa using hε
  have hx0 : (0 : E2) ∈ Vbox := ⟨by simp; linarith, by simp; linarith⟩
  obtain ⟨g, hg, hgy⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hU₀o hU₀c hy
    (show cq.symm 0 ∈ U₀ from Or.inr ⟨0, hx0, rfl⟩)
  obtain ⟨g', hg', hgl, hgr⟩ := hg.exists_inverse
  obtain ⟨φ, hφ⟩ := hg'.exists_diffeomorph
  set C0 := φ.toHomeomorph.toOpenPartialHomeomorph ≫ₕ cp
  have hC0p : IsPositiveChart o C0 := hcpp.comp_diffeomorph φ
    (hφ ▸ hg'.isCompactlyIsotopicToId.isOrientationPreserving)
  have hC0s : ∀ w, C0.symm w = g (cp.symm w) := fun w => by
    refine φ.injective ?_
    show φ (φ.symm (cp.symm w)) = φ (g (cp.symm w))
    rw [φ.apply_symm_apply, hφ, hgl]
  have hC0z : ∀ z, C0 z = cp (g' z) := fun z => congrArg cp (congrFun hφ z)
  have hC0src : ∀ z, z ∈ C0.source ↔ g' z ∈ cp.source := fun z => by
    show (True ∧ φ z ∈ cp.source) ↔ _
    rw [true_and, hφ]
  have hC0t : C0.target = cp.target := by
    ext w
    exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  have hfix : ∀ {z}, z ∉ U₀ → g' z = z := fun hz => hg'.apply_of_notMem hz
  have hfix' : ∀ {z}, z ∉ U₀ → g z = z := fun hz => hg.apply_of_notMem hz
  have hmaps : ∀ {z}, z ∈ U₀ → g z ∈ U₀ := fun {z} hz => by
    by_contra h
    exact h ((hgl z).symm.trans (hfix h) ▸ hz)
  have halpha : ∀ {w}, w ∈ cp.target → g (cp.symm w) ∈ A → g (cp.symm w) ∈ V := by
    intro w hw h
    by_cases hz : cp.symm w ∈ U₀
    · rcases hmaps hz with h' | h'
      · exact absurd (Or.inl (Or.inl h)) (hR h'.1)
      · exact h'
    · rw [hfix' hz] at h
      exact absurd h (hcpc _ (cp.map_target hw)).2.1
  -- the pulled back alpha edge in the box
  set O := C0.target ∩ C0.symm ⁻¹' cq.source
  set h : E2 → ℝ := fun w => cq (C0.symm w) 1
  have hOo : IsOpen O := C0.isOpen_inter_preimage_symm cq.open_source
  have hCd : ContDiffOn ℝ ∞ (cq ∘ C0.symm) O := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_of_mem_maximalAtlas hcqp.1).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hC0p.1).mono inter_subset_left) fun w hw => hw.2)
  have hh : ContDiffOn ℝ ∞ h O :=
    (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).comp_contDiffOn hCd
  have hreg : ∀ w ∈ O, h w = 0 → fderiv ℝ h w ≠ 0 := by
    intro w hw _ h0
    obtain ⟨hdiff, hdet⟩ := hC0p.det_pos hcqp
      (show C0.symm w ∈ C0.source ∩ cq.source from ⟨C0.map_target hw.1, hw.2⟩)
    rw [C0.right_inv hw.1] at hdiff hdet
    set L := fderiv ℝ (cq ∘ C0.symm) w
    have hL : ∀ z, L z 1 = 0 := fun z => by
      have e := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 _ (1 : Fin 2)).comp w hdiff.hasFDerivAt).fderiv
      rw [show ((fun v : E2 => v 1) ∘ (cq ∘ C0.symm)) = h from rfl, h0] at e
      simpa using (DFunLike.congr_fun e z).symm
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      at hdet
    simp [LinearMap.toMatrix_apply, hL] at hdet
  set Γ : Set E2 := {w | (w ∈ O ∧ h w = 0) ∧ |w 0| < ε ∧ |w 1| < ε}
  have hΓiff : ∀ w ∈ cp.target, w ∈ Γ ↔ g (cp.symm w) ∈ A := fun w hw => by
    constructor
    · rintro ⟨⟨⟨-, h2⟩, h3⟩, -⟩
      have h2' : g (cp.symm w) ∈ cq.source := hC0s w ▸ h2
      exact (hcqc _ h2').1.2 (by rw [← hC0s]; exact h3)
    · intro hA
      have hs := hVsrc (halpha hw hA)
      refine ⟨⟨⟨hC0t ▸ hw, show C0.symm w ∈ cq.source by rwa [hC0s]⟩, ?_⟩,
        by rw [hcpt] at hw; exact hw⟩
      show cq (C0.symm w) 1 = 0
      rw [hC0s]
      exact (hcqc _ hs).1.1 hA
  have haxis : ∀ x, !₂[x, 0] ∉ Γ := fun x hx => by
    have hw : (!₂[x, 0] : E2) ∈ cp.target := hC0t ▸ hx.1.1.1
    have hb : cp.symm !₂[x, 0] ∈ B :=
      (hcpc _ (cp.map_target hw)).1.2 (by rw [cp.right_inv hw]; simp)
    have := (hΓiff _ hw).1 hx
    rw [hfix' fun h' => (hU₀B h').1 hb] at this
    exact (hcpc _ (cp.map_target hw)).2.1 this
  have hclosed : ∀ w ∈ closure Γ, |w 0| < ε → |w 1| < ε → w ∈ Γ := fun w hw h0 h1 => by
    have hwt := hcm w h0 h1
    refine (hΓiff w hwt).2 ?_
    have hc : ContinuousAt (fun w => g (cp.symm w)) w := hg.contMDiff.continuous.continuousAt.comp
      (cp.continuousOn_symm.continuousAt (cp.open_target.mem_nhds hwt))
    by_contra hn
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hw _ (Filter.inter_mem
      (cp.open_target.mem_nhds hwt)
      (hc (hA.isOpen_compl.mem_nhds hn)))
    exact hy1.2 ((hΓiff y hy1.1).1 hy2)
  have hmid : !₂[0, ε / 2] ∈ Γ := by
    refine (hΓiff _ hym).2 ?_
    rw [hgy]
    exact (hcqc _ (cq.map_target (hVt hx0))).1.2 (by rw [cq.right_inv (hVt hx0)]; simp)
  obtain ⟨x₀, δ, θ, kf, hδ, hθ, hk, hkpos, hfirst⟩ :=
    exists_graph_firstHit hε hOo hh hreg (fun w => Iff.rfl) hclosed haxis hmid
  obtain ⟨N, hNp, hNs, hNt, hN, hNx⟩ := exists_graphChart hδ hθ hk hkpos
  have hN0 : N.symm !₂[0, 0] = !₂[x₀, 0] := by
    ext l; fin_cases l
    · simpa using hNx 0
    · simpa using (hN _ (N.map_target (x := !₂[0, 0]) (hNt ▸ trivial))).1.1
        (by rw [N.right_inv (hNt ▸ trivial)]; simp)
  have hN1 : N.symm !₂[0, 1] = !₂[x₀, kf x₀] := by
    ext l; fin_cases l
    · simpa using hNx 1
    · simpa [hNx 1] using (hN _ (N.map_target (x := !₂[0, 1]) (hNt ▸ trivial))).2.1.1
        (by rw [N.right_inv (hNt ▸ trivial)]; simp)
  have hNsub : ∀ {w}, w ∈ N.source → w ∈ cp.target ∧ (w ∈ Γ ↔ w 1 = kf (w 0)) := fun {w} hw => by
    rw [hNs] at hw
    obtain ⟨hb, he⟩ := hfirst w hw.1 hw.2.1 hw.2.2
    exact ⟨hcm w hb.1 hb.2, he⟩
  set ch := C0 ≫ₕ N
  have hcht : ch.target = univ := eq_univ_of_forall fun w => ⟨hNt ▸ trivial,
    hC0t ▸ (hNsub (N.map_target (hNt ▸ trivial))).1⟩
  have hback : ∀ {z}, z ∈ C0.source → g (cp.symm (C0 z)) = z := fun {z} hz => by
    rw [← hC0s]; exact C0.left_inv hz
  have hchp : IsPositiveChart o ch := hC0p.trans hNp
  have hchm : ∀ v, ch.symm v ∈ ch.source := fun v => ch.map_target (hcht ▸ trivial)
  have hchc : ∀ v, ch (ch.symm v) = v := fun v => ch.right_inv (hcht ▸ trivial)
  have hchcont : Continuous ch.symm := continuousOn_univ.1 (hcht ▸ ch.continuousOn_symm)
  have hchZ : ∀ z ∈ ch.source, z ∉ Z := fun z hl hz => by
        have h1 := (hC0src _).1 hl.1
        rw [hfix fun h' => (hU₀B h').2 hz] at h1
        exact (hcpc z h1).2.2 hz
  have hchA : ∀ z ∈ ch.source, z ∈ A ↔ ch z 1 = 1 := fun z hz => by
        show _ ↔ N (C0 z) 1 = 1
        rw [(hN (C0 z) hz.2).2.1, ← (hNsub (w := C0 z) hz.2).2, hΓiff (C0 z) (hNsub hz.2).1,
          hback hz.1]
  have hchB : ∀ z ∈ ch.source, z ∈ B ↔ ch z 1 = 0 := fun z hz => by
        show _ ↔ N (C0 z) 1 = 0
        rw [(hN (C0 z) hz.2).1]
        constructor
        · intro hb
          have hz' : z ∉ U₀ := fun h' => (hU₀B h').1 hb
          have h1 := (hC0src z).1 hz.1
          rw [hfix hz'] at h1
          rw [hC0z, hfix hz']
          exact (hcpc _ h1).1.1 hb
        · intro h0
          have hb : cp.symm (C0 z) ∈ B :=
            (hcpc _ (cp.map_target (hNsub hz.2).1)).1.2
              (by rw [cp.right_inv (hNsub hz.2).1]; exact h0)
          rw [← hback hz.1, hfix' fun h' => (hU₀B h').1 hb]
          exact hb
  have hsymm : ∀ v, ch.symm v = g (cp.symm (N.symm v)) := fun v => hC0s _
  -- the two ends of the middle segment
  have hwt : ∀ {y}, -θ * kf x₀ < y → y < (1 + θ) * kf x₀ → (!₂[x₀, y] : E2) ∈ N.source :=
    fun {y} h1 h2 => by
      rw [hNs]
      exact ⟨by simp [hδ], by simpa using h1, by simpa using h2⟩
  have hkx : 0 < kf x₀ := hkpos _ ⟨by linarith, by linarith⟩
  have hw0 : (!₂[x₀, 0] : E2) ∈ cp.target := (hNsub (hwt (by nlinarith) (by nlinarith))).1
  have hw1 : (!₂[x₀, kf x₀] : E2) ∈ N.source := hwt (by nlinarith) (by nlinarith)
  have hbase0 : cp.symm !₂[x₀, 0] ∉ U₀ := fun h' => (hU₀B h').1
    ((hcpc _ (cp.map_target hw0)).1.2 (by rw [cp.right_inv hw0]; simp))
  set p := g (cp.symm !₂[x₀, kf x₀])
  have hpA : p ∈ A :=
    (hΓiff _ (hNsub hw1).1).1 ((hNsub hw1).2.2 (by simp))
  have hpV : p ∈ V := halpha (hNsub hw1).1 hpA
  have hp1 : cq p 1 = 0 := (hcqc _ (hVsrc hpV)).1.1 hpA
  have hpB := (hVmem (hVsrc hpV)).1 hpV
  -- the segment stays off the lower half of the square at the alpha edge
  set q : ℝ → S := fun y => g (cp.symm !₂[x₀, y])
  have hqc : ContinuousOn q (Icc 0 (kf x₀)) := hg.contMDiff.continuous.comp_continuousOn
    (cp.continuousOn_symm.comp (by fun_prop : Continuous fun y : ℝ => (!₂[x₀, y] : E2)).continuousOn
      fun y hy => (hNsub (hwt (by nlinarith [hy.1]) (by nlinarith [hy.2]))).1)
  have hqA : ∀ y ∈ Ico 0 (kf x₀), q y ∉ A := fun y hy hA => by
    have hs := hwt (y := y) (by nlinarith [hy.1]) (by nlinarith [hy.2])
    have := (hNsub hs).2.1 ((hΓiff _ (hNsub hs).1).2 hA)
    simp at this
    exact hy.2.ne this
  have hqK : ∀ y ∈ Ico 0 (kf x₀), q y ∉ K := by
    have hopen : ∀ y ∈ Ico 0 (kf x₀), q y ∈ K → ∃ W ∈ 𝓝 (q y), W ⊆ K := fun y hy hK => by
      have hs := hwt (y := y) (by nlinarith [hy.1]) (by nlinarith [hy.2])
      have hqV : q y ∈ V := by
        by_contra hV
        have hn : q y ∉ U₀ := fun h' => h'.elim (fun h' => h'.2 hK) hV
        have e : cp.symm !₂[x₀, y] = q y := (hgl _).symm.trans (hfix hn)
        exact hcpK _ (cp.map_target (hNsub hs).1) (e ▸ hK)
      have hm := (hKmem (hKsrc hK)).1 hK
      have hlt : cq (q y) 1 < 0 :=
        lt_of_le_of_ne hm.2.2 fun e => hqA y hy ((hcqc _ (hKsrc hK)).1.2 e)
      refine ⟨V ∩ (cq.source ∩ cq ⁻¹' {w | w 1 < 0}), inter_mem (hVopen.mem_nhds hqV)
        ((cq.isOpen_inter_preimage (isOpen_lt (PiLp.continuous_apply 2 _ 1)
          continuous_const)).mem_nhds ⟨hKsrc hK, hlt⟩), fun z ⟨hzV, hzs, hzlt⟩ => ?_⟩
      obtain ⟨h0, h1⟩ := (hVmem hzs).1 hzV
      exact (hKmem hzs).2 ⟨h0.le, (abs_lt.1 h1).1.le, (show cq z 1 < 0 from hzlt).le⟩
    have hpre : IsPreconnected (Ico 0 (kf x₀)) := isPreconnected_Ico
    intro y hy hK
    have := Subtype.preconnectedSpace hpre
    have hcl : IsClopen {y : Ico 0 (kf x₀) | q y ∈ K} := by
      have hc : Continuous fun y : Ico 0 (kf x₀) => q y :=
        (hqc.mono Ico_subset_Icc_self).domRestrict
      refine ⟨hKc.isClosed.preimage hc, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
      obtain ⟨W, hW, hWK⟩ := hopen y y.2 hy
      exact mem_of_superset (hc.continuousAt hW) fun z hz => hWK hz
    have h0 : q 0 ∈ K := by
      have := (hcl.eq_univ ⟨⟨y, hy⟩, hK⟩).symm ▸ mem_univ (⟨0, left_mem_Ico.2 hkx⟩ : Ico 0 (kf x₀))
      exact this
    rw [show q 0 = cp.symm !₂[x₀, 0] from hfix' hbase0] at h0
    exact hcpK _ (cp.map_target hw0) h0
  -- the ends
  have hpt : (!₂[cq p 0, 0] : E2) ∈ cq.target := by
    rw [show (!₂[cq p 0, 0] : E2) = cq p by ext l; fin_cases l <;> simp [hp1]]
    exact cq.map_source (hVsrc hpV)
  have hpx : p = cq.symm !₂[cq p 0, 0] := by
    rw [show (!₂[cq p 0, 0] : E2) = cq p by ext l; fin_cases l <;> simp [hp1],
      cq.left_inv (hVsrc hpV)]
  have hS0 : ch.symm !₂[0, 0] = cp.symm !₂[x₀, 0] := by rw [hsymm, hN0, hfix' hbase0]
  have hS1 : ch.symm !₂[0, 1] = p := by rw [hsymm, hN1]
  have hx₀ : |x₀| < ε := by
    have h' : (!₂[x₀, 0] : E2) ∈ {w : E2 | |w 0| < ε ∧ |w 1| < ε} := hcpt ▸ hw0
    simpa using h'.1
  have hcq0 : |cq p 0| < ε' := by
    have := cq.map_source (hVsrc hpV)
    rw [hcqt] at this
    exact this.1
  -- near the first set the isotopy is the identity
  have hnear0 : ∀ᶠ w in 𝓝[>] (0 : ℝ), cp.symm !₂[x₀, w] ∈ ch.source ∧
      0 < ch (cp.symm !₂[x₀, w]) 1 ∧ ch (cp.symm !₂[x₀, w]) 1 < 1 ∧
      cp.symm !₂[x₀, w] ∈ R := by
    have hc : Tendsto (fun w : ℝ => cp.symm !₂[x₀, w]) (𝓝 0) (𝓝 (cp.symm !₂[x₀, 0])) :=
      (cp.continuousOn_symm.continuousAt (cp.open_target.mem_nhds hw0)).tendsto.comp
        ((by fun_prop : Continuous fun w : ℝ => (!₂[x₀, w] : E2)).tendsto 0)
    filter_upwards [(hc.eventually (hg.eventually_eq_self hbase0)).filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsGT hkx] with w hw hw3
    have hs := hwt (y := w) (by nlinarith [hw3.1]) (by nlinarith [hw3.2])
    have e : cp.symm !₂[x₀, w] = C0.symm !₂[x₀, w] := by rw [hC0s, hw]
    have hm : (!₂[x₀, w] : E2) ∈ C0.target := hC0t ▸ (hNsub hs).1
    have hC : C0 (cp.symm !₂[x₀, w]) = !₂[x₀, w] := by rw [e, C0.right_inv hm]
    refine ⟨⟨e ▸ C0.map_target hm, show C0 _ ∈ N.source by rwa [hC]⟩, ?_, ?_, ?_⟩
    · show 0 < N (C0 _) 1
      rw [hC, (hN _ hs).2.2.1]
      simpa using hw3.1
    · show N (C0 _) 1 < 1
      rw [hC, (hN _ hs).2.2.2]
      simpa using hw3.2
    · refine hcpR _ (cp.map_target (hNsub hs).1) ?_
      rw [cp.right_inv (hNsub hs).1]
      simpa using hw3.1
  have hstrip : ∀ v : E2, v 1 ∈ Ioo 0 1 → ch.symm v ∈ R := by
    have hconvS : Convex ℝ {w : E2 | w 1 ∈ Ioo 0 1} := (convex_Ioo (0 : ℝ) 1).linear_preimage
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap
    obtain ⟨w, hws, h0, h1, hwR⟩ := hnear0.exists
    refine fun v hv => hRcomp _ (hconvS.isPreconnected.image _ hchcont.continuousOn) ?_
      ⟨_, ⟨ch (cp.symm !₂[x₀, w]), ⟨h0, h1⟩, ch.left_inv hws⟩, hwR⟩ ⟨v, hv, rfl⟩
    rintro _ ⟨u, hu, rfl⟩ h
    rcases h with (h | h) | h
    · exact hu.2.ne ((hchc u).symm ▸ (hchA _ (hchm u)).1 h)
    · exact hu.1.ne' ((hchc u).symm ▸ (hchB _ (hchm u)).1 h)
    · exact hchZ _ (hchm u) h
  refine ⟨ch, x₀, cq p 0, hchp, hcht, fun z hz => ⟨hchZ z hz, hchA z hz, hchB z hz⟩, hstrip, hx₀,
    hcq0, hS0, hS1.trans hpx, hnear0.mono fun w h => ⟨h.1, h.2.1⟩, ?_⟩
  -- the segment arrives from the side of the region
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ v ∈ ball (!₂[0, 1] : E2) r, ch.symm v ∈ V := by
    have := hchcont.continuousAt.preimage_mem_nhds
      (hVopen.mem_nhds (show ch.symm !₂[0, 1] ∈ V from hS1 ▸ hpV))
    exact Metric.mem_nhds_iff.1 this
  set f : E2 → ℝ := fun v => cq (ch.symm v) 1
  have hfc : ContinuousOn f (ball !₂[0, 1] r) :=
    (PiLp.continuous_apply 2 _ 1).comp_continuousOn (cq.continuousOn.comp
      hchcont.continuousOn fun v hv => hVsrc (hball v hv))
  have hf0 : ∀ v ∈ ball (!₂[0, 1] : E2) r, (f v = 0 ↔ v 1 = 1) := fun v hv => by
    rw [← (hcqc _ (hVsrc (hball v hv))).1]
    exact (hchA _ (hchm v)).trans (by rw [hchc])
  have hside : ∀ (T : Set E2), IsPreconnected T → T ⊆ ball !₂[0, 1] r → (∀ v ∈ T, v 1 ≠ 1) →
      (∃ v ∈ T, 0 < f v) → ∀ v ∈ T, 0 < f v := by
    rintro T hT hTb hne ⟨v₀, hv₀, hpos⟩ v hv
    by_contra! hle
    obtain ⟨z, hz, hz0⟩ := hT.intermediate_value hv hv₀ (hfc.mono hTb) ⟨hle, hpos.le⟩
    exact hne z hz ((hf0 z (hTb hz)).1 hz0)
  have hlow : ∀ v ∈ ball (!₂[0, 1] : E2) r ∩ {v | v 1 < 1}, 0 < f v := by
    refine hside _ (((convex_ball _ _).inter ((convex_Iio (1 : ℝ)).linear_preimage
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap)).isPreconnected)
      inter_subset_left (fun v hv => hv.2.ne) ?_
    obtain ⟨s, hs0, hs1, hsr⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ 1 - s < r :=
      ⟨max (1 / 2) (1 - r / 2), lt_max_of_lt_left (by norm_num),
        max_lt (by norm_num) (by linarith), by linarith [le_max_right (1 / 2 : ℝ) (1 - r / 2)]⟩
    have hm : (!₂[0, s] : E2) ∈ ball (!₂[0, 1] : E2) r := by
      rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_lt' hr]
      simp [Fin.sum_univ_two]
      nlinarith
    refine ⟨_, ⟨hm, by simpa using hs1⟩, ?_⟩
    set w := N.symm !₂[0, s]
    have hwN : w ∈ N.source := N.map_target (hNt ▸ trivial)
    have hNw : N w = !₂[0, s] := N.right_inv (hNt ▸ trivial)
    have hw0' : w 0 = x₀ := hNx s
    have hwlt : w 1 ∈ Ico 0 (kf x₀) := by
      refine ⟨((hN w hwN).2.2.1.1 (by rw [hNw]; simpa using hs0)).le, ?_⟩
      rw [← hw0']
      exact (hN w hwN).2.2.2.1 (by rw [hNw]; simpa using hs1)
    have hzV := hball _ hm
    have e : ch.symm !₂[0, s] = q (w 1) := by
      rw [hsymm]
      show g (cp.symm w) = g (cp.symm !₂[x₀, w 1])
      rw [show w = !₂[x₀, w 1] by ext l; fin_cases l <;> simp [hw0']]
      simp
    by_contra! hle
    obtain ⟨h0, h1⟩ := (hVmem (hVsrc hzV)).1 hzV
    refine hqK _ hwlt (e ▸ (hKmem (hVsrc hzV)).2 ⟨h0.le, (abs_lt.1 h1).1.le, hle⟩)
  have hopenball : IsOpen (ch.symm '' ball (!₂[0, 1] : E2) r) :=
    ch.isOpen_image_symm_of_subset_target isOpen_ball (hcht ▸ subset_univ _)
  have hband : ∀ (s : Bool), Tendsto
      (fun w : ℝ => cq.symm !₂[cq p 0, sgn s * w])
      (𝓝[>] 0) (𝓝 p) := fun s => by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have h : Tendsto (fun w : ℝ => (!₂[cq p 0, sgn s * w] : E2)) (𝓝 0) (𝓝 !₂[cq p 0, 0]) :=
      (by fun_prop : Continuous fun w : ℝ => (!₂[cq p 0, sgn s * w] : E2)).tendsto' 0 _ (by simp)
    conv => arg 3; rw [hpx]
    exact (cq.continuousOn_symm.continuousAt (cq.open_target.mem_nhds hpt)).tendsto.comp h
  have hmemball : ch.symm '' ball (!₂[0, 1] : E2) r ∈ 𝓝 p :=
    hopenball.mem_nhds ⟨_, mem_ball_self hr, hS1⟩
  have hval : ∀ (s : Bool), ∀ᶠ w in 𝓝[>] (0 : ℝ),
      ∃ v ∈ ball (!₂[0, 1] : E2) r,
        ch.symm v = cq.symm !₂[cq p 0, sgn s * w] ∧
        f v = sgn s * w := fun s => by
    filter_upwards [(hband s).eventually hmemball, Ioo_mem_nhdsGT hε'] with w hw hw'
    obtain ⟨v, hv, hve⟩ := hw
    refine ⟨v, hv, hve, ?_⟩
    have hm : (!₂[cq p 0, sgn s * w] : E2) ∈ cq.target := by
      refine hmemt _ (by simpa using hcq0) ?_
      simp [abs_mul, show |sgn s| = 1 by cases s <;> simp, abs_of_pos hw'.1, hw'.2]
    have e : ch.symm v = cq.symm !₂[cq p 0, sgn s * w] := hve
    show cq (ch.symm v) 1 = _
    rw [e, cq.right_inv hm]
    simp
  filter_upwards [hval true, Ioo_mem_nhdsGT hε'] with w hw hwI
  obtain ⟨v, hv, hve, hfv⟩ := hw
  simp only [sgn_true, one_mul] at hve hfv
  rw [← hve]
  refine ⟨hchm v, ?_⟩
  rw [hchc]
  by_contra! hge
  rcases eq_or_lt_of_le hge with h1 | h1
  · exact hwI.1.ne' (hfv.symm.trans ((hf0 v hv).2 h1.symm))
  have hup : ∀ v ∈ ball (!₂[0, 1] : E2) r ∩ {v | 1 < v 1}, 0 < f v :=
    hside _ (((convex_ball _ _).inter ((convex_Ioi (1 : ℝ)).linear_preimage
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap)).isPreconnected)
      inter_subset_left (fun v hv => (show 1 < v 1 from hv.2).ne')
      ⟨v, ⟨hv, h1⟩, hfv.symm ▸ hwI.1⟩
  obtain ⟨w', ⟨v'', hv'', -, hfv''⟩, hw'pos⟩ := ((hval false).and self_mem_nhdsWithin).exists
  have hneg : f v'' < 0 := by
    rw [hfv'']
    simp only [sgn_false, neg_mul, one_mul, Left.neg_neg_iff]
    exact hw'pos
  rcases lt_trichotomy (v'' 1) 1 with h | h | h
  · exact (hlow _ ⟨hv'', h⟩).not_gt hneg
  · exact hneg.ne ((hf0 _ hv'').2 h)
  · exact (hup _ ⟨hv'', h⟩).not_gt hneg

end Canon.Floer.Heegaard

end
