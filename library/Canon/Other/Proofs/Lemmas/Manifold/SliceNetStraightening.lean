import Canon.Other.Proofs.Lemmas.Analysis.VerticalRegion
import Canon.Other.Proofs.Lemmas.Manifold.LevelStraightening

/-!
# Nets of plane arcs straightened

A net is a convex set in a region of the plane that lies between two graphs, with arcs from it
or from free ends to free ends. Two nets with the same germs at their ends whose arcs out of the
set wind equally about it are carried onto each other, framings included, by a motion of the
region.

## Main results

* `Canon.exists_netStraightening`
-/

noncomputable section

open Set Function Complex
open scoped ContDiff

namespace Canon

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two nets with the same germs whose arcs out of the convex set `Z` make no turns against each
other about `z` are carried onto each other. The levels `lev` put each arc out of `Z` nearer than
arcs of the other kind and beyond at most one of its kind on each side. -/
theorem exists_netStraightening {D : Set E3} (hD : IsClosed D) {l r : ℝ} {f g : ℝ → ℝ}
    (hlr : l < r) (hf : ContinuousOn f (Ioo l r)) (hg : ContinuousOn g (Ioo l r))
    (hfg : ∀ x ∈ Ioo l r, f x < g x)
    (hUD : ∀ q ∈ verticalRegion l r f g, slicePoint q ∈ interior D ∧ 0 < q.im) {Z : Set ℂ}
    (hZ : IsClosed Z) (hZc : Convex ℝ Z) (hZU : Z ⊆ verticalRegion l r f g) {z : ℂ} (hz : z ∈ Z)
    {ι : Type*} [Finite ι] {γ γ' : ι → ℝ → ℂ} (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hγ' : ∀ i, ContDiff ℝ ∞ (γ' i)) (hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (γ i) t ≠ 0)
    (hd' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (γ' i) t ≠ 0)
    (hinj : InjOn (fun p : ι × ℝ ↦ γ p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ) 1})
    (hinj' : InjOn (fun p : ι × ℝ ↦ γ' p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ) 1})
    (hmem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      γ i t ∈ verticalRegion l r f g \ Z ∧ γ' i t ∈ verticalRegion l r f g \ Z)
    {L : ℝ} (hL : L ∈ Ioo (0 : ℝ) (1 / 2))
    (heq : ∀ i, EqOn (γ' i) (γ i) (Icc 0 L ∪ Icc (1 - L) 1)) {port : ι → Option (Fin 2)}
    (hport : ∀ i b, port i = some b → γ i ((b : ℕ) : ℝ) ∈ Z)
    (hzne : ∀ i b, port i = some b → γ i ((b : ℕ) : ℝ) ≠ z)
    (hstar : ∀ i j bi bj, port i = some bi → port j = some bj →
      γ i ((bi : ℕ) : ℝ) ∈ segment ℝ z (γ j ((bj : ℕ) : ℝ)) → i = j)
    {dir : ι → Fin 2 → ℂ}
    (hfree : ∀ i b, port i ≠ some b →
      γ i ((b : ℕ) : ℝ) ∉ verticalRegion l r f g ∧ dir i b ≠ 0 ∧
        ∀ q ∈ verticalRegion l r f g ∪ range (fun p : ι × Fin 2 ↦ γ p.1 ((p.2 : ℕ) : ℝ)),
          q ≠ γ i ((b : ℕ) : ℝ) → ∀ s : ℝ, 0 ≤ s → q ≠ γ i ((b : ℕ) : ℝ) + s • dir i b)
    {lev : ι → ℝ} (hlev : Injective lev) (hlev0 : ∀ i, lev i ≠ 0)
    (hnear : ∀ i j, 0 < lev i * lev j → |lev i| < |lev j| → port j ≠ none → port i ≠ none)
    (hone : ∀ i j k, 0 < lev i * lev j → |lev i| < |lev j| → port j ≠ none →
      0 < lev i * lev k → |lev i| < |lev k| → port k ≠ none → j = k)
    (hwind : ∀ i, port i ≠ none →
      HasWindingGap (fun t ↦ γ i t - z) (fun t ↦ γ' i t - z) 0 1 0) :
    ∃ Φ : E3 → E3, IsHalfSpaceMotion D Φ ∧ (∀ q ∈ Z, Φ (slicePoint q) = slicePoint q) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Φ (slicePoint (γ i t)) = slicePoint (γ' i t)) ∧
      ∀ i, IsTransverselyHomotopic (fun t ↦ slicePoint (γ' i t))
        (fun t ↦ fderiv ℝ Φ (slicePoint (γ i t)) (slicePoint (I * deriv (γ i) t)))
        (fun t ↦ slicePoint (I * deriv (γ' i) t)) := by
  classical
  obtain ⟨hL0, hL1⟩ := hL
  set U := verticalRegion l r f g
  have hb01 : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b ↦ by fin_cases b <;> simp
  have hbd : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc 0 L ∪ Icc (1 - L) 1 := fun b ↦ by
    fin_cases b
    · exact Or.inl ⟨by simp, by simpa using hL0.le⟩
    · exact Or.inr ⟨by simpa using hL0.le, by simp⟩
  have hends : ∀ i (b : Fin 2), γ' i ((b : ℕ) : ℝ) = γ i ((b : ℕ) : ℝ) := fun i b ↦
    heq i (hbd b)
  -- a point of an arc is inside or an end
  have hpt : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      γ i t ∈ U ∪ range (fun p : ι × Fin 2 ↦ γ p.1 ((p.2 : ℕ) : ℝ)) ∧
      γ' i t ∈ U ∪ range (fun p : ι × Fin 2 ↦ γ p.1 ((p.2 : ℕ) : ℝ)) := fun i t ht ↦ by
    by_cases h : t ∈ Ioo (0 : ℝ) 1
    · exact ⟨Or.inl (hmem i t h).1.1, Or.inl (hmem i t h).2.1⟩
    · obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
        rcases not_and_or.1 h with h | h
        · exact ⟨0, by simpa using le_antisymm (not_lt.1 h) ht.1⟩
        · exact ⟨1, by simpa using le_antisymm ht.2 (not_lt.1 h)⟩
      exact ⟨Or.inr ⟨(i, b), rfl⟩, Or.inr ⟨(i, b), (hends i b).symm⟩⟩
  have hoffU : ∀ i b, port i ≠ some b → γ i ((b : ℕ) : ℝ) ∉ Z := fun i b h hq ↦
    (hfree i b h).1 (hZU hq)
  -- the chords from a free end
  have hray : ∀ i b, port i ≠ some b → ∀ u v : ℝ, Icc u v ⊆ Icc 0 1 →
      ((b : ℕ) : ℝ) ∉ Icc u v → γ' i u = γ i u → γ' i v = γ i v →
      HasWindingGap (fun t ↦ γ i t - γ i ((b : ℕ) : ℝ)) (fun t ↦ γ' i t - γ i ((b : ℕ) : ℝ))
        u v 0 := fun i b hb u v hI hnb hu hv ↦ by
    have hne : ∀ t ∈ Icc u v, γ i t ≠ γ i ((b : ℕ) : ℝ) ∧ γ' i t ≠ γ i ((b : ℕ) : ℝ) :=
      fun t ht ↦ by
      refine ⟨fun e ↦ hnb ?_, fun e ↦ hnb ?_⟩
      · have := congrArg Prod.snd (hinj (x₁ := (i, t)) (hI ht) (x₂ := (i, _)) (hb01 b) e)
        simp only at this
        rwa [this] at ht
      · have := congrArg Prod.snd (hinj' (x₁ := (i, t)) (hI ht) (x₂ := (i, _)) (hb01 b)
          (e.trans (hends i b).symm))
        simp only at this
        rwa [this] at ht
    refine hasWindingGap_of_ray (hfree i b hb).2.1 ((hγ i).continuous.continuousOn.sub
      continuousOn_const) ((hγ' i).continuous.continuousOn.sub continuousOn_const)
      (fun t ht s hs e ↦ ?_) (fun t ht s hs e ↦ ?_) (by simp [hu]) (by simp [hv])
    · exact (hfree i b hb).2.2 _ (hpt i t (hI ht)).1 (hne t ht).1 s hs (by rw [← e]; ring)
    · exact (hfree i b hb).2.2 _ (hpt i t (hI ht)).2 (hne t ht).2 s hs (by rw [← e]; ring)
  -- arcs out of the set avoid the segments to other ports
  have hnotin : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (∀ b, port i = some b → t ≠ ((b : ℕ) : ℝ)) →
      γ i t ∉ Z ∧ γ' i t ∉ Z := fun i t ht hne ↦ by
    by_cases h : t ∈ Ioo (0 : ℝ) 1
    · exact ⟨(hmem i t h).1.2, (hmem i t h).2.2⟩
    · obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
        rcases not_and_or.1 h with h | h
        · exact ⟨0, by simpa using le_antisymm (not_lt.1 h) ht.1⟩
        · exact ⟨1, by simpa using le_antisymm ht.2 (not_lt.1 h)⟩
      have hb : port i ≠ some b := fun e ↦ hne b e rfl
      exact ⟨hoffU i b hb, (hends i b).symm ▸ hoffU i b hb⟩
  have hne0 : ∀ b : Fin 2, ∀ t ∈ Icc L (1 - L), t ≠ ((b : ℕ) : ℝ) := fun b t ht e ↦ by
    fin_cases b <;> simp at e <;> linarith [ht.1, ht.2]
  have hseg : ∀ {q : ℂ}, q ∈ Z → segment ℝ z q ⊆ Z := fun hq ↦ hZc.segment_subset hz hq
  -- the turning
  have hturn : ∀ i, HasWindingGap (deriv (γ i)) (deriv (γ' i)) 0 1 0 := fun i ↦ by
    have hi : InjOn (γ i) (Icc 0 1) := fun s hs t ht e ↦
      congrArg Prod.snd (hinj (x₁ := (i, s)) hs (x₂ := (i, t)) ht e)
    have hi' : InjOn (γ' i) (Icc 0 1) := fun s hs t ht e ↦
      congrArg Prod.snd (hinj' (x₁ := (i, s)) hs (x₂ := (i, t)) ht e)
    have hmid : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → EqOn (γ' i) (γ i) (Icc 0 u) →
        EqOn (γ' i) (γ i) (Icc v 1) → (∀ t ∈ Icc u v, γ i t ∉ Z ∧ γ' i t ∉ Z) →
        ∀ b, port i = some b →
        HasWindingGap (fun t ↦ γ i t - γ i ((b : ℕ) : ℝ))
          (fun t ↦ γ' i t - γ i ((b : ℕ) : ℝ)) u v 0 := fun u v hu huv hv hl hr hout b hb ↦ by
      have hz0 : ∀ t ∈ Icc (0 : ℝ) 1, γ i t - z ≠ 0 ∧ γ' i t - z ≠ 0 := fun t ht ↦ by
        by_cases h : ∀ b', port i = some b' → t ≠ ((b' : ℕ) : ℝ)
        · exact ⟨fun e ↦ (hnotin i t ht h).1 (sub_eq_zero.1 e ▸ hz),
            fun e ↦ (hnotin i t ht h).2 (sub_eq_zero.1 e ▸ hz)⟩
        · push Not at h
          obtain ⟨b', hb', rfl⟩ := h
          obtain rfl : b = b' := Option.some_injective _ (hb.symm.trans hb')
          have hne : γ i ((b : ℕ) : ℝ) ≠ z := hzne i b hb
          rw [hends]
          exact ⟨sub_ne_zero.2 hne, sub_ne_zero.2 hne⟩
      refine (((hwind i (by simp [hb])).restrict hu huv hv
        ((hγ i).continuous.continuousOn.sub continuousOn_const)
        ((hγ' i).continuous.continuousOn.sub continuousOn_const) (fun t ht ↦ (hz0 t ht).1)
        (fun t ht ↦ (hz0 t ht).2) (fun t ht ↦ by simp [hl ht]) fun t ht ↦ by simp [hr ht])
        ).move_point huv (hγ i).continuous.continuousOn (hγ' i).continuous.continuousOn
        (fun t ht ↦ ⟨fun h ↦ (hout t ht).1 (hseg (hport i b hb) h),
          fun h ↦ (hout t ht).2 (hseg (hport i b hb) h)⟩)
        (hl (right_mem_Icc.2 hu)).symm (hr (left_mem_Icc.2 hv)).symm
    have h1 : γ' i 1 = γ i 1 := by simpa using hends i 1
    have hfirst : HasWindingGap (fun t ↦ γ i t - γ i 0) (fun t ↦ γ' i t - γ i 0) L 1 0 := by
      have hfix : γ' i L = γ i L := heq i (Or.inl ⟨hL0.le, le_rfl⟩)
      by_cases hb : port i = some 0
      · simpa using hmid L 1 hL0.le (by linarith) le_rfl ((heq i).mono subset_union_left)
          (fun t ht ↦ by rw [le_antisymm ht.2 ht.1]; exact h1)
          (fun t ht ↦ hnotin i t ⟨hL0.le.trans ht.1, ht.2⟩ fun b hb' e ↦ by
            obtain rfl : (0 : Fin 2) = b := Option.some_injective _ (hb.symm.trans hb')
            simp at e; linarith [ht.1]) 0 hb
      · simpa using hray i 0 hb L 1 (Icc_subset_Icc hL0.le le_rfl)
          (fun h ↦ by simp at h; linarith) hfix h1
    have hlast : HasWindingGap (fun t ↦ γ i 1 - γ i t) (fun t ↦ γ i 1 - γ' i t) 0 (1 - L) 0 := by
      have hfix : γ' i (1 - L) = γ i (1 - L) := heq i (Or.inr ⟨le_rfl, by linarith⟩)
      have h0 : γ' i 0 = γ i 0 := by simpa using hends i 0
      have h : HasWindingGap (fun t ↦ γ i t - γ i 1) (fun t ↦ γ' i t - γ i 1) 0 (1 - L) 0 := by
        by_cases hb : port i = some 1
        · simpa using hmid 0 (1 - L) le_rfl (by linarith) (by linarith)
            (fun t ht ↦ by rw [le_antisymm ht.2 ht.1]; exact h0)
            ((heq i).mono subset_union_right)
            (fun t ht ↦ hnotin i t ⟨ht.1, ht.2.trans (by linarith)⟩ fun b hb' e ↦ by
              obtain rfl : (1 : Fin 2) = b := Option.some_injective _ (hb.symm.trans hb')
              simp at e; linarith [ht.2]) 1 hb
        · simpa using hray i 1 hb 0 (1 - L) (Icc_subset_Icc le_rfl (by linarith))
            (fun h ↦ by simp at h; linarith) h0 hfix
      refine h.of_ratio (fun t ht e ↦ ?_) fun t _ ↦ by ring
      have := hi ⟨ht.1, ht.2.trans (by linarith)⟩ (right_mem_Icc.2 zero_le_one) (sub_eq_zero.1 e)
      linarith [ht.2]
    simpa using hasWindingGap_deriv_of_chords (hγ i) (hγ' i) hi hi' (hd i) (hd' i) ⟨hL0, hL1⟩
      (heq i) hfirst hlast
  -- the homotopies
  have hin : ∀ t ∈ Icc (L / 2) (1 - L / 2), t ∈ Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub : Icc (L / 2) L ∪ Icc (1 - L) (1 - L / 2) ⊆ Icc 0 L ∪ Icc (1 - L) 1 :=
    union_subset_union (Icc_subset_Icc (by linarith) le_rfl)
      (Icc_subset_Icc le_rfl (by linarith))
  have hex : ∀ i, ∃ Γ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ Γ ∧ (∀ t, Γ (0, t) = γ i t) ∧
      (∀ t ∈ Icc L (1 - L), Γ (1, t) = γ' i t) ∧
      (∀ s t, t ∉ Ioo L (1 - L) → Γ (s, t) = γ i t) ∧
      ∀ s, ∀ t ∈ Icc L (1 - L), Γ (s, t) ∈ U ∧ ∀ j b, 0 < lev i * lev j →
        |lev i| < |lev j| → port j = some b → Γ (s, t) ≠ γ j ((b : ℕ) : ℝ) := fun i ↦ by
    by_cases h : ∃ j, 0 < lev i * lev j ∧ |lev i| < |lev j| ∧ port j ≠ none
    · obtain ⟨j, hs, ha, hj⟩ := h
      obtain ⟨bi, hbi⟩ := Option.ne_none_iff_exists'.1 (hnear i j hs ha hj)
      obtain ⟨bj, hbj⟩ := Option.ne_none_iff_exists'.1 hj
      set p := γ j ((bj : ℕ) : ℝ)
      have hav : ∀ t ∈ Icc (0 : ℝ) 1, γ i t ∉ segment ℝ z p ∧ γ' i t ∉ segment ℝ z p := by
        intro t ht
        by_cases ht' : t = ((bi : ℕ) : ℝ)
        · subst ht'
          have : γ i ((bi : ℕ) : ℝ) ∉ segment ℝ z p := fun hm ↦ by
            obtain rfl := hstar i j bi bj hbi hbj hm
            exact lt_irrefl _ ha
          exact ⟨this, (hends i bi).symm ▸ this⟩
        · have hne := hnotin i t ht fun b hb ↦ by
            obtain rfl : bi = b := Option.some_injective _ (hbi.symm.trans hb)
            exact ht'
          exact ⟨fun hm ↦ hne.1 (hseg (hport j bj hbj) hm),
            fun hm ↦ hne.2 (hseg (hport j bj hbj) hm)⟩
      have hgap := (hwind i (by simp [hbi])).move_point zero_le_one
        (hγ i).continuous.continuousOn (hγ' i).continuous.continuousOn hav
        (by simpa using (hends i 0).symm) (by simpa using (hends i 1).symm)
      obtain ⟨Γ, h1, h2, h3, h4, h5⟩ := exists_homotopy_verticalRegion_avoiding hlr hf hg hfg
        (hγ i) (hγ' i) ⟨hL0, hL1⟩ ((heq i).mono hsub)
        (fun t ht ↦ ⟨(hmem i t (hin t ht)).1.1, (hmem i t (hin t ht)).2.1⟩)
        (hZU (hport j bj hbj))
        (fun t ht ↦ ⟨fun e ↦ (hmem i t (hin t ht)).1.2 (e ▸ hport j bj hbj),
          fun e ↦ (hmem i t (hin t ht)).2.2 (e ▸ hport j bj hbj)⟩)
        (hgap.restrict hL0.le (by linarith) (by linarith)
          ((hγ i).continuous.continuousOn.sub continuousOn_const)
          ((hγ' i).continuous.continuousOn.sub continuousOn_const)
          (fun t ht e ↦ (hav t ht).1 (sub_eq_zero.1 e ▸ right_mem_segment ℝ z p))
          (fun t ht e ↦ (hav t ht).2 (sub_eq_zero.1 e ▸ right_mem_segment ℝ z p))
          (fun t ht ↦ by simp [heq i (Or.inl ht)]) fun t ht ↦ by simp [heq i (Or.inr ht)])
      refine ⟨Γ, h1, h2, h3, h4, fun s t ht ↦ ⟨(h5 s t ht).1, fun k b hk hka hkb ↦ ?_⟩⟩
      obtain rfl := hone i j k hs ha hj hk hka (by simp [hkb])
      obtain rfl : bj = b := Option.some_injective _ (hbj.symm.trans hkb)
      exact (h5 s t ht).2
    · obtain ⟨Γ, h1, h2, h3, h4, h5⟩ := exists_homotopy_verticalRegion hlr hf hg hfg
        (hγ i) (hγ' i) ⟨hL0, hL1⟩ ((heq i).mono hsub)
        fun t ht ↦ ⟨(hmem i t (hin t ht)).1.1, (hmem i t (hin t ht)).2.1⟩
      exact ⟨Γ, h1, h2, h3, h4, fun s t ht ↦
        ⟨h5 s t ht, fun j b hs ha hb ↦ absurd ⟨j, hs, ha, by simp [hb]⟩ h⟩⟩
  choose Γ hΓ hΓ0 hΓ1 hΓr hΓU using hex
  refine exists_levelStraightening hD (isOpen_verticalRegion hf hg) hUD hγ hγ' hd hd' hinj hinj'
    hZ hmem (fun i t ht h ↦ ?_) ⟨hL0, hL1⟩ heq hΓ hΓ0 hΓ1 hΓr
    (fun i s _ t ht ↦ (hΓU i s t ht).1) hlev hlev0
    (own := fun i ↦ if port i = some 0 then 1 else 0) (fun i s _ t ht e ↦ ?_)
    (fun i j hs ha s _ t ht ↦ ?_) hturn
  · obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
      rcases ht with rfl | rfl
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
    by_cases hb : port i = some b
    · exact h.2 (hport i b hb)
    · exact (hfree i b hb).1 h.1
  · set b : Fin 2 := if port i = some 0 then 1 else 0 with hb
    refine (hfree i b ?_).1 (e ▸ (hΓU i s t ht).1)
    rw [hb]
    split_ifs with h <;> simp [h]
  · have key : ∀ b : Fin 2, Γ i (s, t) ≠ γ j ((b : ℕ) : ℝ) := fun b e ↦ by
      by_cases hb : port j = some b
      · exact (hΓU i s t ht).2 j b hs ha hb e
      · exact (hfree j b hb).1 (e ▸ (hΓU i s t ht).1)
    exact ⟨by simpa using key 0, by simpa using key 1⟩

end Canon

end
