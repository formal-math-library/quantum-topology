import Canon.Lemmas.Port.Topology.Plane.DiscExtension

/-!
# Straightening several crosscuts

Finitely many crosscuts of the closed disc with disjoint interiors and different pairs of ends
are carried onto chords by one homeomorphism of the disc that fixes the circle.
-/

noncomputable section

open Complex Set Metric Function
open scoped Topology

namespace Port

/-- A map of the plane that restricts to a homeomorphism of the closed unit disc fixing the
circle pointwise. -/
structure IsDiscAut (G : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn G (closedBall 0 1)
  injOn : InjOn G (closedBall 0 1)
  image_eq : G '' closedBall 0 1 = closedBall 0 1
  apply_eq : ∀ z, ‖z‖ = 1 → G z = z

namespace IsDiscAut

variable {G K : ℂ → ℂ}

/-- A disc automorphism maps the closed disc to itself. -/
lemma mapsTo (hG : IsDiscAut G) : MapsTo G (closedBall 0 1) (closedBall 0 1) := fun _ hz ↦
  hG.image_eq ▸ mem_image_of_mem G hz

/-- A disc automorphism preserves exactly the circle. -/
lemma norm_eq_one_iff (hG : IsDiscAut G) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖G z‖ = 1 ↔ ‖z‖ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [hG.apply_eq z h, h]⟩
  rw [← hG.injOn (mem_closedBall_zero_iff.2 h.le) (mem_closedBall_zero_iff.2 hz)
    (hG.apply_eq _ h), h]

/-- A disc automorphism preserves the open disc. -/
lemma norm_lt_one (hG : IsDiscAut G) {z : ℂ} (hz : ‖z‖ < 1) : ‖G z‖ < 1 :=
  (mem_closedBall_zero_iff.1 (hG.mapsTo (mem_closedBall_zero_iff.2 hz.le))).lt_of_ne fun h ↦
    hz.ne ((hG.norm_eq_one_iff hz.le).1 h)

/-- The identity is a disc automorphism. -/
lemma id : IsDiscAut id := ⟨continuousOn_id, injOn_id _, image_id _, fun _ _ ↦ rfl⟩

/-- A composite of disc automorphisms is one. -/
lemma comp (hG : IsDiscAut G) (hK : IsDiscAut K) : IsDiscAut (G ∘ K) where
  continuousOn := hG.continuousOn.comp hK.continuousOn hK.mapsTo
  injOn := hG.injOn.comp hK.injOn hK.mapsTo
  image_eq := by rw [image_comp, hK.image_eq, hG.image_eq]
  apply_eq z hz := by rw [comp_apply, hK.apply_eq z hz, hG.apply_eq z hz]

/-- The inverse of a disc automorphism is one. -/
lemma symm (hG : IsDiscAut G) : IsDiscAut (invFunOn G (closedBall 0 1)) where
  continuousOn := by
    simpa only [hG.image_eq] using
      continuousOn_invFunOn (isCompact_closedBall _ _) hG.continuousOn hG.injOn
  injOn x hx y hy h := by
    have hx' : x ∈ G '' closedBall 0 1 := hG.image_eq.symm ▸ hx
    have hy' : y ∈ G '' closedBall 0 1 := hG.image_eq.symm ▸ hy
    rw [← invFunOn_eq hx', h, invFunOn_eq hy']
  image_eq := by
    refine Subset.antisymm ?_ fun z hz ↦ ⟨G z, hG.mapsTo hz, hG.injOn.leftInvOn_invFunOn hz⟩
    rintro _ ⟨z, hz, rfl⟩
    exact invFunOn_mem (hG.image_eq.symm ▸ hz : z ∈ G '' closedBall 0 1)
  apply_eq z hz := by
    have h := hG.injOn.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hz.le)
    rwa [hG.apply_eq z hz] at h

/-- A disc automorphism followed after its inverse is the identity. -/
lemma apply_symm (hG : IsDiscAut G) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    G (invFunOn G (closedBall 0 1) z) = z :=
  invFunOn_eq (hG.image_eq.symm ▸ mem_closedBall_zero_iff.2 hz : z ∈ G '' closedBall 0 1)

/-- The inverse of a disc automorphism undoes it. -/
lemma symm_apply (hG : IsDiscAut G) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    invFunOn G (closedBall 0 1) (G z) = z :=
  hG.injOn.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hz)

end IsDiscAut

variable {e : ℝ → ℂ}

/-- A crosscut lies in the closed disc. -/
lemma IsCrosscut.norm_le (he : IsCrosscut e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖e t‖ ≤ 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact he.norm_zero.le
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact he.norm_one.le
  · exact (he.norm_lt t ⟨h0, h1⟩).le

/-- The image of a crosscut under an automorphism of the disc is a crosscut. -/
lemma IsCrosscut.map (he : IsCrosscut e) {G : ℂ → ℂ} (hG : IsDiscAut G) :
    IsCrosscut (G ∘ e) where
  continuousOn := hG.continuousOn.comp he.continuousOn fun _ ht ↦
    mem_closedBall_zero_iff.2 (he.norm_le ht)
  injOn := hG.injOn.comp he.injOn fun _ ht ↦ mem_closedBall_zero_iff.2 (he.norm_le ht)
  norm_zero := by rw [comp_apply, hG.apply_eq _ he.norm_zero, he.norm_zero]
  norm_one := by rw [comp_apply, hG.apply_eq _ he.norm_one, he.norm_one]
  norm_lt t ht := hG.norm_lt_one (he.norm_lt t ht)

/-- The interior of a crosscut is preconnected. -/
lemma IsCrosscut.isPreconnected_image_Ioo (he : IsCrosscut e) :
    IsPreconnected (e '' Ioo 0 1) :=
  isPreconnected_Ioo.image _ (he.continuousOn.mono Ioo_subset_Icc_self)

/-- A preconnected set avoiding the zeros of a continuous real function lies on one side. -/
lemma forall_sign_of_isPreconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f : X → ℝ} (hf : ContinuousOn f S) (h : ∀ x ∈ S, f x ≠ 0) :
    (∀ x ∈ S, 0 < f x) ∨ ∀ x ∈ S, f x < 0 := by
  by_contra! hc
  obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ := hc
  obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hx hy hf ⟨hx0, hy0⟩
  exact h z hz hz0

/-- The open chord is the zero set of the line function in the open disc. -/
lemma mem_openSegment_iff_sideLine {u v z : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    z ∈ openSegment ℝ u v ↔ ‖z‖ < 1 ∧ sideLine u v z = 0 := by
  constructor
  · intro hz
    refine ⟨?_, sideLine_eq_zero_of_mem_segment (openSegment_subset_segment _ _ _ hz)⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    obtain rfl : a = 1 - b := by linarith
    exact norm_combo_lt_one hu hv huv ⟨hb, by linarith⟩
  · rintro ⟨h1, h0⟩
    obtain ⟨-, hz⟩ := mem_segment_of_sideLine_eq_zero hu hv huv h0 h1.le
    refine mem_openSegment_of_ne_left_right ?_ ?_ hz <;> rintro rfl
    · exact h1.ne hu
    · exact h1.ne hv

/-- The line meets the circle only in the two ends of the chord. -/
lemma eq_or_eq_of_sideLine_eq_zero {u v z : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v)
    (hz : ‖z‖ = 1) (h0 : sideLine u v z = 0) : z = u ∨ z = v := by
  by_contra! h
  obtain ⟨-, hzs⟩ := mem_segment_of_sideLine_eq_zero hu hv huv h0 hz.le
  exact ((mem_openSegment_iff_sideLine hu hv huv).1
    (mem_openSegment_of_ne_left_right h.1.symm h.2.symm hzs)).1.ne hz

/-- The line is not in the interior of a closed side of it. -/
lemma sideLine_ne_zero_of_mem_interior {u v z : ℂ} (huv : u ≠ v) {σ : ℝ} (hσ : σ ≠ 0)
    (h : z ∈ interior {z | 0 ≤ σ * sideLine u v z}) : sideLine u v z ≠ 0 := fun h0 ↦ by
  have hc : Continuous fun s : ℝ ↦ z + (s : ℂ) * ((σ : ℂ) * I * (v - u)) := by fun_prop
  have hev : ∀ᶠ s : ℝ in 𝓝 0,
      0 ≤ σ * sideLine u v (z + (s : ℂ) * ((σ : ℂ) * I * (v - u))) :=
    (hc.tendsto' 0 z (by simp)).eventually (mem_interior_iff_mem_nhds.1 h)
  obtain ⟨s, hs, hs'⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).exists
  have hval : sideLine u v (z + (s : ℂ) * ((σ : ℂ) * I * (v - u)))
      = sideLine u v z - σ * s * normSq (v - u) := by
    simp [sideLine, mul_im, normSq_apply]
    ring
  rw [hval, h0] at hs
  have hσ2 : 0 < σ ^ 2 := by positivity
  nlinarith [mul_pos (mul_pos hσ2 (mem_Ioi.1 hs')) (normSq_pos.2 (sub_ne_zero.2 huv.symm))]

/-- A crosscut in a convex body with the ends on the frontier is moved to its chord by a
homeomorphism of the body fixing the frontier. -/
lemma exists_straighten_in_convex {Q : Set ℂ} (hc : Convex ℝ Q) (hQ : IsCompact Q) {c : ℝ → ℂ}
    (hcc : ContinuousOn c (Icc 0 1)) (hci : InjOn c (Icc 0 1))
    (h0 : c 0 ∈ frontier Q) (h1 : c 1 ∈ frontier Q) (hint : MapsTo c (Ioo 0 1) (interior Q))
    (hchord : openSegment ℝ (c 0) (c 1) ⊆ interior Q) :
    ∃ T : ℂ → ℂ, ContinuousOn T Q ∧ InjOn T Q ∧ T '' Q = Q ∧ (∀ z ∈ frontier Q, T z = z) ∧
      T '' openSegment ℝ (c 0) (c 1) = c '' Ioo 0 1 := by
  have hne : (interior Q).Nonempty := ⟨_, hint (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)⟩
  obtain ⟨φ, hφi, hφc, hφf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hQ.isBounded
  rw [hQ.isClosed.closure_eq] at hφc
  have hsph : ∀ {z}, z ∈ frontier Q → ‖φ z‖ = 1 := fun hz ↦
    mem_sphere_zero_iff_norm.1 (hφf ▸ mem_image_of_mem φ hz)
  have hball : ∀ {z}, z ∈ interior Q → ‖φ z‖ < 1 := fun hz ↦
    mem_ball_zero_iff.1 (hφi ▸ mem_image_of_mem φ hz)
  have hne' : c 0 ≠ c 1 := fun h ↦ zero_ne_one (hci (by simp) (by simp) h)
  set d : ℝ → ℂ := fun t ↦ (1 - t) • c 0 + t • c 1
  have hd : IsCrosscut (φ ∘ d) := by
    refine ⟨(φ.continuous.comp (by fun_prop)).continuousOn, fun s _ t _ h ↦ ?_,
      by simpa [d] using hsph h0, by simpa [d] using hsph h1, fun t ht ↦ hball (hchord ?_)⟩
    · have h' : (1 - s) • c 0 + s • c 1 = (1 - t) • c 0 + t • c 1 := φ.injective h
      have h'' : ((s - t : ℝ) : ℂ) * (c 1 - c 0) = 0 := by
        simp only [Complex.real_smul] at h'
        push_cast at h' ⊢
        linear_combination h'
      rcases mul_eq_zero.1 h'' with h3 | h3
      · exact sub_eq_zero.1 (by exact_mod_cast h3)
      · exact absurd (sub_eq_zero.1 h3).symm hne'
    · exact ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
  have he : IsCrosscut (φ ∘ c) := ⟨φ.continuous.comp_continuousOn hcc,
    φ.injective.comp_injOn hci, hsph h0, hsph h1, fun t ht ↦ hball (hint ht)⟩
  obtain ⟨A, hAc, hAi, hAim, hAf, hAe⟩ := he.exists_straighten
  obtain ⟨B, hBc, hBi, hBim, hBf, hBe⟩ := hd.exists_straighten
  have hA : IsDiscAut A := ⟨hAc, hAi, hAim, hAf⟩
  have hB : IsDiscAut B := ⟨hBc, hBi, hBim, hBf⟩
  have hAB := hA.comp hB.symm
  set T : ℂ → ℂ := fun z ↦ φ.symm ((A ∘ invFunOn B (closedBall 0 1)) (φ z)) with hT
  have hmapsφ : MapsTo φ Q (closedBall 0 1) := fun z hz ↦ hφc ▸ mem_image_of_mem φ hz
  have hTd : ∀ t ∈ Icc (0 : ℝ) 1, T (d t) = c t := fun t ht ↦ by
    have h := hBe t ht
    simp only [comp_apply] at h ⊢
    have hd0 : d 0 = c 0 := by simp [d]
    have hd1 : d 1 = c 1 := by simp [d]
    rw [hd0, hd1] at h
    simp only [hT, comp_apply]
    have hA' := hAe t ht
    simp only [comp_apply] at hA'
    rw [← h, hB.symm_apply, hA', φ.symm_apply_apply]
    exact mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) 1)
      (mem_closedBall_zero_iff.2 (hsph h0).le) (mem_closedBall_zero_iff.2 (hsph h1).le)
      (by linarith [ht.2]) ht.1 (by ring))
  refine ⟨T, φ.symm.continuous.comp_continuousOn
    (hAB.continuousOn.comp φ.continuous.continuousOn hmapsφ),
    φ.symm.injective.comp_injOn (hAB.injOn.comp φ.injective.injOn hmapsφ), ?_, ?_, ?_⟩
  · rw [show T = φ.symm ∘ (A ∘ invFunOn B (closedBall 0 1)) ∘ φ from rfl, image_comp, image_comp,
      hφc, hAB.image_eq, ← hφc, ← image_comp]
    simp
  · intro z hz
    simp only [hT]
    rw [hAB.apply_eq _ (hsph hz), φ.symm_apply_apply]
  · rw [openSegment_eq_image, image_image]
    exact image_congr fun t ht ↦ hTd t (Ioo_subset_Icc_self ht)

variable {ι : Type*} {e : ι → ℝ → ℂ}

/-- **Straightening crosscuts**: finitely many crosscuts with disjoint interiors and different
pairs of ends are images of their chords under one automorphism of the disc. -/
theorem exists_straighten_crosscuts (s : Finset ι) (he : ∀ i ∈ s, IsCrosscut (e i))
    (hd : (s : Set ι).PairwiseDisjoint fun i ↦ e i '' Ioo 0 1)
    (hend : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ({e i 0, e i 1} : Set ℂ) ≠ {e j 0, e j 1}) :
    ∃ G, IsDiscAut G ∧ ∀ i ∈ s, G '' openSegment ℝ (e i 0) (e i 1) = e i '' Ioo 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, IsDiscAut.id, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨G, hG, hGs⟩ := ih (fun i hi ↦ he i (by simp [hi]))
      (hd.subset (by simp)) (fun i hi j hj ↦ hend i (by simp [hi]) j (by simp [hj]))
    have hea := he a (by simp)
    set H := invFunOn G (closedBall 0 1)
    set c := H ∘ e a with hc
    have hcross : IsCrosscut c := hea.map hG.symm
    have hc0 : c 0 = e a 0 := hG.symm.apply_eq _ hea.norm_zero
    have hc1 : c 1 = e a 1 := hG.symm.apply_eq _ hea.norm_one
    set f : ι → ℂ → ℝ := fun j ↦ sideLine (e j 0) (e j 1)
    have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    set σ : ι → ℝ := fun j ↦ if 0 < f j (c (1 / 2)) then 1 else -1
    have hσ : ∀ j ∈ s, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < σ j * f j (c t) := fun j hj ↦ by
      have hje := he j (by simp [hj])
      have hne : ∀ t ∈ Ioo (0 : ℝ) 1, f j (c t) ≠ 0 := fun t ht h ↦ by
        have hmem : c t ∈ openSegment ℝ (e j 0) (e j 1) :=
          (mem_openSegment_iff_sideLine hje.norm_zero hje.norm_one hje.ne).2
            ⟨hcross.norm_lt t ht, h⟩
        have h1 : G (c t) ∈ e j '' Ioo 0 1 := hGs j hj ▸ mem_image_of_mem G hmem
        rw [hc, comp_apply, hG.apply_symm (hea.norm_le (Ioo_subset_Icc_self ht))] at h1
        exact disjoint_left.1 (hd (by simp) (by simp [hj]) (fun h ↦ ha (by rw [h]; exact hj)))
          (mem_image_of_mem _ ht) h1
      rcases forall_sign_of_isPreconnected isPreconnected_Ioo
        ((continuous_sideLine _ _).comp_continuousOn
          (hcross.continuousOn.mono Ioo_subset_Icc_self)) hne with h | h
      · intro t ht
        simp only [σ, if_pos (show 0 < f j (c (1 / 2)) from h _ hmid), one_mul]
        exact h t ht
      · intro t ht
        simp only [σ, if_neg (show ¬ 0 < f j (c (1 / 2)) from not_lt.2 (h _ hmid).le)]
        have : f j (c t) < 0 := h t ht
        linarith
    set Q : Set ℂ := closedBall 0 1 ∩ ⋂ j ∈ s, {z | 0 ≤ σ j * f j z}
    have hQc : Convex ℝ Q := (convex_closedBall _ _).inter <| convex_iInter₂ fun j _ ↦ by
      intro x hx y hy p q hp hq hpq
      simp only [mem_ofPred_eq, f] at *
      rw [sideLine_combo hpq, mul_add, mul_left_comm _ p, mul_left_comm _ q]
      positivity
    have hQk : IsCompact Q := (isCompact_closedBall _ _).inter_right <|
      isClosed_biInter fun j _ ↦ isClosed_le continuous_const
        (continuous_const.mul (continuous_sideLine _ _))
    set O : Set ℂ := ball 0 1 ∩ ⋂ j ∈ s, {z | 0 < σ j * f j z}
    have hO : O ⊆ interior Q := interior_maximal
      (fun z hz ↦ ⟨ball_subset_closedBall hz.1,
        mem_iInter₂.2 fun j hj ↦ (show 0 < σ j * f j z from mem_iInter₂.1 hz.2 j hj).le⟩)
      (isOpen_ball.inter <| isOpen_biInter_finset fun j _ ↦ isOpen_lt continuous_const
        (continuous_const.mul (continuous_sideLine _ _)))
    have hint : MapsTo c (Ioo 0 1) (interior Q) := fun t ht ↦
      hO ⟨mem_ball_zero_iff.2 (hcross.norm_lt t ht), mem_iInter₂.2 fun j hj ↦ hσ j hj t ht⟩
    have hQI : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Q := by
      refine fun t ht ↦ ⟨mem_closedBall_zero_iff.2 (hcross.norm_le ht),
        mem_iInter₂.2 fun j hj ↦ ?_⟩
      have hcl : IsClosed (Icc (0 : ℝ) 1 ∩ (fun t ↦ σ j * f j (c t)) ⁻¹' Ici 0) :=
        (continuousOn_const.mul ((continuous_sideLine _ _).comp_continuousOn
          hcross.continuousOn)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hsub0 : Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ∩ (fun t ↦ σ j * f j (c t)) ⁻¹' Ici 0 :=
        fun t ht ↦ ⟨Ioo_subset_Icc_self ht, (hσ j hj t ht).le⟩
      have hsub := closure_minimal hsub0 hcl
      rw [closure_Ioo zero_ne_one] at hsub
      exact (hsub ht).2
    have hfr : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ = 1 → c t ∈ frontier Q := fun t ht h1 ↦ by
      refine ⟨subset_closure (hQI t ht), fun h ↦ ?_⟩
      have := interior_mono inter_subset_left h
      rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
      exact this.ne h1
    have hchord : openSegment ℝ (c 0) (c 1) ⊆ interior Q := by
      intro z hz
      refine hO ⟨mem_ball_zero_iff.2
        ((mem_openSegment_iff_sideLine hcross.norm_zero hcross.norm_one hcross.ne).1 hz).1,
        mem_iInter₂.2 fun j hj ↦ ?_⟩
      obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz
      have h0 : 0 ≤ σ j * f j (c 0) := mem_iInter₂.1 (hQI 0 (by simp)).2 j hj
      have h1 : 0 ≤ σ j * f j (c 1) := mem_iInter₂.1 (hQI 1 (by simp)).2 j hj
      simp only [mem_ofPred_eq, f] at *
      rw [sideLine_combo hpq]
      by_contra hle
      rw [mul_add, mul_left_comm _ p, mul_left_comm _ q] at hle
      have hσ0 : σ j ≠ 0 := by simp only [σ]; split_ifs <;> norm_num
      have e0 : sideLine (e j 0) (e j 1) (c 0) = 0 := by
        have : σ j * sideLine (e j 0) (e j 1) (c 0) = 0 := by nlinarith
        exact (mul_eq_zero.1 this).resolve_left hσ0
      have e1 : sideLine (e j 0) (e j 1) (c 1) = 0 := by
        have : σ j * sideLine (e j 0) (e j 1) (c 1) = 0 := by nlinarith
        exact (mul_eq_zero.1 this).resolve_left hσ0
      have hje := he j (by simp [hj])
      refine hend a (by simp) j (by simp [hj]) (fun h ↦ ha (h ▸ hj)) ?_
      rw [← hc0, ← hc1]
      have hne := hcross.ne
      rcases eq_or_eq_of_sideLine_eq_zero hje.norm_zero hje.norm_one hje.ne hcross.norm_zero e0
        with h | h <;>
      rcases eq_or_eq_of_sideLine_eq_zero hje.norm_zero hje.norm_one hje.ne hcross.norm_one e1
        with h' | h' <;> rw [h, h'] at hne ⊢
      · exact absurd rfl hne
      · exact pair_comm _ _
      · exact absurd rfl hne
    obtain ⟨T, hTc, hTi, hTim, hTf, hTseg⟩ := exists_straighten_in_convex hQc hQk
      hcross.continuousOn hcross.injOn (hfr 0 (by simp) hcross.norm_zero)
      (hfr 1 (by simp) hcross.norm_one) hint hchord
    set S : ℂ → ℂ := fun z ↦ if z ∈ Q then T z else z
    have hSout : ∀ z ∉ interior Q, S z = z := fun z hz ↦ by
      by_cases h : z ∈ Q
      · simp only [S, if_pos h]
        exact hTf z ⟨subset_closure h, hz⟩
      · exact if_neg h
    have hSQ : MapsTo S Q Q := fun z hz ↦ by
      simp only [S, if_pos hz]
      exact hTim ▸ mem_image_of_mem T hz
    have hS : IsDiscAut S := by
      refine ⟨?_, ?_, Subset.antisymm ?_ fun z hz ↦ ?_, fun z h1 ↦ hSout z fun h ↦ ?_⟩
      · have hcov : closedBall (0 : ℂ) 1 = Q ∪ closedBall 0 1 ∩ (interior Q)ᶜ := ext fun z ↦
          ⟨fun h ↦ (em (z ∈ interior Q)).elim (fun h' ↦ Or.inl (interior_subset h'))
            fun h' ↦ Or.inr ⟨h, h'⟩, fun h ↦ h.elim And.left And.left⟩
        rw [hcov]
        exact (hTc.congr fun z hz ↦ if_pos hz).union_of_isClosed
          (continuousOn_id.congr fun z hz ↦ hSout z hz.2) hQk.isClosed
          (isClosed_closedBall.inter isOpen_interior.isClosed_compl)
      · intro z hz w hw h
        by_cases h1 : z ∈ Q <;> by_cases h2 : w ∈ Q <;> simp only [S, h1, h2,
          ↓reduceIte] at h
        · exact hTi h1 h2 h
        · exact absurd (h ▸ hTim ▸ mem_image_of_mem T h1) h2
        · exact absurd (h.symm ▸ hTim ▸ mem_image_of_mem T h2) h1
        · exact h
      · rintro _ ⟨z, hz, rfl⟩
        by_cases h : z ∈ Q
        · exact (hSQ h).1
        · rwa [show S z = z from if_neg h]
      · by_cases h : z ∈ Q
        · obtain ⟨w, hw, rfl⟩ : z ∈ T '' Q := hTim.symm ▸ h
          exact ⟨w, hw.1, if_pos hw⟩
        · exact ⟨z, hz, if_neg h⟩
      · have := interior_mono inter_subset_left h
        rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
        exact this.ne h1
    refine ⟨G ∘ S, hG.comp hS, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [image_comp, ← hc0, ← hc1]
      have : S '' openSegment ℝ (c 0) (c 1) = T '' openSegment ℝ (c 0) (c 1) :=
        image_congr fun z hz ↦ if_pos (interior_subset (hchord hz))
      rw [this, hTseg, ← image_comp]
      exact image_congr fun t ht ↦ hG.apply_symm (hea.norm_le (Ioo_subset_Icc_self ht))
    · rw [image_comp]
      have : S '' openSegment ℝ (e i 0) (e i 1) = openSegment ℝ (e i 0) (e i 1) := by
        refine (image_congr fun z hz ↦ hSout z fun h ↦ ?_).trans (image_id _)
        have hje := he i (by simp [hi])
        have hz0 : f i z = 0 := ((mem_openSegment_iff_sideLine hje.norm_zero hje.norm_one
          hje.ne).1 hz).2
        have hσ0 : σ i ≠ 0 := by simp only [σ]; split_ifs <;> norm_num
        exact sideLine_ne_zero_of_mem_interior hje.ne hσ0
          (interior_mono (inter_subset_right.trans (biInter_subset_of_mem hi)) h) hz0
      rw [this, hGs i hi]

end Port

end
