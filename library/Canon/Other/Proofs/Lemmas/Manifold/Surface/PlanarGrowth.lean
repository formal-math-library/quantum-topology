import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarChords
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarFill
import Canon.Other.Proofs.Lemmas.Topology.Plane.CrosscutFamily

/-!
# A planar set grows over an embedded disc

In a surface with liftable maps, a planar set and a disc meeting it lie in a common planar set.
Boundary circles of the set inside a slightly larger disc are filled; the remaining ones cross
that disc in crosscuts of which only finitely many reach the smaller disc, and after straightening
those the disc is glued along chords.
-/

noncomputable section

open Complex Set Metric Function
open scoped Topology Real

namespace Canon

variable {S : Type*} [TopologicalSpace S] [T2Space S] [Nonempty S] {K : Set S} {f : S → TwoSphere}
  {ι : Type} [Finite ι] {g : ι → ℂ → TwoSphere} {p : ℂ → S}

/-- Finitely many of a family of disjoint subintervals of an interval are longer than `δ`. -/
lemma finite_of_disjoint_Ioo {X : Set (ℝ × ℝ)} {w w' δ : ℝ} (hδ : 0 < δ)
    (hsub : ∀ x ∈ X, w ≤ x.1 ∧ x.1 ≤ w' ∧ δ ≤ x.2 - x.1)
    (hd : ∀ x ∈ X, ∀ y ∈ X, (Ioo x.1 x.2 ∩ Ioo y.1 y.2).Nonempty → x = y) : X.Finite := by
  refine Finite.of_finite_image (f := fun x : ℝ × ℝ ↦ ⌊x.1 / δ⌋)
    ((finite_Icc ⌊w / δ⌋ ⌊w' / δ⌋).subset ?_) fun x hx y hy e ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, -⟩ := hsub x hx
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right h1 hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right h2 hδ.le)⟩
  · simp only at e
    obtain ⟨-, -, hx'⟩ := hsub x hx
    obtain ⟨-, -, hy'⟩ := hsub y hy
    have habs := Int.abs_sub_lt_one_of_floor_eq_floor e
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at habs
    obtain ⟨hl, hr⟩ := abs_lt.1 habs
    refine hd x hx y hy ⟨(max x.1 y.1 + min x.2 y.2) / 2, ?_⟩
    have hlt : max x.1 y.1 < min x.2 y.2 := max_lt (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by linarith))
    exact ⟨⟨by linarith [le_max_left x.1 y.1], by linarith [min_le_left x.2 y.2]⟩,
      ⟨by linarith [le_max_right x.1 y.1], by linarith [min_le_right x.2 y.2]⟩⟩

/-- The maximal subinterval of an open set of reals around one of its points. -/
lemma exists_maximal_Ioo {O : Set ℝ} (hO : IsOpen O) {w w' t : ℝ} (ht : t ∈ Icc w w') (htO : t ∈ O)
    (hw : w ∉ O) (hw' : w' ∉ O) :
    ∃ a b, w ≤ a ∧ a < t ∧ t < b ∧ b ≤ w' ∧ a ∉ O ∧ b ∉ O ∧ Ioo a b ⊆ O := by
  set A := Icc w t ∩ Oᶜ
  set B := Icc t w' ∩ Oᶜ
  have hA : IsCompact A := isCompact_Icc.inter_right hO.isClosed_compl
  have hB : IsCompact B := isCompact_Icc.inter_right hO.isClosed_compl
  obtain ⟨⟨ha1, ha2⟩, ha⟩ := hA.sSup_mem ⟨w, ⟨le_rfl, ht.1⟩, hw⟩
  obtain ⟨⟨hb1, hb2⟩, hb⟩ := hB.sInf_mem ⟨w', ⟨ht.2, le_rfl⟩, hw'⟩
  refine ⟨sSup A, sInf B, ha1, ha2.lt_of_ne fun e ↦ ha (e ▸ htO),
    hb1.lt_of_ne fun e ↦ hb (e ▸ htO), hb2, ha, hb, fun s hs ↦ ?_⟩
  by_contra hsO
  rcases le_total s t with h | h
  · exact hs.1.not_ge (le_csSup hA.bddAbove ⟨⟨by linarith [hs.1, ha1], h⟩, hsO⟩)
  · exact hs.2.not_ge (csInf_le hB.bddBelow ⟨⟨h, by linarith [hs.2, hb2]⟩, hsO⟩)

omit [Nonempty S] in
/-- Finitely many disjoint arcs with ends outside an embedded disc cross it in a null family of
disjoint crosscuts. -/
theorem IsDiscMap.exists_crosscuts {ι : Type} [Finite ι] (hp : IsDiscMap p) (hS : HasPlaneCharts S)
    (c : ι → ℝ → S) (hcc : ∀ i, Continuous (c i)) (w w' : ι → ℝ)
    (hw : ∀ i, c i (w i) ∉ p '' closedBall 0 1) (hw' : ∀ i, c i (w' i) ∉ p '' closedBall 0 1)
    (hinj : ∀ i j, ∀ s ∈ Ioo (w i) (w' i), ∀ t ∈ Ioo (w j) (w' j), c i s = c j t →
      i = j ∧ s = t) :
    ∃ (κ : Type) (e : κ → ℝ → ℂ), (∀ k, IsCrosscut (e k)) ∧
      (Pairwise fun k l ↦ Disjoint (e k '' Ioo 0 1) (e l '' Ioo 0 1)) ∧
      (∀ k l, k ≠ l → ({e k 0, e k 1} : Set ℂ) ≠ {e l 0, e l 1}) ∧
      (∀ ε > 0, {k | ε < diam (e k '' Icc 0 1)}.Finite) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        p z ∈ ⋃ i, c i '' Icc (w i) (w' i) ↔ ∃ k, z ∈ e k '' Ioo 0 1 := by
  have : Nonempty S := ⟨p 0⟩
  set U := p '' ball (0 : ℂ) 1
  have hUo : IsOpen U := hp.isOpen_image_ball hS
  have hUsub : U ⊆ p '' closedBall 0 1 := image_mono ball_subset_closedBall
  set O : ι → Set ℝ := fun i ↦ c i ⁻¹' U
  let P : ι × ℝ × ℝ → Prop := fun x ↦ w x.1 ≤ x.2.1 ∧ x.2.1 < x.2.2 ∧
    x.2.2 ≤ w' x.1 ∧ x.2.1 ∉ O x.1 ∧ x.2.2 ∉ O x.1 ∧ Ioo x.2.1 x.2.2 ⊆ O x.1
  have hcl : ∀ x, P x → ∀ t ∈ Icc x.2.1 x.2.2, c x.1 t ∈ p '' closedBall 0 1 := by
    rintro ⟨i, a, b⟩ ⟨-, hab, -, -, -, hO⟩ t ht
    have : t ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
    exact closure_minimal (t := c i ⁻¹' (p '' closedBall 0 1))
      (fun s hs ↦ hUsub (hO hs : c i s ∈ U)) (hp.isCompact_image.isClosed.preimage (hcc i)) this
  have hstrict : ∀ x, P x → w x.1 < x.2.1 ∧ x.2.2 < w' x.1 := by
    rintro ⟨i, a, b⟩ hx
    refine ⟨lt_of_le_of_ne hx.1 fun e ↦ hw i ?_, lt_of_le_of_ne hx.2.2.1 fun e ↦ hw' i ?_⟩
    · simp only at e
      exact e ▸ hcl _ hx a ⟨le_rfl, hx.2.1.le⟩
    · simp only at e
      rw [← e]
      exact hcl _ hx b ⟨hx.2.1.le, le_rfl⟩
  have hdis : ∀ x y, P x → P y → x.1 = y.1 →
      (Ioo x.2.1 x.2.2 ∩ Ioo y.2.1 y.2.2).Nonempty → x = y := by
    rintro ⟨i, a, b⟩ ⟨_, a', b'⟩ ⟨-, -, -, ha, hb, hO⟩ ⟨-, -, -, ha', hb', hO'⟩ rfl ⟨t, ht, ht'⟩
    simp only [Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · rcases lt_trichotomy a a' with e | e | e
      · exact absurd (hO ⟨e, ht'.1.trans ht.2⟩) ha'
      · exact e
      · exact absurd (hO' ⟨e, ht.1.trans ht'.2⟩) ha
    · rcases lt_trichotomy b b' with e | e | e
      · exact absurd (hO' ⟨ht'.1.trans ht.2, e⟩) hb
      · exact e
      · exact absurd (hO ⟨ht.1.trans ht'.2, e⟩) hb'
  set q := invFunOn p (closedBall (0 : ℂ) 1)
  have hqc : ContinuousOn q (p '' closedBall 0 1) :=
    continuousOn_invFunOn (isCompact_closedBall _ _) hp.continuousOn hp.injOn
  let e : {x // P x} → ℝ → ℂ := fun x s ↦ q (c x.1.1 (x.1.2.1 + s * (x.1.2.2 - x.1.2.1)))
  have harg : ∀ x : {x // P x}, ∀ s ∈ Icc (0 : ℝ) 1,
      x.1.2.1 + s * (x.1.2.2 - x.1.2.1) ∈ Icc x.1.2.1 x.1.2.2 := fun x s hs ↦
    ⟨by nlinarith [hs.1, x.2.2.1], by nlinarith [hs.2, x.2.2.1]⟩
  have hargo : ∀ x : {x // P x}, ∀ s ∈ Ioo (0 : ℝ) 1,
      x.1.2.1 + s * (x.1.2.2 - x.1.2.1) ∈ Ioo x.1.2.1 x.1.2.2 := fun x s hs ↦
    ⟨by nlinarith [mul_pos hs.1 (sub_pos.2 x.2.2.1)],
      by nlinarith [mul_pos (sub_pos.2 hs.2) (sub_pos.2 x.2.2.1)]⟩
  have hpe : ∀ x : {x // P x}, ∀ s ∈ Icc (0 : ℝ) 1,
      p (e x s) = c x.1.1 (x.1.2.1 + s * (x.1.2.2 - x.1.2.1)) := fun x s hs ↦
    invFunOn_eq (hcl _ x.2 _ (harg x s hs))
  have hnorm : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → p z ∉ U → ‖z‖ = 1 := fun {z} hz hzU ↦
    (mem_closedBall_zero_iff.1 hz).antisymm
      (not_lt.1 fun hlt ↦ hzU (mem_image_of_mem p (mem_ball_zero_iff.2 hlt)))
  have hwin : ∀ x : {x // P x}, ∀ t ∈ Icc x.1.2.1 x.1.2.2,
      t ∈ Ioo (w x.1.1) (w' x.1.1) := fun x t ht ↦
    ⟨(hstrict _ x.2).1.trans_le ht.1, ht.2.trans_lt (hstrict _ x.2).2⟩
  have hecross : ∀ x, IsCrosscut (e x) := fun x ↦
    { continuousOn := hqc.comp ((hcc _).comp (by fun_prop)).continuousOn fun s hs ↦
        hcl _ x.2 _ (harg x s hs)
      injOn := fun s hs t ht he ↦ by
        have h' := congrArg p he
        rw [hpe x s hs, hpe x t ht] at h'
        have := (hinj _ _ _ (hwin x _ (harg x s hs)) _ (hwin x _ (harg x t ht)) h').2
        exact mul_right_cancel₀ (sub_pos.2 x.2.2.1).ne' (by linarith)
      norm_zero := by
        refine hnorm (invFunOn_mem (hcl _ x.2 _ (harg x 0 (by simp)))) ?_
        rw [hpe x 0 (by simp), zero_mul, add_zero]
        exact x.2.2.2.2.1
      norm_one := by
        refine hnorm (invFunOn_mem (hcl _ x.2 _ (harg x 1 (by simp)))) ?_
        rw [hpe x 1 (by simp), one_mul, add_sub_cancel]
        exact x.2.2.2.2.2.1
      norm_lt := fun s hs ↦ by
        obtain ⟨z, hz, hze⟩ : c x.1.1 (x.1.2.1 + s * (x.1.2.2 - x.1.2.1)) ∈ U :=
          x.2.2.2.2.2.2 (hargo x s hs)
        rw [← hpe x s (Ioo_subset_Icc_self hs)] at hze
        rw [← hp.injOn (ball_subset_closedBall hz)
          (show e x s ∈ closedBall (0 : ℂ) 1 from
            invFunOn_mem (hcl _ x.2 _ (harg x s (Ioo_subset_Icc_self hs)))) hze]
        exact mem_ball_zero_iff.1 hz }
  have hsame : ∀ (x y : {x // P x}), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, e x s = e y t →
      x.1.1 = y.1.1 ∧ x.1.2.1 + s * (x.1.2.2 - x.1.2.1) = y.1.2.1 + t * (y.1.2.2 - y.1.2.1) := by
    intro x y s hs t ht he
    have h' := congrArg p he
    rw [hpe x s hs, hpe y t ht] at h'
    exact hinj _ _ _ (hwin x _ (harg x s hs)) _ (hwin y _ (harg y t ht)) h'
  refine ⟨{x // P x}, e, hecross, fun x y hxy ↦ disjoint_left.2 ?_, fun x y hxy he ↦ hxy ?_,
    fun ε hε ↦ ?_, fun z hz ↦ ⟨fun hzK ↦ ?_, ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
    obtain ⟨h1, h2⟩ := hsame x y s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht) hts.symm
    exact hxy (Subtype.ext (hdis _ _ x.2 y.2 h1 ⟨_, hargo x s hs, h2 ▸ hargo y t ht⟩))
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have m0 : e x 0 ∈ ({e y 0, e y 1} : Set ℂ) := he ▸ mem_insert _ _
    have m1 : e x 1 ∈ ({e y 0, e y 1} : Set ℂ) := he ▸ mem_insert_of_mem _ rfl
    simp only [mem_insert_iff, mem_singleton_iff] at m0 m1
    have := x.2.2.1
    have := y.2.2.1
    refine Subtype.ext ?_
    rcases m0 with m0 | m0 <;> rcases m1 with m1 | m1
    · exact absurd (m0.trans m1.symm) (hecross x).ne
    · obtain ⟨e1, e2⟩ := hsame x y 0 h0 0 h0 m0
      obtain ⟨-, e3⟩ := hsame x y 1 h1 1 h1 m1
      exact Prod.ext e1 (Prod.ext (by linarith) (by linarith))
    · obtain ⟨-, e2⟩ := hsame x y 0 h0 1 h1 m0
      obtain ⟨-, e3⟩ := hsame x y 1 h1 0 h0 m1
      linarith
    · exact absurd (m0.trans m1.symm) (hecross x).ne
  · have hunif : ∀ i, ∃ δ > 0, ∀ s ∈ Icc (w i) (w' i) ∩ c i ⁻¹' (p '' closedBall 0 1),
        ∀ t ∈ Icc (w i) (w' i) ∩ c i ⁻¹' (p '' closedBall 0 1),
          dist s t < δ → dist (q (c i s)) (q (c i t)) < ε := fun i ↦ by
      have hTc : IsCompact (Icc (w i) (w' i) ∩ c i ⁻¹' (p '' closedBall 0 1)) :=
        isCompact_Icc.inter_right (hp.isCompact_image.isClosed.preimage (hcc i))
      exact Metric.uniformContinuousOn_iff.1 (hTc.uniformContinuousOn_of_continuous
        (hqc.comp (hcc i).continuousOn fun s hs ↦ hs.2)) ε hε
    choose δ hδ hδε using hunif
    have hfin : (⋃ i, (fun ab : ℝ × ℝ ↦ (i, ab)) ''
        {ab | P (i, ab) ∧ δ i ≤ ab.2 - ab.1}).Finite :=
      finite_iUnion fun i ↦ (finite_of_disjoint_Ioo (w := w i) (w' := w' i) (hδ i)
        (fun ab hab ↦ ⟨hab.1.1, hab.1.2.1.le.trans hab.1.2.2.1, hab.2⟩)
        fun ab hab ab' hab' hne ↦ (Prod.mk.injEq _ _ _ _ ▸
          hdis (i, ab) (i, ab') hab.1 hab'.1 rfl hne : i = i ∧ ab = ab').2).image _
    refine (hfin.preimage Subtype.val_injective.injOn).subset fun x hx ↦ ?_
    refine mem_iUnion.2 ⟨x.1.1, x.1.2, ⟨x.2, ?_⟩, rfl⟩
    by_contra! hlt
    refine hx.not_ge (diam_le_of_forall_dist_le hε.le ?_)
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hT : ∀ r ∈ Icc (0 : ℝ) 1, x.1.2.1 + r * (x.1.2.2 - x.1.2.1) ∈
        Icc (w x.1.1) (w' x.1.1) ∩ c x.1.1 ⁻¹' (p '' closedBall 0 1) := fun r hr ↦
      ⟨Ioo_subset_Icc_self (hwin x _ (harg x r hr)), hcl _ x.2 _ (harg x r hr)⟩
    refine (hδε _ _ (hT s hs) _ (hT t ht) (lt_of_le_of_lt ?_ hlt)).le
    exact Real.dist_le_of_mem_Icc (harg x s hs) (harg x t ht)
  · obtain ⟨i, t, ht, hyz⟩ := mem_iUnion.1 hzK
    have htO : t ∈ O i := ⟨z, hz, hyz.symm⟩
    obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h7⟩ := exists_maximal_Ioo (hUo.preimage (hcc i))
      ht htO (fun h' ↦ hw i (hUsub h')) (fun h' ↦ hw' i (hUsub h'))
    refine ⟨⟨(i, a, b), h1, h2.trans h3, h4, h5, h6, h7⟩, (t - a) / (b - a),
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
    simp only [e]
    rw [div_mul_cancel₀ _ (by linarith : b - a ≠ 0), add_sub_cancel, hyz]
    exact hp.injOn.leftInvOn_invFunOn (ball_subset_closedBall hz)
  · rintro ⟨x, s, hs, rfl⟩
    rw [hpe x s (Ioo_subset_Icc_self hs)]
    exact mem_iUnion.2 ⟨x.1.1,
      mem_image_of_mem _ (Ioo_subset_Icc_self (hwin x _ (harg x s (Ioo_subset_Icc_self hs))))⟩

/-- The boundary circles of a planar region, none of them inside an embedded disc, cross the disc
in a null family of disjoint crosscuts. -/
theorem IsPlanarRegion.exists_crosscuts (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S)
    (hp : IsDiscMap p) (hbig : ∀ i, ¬ IsPlanarRegion.circle K f g i ⊆ p '' closedBall 0 1) :
    ∃ (κ : Type) (e : κ → ℝ → ℂ), (∀ k, IsCrosscut (e k)) ∧
      (Pairwise fun k l ↦ Disjoint (e k '' Ioo 0 1) (e l '' Ioo 0 1)) ∧
      (∀ k l, k ≠ l → ({e k 0, e k 1} : Set ℂ) ≠ {e l 0, e l 1}) ∧
      (∀ ε > 0, {k | ε < diam (e k '' Icc 0 1)}.Finite) ∧
      ∀ z ∈ ball (0 : ℂ) 1, p z ∈ frontier K ↔ ∃ k, z ∈ e k '' Ioo 0 1 := by
  choose γ hγc hγi hγim hγg using h.exists_circle_param
  set c : ι → ℝ → S := fun i t ↦ γ i (anglePoint t)
  have hsph : ∀ t, anglePoint t ∈ sphere (0 : ℂ) 1 := fun t ↦
    mem_sphere_zero_iff_norm.2 (norm_anglePoint t)
  have hcmem : ∀ i t, c i t ∈ IsPlanarRegion.circle K f g i := fun i t ↦
    hγim i ▸ mem_image_of_mem _ (hsph t)
  have hw : ∀ i, ∃ w, c i w ∉ p '' closedBall 0 1 := fun i ↦ by
    obtain ⟨x, hx, hxp⟩ := not_subset.1 (hbig i)
    rw [← hγim i] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨t, -, rfl⟩ := exists_anglePoint_eq 0 (mem_sphere_zero_iff_norm.1 hz)
    exact ⟨t, hxp⟩
  choose w hw using hw
  obtain ⟨κ, e, he, hd, hend, hnull, hcov⟩ := hp.exists_crosscuts hS c
    (fun i ↦ (hγc i).comp_continuous continuous_anglePoint hsph) w (fun i ↦ w i + 2 * π) hw
    (fun i ↦ by simpa [c, anglePoint_add_two_pi] using hw i) fun i j s hs t ht he ↦ by
      obtain rfl : i = j := h.eq_of_mem_circle (he ▸ hcmem i s) (hcmem j t)
      refine ⟨rfl, ?_⟩
      rcases eq_or_eq_of_anglePoint_eq (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
        (hγi i (hsph s) (hsph t) he) with e | e | e
      · exact e
      · linarith [hs.1, e.1]
      · linarith [hs.2, e.1]
  refine ⟨κ, e, he, hd, hend, hnull, fun z hz ↦ ?_⟩
  rw [← hcov z hz, h.frontier_eq hS]
  refine iff_of_eq (congrArg (p z ∈ ·) (iUnion_congr fun i ↦ ?_))
  refine Subset.antisymm (fun y hy ↦ ?_) (image_subset_iff.2 fun t _ ↦ hcmem i t)
  obtain ⟨y', hy', rfl⟩ := hγim i ▸ hy
  obtain ⟨t, ht, rfl⟩ := exists_anglePoint_eq (w i) (mem_sphere_zero_iff_norm.1 hy')
  exact mem_image_of_mem _ (Ico_subset_Icc_self ht)

/-- **Growth**: a planar set and a disc that meets it lie in a planar set. -/
theorem IsPlanar.exists_superset (hK : IsPlanar K) (hS : HasPlaneCharts S) (hl : HasLiftableMaps S)
    (hp : IsDiscMap p) {ρ : ℝ} (hρ : ρ < 1) (hmeet : (p '' closedBall 0 ρ ∩ K).Nonempty) :
    ∃ K', IsPlanar K' ∧ K ∪ p '' closedBall 0 ρ ⊆ K' := by
  obtain ⟨f, ι, hι, g, hfg⟩ := hK
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing K f ι with
  | _ n ih =>
  have := hι
  by_cases hcase : ∃ i, IsPlanarRegion.circle K f g i ⊆ p '' closedBall 0 1
  · obtain ⟨i, hi⟩ := hcase
    rcases hfg.exists_fill hS hp hi with hsub | ⟨T, f', ι', hι', g', hfg', hlt⟩
    · exact ⟨_, hp.isPlanar, union_subset hsub (image_mono (closedBall_subset_closedBall hρ.le))⟩
    · obtain ⟨K', hK', hKK'⟩ := ih _ (hn ▸ hlt) (hmeet.mono (inter_subset_inter_right _
        subset_union_left)) f' ι' hι' g' hfg' rfl
      exact ⟨K', hK', (union_subset_union_left _ subset_union_left).trans hKK'⟩
  obtain ⟨κ, e, he, hd, hend, hnull, hcov⟩ :=
    hfg.exists_crosscuts hS hp (fun i hi ↦ hcase ⟨i, hi⟩)
  obtain ⟨G, s, u, v, hGc, hGi, hGm, hGb, hρG, huv, hsd, hsG⟩ := exists_disc_of_crosscuts he hd
    hend hnull (ρ := max ρ (1 / 2)) (lt_max_of_lt_right (by norm_num))
    (max_lt hρ (by norm_num))
  set L := closedBall (0 : ℂ) 1 ∩ G ⁻¹' closedBall 0 (max ρ (1 / 2))
  have hL : IsCompact L := (isCompact_closedBall _ _).of_isClosed_subset
    (hGc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_closedBall) inter_subset_left
  have hLlt : ∀ z ∈ L, ‖z‖ < 1 := fun z hz ↦ by
    obtain ⟨y, hy, hyz⟩ := hρG hz.2
    rw [← hGi (ball_subset_closedBall hy) hz.1 hyz]
    exact mem_ball_zero_iff.1 hy
  obtain ⟨r₀, hr₀, hr₀'⟩ : ∃ r₀ < 1, ∀ z ∈ L, ‖z‖ ≤ r₀ := by
    rcases L.eq_empty_or_nonempty with hLe | hLe
    · exact ⟨0, one_pos, fun z hz ↦ absurd hz (hLe ▸ notMem_empty z)⟩
    · obtain ⟨z, hz, hzmax⟩ := hL.exists_isMaxOn hLe continuous_norm.continuousOn
      exact ⟨‖z‖, hLlt z hz, fun y hy ↦ hzmax hy⟩
  have hmid : ∀ i ∈ s, ‖(1 / 2 : ℝ) • u i + (1 / 2 : ℝ) • v i‖ < 1 := fun i hi ↦ by
    obtain ⟨h1, h2, h3⟩ := huv i hi
    exact ((mem_openSegment_iff_sideLine h1 h2 h3).1
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩).1
  set M := insert r₀ (insert (1 / 2)
    (s.image fun i ↦ ‖(1 / 2 : ℝ) • u i + (1 / 2 : ℝ) • v i‖))
  have hM : M.max' (Finset.insert_nonempty _ _) < 1 :=
    (Finset.max'_lt_iff _ _).2 fun y hy ↦ by
      simp only [M, Finset.mem_insert, Finset.mem_image] at hy
      rcases hy with rfl | rfl | ⟨i, hi, rfl⟩
      · exact hr₀
      · norm_num
      · exact hmid i hi
  obtain ⟨r, hrM, hr⟩ : ∃ r, (∀ x ∈ M, x < r) ∧ r < 1 :=
    ⟨(M.max' (Finset.insert_nonempty _ _) + 1) / 2, fun x hx ↦ by linarith [M.le_max' x hx],
      by linarith⟩
  have hr0 : 0 < r := lt_trans (by norm_num : (0 : ℝ) < 1 / 2)
    (hrM _ (by simp [M]))
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, (r : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith [mem_closedBall_zero_iff.1 hz, norm_nonneg z]
  set p' := p ∘ G ∘ fun z : ℂ ↦ (r : ℂ) * z
  have hp' : IsDiscMap p' := hp.comp
    ⟨hGc.comp (by fun_prop) fun z hz ↦ ball_subset_closedBall (hball z hz),
      hGi.comp (mul_right_injective₀ (by exact_mod_cast hr0.ne')).injOn
        fun z hz ↦ ball_subset_closedBall (hball z hz)⟩
    fun z hz ↦ hGm (ball_subset_closedBall (hball z hz))
  have hscale : ∀ i z, sideLine (u i / r) (v i / r) z =
      sideLine (u i) (v i) ((r : ℂ) * z) / r ^ 2 := fun i z ↦ by
    simp [sideLine, mul_im, div_ofReal_re, div_ofReal_im]
    field_simp
    ring
  have hzero : ∀ i ∈ s, ∀ z ∈ closedBall (0 : ℂ) 1,
      sideLine (u i / r) (v i / r) z = 0 ↔ (r : ℂ) * z ∈ openSegment ℝ (u i) (v i) := by
    intro i hi z hz
    obtain ⟨h1, h2, h3⟩ := huv i hi
    rw [mem_openSegment_iff_sideLine h1 h2 h3, hscale, div_eq_zero_iff]
    have := hball z hz
    exact ⟨fun h ↦ ⟨mem_ball_zero_iff.1 this, h.resolve_right (by positivity)⟩,
      fun h ↦ Or.inl h.2⟩
  have hpρ : p '' closedBall 0 ρ ⊆ p' '' closedBall 0 1 := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' := closedBall_subset_closedBall (le_max_left ρ (1 / 2)) hy
    obtain ⟨z, hz, rfl⟩ := hρG hy'
    have hzr : ‖z‖ ≤ r := (hr₀' z ⟨ball_subset_closedBall hz, hy'⟩).trans
      (hrM r₀ (by simp [M])).le
    refine ⟨z / r, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hr0.le,
        div_le_one hr0]
      exact hzr
    · have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
      simp only [p', comp_apply, mul_div_cancel₀ _ this]
  refine ⟨K ∪ p' '' closedBall 0 1, ?_, union_subset_union_right K hpρ⟩
  refine IsPlanar.union_of_chords (κ := {i // i ∈ s}) (u := fun i ↦ u i / r) (v := fun i ↦ v i / r)
    ⟨f, ι, hι, g, hfg⟩ hS hl hp' (fun i ↦ ?_) (fun i j hji z hz h1 h2 ↦ ?_) (fun i ↦ ?_)
    (fun z hz ↦ ?_) (hmeet.mono (inter_subset_inter_left _ hpρ))
  · obtain ⟨-, -, h3⟩ := huv i i.2
    exact fun e ↦ h3 ((div_left_inj' (by exact_mod_cast hr0.ne')).1 e)
  · exact disjoint_left.1 (hsd i.2 j.2 fun e ↦ hji (Subtype.ext e.symm))
      ((hzero i i.2 z hz).1 h1) ((hzero j j.2 z hz).1 h2)
  · set m := (1 / 2 : ℝ) • u i + (1 / 2 : ℝ) • v i
    have hm : ‖m / (r : ℂ)‖ < 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0]
      exact hrM _ (by
        simp only [M, Finset.mem_insert, Finset.mem_image]
        exact Or.inr (Or.inr ⟨i, i.2, rfl⟩))
    refine ⟨m / r, hm, (hzero i i.2 _ (mem_closedBall_zero_iff.2 hm.le)).2 ?_⟩
    rw [mul_div_cancel₀ _ (by exact_mod_cast hr0.ne')]
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  · simp only [p', comp_apply, hcov _ (hGb (hball z hz)), hsG _ (hball z hz), Subtype.exists,
      exists_prop]
    exact exists_congr fun i ↦ and_congr_right fun hi ↦ (hzero i hi z hz).symm

end Canon

end
