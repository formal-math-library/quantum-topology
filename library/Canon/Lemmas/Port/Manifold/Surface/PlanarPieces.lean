import Canon.Lemmas.Port.Manifold.Surface.PlanarBand

/-!
# A disc glued along several arcs

In a surface with liftable maps a disc that meets a planar set in finitely many arcs of its
boundary glues to it as a planar set: the disc is halved until every half carries at most two
arcs.
-/

noncomputable section

open Complex Set Metric Function
open scoped Topology Real ComplexConjugate

namespace Port

/-- An angle strictly between zero and a half turn gives a point above the axis. -/
lemma im_anglePoint_pos {t : ℝ} (ht : t ∈ Ioo 0 π) : 0 < (anglePoint t).im := by
  rw [anglePoint_im]
  exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2

/-- An angle strictly between a half and a whole turn gives a point below the axis. -/
lemma im_anglePoint_neg {t : ℝ} (ht : t ∈ Ioo π (2 * π)) : (anglePoint t).im < 0 := by
  rw [anglePoint_im, ← Real.sin_sub_two_pi]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht.1])

/-- The first half turn covers the closed upper half circle. -/
lemma image_anglePoint_Icc_zero_pi :
    anglePoint '' Icc 0 π = {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨norm_anglePoint t, by
      rw [anglePoint_im]; exact Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht, rfl⟩ := exists_anglePoint_eq 0 h1
    refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
    by_contra! h
    exact (im_anglePoint_neg ⟨h, by linarith [ht.2]⟩).not_ge h2

/-- Squashing down sends exactly the upper arc to the axis. -/
lemma squashDown_im_eq_zero_iff {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (squashDown z).im = 0 ↔ ‖z‖ = 1 ∧ 0 ≤ z.im := by
  obtain ⟨-, -, -, h4, h5⟩ := squashDown_props hz
  constructor
  · intro h
    rcases lt_or_eq_of_le hz with h' | h'
    · exact absurd h (h5 h').ne
    · refine ⟨h', ?_⟩
      by_contra! hlt
      rw [h4 h' hlt.le] at h
      exact hlt.ne h
  · rintro ⟨h1, h2⟩
    have h3 : z.im = √(1 - z.re ^ 2) := by
      rw [← Real.sqrt_sq h2]
      congr 1
      linarith [norm_eq_one_iff_sq.1 h1]
    simp [squashDown, ← h3]

variable {S : Type*} [TopologicalSpace S] [T2Space S] [Nonempty S] {K : Set S} {p : ℂ → S}

/-- A disc meeting a planar set in finitely many boundary arcs glues to a planar set. -/
theorem IsPlanar.glue_arcs (hK : IsPlanar K) (hS : HasPlaneCharts S) (hl : HasLiftableMaps S)
    (hp : IsDiscMap p) {w : ℝ} {s : Finset (ℝ × ℝ)} (hne : s.Nonempty)
    (hs : ∀ I ∈ s, w < I.1 ∧ I.1 < I.2 ∧ I.2 < w + 2 * π)
    (hd : (s : Set (ℝ × ℝ)).PairwiseDisjoint fun I ↦ Icc I.1 I.2)
    (harc : ∀ z ∈ closedBall (0 : ℂ) 1,
      p z ∈ K ↔ ∃ I ∈ s, z ∈ anglePoint '' Icc I.1 I.2) :
    IsPlanar (K ∪ p '' closedBall 0 1) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s K p w with
  | _ n ih =>
  have hπ := Real.pi_pos
  have hlt : ∀ I ∈ s, ∀ J ∈ s, I ≠ J → I.1 ≤ J.1 → I.2 < J.1 := fun I hI J hJ hIJ hle ↦ by
    by_contra! h
    exact disjoint_left.1 (hd hI hJ hIJ) ⟨hle, h⟩ ⟨le_rfl, (hs J hJ).2.1.le⟩
  obtain ⟨I, hI, hImin⟩ := s.exists_min_image Prod.fst hne
  obtain ⟨hwa, hab, hbw⟩ := hs I hI
  rcases (s.erase I).eq_empty_or_nonempty with h1 | h1
  · obtain ⟨f, ι, hι, g, hfg⟩ := hK
    refine (hfg.glue_arc hS hp hwa hab hbw fun z hz ↦ ?_).1
    rw [harc z hz]
    refine ⟨fun ⟨J, hJ, hJz⟩ ↦ ?_, fun h ↦ ⟨I, hI, h⟩⟩
    by_cases hJI : J = I
    · rwa [hJI] at hJz
    · exact absurd (Finset.mem_erase.2 ⟨hJI, hJ⟩) (by simp [h1])
  obtain ⟨J, hJ, hJmin⟩ := (s.erase I).exists_min_image Prod.fst h1
  obtain ⟨hJI, hJs⟩ := Finset.mem_erase.1 hJ
  obtain ⟨-, hab', hbw'⟩ := hs J hJs
  have hIJ := hlt I hI J hJs (Ne.symm hJI) (hImin J hJs)
  set t := (s.erase I).erase J
  have hst : ∀ L, L ∈ s ↔ L = I ∨ L = J ∨ L ∈ t := fun L ↦ by
    simp only [t, Finset.mem_erase]
    constructor
    · intro h
      tauto
    · rintro (rfl | rfl | ⟨-, -, h⟩) <;> assumption
  rcases t.eq_empty_or_nonempty with h2 | h2
  · obtain ⟨f, ι, hι, g, hfg⟩ := hK
    refine hfg.glue_pair hS hl hp hwa hab hIJ hab' hbw' fun z hz ↦ ?_
    rw [harc z hz]
    refine ⟨?_, fun h ↦ h.elim (fun h ↦ ⟨I, hI, h⟩) fun h ↦ ⟨J, hJs, h⟩⟩
    rintro ⟨L, hL, hLz⟩
    rcases (hst L).1 hL with rfl | rfl | h
    · exact Or.inl hLz
    · exact Or.inr hLz
    · simp [h2] at h
  obtain ⟨M, hM, hMmin⟩ := t.exists_min_image Prod.fst h2
  have hts : ∀ L ∈ t, L ∈ s ∧ L ≠ I ∧ L ≠ J ∧ M.1 ≤ L.1 := fun L hL ↦ by
    have := hL
    simp only [t, Finset.mem_erase] at this
    exact ⟨this.2.2, this.2.1, this.1, hMmin L hL⟩
  have hJM : J.2 < M.1 := hlt J hJs M (hts M hM).1 (hts M hM).2.2.1.symm
    (hJmin M (Finset.mem_erase.2 ⟨(hts M hM).2.1, (hts M hM).1⟩))
  obtain ⟨-, habM, hbwM⟩ := hs M (hts M hM).1
  set r := (w + I.1) / 2 with hr
  set q := (J.2 + M.1) / 2 with hq
  have hrq : r < q := by linarith
  have hqr : q < r + 2 * π := by linarith
  obtain ⟨u, hu, hu0, hu1⟩ := exists_strictMono_affine (p := 0) (q := π) hrq hπ
  obtain ⟨v, hv, hv0, hv1⟩ :=
    exists_strictMono_affine (p := π) (q := 2 * π) hqr (by linarith)
  obtain ⟨φ, hφ, hφu, hφv⟩ := exists_strictMono_glue hrq.le hqr.le hu hv (hu1.trans hv0.symm)
  have hr0 : φ r = 0 := (hφu (left_mem_Icc.2 hrq.le)).trans hu0
  have hq0 : φ q = π := (hφu (right_mem_Icc.2 hrq.le)).trans hu1
  have hend : φ (r + 2 * π) = 2 * π := (hφv (right_mem_Icc.2 hqr.le)).trans hv1
  obtain ⟨R, hR, hRe⟩ := exists_homeomorph_of_window (w' := 0) hφ.1 hφ.2 hr0
    (by rw [hend, zero_add])
  have hφI : ∀ L ∈ s, r < L.1 ∧ L.1 < L.2 ∧ L.2 < r + 2 * π ∧
      φ '' Icc L.1 L.2 = Icc (φ L.1) (φ L.2) := fun L hL ↦ by
    obtain ⟨e1, e2, e3⟩ := hs L hL
    have e1' : r < L.1 := by linarith [hImin L hL]
    have e3' : L.2 < r + 2 * π := by linarith
    have hsub : Icc L.1 L.2 ⊆ Icc r (r + 2 * π) := Icc_subset_Icc e1'.le e3'.le
    refine ⟨e1', e2, e3', Subset.antisymm ?_ (intermediate_value_Icc e2.le (hφ.1.mono hsub))⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hφ.2.monotoneOn (hsub (left_mem_Icc.2 e2.le)) (hsub hx) hx.1,
      hφ.2.monotoneOn (hsub hx) (hsub (right_mem_Icc.2 e2.le)) hx.2⟩
  set p' : ℂ → S := p ∘ R.symm
  have hR' : ∀ z, ‖R.symm z‖ = ‖z‖ := fun z ↦ by rw [← hR, R.apply_symm_apply]
  have hRm : MapsTo R.symm (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff, hR']; exact mem_closedBall_zero_iff.1 hz
  have hp' : IsDiscMap p' :=
    hp.comp ⟨R.symm.continuous.continuousOn, R.symm.injective.injOn⟩ hRm
  have himg : p' '' closedBall 0 1 = p '' closedBall 0 1 := by
    rw [image_comp]
    congr 1
    refine hRm.image_subset.antisymm fun z hz ↦ ⟨R z, ?_, R.symm_apply_apply z⟩
    rw [mem_closedBall_zero_iff, hR]
    exact mem_closedBall_zero_iff.1 hz
  have harc' : ∀ z ∈ closedBall (0 : ℂ) 1,
      p' z ∈ K ↔ ∃ L ∈ s, z ∈ anglePoint '' Icc (φ L.1) (φ L.2) := fun z hz ↦ by
    show p (R.symm z) ∈ K ↔ _
    rw [harc _ (hRm hz)]
    refine exists_congr fun L ↦ and_congr_right fun hL ↦ ?_
    obtain ⟨e1, e2, e3, e4⟩ := hφI L hL
    rw [← e4, image_image]
    have hsub : Icc L.1 L.2 ⊆ Icc r (r + 2 * π) := Icc_subset_Icc e1.le e3.le
    constructor
    · rintro ⟨x, hx, hxz⟩
      refine ⟨x, hx, show anglePoint (φ x) = z from ?_⟩
      rw [← hRe x (hsub hx), hxz, R.apply_symm_apply]
    · rintro ⟨x, hx, hxz⟩
      refine ⟨x, hx, ?_⟩
      simp only at hxz
      rw [← hxz, ← hRe x (hsub hx), R.symm_apply_apply]
  have hmem : r ∈ Icc r (r + 2 * π) := ⟨le_rfl, by linarith⟩
  have hqm : q ∈ Icc r (r + 2 * π) := ⟨hrq.le, hqr.le⟩
  have hupper : ∀ L, L = I ∨ L = J → Icc (φ L.1) (φ L.2) ⊆ Ioo 0 π := fun L hL ↦ by
    have hLs : L ∈ s := hL.elim (fun e ↦ e ▸ hI) fun e ↦ e ▸ hJs
    have hLq : L.2 < q := hL.elim (fun e ↦ by rw [e]; linarith) fun e ↦ by rw [e]; linarith
    obtain ⟨e1, e2, e3, -⟩ := hφI L hLs
    rw [← hr0, ← hq0]
    exact Icc_subset_Ioo (hφ.2 hmem ⟨e1.le, by linarith⟩ e1)
      (hφ.2 ⟨by linarith, e3.le⟩ hqm hLq)
  have hlower : ∀ L ∈ t, Icc (φ L.1) (φ L.2) ⊆ Ioo π (2 * π) := fun L hL ↦ by
    obtain ⟨hLs, -, -, hLM⟩ := hts L hL
    obtain ⟨e1, e2, e3, -⟩ := hφI L hLs
    refine Icc_subset_Ioo ?_ ?_
    · rw [← hq0]
      exact hφ.2 hqm ⟨e1.le, by linarith⟩ (by linarith)
    · rw [← hend]
      exact hφ.2 ⟨by linarith, e3.le⟩ (right_mem_Icc.2 (by linarith)) e3
  have hmono : ∀ {x y : ℝ}, r ≤ x → x < y → y ≤ r + 2 * π → φ x < φ y := fun h1 h2 h3 ↦
    hφ.2 ⟨h1, by linarith⟩ ⟨by linarith, h3⟩ h2
  have hUm : MapsTo squashUp (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun z hz ↦
    mem_closedBall_zero_iff.2 (squashUp_props (mem_closedBall_zero_iff.1 hz)).1
  have hDm : MapsTo squashDown (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun z hz ↦
    mem_closedBall_zero_iff.2 (squashDown_props (mem_closedBall_zero_iff.1 hz)).1
  obtain ⟨hrI, -, -, -⟩ := hφI I hI
  obtain ⟨-, -, hJr, -⟩ := hφI J hJs
  set K₁ := K ∪ (p' ∘ squashUp) '' closedBall 0 1
  have hK₁ : IsPlanar K₁ := by
    obtain ⟨f, ι, hι, g, hfg⟩ := hK
    refine hfg.glue_pair hS hl (hp'.comp isDiscMap_squashUp hUm) (w := 0)
      (a := φ I.1) (b := φ I.2) (a' := φ J.1) (b' := φ J.2)
      (by rw [← hr0]; exact hmono le_rfl hrI (by linarith)) (hmono hrI.le hab (by linarith))
      (hmono (by linarith) hIJ (by linarith)) (hmono (by linarith) hab' hJr.le)
      (by rw [zero_add, ← hend]; exact hmono (by linarith) hJr le_rfl) fun z hz ↦ ?_
    obtain ⟨-, h2, h3, h4, -⟩ := squashUp_props (mem_closedBall_zero_iff.1 hz)
    rw [comp_apply, harc' _ (hUm hz)]
    constructor
    · rintro ⟨L, hL, x, hx, hxz⟩
      rcases (hst L).1 hL with e | e | e
      · have hn : ‖squashUp z‖ = 1 := by rw [← hxz]; exact norm_anglePoint x
        rw [h4 (h3 hn).1 (h3 hn).2] at hxz
        exact Or.inl ⟨x, e ▸ hx, hxz⟩
      · have hn : ‖squashUp z‖ = 1 := by rw [← hxz]; exact norm_anglePoint x
        rw [h4 (h3 hn).1 (h3 hn).2] at hxz
        exact Or.inr ⟨x, e ▸ hx, hxz⟩
      · have := im_anglePoint_neg (hlower L e hx)
        rw [hxz] at this
        linarith
    · have key : ∀ L, (L = I ∨ L = J) → z ∈ anglePoint '' Icc (φ L.1) (φ L.2) →
          ∃ L' ∈ s, squashUp z ∈ anglePoint '' Icc (φ L'.1) (φ L'.2) := by
        rintro L hL ⟨x, hx, rfl⟩
        rw [h4 (norm_anglePoint x) (im_anglePoint_pos (hupper L hL hx)).le]
        exact ⟨L, hL.elim (fun e ↦ e ▸ hI) fun e ↦ e ▸ hJs, x, hx, rfl⟩
      exact fun h ↦ h.elim (key I (Or.inl rfl)) (key J (Or.inr rfl))
  obtain ⟨Mx, hMx, hMmax⟩ := t.exists_max_image Prod.snd h2
  set b := φ Mx.2
  have hb : b < 2 * π := (hlower Mx hMx (right_mem_Icc.2 (hmono (hφI Mx (hts Mx hMx).1).1.le
    (hφI Mx (hts Mx hMx).1).2.1 (hφI Mx (hts Mx hMx).1).2.2.1.le).le)).2
  have hbπ : π < b := (hlower Mx hMx (right_mem_Icc.2 (hmono (hφI Mx (hts Mx hMx).1).1.le
    (hφI Mx (hts Mx hMx).1).2.1 (hφI Mx (hts Mx hMx).1).2.2.1.le).le)).1
  set s' : Finset (ℝ × ℝ) := insert (0, π) (t.image fun L ↦ (φ L.1, φ L.2))
  have hcard : s'.card < n := by
    have e1 : (t.image fun L ↦ (φ L.1, φ L.2)).card ≤ t.card := Finset.card_image_le
    have e2 : s'.card ≤ (t.image fun L ↦ (φ L.1, φ L.2)).card + 1 := Finset.card_insert_le _ _
    have e3 : t.card + 1 = (s.erase I).card := Finset.card_erase_add_one hJ
    have e4 : (s.erase I).card + 1 = s.card := Finset.card_erase_add_one hI
    omega
  have hfinal := ih s'.card hcard hK₁ (hp'.comp isDiscMap_squashDown hDm) (w := (b - 2 * π) / 2)
    (Finset.insert_nonempty _ _) (fun L hL ↦ ?_) ?_ (fun z hz ↦ ?_) rfl
  · have hcover : p' '' closedBall 0 1 ⊆
        (p' ∘ squashUp) '' closedBall 0 1 ∪ (p' ∘ squashDown) '' closedBall 0 1 := by
      rintro _ ⟨z, hz, rfl⟩
      rcases le_total 0 z.im with h | h
      · obtain ⟨y, hy, hyz, -⟩ := exists_squashUp_eq (mem_closedBall_zero_iff.1 hz) h
        exact Or.inl ⟨y, mem_closedBall_zero_iff.2 hy, by rw [comp_apply, hyz]⟩
      · obtain ⟨y, hy, hyz, -⟩ := exists_squashDown_eq (mem_closedBall_zero_iff.1 hz) h
        exact Or.inr ⟨y, mem_closedBall_zero_iff.2 hy, by rw [comp_apply, hyz]⟩
    convert hfinal using 1
    rw [union_assoc, ← himg]
    refine congrArg (K ∪ ·) (hcover.antisymm (union_subset ?_ ?_))
    · rw [image_comp]; exact image_mono hUm.image_subset
    · rw [image_comp]; exact image_mono hDm.image_subset
  · rcases Finset.mem_insert.1 hL with rfl | hL
    · exact ⟨by simp only; linarith, hπ, by simp only; linarith⟩
    · obtain ⟨L', hL', rfl⟩ := Finset.mem_image.1 hL
      obtain ⟨e1, e2, e3, -⟩ := hφI L' (hts L' hL').1
      have e4 := hlower L' hL' (left_mem_Icc.2 (hmono e1.le e2 e3.le).le)
      have e5 : φ L'.2 ≤ b := hφ.2.monotoneOn ⟨by linarith, e3.le⟩
        ⟨by linarith [(hφI Mx (hts Mx hMx).1).1, (hφI Mx (hts Mx hMx).1).2.1],
          (hφI Mx (hts Mx hMx).1).2.2.1.le⟩ (hMmax L' hL')
      exact ⟨by simp only; linarith [e4.1], hmono e1.le e2 e3.le, by simp only; linarith⟩
  · intro X hX Y hY hXY
    simp only [Finset.coe_insert, Finset.coe_image, mem_insert_iff, mem_image,
      Finset.mem_coe] at hX hY
    have hzero : ∀ L ∈ t, Disjoint (Icc (0 : ℝ) π) (Icc (φ L.1) (φ L.2)) := fun L hL ↦
      disjoint_left.2 fun x hx hx' ↦ (hlower L hL hx').1.not_ge hx.2
    rcases hX with rfl | ⟨L, hL, rfl⟩ <;> rcases hY with rfl | ⟨L', hL', rfl⟩
    · exact absurd rfl hXY
    · exact hzero L' hL'
    · exact (hzero L hL).symm
    · have hne' : L ≠ L' := fun e ↦ hXY (by rw [e])
      obtain ⟨e1, e2, e3, e4⟩ := hφI L (hts L hL).1
      obtain ⟨f1, f2, f3, f4⟩ := hφI L' (hts L' hL').1
      show Disjoint (Icc (φ L.1) (φ L.2)) (Icc (φ L'.1) (φ L'.2))
      rw [← e4, ← f4, disjoint_iff_inter_eq_empty, ← hφ.2.injOn.image_inter
        (Icc_subset_Icc e1.le e3.le) (Icc_subset_Icc f1.le f3.le),
        (hd (hts L hL).1 (hts L' hL').1 hne').inter_eq, image_empty]
  · rw [comp_apply]
    obtain ⟨-, h2, h3, h4, -⟩ := squashDown_props (mem_closedBall_zero_iff.1 hz)
    have hUp : (∃ y ∈ closedBall (0 : ℂ) 1, p' (squashUp y) = p' (squashDown z)) ↔
        ‖z‖ = 1 ∧ 0 ≤ z.im := by
      rw [← squashDown_im_eq_zero_iff (mem_closedBall_zero_iff.1 hz)]
      constructor
      · rintro ⟨y, hy, he⟩
        have := hp'.injOn (hUm hy) (hDm hz) he
        exact le_antisymm h2 (this ▸ (squashUp_props (mem_closedBall_zero_iff.1 hy)).2.1)
      · intro he
        obtain ⟨y, hy, hye, -⟩ :=
          exists_squashUp_eq (mem_closedBall_zero_iff.1 (hDm hz)) he.ge
        exact ⟨y, mem_closedBall_zero_iff.2 hy, by rw [hye]⟩
    have hs' : (∃ L ∈ s', z ∈ anglePoint '' Icc L.1 L.2) ↔ (‖z‖ = 1 ∧ 0 ≤ z.im) ∨
        ∃ L ∈ t, z ∈ anglePoint '' Icc (φ L.1) (φ L.2) := by
      simp only [s', Finset.exists_mem_insert, Finset.exists_mem_image,
        image_anglePoint_Icc_zero_pi, mem_ofPred_eq]
    rw [hs', mem_union, mem_image, harc' _ (hDm hz)]
    simp only [comp_apply]
    rw [hUp]
    constructor
    · rintro (⟨L, hL, x, hx, hxz⟩ | h)
      · rcases (hst L).1 hL with e | e | e
        · have := im_anglePoint_pos (hupper L (Or.inl e) hx)
          rw [hxz] at this
          linarith
        · have := im_anglePoint_pos (hupper L (Or.inr e) hx)
          rw [hxz] at this
          linarith
        · have hn : ‖squashDown z‖ = 1 := by rw [← hxz]; exact norm_anglePoint x
          rw [h4 (h3 hn).1 (h3 hn).2] at hxz
          exact Or.inr ⟨L, e, x, hx, hxz⟩
      · exact Or.inl h
    · rintro (h | ⟨L, hL, x, hx, rfl⟩)
      · exact Or.inr h
      · refine Or.inl ⟨L, (hts L hL).1, x, hx, ?_⟩
        rw [h4 (norm_anglePoint x) (im_anglePoint_neg (hlower L hL hx)).le]

end Port

end
