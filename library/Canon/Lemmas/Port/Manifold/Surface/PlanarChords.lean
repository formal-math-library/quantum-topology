import Canon.Lemmas.Port.Manifold.Surface.PlanarPieces
import Canon.Lemmas.Port.Topology.Plane.Straightening

/-!
# A disc crossed by the frontier of a planar set in disjoint chords

Where the frontier of a planar set crosses an embedded disc in finitely many disjoint chords, the
chords cut the disc into convex regions; those outside the set are glued to it one after another
along their chords, so the set and the disc together are planar.
-/

noncomputable section

open Complex Set Metric Function
open scoped Topology Real

namespace Port

/-- A compact preconnected part of the circle missing the direction `w`, with two points, is the
arc over a closed interval of angles. -/
lemma exists_Icc_image_anglePoint {A : Set ℂ} (hA : IsCompact A) (hAp : IsPreconnected A)
    (hA2 : A.Nontrivial) (hn : ∀ z ∈ A, ‖z‖ = 1) {w : ℝ} (hw : anglePoint w ∉ A) :
    ∃ a b, w < a ∧ a < b ∧ b < w + 2 * π ∧ A = anglePoint '' Icc a b := by
  set T := Icc w (w + 2 * π) ∩ anglePoint ⁻¹' A
  have hAT : A = anglePoint '' T := by
    refine Subset.antisymm (fun z hz ↦ ?_) (by rintro _ ⟨t, ht, rfl⟩; exact ht.2)
    obtain ⟨t, ht, rfl⟩ := exists_anglePoint_eq w (hn z hz)
    exact mem_image_of_mem _ ⟨Ico_subset_Icc_self ht, hz⟩
  have hTc : IsCompact T :=
    isCompact_Icc.inter_right (hA.isClosed.preimage continuous_anglePoint)
  have hTne : T.Nonempty := image_nonempty.1 (hAT ▸ hA2.nonempty)
  have hT : ∀ t ∈ T, w < t ∧ t < w + 2 * π := fun t ht ↦
    ⟨lt_of_le_of_ne ht.1.1 fun e ↦ hw (e ▸ ht.2),
      lt_of_le_of_ne ht.1.2 fun e ↦ hw (anglePoint_add_two_pi w ▸ e ▸ ht.2)⟩
  set a := sInf T
  set b := sSup T
  obtain ⟨ha1, -⟩ := hT a (hTc.sInf_mem hTne)
  obtain ⟨-, hb2⟩ := hT b (hTc.sSup_mem hTne)
  have hsub : T ⊆ Icc a b := fun t ht ↦
    ⟨csInf_le hTc.bddBelow ht, le_csSup hTc.bddAbove ht⟩
  have hinj : InjOn anglePoint (Icc a b) := injOn_anglePoint ha1 hb2.le
  have hTeq : invFunOn anglePoint (Icc a b) '' A = T := by
    rw [hAT]
    exact hinj.invFunOn_image hsub
  have hTp : IsPreconnected T := by
    rw [← hTeq]
    exact hAp.image _ ((continuousOn_invFunOn isCompact_Icc continuous_anglePoint.continuousOn
      hinj).mono (hAT ▸ image_mono hsub))
  have hTI : T = Icc a b :=
    hsub.antisymm (hTp.Icc_subset (hTc.sInf_mem hTne) (hTc.sSup_mem hTne))
  refine ⟨a, b, ha1, ?_, hb2, hTI ▸ hAT⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hA2
  rw [hAT, hTI] at hx hy
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  by_contra! hba
  exact hxy (by rw [show s = t by linarith [hs.1, hs.2, ht.1, ht.2]])

/-- The unit circle does not embed in a segment of the line. -/
lemma not_injOn_sphere {h : ℂ → ℝ} (hc : ContinuousOn h (sphere 0 1)) :
    ¬ InjOn h (sphere (0 : ℂ) 1) := fun hi ↦
  not_injective_of_continuous_circle (v := fun u : Circle ↦ h u)
    (hc.comp_continuous continuous_subtype_val fun u ↦
      mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)) fun u v e ↦ Circle.ext (hi
      (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))
      (mem_sphere_zero_iff_norm.2 (Circle.norm_coe v)) e)

section Regions

variable {κ : Type*} {u v : κ → ℂ}

/-- The closed region of the disc cut out by choices of sides of chords. -/
def chordRegion (u v : κ → ℂ) (σ : κ → Bool) : Set ℂ :=
  closedBall 0 1 ∩ ⋂ j, {z | 0 ≤ (if σ j then 1 else -1 : ℝ) * sideLine (u j) (v j) z}

/-- The open region of the disc cut out by choices of sides of chords. -/
def openChordRegion (u v : κ → ℂ) (σ : κ → Bool) : Set ℂ :=
  ball 0 1 ∩ ⋂ j, {z | 0 < (if σ j then 1 else -1 : ℝ) * sideLine (u j) (v j) z}

/-- An open chord region lies in the closed one. -/
lemma openChordRegion_subset (σ : κ → Bool) : openChordRegion u v σ ⊆ chordRegion u v σ :=
  inter_subset_inter ball_subset_closedBall (iInter_mono fun _ _ h ↦ (le_of_lt (mem_ofPred.1 h) :))

/-- A chord region is compact. -/
lemma isCompact_chordRegion (σ : κ → Bool) : IsCompact (chordRegion u v σ) :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun j ↦ isClosed_le continuous_const (by fun_prop))

/-- A chord region is convex. -/
lemma convex_chordRegion (σ : κ → Bool) : Convex ℝ (chordRegion u v σ) := by
  refine (convex_closedBall _ _).inter (convex_iInter fun j ↦ ?_)
  intro x hx y hy a b ha hb hab
  rw [mem_ofPred_eq] at *
  rw [sideLine_combo hab]
  nlinarith

/-- A chord is convex. -/
lemma convex_chord (j : κ) :
    Convex ℝ (closedBall (0 : ℂ) 1 ∩ {z | sideLine (u j) (v j) z = 0}) := by
  refine (convex_closedBall _ _).inter fun x hx y hy a b ha hb hab ↦ ?_
  rw [mem_ofPred_eq] at *
  rw [sideLine_combo hab, hx, hy]
  ring

/-- An open chord region is open. -/
lemma isOpen_openChordRegion [Finite κ] (σ : κ → Bool) : IsOpen (openChordRegion u v σ) :=
  isOpen_ball.inter (isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (by fun_prop))

/-- The interior of a chord region is the open chord region. -/
lemma interior_chordRegion [Finite κ] (huv : ∀ j, u j ≠ v j) (σ : κ → Bool) :
    interior (chordRegion u v σ) = openChordRegion u v σ := by
  refine Subset.antisymm ?_ (interior_maximal (openChordRegion_subset σ) (isOpen_openChordRegion σ))
  rw [chordRegion, interior_inter, interior_closedBall _ one_ne_zero, interior_iInter_of_finite]
  refine inter_subset_inter_right _ (iInter_mono fun j z hz ↦ ?_)
  have hne := sideLine_ne_zero_of_mem_interior (huv j)
    (σ := (if σ j then 1 else -1 : ℝ)) (by split_ifs <;> norm_num) hz
  have hle := interior_subset hz
  rw [mem_ofPred_eq] at hle ⊢
  refine lt_of_le_of_ne hle (Ne.symm (mul_ne_zero ?_ hne))
  split_ifs <;> norm_num

/-- A non-empty open chord region has the closed one as its closure. -/
lemma closure_openChordRegion [Finite κ] (huv : ∀ j, u j ≠ v j) {σ : κ → Bool}
    (hne : (openChordRegion u v σ).Nonempty) :
    closure (openChordRegion u v σ) = chordRegion u v σ := by
  rw [← interior_chordRegion huv σ] at hne ⊢
  rw [(convex_chordRegion σ).closure_interior_eq_closure_of_nonempty_interior hne,
    (isCompact_chordRegion σ).isClosed.closure_eq]

/-- A chord that a region meets lies in it. -/
lemma chord_subset_chordRegion {j : κ} (hd : ∀ k, k ≠ j → ∀ z ∈ closedBall (0 : ℂ) 1,
      sideLine (u j) (v j) z = 0 → sideLine (u k) (v k) z ≠ 0) {σ : κ → Bool} {z : ℂ}
    (hz : z ∈ chordRegion u v σ) (hz0 : sideLine (u j) (v j) z = 0) :
    closedBall (0 : ℂ) 1 ∩ {y | sideLine (u j) (v j) y = 0} ⊆ chordRegion u v σ := fun y hy ↦ by
  refine ⟨hy.1, mem_iInter.2 fun k ↦ ?_⟩
  rw [mem_ofPred_eq]
  by_cases hk : k = j
  · rw [hk, show sideLine (u j) (v j) y = 0 from hy.2, mul_zero]
  set c : ℝ := if σ k then 1 else -1
  by_contra! hlt
  have hzk : 0 ≤ c * sideLine (u k) (v k) z := mem_iInter.1 hz.2 k
  obtain ⟨x, hx, hx0⟩ := (convex_chord (u := u) (v := v) j).isPreconnected.intermediate_value hy
    (show z ∈ _ from ⟨hz.1, hz0⟩) (f := fun x ↦ c * sideLine (u k) (v k) x)
    (by fun_prop) (show (0 : ℝ) ∈ Icc _ _ from ⟨hlt.le, hzk⟩)
  refine hd k hk x hx.1 hx.2 ((mul_eq_zero.1 hx0).resolve_left ?_)
  simp only [c]
  split_ifs <;> norm_num

/-- The open regions are dense in the disc. -/
lemma exists_mem_chordRegion [Finite κ] (huv : ∀ j, u j ≠ v j) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    ∃ σ, z ∈ chordRegion u v σ ∧ (openChordRegion u v σ).Nonempty := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  set t := Finset.univ.filter fun σ : κ → Bool ↦ (openChordRegion u v σ).Nonempty
  set C := ⋃ σ ∈ t, chordRegion u v σ
  suffices z ∈ C by
    obtain ⟨σ, hσ, h⟩ := mem_iUnion₂.1 this
    exact ⟨σ, h, (Finset.mem_filter.1 hσ).2⟩
  have hCc : IsClosed C :=
    isClosed_biUnion_finset fun σ _ ↦ (isCompact_chordRegion σ).isClosed
  have hzero : ∀ s : Finset κ, interior (⋃ j ∈ s, {y | sideLine (u j) (v j) y = 0}) = ∅ := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.set_biUnion_insert,
        interior_union_isClosed_of_interior_empty (isClosed_eq (by fun_prop) continuous_const) ih]
      refine eq_empty_of_forall_notMem fun y hy ↦ sideLine_ne_zero_of_mem_interior (huv j)
        one_ne_zero ?_ (interior_subset (s := {y | sideLine (u j) (v j) y = 0}) hy)
      exact interior_mono (fun x (hx : sideLine (u j) (v j) x = 0) ↦ by simp [hx]) hy
  set Z := ⋃ j ∈ (Finset.univ : Finset κ), {y | sideLine (u j) (v j) y = 0}
  have hsub : ball (0 : ℂ) 1 ∩ Zᶜ ⊆ C := fun y hy ↦ by
    have hy' : y ∈ openChordRegion u v fun j ↦ decide (0 < sideLine (u j) (v j) y) := by
      refine ⟨hy.1, mem_iInter.2 fun j ↦ ?_⟩
      have hj : sideLine (u j) (v j) y ≠ 0 := fun e ↦
        hy.2 (mem_iUnion₂.2 ⟨j, Finset.mem_univ j, e⟩)
      rw [mem_ofPred_eq]
      simp only [decide_eq_true_eq]
      split_ifs with h
      · simpa using h
      · linarith [lt_of_le_of_ne (not_lt.1 h) hj]
    exact mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨y, hy'⟩⟩,
      openChordRegion_subset _ hy'⟩
  have hdense : Dense Zᶜ := interior_eq_empty_iff_dense_compl.1 (hzero _)
  have := closure_minimal
    (hdense.open_subset_closure_inter (isOpen_ball (x := (0 : ℂ)) (ε := 1))) isClosed_closure
  rw [closure_ball _ one_ne_zero] at this
  exact closure_minimal hsub hCc (this hz)

end Regions

variable {S : Type*} [TopologicalSpace S] [T2Space S] [Nonempty S] {K : Set S} {p : ℂ → S}
  {κ : Type*} [Finite κ] {u v : κ → ℂ}

omit [Nonempty S] [Finite κ] in
/-- An open region of the disc lies in a planar set or outside it. -/
lemma openChordRegion_subset_or_disjoint (hK : IsCompact K) (hp : IsDiscMap p)
    (hfr : ∀ z ∈ closedBall (0 : ℂ) 1,
      p z ∈ frontier K ↔ ∃ j, sideLine (u j) (v j) z = 0)
    (σ : κ → Bool) :
    p '' openChordRegion u v σ ⊆ K ∨ Disjoint (p '' openChordRegion u v σ) K := by
  have hconv : Convex ℝ (openChordRegion u v σ) := by
    refine (convex_ball _ _).inter (convex_iInter fun j ↦ ?_)
    intro x hx y hy a b ha hb hab
    rw [mem_ofPred_eq] at *
    rw [sideLine_combo hab]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hy
    · nlinarith [mul_pos ha' hx]
  have hpre : IsPreconnected (p '' openChordRegion u v σ) := hconv.isPreconnected.image p
    (hp.continuousOn.mono (inter_subset_left.trans ball_subset_closedBall))
  have hdis : Disjoint (p '' openChordRegion u v σ) (frontier K) := disjoint_left.2 <| by
    rintro _ ⟨z, hz, rfl⟩ hzK
    obtain ⟨j, hj⟩ := (hfr z (ball_subset_closedBall hz.1)).1 hzK
    have := mem_iInter.1 hz.2 j
    simp [hj] at this
  refine or_iff_not_imp_right.2 fun h ↦ ?_
  obtain ⟨x, hx, hxK⟩ := not_disjoint_iff.1 h
  have hint : ∀ y ∈ p '' openChordRegion u v σ, y ∈ K → y ∈ interior K := fun y hy hyK ↦ by
    by_contra hyi
    exact disjoint_left.1 hdis hy ⟨subset_closure hyK, hyi⟩
  exact (hpre.subset_left_of_subset_union isOpen_interior hK.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset)
    (fun y hy ↦ (em (y ∈ K)).imp (hint y hy) id) ⟨x, hx, hint x hx hxK⟩).trans interior_subset

/-- A planar set and a disc in which its frontier is a finite family of disjoint chords are
together planar. -/
theorem IsPlanar.union_of_chords (hK : IsPlanar K) (hS : HasPlaneCharts S)
    (hl : HasLiftableMaps S) (hp : IsDiscMap p) (huv : ∀ j, u j ≠ v j)
    (hd : ∀ j k, k ≠ j → ∀ z ∈ closedBall (0 : ℂ) 1,
      sideLine (u j) (v j) z = 0 → sideLine (u k) (v k) z ≠ 0)
    (hmeet : ∀ j, ∃ z, ‖z‖ < 1 ∧ sideLine (u j) (v j) z = 0)
    (hfr : ∀ z ∈ closedBall (0 : ℂ) 1, p z ∈ frontier K ↔ ∃ j, sideLine (u j) (v j) z = 0)
    (hne : (p '' closedBall 0 1 ∩ K).Nonempty) :
    IsPlanar (K ∪ p '' closedBall 0 1) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have hKc : IsCompact K := by
    obtain ⟨f, ι, hι, g, hfg⟩ := hK
    exact hfg.isCompact
  set out := Finset.univ.filter fun σ : κ → Bool ↦
    (openChordRegion u v σ).Nonempty ∧ ¬ p '' openChordRegion u v σ ⊆ K
  have hout : ∀ σ ∈ out, ∀ z ∈ chordRegion u v σ,
      p z ∈ K ↔ ∃ j, sideLine (u j) (v j) z = 0 := fun σ hσ z hz ↦ by
    obtain ⟨-, hσne, hσK⟩ := Finset.mem_filter.1 hσ
    have hdisj := (openChordRegion_subset_or_disjoint hKc hp hfr σ).resolve_left hσK
    refine ⟨fun hzK ↦ (hfr z hz.1).1 ⟨subset_closure hzK, fun hzi ↦ ?_⟩,
      fun h ↦ hKc.isClosed.frontier_subset ((hfr z hz.1).2 h)⟩
    have hcl : p z ∈ closure (p '' openChordRegion u v σ) :=
      ContinuousWithinAt.mem_closure_image ((hp.continuousOn z hz.1).mono
        (inter_subset_left.trans ball_subset_closedBall))
        (by rw [closure_openChordRegion huv hσne]; exact hz)
    obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1 hcl _ isOpen_interior hzi
    exact disjoint_left.1 hdisj hy' (interior_subset hy)
  have key : ∀ t ⊆ out, IsPlanar (K ∪ ⋃ σ ∈ t, p '' chordRegion u v σ) := by
    intro t
    induction t using Finset.induction with
    | empty => simpa using hK
    | insert σ t hσt ih =>
      intro ht
      rw [Finset.insert_subset_iff] at ht
      obtain ⟨hσ, ht⟩ := ht
      obtain ⟨-, hσne, -⟩ := Finset.mem_filter.1 hσ
      set R := chordRegion u v σ
      set K' := K ∪ ⋃ τ ∈ t, p '' chordRegion u v τ
      have hK'R : ∀ z ∈ R, p z ∈ K' ↔ ∃ j, sideLine (u j) (v j) z = 0 := fun z hz ↦ by
        refine ⟨fun h ↦ h.elim (hout σ hσ z hz).1 fun h ↦ ?_,
          fun h ↦ Or.inl ((hout σ hσ z hz).2 h)⟩
        obtain ⟨τ, hτ, y, hy, hyz⟩ := mem_iUnion₂.1 h
        obtain rfl := hp.injOn hy.1 hz.1 hyz
        obtain ⟨j, hj⟩ : ∃ j, σ j ≠ τ j := by
          by_contra! h
          exact hσt (funext h ▸ hτ)
        refine ⟨j, ?_⟩
        have h1 := mem_iInter.1 hz.2 j
        have h2 := mem_iInter.1 hy.2 j
        simp only [mem_ofPred_eq] at h1 h2
        rcases Bool.eq_false_or_eq_true (σ j) with e | e <;>
          rcases Bool.eq_false_or_eq_true (τ j) with e' | e' <;> simp [e, e'] at h1 h2 hj <;>
          linarith
      obtain ⟨c, hc, hcR, hci⟩ := exists_discMap_of_convex (convex_chordRegion σ)
        (isCompact_chordRegion σ) (by rw [interior_chordRegion huv]; exact hσne)
      rw [interior_chordRegion huv] at hci
      replace hcR : c '' closedBall 0 1 = R := hcR
      have hcR' : ∀ z ∈ closedBall (0 : ℂ) 1, c z ∈ R := fun z hz ↦
        hcR ▸ mem_image_of_mem c hz
      have hcm : MapsTo c (closedBall 0 1) (closedBall 0 1) := fun z hz ↦ (hcR' z hz).1
      set A : κ → Set ℂ := fun j ↦ closedBall 0 1 ∩ c ⁻¹' {y | sideLine (u j) (v j) y = 0}
      have hAn : ∀ j, ∀ z ∈ A j, ‖z‖ = 1 := fun j z hz ↦ by
        refine (mem_closedBall_zero_iff.1 hz.1).antisymm (not_lt.1 fun hlt ↦ ?_)
        have := mem_iInter.1
          (hci ▸ mem_image_of_mem c (mem_ball_zero_iff.2 hlt) : c z ∈ openChordRegion u v σ).2 j
        simp [show sideLine (u j) (v j) (c z) = 0 from hz.2] at this
      have hAc : ∀ j, IsCompact (A j) := fun j ↦
        (isCompact_closedBall _ _).of_isClosed_subset (hc.continuousOn.preimage_isClosed_of_isClosed
          isClosed_closedBall (isClosed_eq (by fun_prop) continuous_const)) inter_subset_left
      have hinv := continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hc.continuousOn hc.injOn
      have hAchord : ∀ j, (A j).Nonempty →
          invFunOn c (closedBall 0 1) '' (closedBall 0 1 ∩ {y | sideLine (u j) (v j) y = 0}) = A j ∧
            closedBall 0 1 ∩ {y | sideLine (u j) (v j) y = 0} ⊆ R := fun j ⟨z, hz, hz0⟩ ↦ by
        have hsub := chord_subset_chordRegion (hd j) (hcR' z hz) hz0
        refine ⟨Subset.antisymm ?_ fun y hy ↦ ?_, hsub⟩
        · rintro _ ⟨y, hy, rfl⟩
          have hy' : y ∈ c '' closedBall 0 1 := hcR ▸ hsub hy
          refine ⟨invFunOn_mem hy', ?_⟩
          rw [mem_preimage, invFunOn_eq hy']
          exact hy.2
        · exact ⟨c y, ⟨hcm hy.1, hy.2⟩, hc.injOn.leftInvOn_invFunOn hy.1⟩
      have hAp : ∀ j, (A j).Nonempty → IsPreconnected (A j) := fun j hj ↦ by
        obtain ⟨he, hsub⟩ := hAchord j hj
        rw [← he]
        exact (convex_chord j).isPreconnected.image _ (hinv.mono (hcR.symm ▸ hsub))
      have hA2 : ∀ j, (A j).Nonempty → (A j).Nontrivial := fun j hj ↦ by
        obtain ⟨he, hsub⟩ := hAchord j hj
        obtain ⟨z, hz, hz0⟩ := hmeet j
        obtain ⟨δ, hδ, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ ‖z + δ • (v j - u j)‖ < 1 := by
          have hev : ∀ᶠ δ : ℝ in 𝓝 0, ‖z + δ • (v j - u j)‖ < 1 :=
            (Continuous.tendsto' (by fun_prop) 0 ‖z‖ (by simp)).eventually (Iio_mem_nhds hz)
          obtain ⟨δ, h1, h2⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
            self_mem_nhdsWithin).exists
          exact ⟨δ, h2, h1⟩
        have hzero : sideLine (u j) (v j) (z + δ • (v j - u j)) = 0 := by
          simp only [sideLine, Complex.real_smul] at hz0 ⊢
          simp [mul_im] at hz0 ⊢
          linear_combination hz0
        have hm1 : z ∈ closedBall (0 : ℂ) 1 ∩ {y | sideLine (u j) (v j) y = 0} :=
          ⟨mem_closedBall_zero_iff.2 hz.le, hz0⟩
        have hm2 : z + δ • (v j - u j) ∈ closedBall (0 : ℂ) 1 ∩ {y | sideLine (u j) (v j) y = 0} :=
          ⟨mem_closedBall_zero_iff.2 hδ1.le, hzero⟩
        refine ⟨_, he ▸ mem_image_of_mem _ hm1, _, he ▸ mem_image_of_mem _ hm2, fun e ↦ ?_⟩
        have := congrArg c e
        rw [invFunOn_eq (hcR.symm ▸ hsub hm1 : z ∈ c '' closedBall 0 1),
          invFunOn_eq (hcR.symm ▸ hsub hm2 : _ ∈ c '' closedBall 0 1), left_eq_add,
          smul_eq_zero] at this
        exact this.elim hδ.ne' fun h ↦ huv j (sub_eq_zero.1 h).symm
      have hAd : ∀ j k, j ≠ k → Disjoint (A j) (A k) := fun j k hjk ↦
        disjoint_left.2 fun z hz hz' ↦ hd j k hjk.symm (c z) (hcm hz.1) hz.2 hz'.2
      have hex : ∃ j, (A j).Nonempty := by
        by_contra! hnone
        have hRside : ∀ y ∈ R, y ∈ closedBall (0 : ℂ) 1 ∧
            ∀ j, 0 < (if σ j then 1 else -1 : ℝ) * sideLine (u j) (v j) y := fun y hy ↦ by
          refine ⟨hy.1, fun j ↦ lt_of_le_of_ne (mem_iInter.1 hy.2 j) fun e ↦ ?_⟩
          have hy0 : sideLine (u j) (v j) y = 0 := by
            refine (mul_eq_zero.1 e.symm).resolve_left ?_
            split_ifs <;> norm_num
          obtain ⟨z, hz, rfl⟩ : y ∈ c '' closedBall 0 1 := hcR.symm ▸ hy
          exact eq_empty_iff_forall_notMem.1 (hnone j) z ⟨hz, hy0⟩
        set O := ⋂ j, {z | 0 < (if σ j then 1 else -1 : ℝ) * sideLine (u j) (v j) z}
        have hOopen : IsOpen O :=
          isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (by fun_prop)
        have hall : closedBall (0 : ℂ) 1 ⊆ O := fun y hy ↦ by
          by_contra hyO
          obtain ⟨q, hq⟩ := hσne
          obtain ⟨x, hx, hxO, hxR⟩ := (convex_closedBall (0 : ℂ) 1).isPreconnected O
            (chordRegion u v σ)ᶜ hOopen (isCompact_chordRegion σ).isClosed.isOpen_compl
            (fun x _ ↦ (em (x ∈ chordRegion u v σ)).imp
              (fun h ↦ mem_iInter.2 (hRside x h).2) id)
            ⟨q, ball_subset_closedBall hq.1, hq.2⟩
            ⟨y, hy, fun h ↦ hyO (mem_iInter.2 (hRside y h).2)⟩
          exact hxR ⟨hx, mem_iInter.2 fun j ↦ (le_of_lt (mem_ofPred.1 (mem_iInter.1 hxO j)) :)⟩
        obtain ⟨_, ⟨y, hy, rfl⟩, hyK⟩ := hne
        obtain ⟨j, hj⟩ := (hout σ hσ y ⟨hy, mem_iInter.2 fun j ↦
          (le_of_lt (mem_ofPred.1 (mem_iInter.1 (hall hy) j)) :)⟩).1 hyK
        have := mem_iInter.1 (hall hy) j
        simp [hj] at this
      obtain ⟨j₀, hj₀⟩ := hex
      obtain ⟨w, hw⟩ : ∃ w, ∀ j, anglePoint w ∉ A j := by
        by_contra! hcov
        have hcov' : sphere (0 : ℂ) 1 ⊆ A j₀ := by
          intro z hz
          by_contra hzA
          obtain ⟨t, -, rfl⟩ := exists_anglePoint_eq 0 (mem_sphere_zero_iff_norm.1 hz)
          have hopenA : IsClosed (⋃ j ∈ ({j₀}ᶜ : Set κ), A j) :=
            (toFinite _).isClosed_biUnion fun j _ ↦ (hAc j).isClosed
          obtain ⟨y, hy⟩ := hj₀
          have := isPreconnected_closed_iff.1
            (isConnected_sphere (by simp [Complex.rank_real_complex])
            (0 : ℂ) zero_le_one).isPreconnected _ _ (hAc j₀).isClosed hopenA (fun x hx ↦ ?_)
            ⟨y, mem_sphere_zero_iff_norm.2 (hAn j₀ y hy), hy⟩ ?_
          · obtain ⟨x, -, hx1, hx2⟩ := this
            obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx2
            exact disjoint_left.1 (hAd j₀ j (Ne.symm hj)) hx1 hxj
          · obtain ⟨s, -, rfl⟩ := exists_anglePoint_eq 0 (mem_sphere_zero_iff_norm.1 hx)
            obtain ⟨j, hj⟩ := hcov s
            by_cases h : j = j₀
            · exact Or.inl (h ▸ hj)
            · exact Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩)
          · obtain ⟨j, hj⟩ := hcov t
            exact ⟨_, hz, mem_iUnion₂.2 ⟨j, fun h ↦ hzA (h ▸ hj), hj⟩⟩
        refine not_injOn_sphere (h := fun z ↦ lineParam (u j₀) (v j₀) (c z)) ?_
          fun x hx y hy e ↦ hc.injOn (sphere_subset_closedBall hx) (sphere_subset_closedBall hy) ?_
        · have : Continuous (lineParam (u j₀) (v j₀)) := by unfold lineParam; fun_prop
          exact this.comp_continuousOn (hc.continuousOn.mono sphere_subset_closedBall)
        · rw [eq_combo_of_sideLine_eq_zero (huv j₀) (hcov' hx).2,
            eq_combo_of_sideLine_eq_zero (huv j₀) (hcov' hy).2]
          simp only at e
          rw [e]
      choose a b hwa hab hbw hAab using fun (j : {j // (A j).Nonempty}) ↦
        exists_Icc_image_anglePoint (hAc j) (hAp j j.2) (hA2 j j.2) (hAn j) (hw j)
      have hfin := (ih ht).glue_arcs hS hl (hp.comp hc hcm) (w := w)
        (s := Finset.univ.image fun j : {j // (A j).Nonempty} ↦ (a j, b j))
        ⟨(a ⟨j₀, hj₀⟩, b ⟨j₀, hj₀⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        (fun I hI ↦ ?_) ?_ (fun z hz ↦ ?_)
      · rw [image_comp, hcR] at hfin
        convert hfin using 1
        rw [Finset.set_biUnion_insert, union_assoc]
        exact congrArg (K ∪ ·) (union_comm _ _)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hI
        exact ⟨hwa j, hab j, hbw j⟩
      · intro I hI J hJ hIJ
        simp only [Finset.coe_image, mem_image] at hI hJ
        obtain ⟨j, -, rfl⟩ := hI
        obtain ⟨k, -, rfl⟩ := hJ
        refine disjoint_left.2 fun t ht ht' ↦ disjoint_left.1 (hAd j k fun e ↦ hIJ ?_)
          (hAab j ▸ mem_image_of_mem _ ht) (hAab k ▸ mem_image_of_mem _ ht')
        rw [Subtype.ext e]
      · rw [comp_apply, hK'R _ (hcR' z hz)]
        simp only [Finset.exists_mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j, z, hz, hj⟩, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩⟩
        · rw [← hAab]
          exact ⟨hz, hj⟩
        · exact (hAab j ▸ hj : z ∈ A j).2
  convert key out Subset.rfl using 1
  refine (union_subset subset_union_left ?_).antisymm (union_subset subset_union_left ?_)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨σ, hzσ, hσne⟩ := exists_mem_chordRegion huv hz
    by_cases hσ : σ ∈ out
    · exact Or.inr (mem_iUnion₂.2 ⟨σ, hσ, mem_image_of_mem p hzσ⟩)
    · simp only [out, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hσ
      refine Or.inl (hKc.isClosed.closure_subset_iff.2 (hσ hσne)
        (ContinuousWithinAt.mem_closure_image ((hp.continuousOn z hz).mono
          (inter_subset_left.trans ball_subset_closedBall)) ?_))
      rw [closure_openChordRegion huv hσne]
      exact hzσ
  · refine iUnion₂_subset fun σ _ ↦ subset_union_of_subset_right (image_mono inter_subset_left) _

end Port

end
