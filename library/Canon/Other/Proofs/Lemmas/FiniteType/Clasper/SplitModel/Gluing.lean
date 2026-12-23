import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SplitModel.Turns
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ThinGluing

/-!
# Surgery on the two new components of a cut edge

Surgery on the two new ovals of a cut edge gives the edge back by a map which is the identity off
the middle of the edge and carries the two moved halves onto the halves of the old edge, keeping
their planes.

## Main results

* `Canon.Clasper.exists_edgeSplit`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

namespace Clasper

open SplitModel
open UnknotTube (V)

/-- An edge can be cut into two short edges with new leaves so that surgery on the two new
components gives the edge back, by a map supported in its middle which carries the two moved
halves to the old ones and keeps their planes. -/
theorem exists_edgeSplit :
    ∃ (K : Bool → V → V) (τ σ : Bool → Circle × ℂ → V) (φ : V → V) (B : Set V), IsEdgeCut K ∧
      IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ φ ∧
      IsCompact B ∧ B ⊆ edgeRegion ∧ (∀ b, Disjoint B (edgeTurn b '' joint)) ∧
      (∀ p ∉ B, φ p = p) ∧ (∀ b, range (τ b) ⊆ B) ∧
      (∀ b, coreCircle (τ b) = K b '' (leafPlace b '' hairpin ∪ edgeTurn (!b) '' hairpin) ∧
        ∀ z (t : ℝ), τ b (z, (t : ℂ)) ∈
          K b '' (leafPlace b '' framingPlane ∪ edgeTurn (!b) '' framingPlane)) ∧
      ∀ b, φ '' (K b '' (edgeTurn b '' hairpin)) = edgeTurn b '' hairpin ∧
        ∃ W, IsOpen W ∧ hairpin ⊆ W ∧
          ∀ p ∈ W ∩ framingPlane, φ (K b (edgeTurn b p)) ∈ edgeTurn b '' framingPlane := by
  obtain ⟨η, R, σ₀, φ, hη, hη', hglue, hrange, hfar, hfix, harm, hkeep⟩ :=
    exists_chainGluing isPositiveEmbeddingOn_place
  obtain ⟨ε, hε, hcut⟩ := exists_isEdgeCut hη hη'
  set K := cut η ε
  set B := place '' Metric.closedBall (0 : V) R
  have hpc : Continuous place :=
    continuousOn_univ.1 isPositiveEmbeddingOn_place.2.1.continuousOn
  have hB : IsCompact B := (isCompact_closedBall _ _).image hpc
  have hKo : ∀ b, IsOpenMap (K b) := fun b =>
    (IsOpenEmbedding.isOpenMap (by
      simpa [Set.domRestrict, Function.comp_def] using
        (hcut.isPositiveEmbeddingOn b).1.comp (Homeomorph.Set.univ V).symm.isOpenEmbedding))
  have hcore : ∀ b, coreCircle (place ∘ sweptTube η ∘ SlamDunk.pairTube b) = K b '' cutOval b :=
    fun b => by
      rw [image_cutOval hη (by linarith) b, coreCircle, coreCircle, ← range_comp]
      rfl
  obtain ⟨τ, σ, hg, hτW, hτc, hτl⟩ := hglue.exists_thin (W := fun b => K b '' cutWindow b)
    (fun b => hKo b _ (isOpen_cutWindow b))
    fun b => hcore b ▸ image_mono (cutOval_subset_window b)
  have hKy : ∀ b p, K b p (bif b then 2 else 1) = 0 → p (bif b then 2 else 1) = 0 := by
    intro b p h
    cases b <;> simp [K, cut, (cutY_pos hη hε _ _).ne', (cutZ_pos hε _ _).ne'] at h <;> exact h
  refine ⟨K, τ, σ, φ, B, hcut, hg, hB, ?_, fun b => ?_, hfar, fun b => ?_,
    fun b => ⟨(hτc b).trans (hcore b), fun z t => ?_⟩, fun b => ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := place_mem q
    rw [abs_lt] at h1 h2
    exact ClasperModels.mem_edgeRegion.2
      ⟨⟨by linarith, by linarith⟩, ⟨h1.1.le, h1.2.le⟩, h2.1.le, h2.2.le⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, -, rfl⟩ ⟨m, ⟨⟨h4, -⟩, -, -⟩, e⟩
    obtain ⟨⟨h0, h0'⟩, -, -⟩ := place_mem q
    have e0 := congrArg (fun v : V => v 0) e
    cases b <;> simp [edgeTurn] at e0 <;> linarith
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := (hτW b (mem_range_self p)).2
    exact hq ▸ mem_image_of_mem place (mem_closedBall_zero_iff.2 (hrange b q))
  · obtain ⟨s, hs⟩ := hτl b z t
    obtain ⟨p, hp, hpe⟩ := (hτW b (mem_range_self (z, (t : ℂ)))).1
    refine ⟨p, mem_planes hp (hKy b p ?_), hpe⟩
    rw [hpe, hs, comp_apply, comp_apply, place]
    cases b
    · have h := pairTube_real η false z s
      simp only [cond_false] at h ⊢
      simp [h, ClaspModel.clamp_props (b := 1) (B := 2) (by norm_num) (by norm_num) (0 : ℝ)]
    · have h := pairTube_real η true z s
      simp only [cond_true] at h ⊢
      simp [h, ClaspModel.clamp_props (b := 1) (B := 2) (by norm_num) (by norm_num) (0 : ℝ)]
  cases b
  · -- the half at the hole is fixed
    have hnear : ∀ p ∈ edgeTurn false '' hairpin, ∀ᶠ x in 𝓝 p, φ x = x := fun p hp => by
      by_cases hr : p ∈ range place
      · obtain ⟨q, rfl⟩ := hr
        exact eventually_nhdsSet_iff_forall.1 hfix _ (mem_image_of_mem _ (mem_throughHairpin hp))
      · filter_upwards [hB.isClosed.isOpen_compl.mem_nhds
          (fun h => hr (image_subset_range _ _ h))] with x hx using hfar x hx
    obtain ⟨N, hN, hsubN, hfixN⟩ : ∃ N : Set V, IsOpen N ∧ edgeTurn false '' hairpin ⊆ N ∧
        ∀ x ∈ N, φ x = x := by
      obtain ⟨N, hN, hsub, hφ⟩ :=
        mem_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2 hnear)
      exact ⟨N, hN, hsub, hφ⟩
    have himg := image_cut_false η ε
    refine ⟨by
      rw [himg]
      exact (image_congr fun x hx => hfixN x (hsubN hx)).trans (image_id _), ?_⟩
    obtain ⟨W₀, -, hsub₀, hbox, -, -⟩ := exists_goodSet
    obtain ⟨L, hL, -⟩ := exists_edgeTurn_linear false
    have hKc : Continuous fun p => K false (edgeTurn false p) :=
      (continuousOn_univ.1 (hcut.isPositiveEmbeddingOn false).2.1.continuousOn).comp
        (hL ▸ L.continuous)
    have c := fun i : Fin 3 => (UnknotTube.contDiff_coord i).continuous
    refine ⟨_, (hN.inter ((isOpen_lt (c 0) (continuous_const (y := (3 : ℝ)))).inter
      ((isOpen_lt (c 1).abs (continuous_const (y := (2 : ℝ)))).inter
        (isOpen_lt (continuous_const (y := (1 / 4 : ℝ)))
          (((c 0).pow 2).add ((c 1).pow 2)))))).preimage hKc, fun p hp => ?_, ?_⟩
    · have hm : K false (edgeTurn false p) ∈ edgeTurn false '' hairpin :=
        himg.subset (mem_image_of_mem _ (mem_image_of_mem _ hp))
      refine ⟨hsubN hm, ?_⟩
      obtain ⟨m, hm', e⟩ := hm
      obtain ⟨h3, h1, -, hr⟩ := hbox m (hsub₀ hm')
      show K false (edgeTurn false p) ∈ _
      rw [← e]
      exact ⟨show edgeTurn false m 0 < 3 by simp [edgeTurn]; linarith,
        show |edgeTurn false m 1| < 2 by simpa [edgeTurn] using h1,
        show 1 / 4 < edgeTurn false m 0 ^ 2 + edgeTurn false m 1 ^ 2 by simpa [edgeTurn] using hr⟩
    · rintro p ⟨⟨hpN, hx, hy, hr⟩, ⟨⟨⟨-, h6⟩, -, -⟩, hz, -⟩⟩
      rw [hfixN _ hpN]
      set x := K false (edgeTurn false p) with hxdef
      have hx2 : x 2 = 0 := by simp [hxdef, K, cut, edgeTurn, hz]
      have hx0 : -6 ≤ x 0 := by
        refine le_of_eq_of_le (cutAxis_eq_self (b := false) (a := -6) (by norm_num)).symm ?_
        simpa [hxdef, K, cut, edgeTurn] using
          (strictMono_cutAxis false).monotone (show -6 ≤ -p 0 by linarith)
      simp only [mem_ofPred_eq, abs_lt] at hx hy hr
      refine ⟨!₂[-x 0, x 1, 0], ⟨⟨?_, ?_, ?_⟩, by simp, by simpa using hr.le⟩, ?_⟩
      · simp; constructor <;> linarith
      · simpa using And.intro hy.1.le hy.2.le
      · simp
      · show edgeTurn false _ = x
        ext i; fin_cases i <;> simp [edgeTurn, hx2]
  · -- the half beyond the box moves back
    have hKT : ∀ {p : V}, p ∈ edgeTurn true '' hairpin → K true p ∈ place '' arm 0 ∨
        K true p ∉ range place ∧ K true p ∈ edgeTurn true '' hairpin := exists_arm_of_moved
    have hid : ∀ {x : V}, x ∉ range place → φ x = x := fun h =>
      hfar _ fun hm => h (image_subset_range _ _ hm)
    obtain ⟨harmOld, harmNew⟩ := place_arm_subset (η := η) (ε := ε)
    have himg : φ '' (K true '' (edgeTurn true '' hairpin)) = edgeTurn true '' hairpin := by
      apply Subset.antisymm
      · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        rcases hKT hp with h | ⟨h, h'⟩
        · exact harmOld (harm.subset (mem_image_of_mem φ h))
        · rwa [hid h]
      · intro p hp
        rcases exists_arm_of_old (η := η) (ε := ε) hp with h | ⟨h, h'⟩
        · obtain ⟨x, hx, rfl⟩ := harm.superset h
          exact mem_image_of_mem φ (harmNew hx)
        · exact ⟨p, h', hid h⟩
    refine ⟨himg, ?_⟩
    -- the two cores and where the turn is moved
    set T : Bool → Circle × ℂ → V := fun b => place ∘ sweptTube η ∘ SlamDunk.pairTube b
    set U : Set V := (⋃ b, coreCircle (T b))ᶜ
    set O : Set V := place '' {q | 1 < q 0 ^ 2 + q 2 ^ 2} ∪ Bᶜ
    have hU : IsOpen U := hglue.isOpen_compl_core
    have hφc : ContinuousOn φ U := hglue.contMDiffOn.continuousOn
    have c := fun i : Fin 3 => (UnknotTube.contDiff_coord i).continuous
    have hO : IsOpen O := by
      refine ((IsOpenEmbedding.isOpenMap (by
        simpa [Set.domRestrict, Function.comp_def] using
          isPositiveEmbeddingOn_place.1.comp (Homeomorph.Set.univ V).symm.isOpenEmbedding))
        _ ?_).union hB.isClosed.isOpen_compl
      exact isOpen_lt continuous_const (((c 0).pow 2).add ((c 2).pow 2))
    have hmoved : ∀ {x : V}, x ∈ K true '' (edgeTurn true '' hairpin) →
        x ∈ U ∩ O := by
      rintro _ ⟨p, hp, rfl⟩
      rcases hKT hp with ⟨_, ⟨⟨u, v⟩, hw, rfl⟩, e⟩ | ⟨hr, -⟩
      · simp only [mem_ofPred_eq, sub_zero] at hw
        have hu := turn_le_of_mem hw
        rw [← e]
        refine ⟨fun hm => ?_, .inl ⟨_, by simp [planePoint]; nlinarith, rfl⟩⟩
        obtain ⟨b, z, hz⟩ := mem_iUnion.1 hm
        have hq : planePoint ⟨u, v⟩ ∈ coreCircle (sweptTube η ∘ SlamDunk.pairTube b) :=
          ⟨z, place_injective hz⟩
        cases b
        · rw [coreCircle_false] at hq
          obtain ⟨-, h⟩ := hq
          simp [planePoint] at h
          nlinarith
        · rw [coreCircle_true hη.ne'] at hq
          obtain ⟨h2, r, h0, h1⟩ := hq
          simp [planePoint] at h0 h1 h2
          rw [h2] at hw
          have hu' : u = 7 / 13 := by
            rcases le_or_gt u (8 / 13) with h | h
            · rw [armProfile, profile_eq_of_le (by linarith)] at hw
              linarith
            · rw [armProfile] at hw
              have := half_le_profile (a := 13 * u / 2 - 5) (by linarith)
              linarith
          subst hu'
          rcases h1 with h1 | h1
          · linarith
          · have : r ^ 2 = 1 := by linarith
            rcases sq_eq_one_iff.1 this with rfl | rfl
            · rw [radius_eq_eight (by norm_num)] at h0; norm_num at h0
            · rw [radius_eq_affine (by norm_num) (by norm_num)] at h0; norm_num at h0
      · exact ⟨fun hm => by
          obtain ⟨b, z, hz⟩ := mem_iUnion.1 hm
          exact hr ⟨_, hz⟩, .inr fun hm => hr (image_subset_range _ _ hm)⟩
    obtain ⟨L, hL, -⟩ := exists_edgeTurn_linear true
    have hKc : Continuous fun p => K true (edgeTurn true p) :=
      (continuousOn_univ.1 (hcut.isPositiveEmbeddingOn true).2.1.continuousOn).comp
        (hL ▸ L.continuous)
    have hgood : IsOpen {x : V | |x 2| < 2 ∧ 1 / 4 < x 0 ^ 2 + x 2 ^ 2} :=
      (isOpen_lt (c 2).abs continuous_const).inter
        (isOpen_lt continuous_const (((c 0).pow 2).add ((c 2).pow 2)))
    obtain ⟨W₀, -, hsub₀, hbox, -, -⟩ := exists_goodSet
    refine ⟨_, ((hφc.isOpen_inter_preimage hU hgood).inter hO).preimage hKc, fun p hp => ?_, ?_⟩
    · have hm : K true (edgeTurn true p) ∈ K true '' (edgeTurn true '' hairpin) :=
        mem_image_of_mem _ (mem_image_of_mem _ hp)
      refine ⟨⟨(hmoved hm).1, ?_⟩, (hmoved hm).2⟩
      obtain ⟨m, hm', e⟩ := himg.subset (mem_image_of_mem φ hm)
      obtain ⟨-, h1, -, hr⟩ := hbox m (hsub₀ hm')
      rw [mem_preimage, ← e]
      exact ⟨by simpa [edgeTurn] using h1, by simpa [edgeTurn] using hr⟩
    · rintro p ⟨⟨⟨-, hg⟩, hxO⟩, ⟨⟨⟨h3, h6⟩, -, -⟩, hz, -⟩⟩
      set x := K true (edgeTurn true p) with hxdef
      have hx1 : x 1 = 0 := by simp [hxdef, K, cut, edgeTurn, hz]
      have hx0 : x 0 = cutAxis true (p 0) := by simp [hxdef, K, cut, edgeTurn]
      change x ∈ O at hxO
      have key : φ x 1 = 0 ∧ φ x 0 ∈ Icc (-3 : ℝ) 6 := by
        rcases hxO with ⟨q, hq, e⟩ | hxB
        · have hq1 : q 1 = 0 := by
            refine ClaspModel.injective_clamp (b := 1) (B := 2) (by norm_num) (by norm_num) ?_
            rw [(ClaspModel.clamp_props (b := 1) (B := 2) (by norm_num) (by norm_num) 0).1
              (by norm_num)]
            simpa [place, hx1] using congrArg (fun v : V => v 1) e
          obtain ⟨q', hq', e'⟩ := hkeep q hq1 hq
          rw [← e, e']
          obtain ⟨⟨h0, h0'⟩, -, -⟩ := place_mem q'
          exact ⟨by simp [place, hq', ClaspModel.clamp_props (b := 1) (B := 2) (by norm_num)
            (by norm_num) (0 : ℝ)], h0.le, by linarith⟩
        · rw [hfar x hxB, hx0]
          refine ⟨hx1, ?_, le_of_le_of_eq ((strictMono_cutAxis true).monotone h6)
            (cutAxis_eq_self (b := true) (by norm_num))⟩
          rcases le_or_gt (p 0) 3 with h | h
          · rw [cutAxis_true_eq h]; exact (axisMap_mem _).1.le
          · refine le_trans ?_ ((strictMono_cutAxis true).monotone h.le)
            rw [cutAxis_true_eq le_rfl]; exact (axisMap_mem _).1.le
      obtain ⟨hg2, hg02⟩ := hg
      rw [abs_lt] at hg2
      refine ⟨!₂[φ x 0, φ x 2, 0], ⟨⟨?_, ?_, ?_⟩, by simp, by simpa using hg02.le⟩, ?_⟩
      · simpa using key.2
      · simpa using And.intro hg2.1.le hg2.2.le
      · simp
      · ext i; fin_cases i <;> simp [edgeTurn, key.1]

end Clasper

end Canon
