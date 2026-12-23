import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.SideCrossing

/-!
# A piece on one side along its rim

A piece of the second of two crossing sets off the first that is on one side of the first along
its rim is, near each point of the rim, a half line in the coordinates of the tube. So the rim is
open among the common points and the piece retracts from a neighbourhood in the second set onto
its closure, what is outside going into the rim.

## Main definitions

* `Canon.SideCrossing.rim`
* `Canon.SideCrossing.IsOneSided`

## Main results

* `Canon.subset_pathComponentIn_of_isPreconnected`
* `Canon.SideCrossing.exists_half`
* `Canon.SideCrossing.isOpen_rim`
* `Canon.SideCrossing.exists_retraction_of_half`, `Canon.SideCrossing.exists_retraction`
-/

noncomputable section

open Set Topology Filter

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- In a locally path-connected set a connected part that meets a path component lies in it. -/
theorem subset_pathComponentIn_of_isPreconnected {F H : Set M} {x : M}
    [LocallyPathConnectedSpace F] (hH : IsPreconnected H) (hHF : H ⊆ F)
    (hne : (H ∩ pathComponentIn F x).Nonempty) : H ⊆ pathComponentIn F x := by
  obtain ⟨y, hyH, hy⟩ := hne
  rw [← pathComponentIn_congr hy]
  intro w hw
  have hpre : IsPreconnected (Subtype.val ⁻¹' H : Set F) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hHF]
    exact hH
  have hc : IsClopen (pathComponent (⟨y, hHF hyH⟩ : F)) := IsClopen.pathComponent _
  obtain ⟨γ⟩ := hpre.subset_isClopen hc ⟨⟨y, hHF hyH⟩, hyH, mem_pathComponent_self _⟩
    (show (⟨w, hHF hw⟩ : F) ∈ Subtype.val ⁻¹' H from hw)
  exact ⟨γ.map continuous_subtype_val, fun t => (γ t).2⟩

namespace SideCrossing

variable {S T E : Set M} (C : SideCrossing S T E)

/-- The rim of a part of the space: the common points in its closure. -/
def rim (_ : SideCrossing S T E) (P : Set M) : Set ↥(S ∩ T) :=
  {p | (p : M) ∈ closure P}

/-- A part of the second set is one-sided when a collar of the first has one sign on it along its
rim. -/
def IsOneSided (C : SideCrossing S T E) (P : Set M) : Prop :=
  ∃ (D : TwoSidedCut M) (a : ℝ), D.surface = S ∧ a ≠ 0 ∧
    ∀ p ∈ C.rim P, ∀ᶠ y in 𝓝 (p : M), y ∈ P →
      ∀ h : y ∈ range D.collar, 0 < a * (D.coord ⟨y, h⟩).2

variable [LocallyPathConnectedSpace M] {y₀ : M}

/-- Near a point of its rim a one-sided piece is a half line in the coordinates, and its closure
the closed half line. -/
theorem exists_half [LocallyPathConnectedSpace ↥(T \ S)] (hT : IsClosed T)
    (hP : C.IsOneSided (pathComponentIn (T \ S) y₀))
    {z : ↥(S ∩ T)} (hz : z ∈ C.rim (pathComponentIn (T \ S) y₀)) :
    ∃ G, IsOpen G ∧ IsPreconnected G ∧ z ∈ G ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ σ : ℝ, σ ≠ 0 ∧ ((z : M) ∈ E → 0 < σ) ∧
        C.box G (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) ∈ 𝓝 (z : M) ∧
        ∀ q, C.tube q ∈ C.box G (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) →
          (C.tube q ∈ pathComponentIn (T \ S) y₀ ↔ q.1.2.2 = 0 ∧ 0 < σ * q.1.2.1) ∧
          (C.tube q ∈ closure (pathComponentIn (T \ S) y₀) ↔ q.1.2.2 = 0 ∧ 0 ≤ σ * q.1.2.1) := by
  obtain ⟨D, a, hD, ha, hside⟩ := hP
  set P := pathComponentIn (T \ S) y₀
  obtain ⟨σ₀, hσ₀, hev⟩ := C.exists_sign D hD z
  obtain ⟨G, hG, hGc, hzG, ε, hε, hε1, hnhds, hsub⟩ := C.exists_box z
    (inter_mem hev (hside z hz))
  set B := C.box G (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) with hB
  have hPT : P ⊆ T \ S := pathComponentIn_subset
  have hin : ∀ q, C.tube q ∈ B → C.tube q ∈ P → q.1.2.2 = 0 ∧ 0 < σ₀ * a * q.1.2.1 :=
    fun q hq hqP => by
      refine ⟨(C.mem_right q).1 (hPT hqP).1, ?_⟩
      obtain ⟨q', h, he, hpos⟩ := (hsub hq).1 (hPT hqP).2
      obtain rfl := C.isOpenEmbedding_tube.injective he
      have h2 := (hsub hq).2 hqP h
      have := mul_pos hpos h2
      nlinarith [sq_nonneg (D.coord ⟨_, h⟩).2]
  -- a point of the piece in the box
  obtain ⟨w, hwB, hwP⟩ := mem_closure_iff_nhds.1 hz B hnhds
  obtain ⟨qw, hqwJ, hqw⟩ := hwB
  have hw := hin qw ⟨qw, hqwJ, rfl⟩ (hqw ▸ hwP)
  have hEdge : ∀ p ∈ G, ((p : M) ∈ E ↔ (z : M) ∈ E) := fun p hp => by
    by_cases h : (z : M) ∈ E
    · exact iff_of_true (hGc.subset_isClopen C.isClopen_edge ⟨z, hzG, h⟩ hp) h
    · exact iff_of_false (hGc.subset_isClopen C.isClopen_edge.compl ⟨z, hzG, h⟩ hp) h
  have hσE : (z : M) ∈ E → 0 < σ₀ * a := fun h => by
    have h3 := qw.2.2.2 ((hEdge _ hqwJ.1).2 h)
    rw [hw.1, add_zero] at h3
    by_contra! hle
    nlinarith [hw.2]
  -- the half line lies in the piece
  set J : Set (ℝ × ℝ) := ({s : ℝ | 0 < σ₀ * a * s} ∩ Ioo (-ε) ε) ×ˢ {0}
  have hJ : Convex ℝ J :=
    ((((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ (σ₀ * a)))).inter
      (convex_Ioo _ _)).prod (convex_singleton 0)
  have hHP : C.box G J ⊆ P := by
    refine subset_pathComponentIn_of_isPreconnected (C.isPreconnected_box hGc hJ) ?_
      ⟨w, ⟨qw, ⟨hqwJ.1, ⟨hw.2, hqwJ.2.1⟩, hw.1⟩, hqw⟩, hwP⟩
    rintro _ ⟨q, ⟨-, ⟨hq1, -⟩, hq2⟩, rfl⟩
    exact ⟨(C.mem_right q).2 hq2, fun h => by
      rw [mem_ofPred_eq, (C.mem_left q).1 h, mul_zero] at hq1; exact hq1.false⟩
  refine ⟨G, hG, hGc, hzG, ε, hε, hε1, σ₀ * a, mul_ne_zero hσ₀ ha, hσE, hnhds,
    fun q hq => ⟨⟨hin q hq, fun h => hHP ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · obtain ⟨hqG, hq1, -⟩ := C.tube_mem_box.1 hq
    exact C.tube_mem_box.2 ⟨hqG, ⟨h.2, hq1⟩, h.1⟩
  · refine ⟨(C.mem_right q).1 (hT.closure_subset_iff.2 (fun y hy => (hPT hy).1) h), ?_⟩
    by_contra! hneg
    have hN : {q' : SideCrossingDomain S T E |
        σ₀ * a * q'.1.2.1 < 0 ∧ q'.1.1 ∈ G ∧ q'.1.2 ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε} ∈ 𝓝 q :=
      ((isOpen_lt (f := fun q' : SideCrossingDomain S T E => σ₀ * a * q'.1.2.1) (by fun_prop)
        (continuous_const (y := (0 : ℝ)))).inter
        ((hG.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage continuous_subtype_val)).mem_nhds
        ⟨hneg, C.tube_mem_box.1 hq⟩
    obtain ⟨_, ⟨q', hq', rfl⟩, hy⟩ :=
      mem_closure_iff_nhds.1 h _ (C.isOpenEmbedding_tube.image_mem_nhds.2 hN)
    exact hq'.1.not_gt (hin q' (C.tube_mem_box.2 hq'.2) hy).2
  · obtain ⟨hqG, ⟨hq1, hq1'⟩, -⟩ := C.tube_mem_box.1 hq
    -- the closed half line is in the closure of the open one
    classical
    set σ := σ₀ * a
    let δ : ℝ → SideCrossingDomain S T E := fun s =>
      if hs : |q.1.2.1 + s * σ| < 1 ∧ ((q.1.1 : M) ∈ E → 0 ≤ q.1.2.1 + s * σ) then
        ⟨(q.1.1, q.1.2.1 + s * σ, 0), hs.1, by simp, fun he => by simpa using hs.2 he⟩
      else q
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧
        q.1.2.1 + s * σ ∈ Ioo (-ε) ε ∧
        (δ s).1 = (q.1.1, q.1.2.1 + s * σ, 0) := by
      have hopen : ∀ᶠ s in 𝓝 (0 : ℝ), q.1.2.1 + s * σ ∈ Ioo (-ε) ε :=
        (Continuous.tendsto' (by fun_prop) 0 q.1.2.1 (by simp)).eventually
          (Ioo_mem_nhds hq1 hq1')
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with s (hs : 0 < s) hI
      refine ⟨hs, hI, ?_⟩
      have hs1 : |q.1.2.1 + s * σ| < 1 := (abs_lt.2 hI).trans hε1
      have hs2 : (q.1.1 : M) ∈ E → 0 ≤ q.1.2.1 + s * σ := fun he => by
        have h0 := q.2.2.2 he
        rw [h.1, add_zero] at h0
        nlinarith [hσE ((hEdge _ hqG).1 he)]
      simp only [δ, dif_pos (And.intro hs1 hs2)]
    refine mem_closure_of_tendsto (f := fun s => C.tube (δ s)) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
    · refine (C.isOpenEmbedding_tube.continuous.tendsto q).comp (tendsto_subtype_rng.2 ?_)
      refine Tendsto.congr' (hev.mono fun s hs => hs.2.2.symm) ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 q.1 ?_)
      exact Prod.ext rfl (Prod.ext (by simp) h.1.symm)
    · filter_upwards [hev] with s hs
      refine hHP (C.tube_mem_box.2 ?_)
      rw [hs.2.2]
      exact ⟨hqG, ⟨by show 0 < σ * (q.1.2.1 + s * σ)
                      nlinarith [h.2, mul_pos hs.1 (sq_pos_of_ne_zero (mul_ne_zero hσ₀ ha))],
        hs.2.1⟩, rfl⟩

/-- The rim of a one-sided piece is open among the common points. -/
theorem isOpen_rim [LocallyPathConnectedSpace ↥(T \ S)] (hT : IsClosed T)
    (hP : C.IsOneSided (pathComponentIn (T \ S) y₀)) :
    IsOpen (C.rim (pathComponentIn (T \ S) y₀)) := isOpen_iff_mem_nhds.2 fun z hz => by
  obtain ⟨G, hG, -, hzG, ε, hε, hε1, σ, -, -, -, hbox⟩ := C.exists_half hT hP hz
  refine mem_of_superset (hG.mem_nhds hzG) fun p hp => ?_
  have h := (hbox ⟨(p, 0, 0), by simp⟩ (C.tube_mem_box.2
    ⟨hp, ⟨neg_neg_of_pos hε, hε⟩, neg_neg_of_pos hε, hε⟩)).2.2 ⟨rfl, by simp⟩
  rwa [C.tube_zero] at h

omit [LocallyPathConnectedSpace M] in
/-- Where a set is a closed half line in the coordinates it is a retract of the second set, what is
off it going to the common part. -/
private theorem exists_localRetraction {K : Set M} {R : Set ↥(S ∩ T)}
    {z : ↥(S ∩ T)} {G : Set ↥(S ∩ T)} (hGc : IsPreconnected G) (hzG : z ∈ G) (hGR : G ⊆ R)
    {ε σ : ℝ} (hσ : σ ≠ 0) (hσE : (z : M) ∈ E → 0 < σ)
    (hnhds : C.box G (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) ∈ 𝓝 (z : M))
    (hbox : ∀ q, C.tube q ∈ C.box G (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) →
      (C.tube q ∈ K ↔ q.1.2.2 = 0 ∧ 0 ≤ σ * q.1.2.1)) :
    ∃ O ∈ 𝓝 (z : M), ∃ φ : M → M, ContinuousOn φ (O ∩ T) ∧ ∀ y ∈ O ∩ T,
      (y ∈ K → φ y = y) ∧
      (y ∉ K → ∃ q, C.tube q = y ∧ φ y = q.1.1 ∧ q.1.1 ∈ R) := by
  classical
  set B := C.box G (Ioo (-ε) ε ×ˢ Ioo (-ε) ε)
  have hσp : ∀ p ∈ G, (p : M) ∈ E → 0 < σ := fun p hp he =>
    hσE (hGc.subset_isClopen C.isClopen_edge ⟨p, hp, he⟩ hzG)
  have hBT : ∀ w : ↥(B ∩ T), (w : M) ∈ range C.tube := fun w => image_subset_range _ _ w.2.1
  let co : ↥(B ∩ T) → SideCrossingDomain S T E := fun w =>
    C.isOpenEmbedding_tube.isEmbedding.toHomeomorph.symm ⟨w, hBT w⟩
  have hco : ∀ w, C.tube (co w) = w := fun w => congrArg Subtype.val
    (C.isOpenEmbedding_tube.isEmbedding.toHomeomorph.apply_symm_apply ⟨(w : M), hBT w⟩)
  have hcoG : ∀ w, (co w).1.1 ∈ G := fun w =>
    (C.tube_mem_box.1 ((hco w).symm ▸ w.2.1)).1
  have hclamp : ∀ a : ℝ, |max (σ * a) 0 / σ| ≤ |a| := fun a => by
    rw [abs_div, div_le_iff₀ (abs_pos.2 hσ), abs_of_nonneg (le_max_right (σ * a) 0)]
    refine max_le ?_ (by positivity)
    rw [mul_comm]
    exact (le_abs_self _).trans (abs_mul a σ).le
  let F : ↥(B ∩ T) → SideCrossingDomain S T E := fun w =>
    ⟨((co w).1.1, max (σ * (co w).1.2.1) 0 / σ, 0), (hclamp _).trans_lt (co w).2.1, by simp,
      fun he => by
        have := hσp _ (hcoG w) he
        simp only [add_zero]
        positivity⟩
  have hF : Continuous fun w => C.tube (F w) := by
    refine C.isOpenEmbedding_tube.continuous.comp (Continuous.subtype_mk ?_ _)
    have hc : Continuous fun w => (co w).1 := continuous_subtype_val.comp
      (C.isOpenEmbedding_tube.isEmbedding.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))
    fun_prop
  refine ⟨B, hnhds, fun y => if h : y ∈ B ∩ T then C.tube (F ⟨y, h⟩) else y, ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hF.congr fun w => ?_
    simp only [Set.domRestrict_apply, dif_pos w.2, Subtype.coe_eta]
  · simp only [dif_pos hy]
    set w : ↥(B ∩ T) := ⟨y, hy⟩
    have hb : (co w).1.2.2 = 0 := (C.mem_right _).1 ((hco w).symm ▸ hy.2)
    have hK : y ∈ K ↔ 0 ≤ σ * (co w).1.2.1 := by
      have h := hbox (co w) ((hco w).symm ▸ hy.1)
      rw [hco w] at h
      exact h.trans (and_iff_right hb)
    refine ⟨fun h => ?_, fun h => ⟨co w, hco w, ?_, ?_⟩⟩
    · have he : F w = co w := Subtype.ext (Prod.ext rfl (Prod.ext
        (by show max (σ * (co w).1.2.1) 0 / σ = _
            rw [max_eq_left (hK.1 h), mul_div_cancel_left₀ _ hσ]) hb.symm))
      rw [he, hco w]
    · have he : F w = ⟨((co w).1.1, 0, 0), by simp⟩ := Subtype.ext (Prod.ext rfl (Prod.ext
        (by show max (σ * (co w).1.2.1) 0 / σ = 0
            rw [max_eq_right (le_of_not_ge fun h' => h (hK.2 h')), zero_div]) rfl))
      rw [he, C.tube_zero]
    · exact hGR (hcoG w)

omit [LocallyPathConnectedSpace M] in
/-- A path component of what is left of the second set off the first is open in the second set. -/
theorem isOpen_piece [LocallyPathConnectedSpace T] (hS : IsClosed S) :
    IsOpen (Subtype.val ⁻¹' pathComponentIn (T \ S) y₀ : Set T) := by
  have hO : IsOpen (Subtype.val ⁻¹' Sᶜ : Set T) := hS.isOpen_compl.preimage continuous_subtype_val
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨N, ⟨hN, hNc⟩, hNS⟩ :=
    (path_connected_basis y).mem_iff.1 (hO.mem_nhds (pathComponentIn_subset hy).2)
  refine mem_of_superset hN fun w hw => ?_
  rw [mem_preimage, ← pathComponentIn_congr hy]
  obtain ⟨γ, hγ⟩ := hNc.joinedIn y (mem_of_mem_nhds hN) w hw
  exact ⟨γ.map continuous_subtype_val, fun t => ⟨(γ t).2, hNS (hγ t)⟩⟩

omit [LocallyPathConnectedSpace M] in
/-- A path component of what is left of the second set off the first is closed off the first. -/
theorem closure_piece_sdiff_subset [LocallyPathConnectedSpace T] (hT : IsClosed T)
    (hS : IsClosed S) :
    closure (pathComponentIn (T \ S) y₀) \ S ⊆ pathComponentIn (T \ S) y₀ := fun y hy => by
  have hyT : y ∈ T :=
    hT.closure_subset_iff.2 (fun w hw => (pathComponentIn_subset hw).1) hy.1
  have hO : IsOpen (Subtype.val ⁻¹' Sᶜ : Set T) := hS.isOpen_compl.preimage continuous_subtype_val
  obtain ⟨N, ⟨hN, hNc⟩, hNS⟩ :=
    (path_connected_basis (⟨y, hyT⟩ : T)).mem_iff.1 (hO.mem_nhds hy.2)
  obtain ⟨U, hU, hUN⟩ := (mem_nhds_subtype _ _ _).1 hN
  obtain ⟨w, hwU, hwP⟩ := mem_closure_iff_nhds.1 hy.1 U hU
  rw [← pathComponentIn_congr hwP]
  obtain ⟨γ, hγ⟩ := hNc.joinedIn ⟨w, (pathComponentIn_subset hwP).1⟩ (hUN hwU) ⟨y, hyT⟩
    (mem_of_mem_nhds hN)
  exact ⟨γ.map continuous_subtype_val, fun t => ⟨(γ t).2, hNS (hγ t)⟩⟩

omit [LocallyPathConnectedSpace M] in
/-- A closed part of the second set that near a part `R` of the common points is a closed half
line in the coordinates is a retract of a neighbourhood, what is off it going to `R`. -/
theorem exists_retraction_of_half {K : Set M} (hKT : K ⊆ T) {R : Set ↥(S ∩ T)}
    (hRK : ∀ p ∈ R, (p : M) ∈ K)
    (hopen : IsOpen (Subtype.val ⁻¹' (K \ Subtype.val '' R) : Set T))
    (hhalf : ∀ z ∈ R, ∃ G, IsPreconnected G ∧ z ∈ G ∧ G ⊆ R ∧ ∃ ε σ : ℝ, 0 < ε ∧ σ ≠ 0 ∧
      ((z : M) ∈ E → 0 < σ) ∧ C.box G (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) ∈ 𝓝 (z : M) ∧
      ∀ q, C.tube q ∈ C.box G (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) →
        (C.tube q ∈ K ↔ q.1.2.2 = 0 ∧ 0 ≤ σ * q.1.2.1)) :
    ∃ (V : Set T) (r : C(V, T)), IsOpen V ∧ Subtype.val ⁻¹' K ⊆ V ∧
      (∀ z, (r z : M) ∈ K) ∧ (∀ z : V, ((z : T) : M) ∈ K → r z = z) ∧
      ∀ z : V, ((z : T) : M) ∉ K \ Subtype.val '' R → (r z : M) ∈ Subtype.val '' R := by
  classical
  choose G hGc hzG hGR ε σ _ hσ hσE hnhds hbox using hhalf
  choose O hO φ hφc hφ using fun z (hz : z ∈ R) => C.exists_localRetraction (hGc z hz) (hzG z hz)
    (hGR z hz) (hσ z hz) (hσE z hz) (hnhds z hz) (hbox z hz)
  set W : Set M := ⋃ (z) (hz : z ∈ R), interior (O z hz)
  set P := K \ Subtype.val '' R
  -- outside the part the tube projects to the common part
  let g : M → M := fun y => if y ∈ K then y else
    if h : ∃ q, C.tube q = y then (h.choose.1.1 : M) else y
  have hgW : ∀ z (hz : z ∈ R), ∀ y ∈ O z hz ∩ T,
      g y = φ z hz y ∧ g y ∈ K ∧ (y ∉ P → g y ∈ Subtype.val '' R) := fun z hz y hy => by
    by_cases h : y ∈ K
    · simp only [g, if_pos h, (hφ z hz y hy).1 h, true_and]
      exact ⟨h, fun h' => not_not.1 fun hR => h' ⟨h, hR⟩⟩
    · obtain ⟨q, hq, hφq, hqR⟩ := (hφ z hz y hy).2 h
      have he : (∃ q, C.tube q = y) := ⟨q, hq⟩
      simp only [g, if_neg h, dif_pos he,
        C.isOpenEmbedding_tube.injective (he.choose_spec.trans hq.symm)]
      exact ⟨hφq.symm, hRK _ hqR, fun _ => mem_image_of_mem _ hqR⟩
  have hgmem : ∀ y ∈ T, y ∈ P ∪ W → g y ∈ K ∧ (y ∉ P → g y ∈ Subtype.val '' R) := by
    rintro y hyT (hy | hy)
    · exact ⟨by simp [g, hy.1], fun h => absurd hy h⟩
    · obtain ⟨z, hz, hy⟩ := mem_iUnion₂.1 hy
      exact (hgW z hz y ⟨interior_subset hy, hyT⟩).2
  set V : Set T := Subtype.val ⁻¹' (P ∪ W)
  let F : V → T := fun z => ⟨g (z : T), hKT (hgmem _ (z : T).2 z.2).1⟩
  have hv : Continuous fun w : V => ((w : T) : M) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hFc : Continuous F := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun (z : V) => ?_) _
    rcases z.2 with hP' | hW'
    · refine hv.continuousAt.congr ?_
      filter_upwards [(hopen.preimage continuous_subtype_val).mem_nhds
        (show z ∈ Subtype.val ⁻¹' (Subtype.val ⁻¹' P : Set T) from hP')] with (w : V) (hw : _ ∈ P)
      exact (if_pos hw.1).symm
    · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hW'
      have hev : ∀ᶠ w : V in 𝓝 z, ((w : T) : M) ∈ O x hx ∩ T :=
        (hv.continuousAt.eventually (isOpen_interior.mem_nhds hzx)).mono
          fun w hw => ⟨interior_subset hw, (w : T).2⟩
      refine ContinuousAt.congr (f := fun w : V => φ x hx ((w : T) : M)) ?_
        (hev.mono fun w hw => ((hgW x hx _ hw).1).symm)
      exact ((hφc x hx _ ⟨interior_subset hzx, (z : T).2⟩).tendsto).comp
        (tendsto_nhdsWithin_iff.2 ⟨hv.continuousAt, hev⟩)
  have hFK : ∀ z : V, ((z : T) : M) ∈ K → F z = z := fun z hz => Subtype.ext (if_pos hz)
  have hFR : ∀ z : V, ((z : T) : M) ∉ P → (F z : M) ∈ Subtype.val '' R := fun z hz =>
    (hgmem _ (z : T).2 z.2).2 hz
  have hFm : ∀ z : V, (F z : M) ∈ K := fun z => (hgmem _ (z : T).2 z.2).1
  clear_value F
  refine ⟨V, ⟨F, hFc⟩, ?_, fun y hy => ?_, hFm, hFK, hFR⟩
  · simp only [V, preimage_union]
    exact hopen.union ((isOpen_iUnion fun z => isOpen_iUnion fun _ => isOpen_interior).preimage
      continuous_subtype_val)
  · by_cases hyR : (y : M) ∈ Subtype.val '' R
    · obtain ⟨p, hp, hpy⟩ := hyR
      refine Or.inr (mem_iUnion₂.2 ⟨p, hp, ?_⟩)
      rw [← hpy]
      exact mem_interior_iff_mem_nhds.2 (hO p hp)
    · exact Or.inl ⟨hy, hyR⟩

/-- The closure of a one-sided piece is a retract of a neighbourhood in the second set, what is
off the piece going into the rim. -/
theorem exists_retraction [LocallyPathConnectedSpace ↥(T \ S)] [LocallyPathConnectedSpace T]
    (hT : IsClosed T) (hS : IsClosed S) (hP : C.IsOneSided (pathComponentIn (T \ S) y₀)) :
    ∃ (V : Set T) (r : C(V, T)), IsOpen V ∧
      Subtype.val ⁻¹' closure (pathComponentIn (T \ S) y₀) ⊆ V ∧
      (∀ z, (r z : M) ∈ closure (pathComponentIn (T \ S) y₀)) ∧
      (∀ z : V, ((z : T) : M) ∈ closure (pathComponentIn (T \ S) y₀) → r z = z) ∧
      ∀ z : V, ((z : T) : M) ∉ pathComponentIn (T \ S) y₀ → (r z : M) ∈ S := by
  set P := pathComponentIn (T \ S) y₀
  have hKT : closure P ⊆ T := hT.closure_subset_iff.2 fun y hy => (pathComponentIn_subset hy).1
  have hKR : closure P \ Subtype.val '' C.rim P = P := Set.ext fun y =>
    ⟨fun h => closure_piece_sdiff_subset hT hS ⟨h.1, fun hyS =>
      h.2 ⟨⟨y, hyS, hKT h.1⟩, h.1, rfl⟩⟩,
      fun h => ⟨subset_closure h, fun ⟨p, _, hp⟩ => (pathComponentIn_subset h).2 (hp ▸ p.2.1)⟩⟩
  obtain ⟨V, r, hV, hKV, hrK, hr, hrR⟩ := C.exists_retraction_of_half (K := closure P) hKT
    (R := C.rim P) (fun p hp => hp) (by rw [hKR]; exact isOpen_piece hS) fun z hz => by
      obtain ⟨G, -, hGc, hzG, ε, hε, -, σ, hσ, hσE, hnhds, hbox⟩ := C.exists_half hT hP hz
      refine ⟨G, hGc, hzG, fun p hp => ?_, ε, σ, hε, hσ, hσE, hnhds, fun q hq => (hbox q hq).2⟩
      have h := (hbox ⟨(p, 0, 0), by simp⟩ (C.tube_mem_box.2
        ⟨hp, ⟨neg_neg_of_pos hε, hε⟩, neg_neg_of_pos hε, hε⟩)).2.2 ⟨rfl, by simp⟩
      rwa [C.tube_zero] at h
  refine ⟨V, r, hV, hKV, hrK, hr, fun z hz => ?_⟩
  obtain ⟨p, -, hp⟩ := hrR z (hKR.symm ▸ hz)
  exact hp ▸ p.2.1

end SideCrossing

end Canon

end
