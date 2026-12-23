import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Leading
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SameSigns
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSets

/-!
# Frames carried by diffeomorphisms

A diffeomorphism that carries the height of one piece to that of another pulls a frame back, with
the same labels, when afterwards the mouths are off the sutures, the discs cross these
transversally and every free disc does so twice. The discs, squares and regions are the preimages.
When the sutures and what is filled correspond too, so in particular when the diffeomorphism keeps
the sets of a piece, the measure stays.

## Main definitions

* `Canon.Sutured.Frame.pullback`: the frame pulled back.

## Main results

* `Canon.Sutured.Frame.discs_pullback`, `Canon.Sutured.Frame.regions_pullback`
* `Canon.Sutured.Frame.exists_moved`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P Q : Piece N}

/-- The heights of the pieces have the same signs through the diffeomorphism. -/
def KeepsHeight (P Q : Piece N) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : Prop :=
  ∀ x, (0 < P.height (e x) ↔ 0 < Q.height x) ∧ (P.height (e x) = 0 ↔ Q.height x = 0)

variable {e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}

theorem KeepsHeight.nonneg_iff (he : KeepsHeight P Q e) (x : N) :
    0 ≤ P.height (e x) ↔ 0 ≤ Q.height x := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, (he x).1, (he x).2, @eq_comm _ (0 : ℝ)]

theorem KeepsHeight.side_eq (he : KeepsHeight P Q e) : e ⁻¹' P.side = Q.side :=
  Set.ext he.nonneg_iff

/-- Transversality to the edge is pulled back. -/
theorem KeepsHeight.surjective (he : KeepsHeight P Q e) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G : N → V} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) {x : N} (hx : Q.height x = 0)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (P.height y, G y)) (e x))) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (Q.height y, G (e y))) x) :=
  surjective_mfderiv_prodMk_congr (f := fun y => P.height (e y))
    (((P.isCompactSide.contMDiff.comp e.contMDiff) x).mdifferentiableAt (by simp))
    ((Q.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
    (((hG.comp e.contMDiff) x).mdifferentiableAt (by simp)) ((he x).2.2 hx) hx
    (Q.isCompactSide.regular x hx) (Eventually.of_forall fun y hy => ((he y).1.1 hy).le)
    (surjective_mfderiv_comp_diffeo (P.isCompactSide.contMDiff.prodMk_space hG) e hs)

private theorem setOf_sheet (he : KeepsHeight P Q e) (F : Frame O P) :
    discSet Q (fun i => F.core i ∘ e) (F.disc ∘ e) = e ⁻¹' discSet P F.core F.disc :=
  Set.ext fun x => and_congr_left' (and_congr_left' (he.nonneg_iff x).symm)

private theorem setOf_regions (he : KeepsHeight P Q e) (F : Frame O P) :
    {x | 0 < Q.height x ∧ (∀ i, (F.core i ∘ e) x < 0) ∧ (F.disc ∘ e) x ≠ 1} =
      e ⁻¹' {x | 0 < P.height x ∧ (∀ i, F.core i x < 0) ∧ F.disc x ≠ 1} :=
  Set.ext fun x => and_congr_left' (he x).1.symm

/-- The frame pulled back by a diffeomorphism that carries the height of `Q` to that of `P`. -/
def pullback (F : Frame O P) (Q : Piece N) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (he : KeepsHeight P Q e)
    (hmouth : ∀ i x, Q.height x = 0 → 0 ≤ F.core i (e x) → Q.sign x ≠ 0)
    (htr : ∀ x, e x ∈ discSet P F.core F.disc → Q.height x = 0 → Q.sign x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (Q.height y, Q.sign y, (F.disc (e y)).im)) x))
    (htwo : ∀ D ∈ F.freeDiscs, 2 ≤ (e ⁻¹' D ∩ Q.sutures).ncard) : Frame O Q :=
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hk : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core i) := fun i =>
    (F.isStage i).isCompactSide.contMDiff
  { card := F.card
    core := fun i => F.core i ∘ e
    label := F.label
    disc := F.disc ∘ e
    isStage_label := F.isStage_label
    isShrunk := fun i => by
      obtain ⟨G, h1, h2, h3⟩ := F.isShrunk i
      have h : (F.core i ∘ e) ∘ G.trans e.symm = F.core i ∘ G :=
        funext fun x => congrArg (F.core i) (e.apply_symm_apply (G x))
      exact ⟨G.trans e.symm, by rwa [h], by rwa [h], fun x hx => h3 (by
        show 0 < F.core i (G x)
        rw [← e.apply_symm_apply (G x)]
        exact hx)⟩
    disjoint := fun i j hij => (F.disjoint hij).preimage e
    core_transverse := fun i x hx hxk =>
      he.surjective (hk i) hx (F.core_transverse i (e x) ((he x).2.2 hx) hxk)
    mouth := fun i => by
      obtain ⟨f⟩ := F.mouth i
      exact ⟨(e.toHomeomorph.subtype fun x => and_congr_left' (he x).2.symm).trans f⟩
    mouth_off_sutures := hmouth
    discsRetreat := fun i => by
      have h : {x | 0 ≤ Q.height x ∧ 0 ≤ (F.core i ∘ e) x} =
          e.toHomeomorph ⁻¹' {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x} :=
        Set.ext fun x => and_congr_left' (he.nonneg_iff x).symm
      rw [h, ← he.side_eq]
      exact (F.discsRetreat i).preimage e.toHomeomorph
    exists_loop := fun i => by
      obtain ⟨f, hf, hfm, hno⟩ := F.exists_loop i
      refine ⟨e.symm ∘ f, e.symm.continuous.comp_continuousOn hf, fun z hz => ?_,
        fun ⟨g, hg, hgm, hge⟩ => hno ⟨e ∘ g, e.continuous.comp_continuousOn hg,
          fun z hz => (he.nonneg_iff _).2 (hgm hz), fun z hz => by simp [hge hz]⟩⟩
      refine ⟨(he.nonneg_iff _).1 ?_, ?_⟩ <;> simp only [comp_apply, e.apply_symm_apply]
      exacts [(hfm hz).1, (hfm hz).2]
    contMDiff := F.contMDiff.comp e.contMDiff
    norm_eq_one := fun x hx => F.norm_eq_one (e x) ⟨(he.nonneg_iff x).2 hx.1, hx.2⟩
    regular := fun x hx => mfderiv_comp_diffeo_ne_zero hv e (F.regular _ ((setOf_sheet he F).le hx))
    transverse_edge := fun x hx hx0 => he.surjective hv hx0
      (F.transverse_edge _ ((setOf_sheet he F).le hx) ((he x).2.2 hx0))
    transverse_sutures := fun x hx => htr x ((setOf_sheet he F).le hx)
    transverse_core := fun i x hx hxk => surjective_mfderiv_comp_diffeo
      ((hk i).prodMk_space hv) e (F.transverse_core i _ ((setOf_sheet he F).le hx) hxk)
    transverse_mouth := fun i x hx hx0 hxk => he.surjective ((hk i).prodMk_space hv) hx0
      (F.transverse_mouth i _ ((setOf_sheet he F).le hx) ((he x).2.2 hx0) hxk)
    isDisc := fun x hx => by
      obtain ⟨f⟩ := F.isDisc _ ((setOf_sheet he F).le hx)
      rw [setOf_sheet he F, connectedComponentIn_preimage]
      exact ⟨(e.toHomeomorph.subtype fun _ => Iff.rfl).trans f⟩
    simplyConnected := fun x h1 h2 h3 => by
      rw [setOf_regions he F, connectedComponentIn_preimage]
      exact (e.toHomeomorph.subtype fun _ => Iff.rfl).toHomotopyEquiv.simplyConnectedSpace
        (hY := F.simplyConnected (e x) ((he x).1.2 h1) h2 h3)
    isPreconnected_collar := fun i => by
      rw [show {x | 0 < Q.height x ∧ (F.core i ∘ e) x = 0 ∧ (F.disc ∘ e) x ≠ 1} =
        e ⁻¹' {x | 0 < P.height x ∧ F.core i x = 0 ∧ F.disc x ≠ 1} from
          Set.ext fun x => and_congr_left' (he x).1.symm]
      exact e.toHomeomorph.isPreconnected_preimage.2 (F.isPreconnected_collar i)
    isPreconnected_bottom := fun x hx => by
      rw [setOf_sheet he F, connectedComponentIn_preimage,
        show {y | ∃ i, (F.core i ∘ e) y = 0} = e ⁻¹' {y | ∃ i, F.core i y = 0} from rfl,
        ← preimage_inter]
      exact e.toHomeomorph.isPreconnected_preimage.2
        (F.isPreconnected_bottom _ ((setOf_sheet he F).le hx))
    two_le_crossings := fun x hx hd => by
      rw [setOf_sheet he F, connectedComponentIn_preimage] at hd ⊢
      have hx' := (setOf_sheet he F).le hx
      refine htwo _ ⟨mem_image_of_mem _ hx', fun ⟨_, i, y, hy, hy0⟩ => disjoint_left.1 (hd i)
        (show e.symm y ∈ e ⁻¹' _ by rwa [mem_preimage, e.apply_symm_apply]) ?_⟩
      show F.core i (e (e.symm y)) = 0
      rwa [e.apply_symm_apply] }

variable {F : Frame O P} {he : KeepsHeight P Q e}
  {hmouth : ∀ i x, Q.height x = 0 → 0 ≤ F.core i (e x) → Q.sign x ≠ 0}
  {htr : ∀ x, e x ∈ discSet P F.core F.disc → Q.height x = 0 → Q.sign x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (Q.height y, Q.sign y, (F.disc (e y)).im)) x)}
  {htwo : ∀ D ∈ F.freeDiscs, 2 ≤ (e ⁻¹' D ∩ Q.sutures).ncard}

private theorem preimage_injective' (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :
    Injective (fun S : Set N => e ⁻¹' S) := e.surjective.preimage_injective

/-- The discs of the frame pulled back are the preimages. -/
theorem discs_pullback : (F.pullback Q e he hmouth htr htwo).discs =
      (fun D => e ⁻¹' D) '' F.discs := by
  show connectedComponentIn (discSet Q (fun i => F.core i ∘ e) (F.disc ∘ e)) ''
    discSet Q (fun i => F.core i ∘ e) (F.disc ∘ e) = _
  rw [setOf_sheet he F, Frame.discs, image_image]
  refine Set.ext fun D => ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, hx, (connectedComponentIn_preimage e _ x).symm⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e.symm y, by rwa [mem_preimage, e.apply_symm_apply], ?_⟩
    rw [connectedComponentIn_preimage, e.apply_symm_apply]

/-- The regions of the frame pulled back are the preimages. -/
theorem regions_pullback : (F.pullback Q e he hmouth htr htwo).regions =
      (fun R => e ⁻¹' R) '' F.regions := by
  show connectedComponentIn _ '' {x | 0 < Q.height x ∧ (∀ i, (F.core i ∘ e) x < 0) ∧
    (F.disc ∘ e) x ≠ 1} = _
  simp only [Frame.regions]
  rw [setOf_regions he F, image_image]
  refine Set.ext fun D => ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, hx, (connectedComponentIn_preimage e _ x).symm.trans
      (congrArg (connectedComponentIn · x) (setOf_regions he F).symm)⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e.symm y, by rwa [mem_preimage, e.apply_symm_apply], ?_⟩
    exact (congrArg (connectedComponentIn · _) (setOf_regions he F)).trans
      (by rw [connectedComponentIn_preimage, e.apply_symm_apply])

/-- The squares of the frame pulled back are the preimages. -/
theorem squares_pullback : (F.pullback Q e he hmouth htr htwo).squares =
      (fun D => e ⁻¹' D) '' F.squares := by
  refine Set.ext fun D => ⟨?_, ?_⟩
  · rintro ⟨hD, i, x, hx, hx0⟩
    obtain ⟨E, hE, rfl⟩ := (discs_pullback (he := he)).le hD
    exact ⟨E, ⟨hE, i, e x, hx, hx0⟩, rfl⟩
  · rintro ⟨E, ⟨hE, i, y, hy, hy0⟩, rfl⟩
    refine ⟨(discs_pullback (he := he)).ge ⟨E, hE, rfl⟩, i, e.symm y, ?_, ?_⟩
    · show e (e.symm y) ∈ E
      rwa [e.apply_symm_apply]
    · show F.core i (e (e.symm y)) = 0
      rwa [e.apply_symm_apply]

/-- The free discs of the frame pulled back are the preimages. -/
theorem freeDiscs_pullback : (F.pullback Q e he hmouth htr htwo).freeDiscs =
      (fun D => e ⁻¹' D) '' F.freeDiscs := by
  simp only [Frame.freeDiscs, discs_pullback, squares_pullback,
    image_sdiff (preimage_injective' e)]

/-- The crossings of the squares after a pullback. -/
theorem collarIndex_pullback :
    (F.pullback Q e he hmouth htr htwo).collarIndex =
          ∑ᶠ D ∈ F.squares, (e ⁻¹' D ∩ Q.sutures).ncard := by
  rw [Frame.collarIndex, squares_pullback]
  exact finsum_mem_image (preimage_injective' e).injOn

/-- The total index after a pullback. -/
theorem total_pullback :
    (F.pullback Q e he hmouth htr htwo).total =
          ∑ᶠ D ∈ F.freeDiscs, ((e ⁻¹' D ∩ Q.sutures).ncard - 2) := by
  rw [Frame.total, freeDiscs_pullback]
  exact finsum_mem_image (preimage_injective' e).injOn

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
private theorem hasLiftOn_comp {g : N → Circle} {S : Set N} {f : N → N} (hf : Continuous f)
    (h : HasLiftOn g S) : HasLiftOn (g ∘ f) (f ⁻¹' S) :=
  have ⟨θ, hθ, hθg⟩ := h
  ⟨θ ∘ f, hθ.comp hf.continuousOn fun _ hx => hx, fun _ hx => hθg _ hx⟩

/-- A diffeomorphism that carries the side and a set keeps the rank of the classes that vanish on
the set. -/
theorem classRank_pullback (hside : e ⁻¹' P.side = Q.side) {S T : Set N} (hs : e ⁻¹' S = T) :
    Q.classRank T = P.classRank S := by
  have hback : ∀ S : Set N, e.symm ⁻¹' (e ⁻¹' S) = S := fun S =>
    Set.ext fun x => by rw [mem_preimage, mem_preimage, e.apply_symm_apply]
  refine congrArg sSup (Set.ext fun n => ⟨?_, ?_⟩)
  · rintro ⟨g, hg, hind⟩
    refine ⟨fun i => g i ∘ e.symm, fun i => ⟨(hg i).1.comp e.symm.continuous.continuousOn
      fun x hx => ?_, ?_⟩, fun m hm => hind m ?_⟩
    · rw [← hside, mem_preimage, e.apply_symm_apply]
      exact hx
    · have := hasLiftOn_comp e.symm.continuous (hg i).2
      rwa [← hs, hback] at this
    · rw [← hside]
      simpa [comp_def] using hasLiftOn_comp e.continuous hm
  · rintro ⟨g, hg, hind⟩
    refine ⟨fun i => g i ∘ e, fun i => ⟨?_, ?_⟩, fun m hm => hind m ?_⟩
    · rw [← hside]
      exact (hg i).1.comp e.continuous.continuousOn (mapsTo_preimage e P.side)
    · rw [← hs]
      exact hasLiftOn_comp e.continuous (hg i).2
    · rw [← hside] at hm
      have := hasLiftOn_comp e.symm.continuous hm
      rw [hback] at this
      simpa [comp_def] using this

/-- When sutures and filled sutures correspond, the measure stays. -/
theorem measure_pullback (hs : e ⁻¹' P.sutures = Q.sutures) (hf : e ⁻¹' P.filled = Q.filled) :
    (F.pullback Q e he hmouth htr htwo).measure = F.measure := by
  have hinj := preimage_injective' e
  have hcard : ∀ S : Set N, (e ⁻¹' S).ncard = S.ncard := fun S =>
    ncard_preimage_of_injective_subset_range e.injective (by simp)
  have hcr : ∀ D, (e ⁻¹' D ∩ Q.sutures).ncard = (D ∩ P.sutures).ncard := fun D => by
    rw [← hs, ← preimage_inter, hcard]
  have hpos : (F.pullback Q e he hmouth htr htwo).posDiscs = (fun D => e ⁻¹' D) '' F.posDiscs := by
    rw [Frame.posDiscs, freeDiscs_pullback]
    refine Set.ext fun D => ⟨?_, ?_⟩
    · rintro ⟨⟨E, hE, rfl⟩, hlt⟩
      exact ⟨E, ⟨hE, by rwa [hcr] at hlt⟩, rfl⟩
    · rintro ⟨E, ⟨hE, hlt⟩, rfl⟩
      exact ⟨⟨E, hE, rfl⟩, by rwa [hcr]⟩
  have hcl : ∀ R D, (closure (e ⁻¹' R) ∩ e ⁻¹' D).Nonempty ↔ (closure R ∩ D).Nonempty :=
      fun R D => by
    rw [← e.coe_toHomeomorph, ← e.toHomeomorph.preimage_closure, ← preimage_inter]
    exact ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun h => h.preimage e.toHomeomorph.surjective⟩
  have hposR : (F.pullback Q e he hmouth htr htwo).posRegions =
        (fun R => e ⁻¹' R) '' F.posRegions := by
    rw [Frame.posRegions, regions_pullback, hpos]
    refine Set.ext fun D => ⟨?_, ?_⟩
    · rintro ⟨⟨E, hE, rfl⟩, _, ⟨D', hD', rfl⟩, hne⟩
      exact ⟨E, ⟨hE, D', hD', (hcl _ _).1 hne⟩, rfl⟩
    · rintro ⟨E, ⟨hE, D', hD', hne⟩, rfl⟩
      exact ⟨⟨E, hE, rfl⟩, _, ⟨D', hD', rfl⟩, (hcl _ _).2 hne⟩
  have hrank : Q.classRank Q.sutures = P.classRank P.sutures := classRank_pullback he.side_eq hs
  have hrank₀ : Q.classRank ∅ = P.classRank ∅ := classRank_pullback he.side_eq preimage_empty
  have hfc : filledCircles Q = (fun C => e ⁻¹' C) '' filledCircles P := by
    rw [filledCircles, filledCircles, ← hf, image_image]
    refine Set.ext fun C => ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, hx, (connectedComponentIn_preimage e _ x).symm⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e.symm y, by rwa [mem_preimage, e.apply_symm_apply], ?_⟩
      rw [connectedComponentIn_preimage, e.apply_symm_apply]
  have htot : (F.pullback Q e he hmouth htr htwo).total = F.total := by
    rw [total_pullback, Frame.total]
    simp only [hcr]
  have hidx : (F.pullback Q e he hmouth htr htwo).collarIndex = F.collarIndex := by
    rw [collarIndex_pullback, Frame.collarIndex]
    simp only [hcr]
  simp only [Frame.measure, hidx, htot, hrank, hrank₀, hfc, hpos, hposR, freeDiscs_pullback,
    ncard_image_of_injective _ hinj, ← image_sdiff hinj]
  rfl

variable (F)

/-- A diffeomorphism that keeps the sets of the piece moves the frame, with labels and measure
kept. -/
theorem exists_moved [IsManifold (𝓡 3) ∞ N] (hP : Piece.HasSameSets P (P.comap e)) :
    ∃ G : Frame O P, ∃ h : G.card = F.card, (∀ i, G.core i = F.core (Fin.cast h i) ∘ e) ∧
      (∀ i, G.label i = F.label (Fin.cast h i)) ∧ G.disc = F.disc ∘ e ∧
      G.measure = F.measure := by
  have he : KeepsHeight P P e := fun x => ⟨hP.height_pos_iff x, hP.height_eq_zero_iff x⟩
  have hs : e ⁻¹' P.sutures = P.sutures := hP.sutures_eq
  have hf : e ⁻¹' P.filled = P.filled := hP.filled_eq
  refine ⟨F.pullback P e he ?_ ?_ ?_, rfl, fun i => rfl, fun i => rfl, rfl,
    measure_pullback hs hf⟩
  · exact fun i x hx hk h0 => F.mouth_off_sutures i (e x) ((he x).2.2 hx) hk
      ((hP.sign_eq_zero_iff hx).2 h0)
  · intro x hx hx0 hxs
    have hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc (e y)).im :=
      (Complex.imCLM.contMDiff.comp F.contMDiff).comp e.contMDiff
    have hm : x ∈ (P.comap e).sutures := hP.sutures_eq.ge ⟨hx0, hxs⟩
    refine hP.symm.surjective_sutures hm hv ?_
    exact surjective_mfderiv_comp_diffeo (P.isCompactSide.contMDiff.prodMk_space
      (P.contMDiff_sign.prodMk_space (Complex.imCLM.contMDiff.comp F.contMDiff))) e
      (F.transverse_sutures (e x) hx hm.1 hm.2)
  · intro D hD
    have hcard : (e ⁻¹' (D ∩ P.sutures)).ncard = (D ∩ P.sutures).ncard :=
      ncard_preimage_of_injective_subset_range e.injective (by simp)
    conv_rhs => rw [← hs, ← preimage_inter, hcard]
    obtain ⟨⟨x, hx, rfl⟩, hns⟩ := hD
    exact F.two_le_crossings x hx fun i => disjoint_left.2 fun y hy hy0 =>
      hns ⟨mem_image_of_mem _ hx, i, y, hy, hy0⟩

end Canon.Sutured.Frame

end
