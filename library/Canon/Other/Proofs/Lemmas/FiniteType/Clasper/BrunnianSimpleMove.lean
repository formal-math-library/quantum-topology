import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Squeeze
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ChordBundle.West
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RealisesMoves
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.StageInduction

/-!
# A Brunnian move is a simple move along a tree, in both directions

A chord realises the clasp and, a degree higher, a tree in standard position realises the
commutator of the wide twist of its first slot with the motion of the stage. Seen from the line
through the leaf this is the next stage backwards, and the classes of the stages are conjugates of
that of `Bₙ` or of its inverse, both signs occurring.

## Main results

* `Canon.Clasper.IsStage.exists_toSlots_class`, `Canon.Clasper.ChordBundle.exists_toSlots_class`:
  the trees carried onto the slots, with their classes
* `Canon.BrunnianMove.isSimpleCkMove`
* `Canon.reflTransGen_isSimpleCkMove_of_eqvGen`
-/

noncomputable section

open Set
open scoped ContDiff Real commutatorElement
open Real (smoothTransition)

namespace Canon.Clasper

open PlaneMotion (MeetsInLines IsTracks Homotopic TrackGroup slots slotPoint rect halfTurn
  stemDrop stemBump claspMotion stageMotion stageArea isTracks_brunnian isTracks_claspMotion
  isTracks_stageMotion moveOne moveOne_self moveOne_of_ne)

variable {C P : Set ℂ} {n : ℕ}

private lemma norm_sub_sq (v : ℂ) (m : ℝ) : ‖v - m‖ ^ 2 = (v.re - m) ^ 2 + v.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- With no other point in its disc the narrow twist may be undone. -/
theorem homotopic_narrowTwist_const (hwin : Icc (-200 : ℝ) 2 ×ℂ Icc (-200 : ℝ) 200 ⊆ C) (hS : P ⊆ C)
    (hP : ∀ q ∈ P, q = 1 ∨ 9 / 10 ≤ (q.re - 1 / 4) ^ 2 + q.im ^ 2) :
    Homotopic C P narrowTwist.tracks fun q _ => q := by
  set c := fun z => narrowTwist.toFun z 1 with hc
  have hcz : ∀ z, ((c z).re - 1 / 4) ^ 2 + (c z).im ^ 2 = 9 / 16 := fun z => by
    rw [show c z = _ from PlaneMotion.twist_toFun_of_mem_band (by norm_num) (by norm_num)
      (by rw [norm_sub_sq]; norm_num) 1 z]
    simp [Complex.exp_re, Complex.exp_im]
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * smoothTransition z)]
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (1 - s) • c z + s • (1 : ℂ) ∈ C ∧
      ((1 - s) • c z + s • (1 : ℂ) ∈ P → (1 - s) • c z + s • (1 : ℂ) = 1) := fun s hs z => by
    set w := (1 - s) • c z + s • (1 : ℂ) with hw
    have hwd : (w.re - 1 / 4) ^ 2 + w.im ^ 2 ≤ 9 / 16 := by
      simp [hw]
      have key : ((1 - s) * (c z).re + s - 4⁻¹) ^ 2 + ((1 - s) * (c z).im) ^ 2 =
          9 / 16 - s * (1 - s) * (((c z).re - 1) ^ 2 + (c z).im ^ 2) := by
        linear_combination (1 - s) * hcz z
      nlinarith [mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hs.2))
        (add_nonneg (sq_nonneg ((c z).re - 1)) (sq_nonneg (c z).im))]
    refine ⟨hwin ?_, fun hq => (hP w hq).resolve_right (by linarith)⟩
    have h1 : |w.re - 1 / 4| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
    have h2 : |w.im| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
    rw [abs_le] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hends : ∀ z ∉ Ioo (0 : ℝ) 1, c z = 1 := fun z hz => by
    rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
    · exact narrowTwist.before z h 1
    · exact (narrowTwist.after z h 1).trans twists_toFun_one_one.2
  have hfam := PlaneMotion.homotopic_moveOne hS (e := (1 : ℂ))
    (c := fun s z => (1 - s) • c z + s • (1 : ℂ))
    (((contDiff_const.sub contDiff_fst).smul
      ((narrowTwist.contDiff_tracks 1).comp contDiff_snd)).add (contDiff_fst.smul contDiff_const))
    (fun s _ z hz => by rw [hends z hz, ← add_smul, sub_add_cancel, one_smul]) hmem
  refine ((Homotopic.of_eq hfam.left fun q hq => ?_).symm.trans hfam).trans
    (Homotopic.of_eq hfam.right fun q _ => ?_)
  · funext z
    rcases eq_or_ne q 1 with rfl | h
    · simp [moveOne_self, hc, PlaneMotion.tracks]
    · rw [moveOne_of_ne h, PlaneMotion.tracks,
        narrowTwist_toFun_eq_self (.inr ((hP q hq).resolve_left h))]
  · funext z
    rcases eq_or_ne q 1 with rfl | h
    · simp [moveOne_self]
    · rw [moveOne_of_ne h]

/-- The narrow twist acts in the disc of squared radius `9 / 10` about `1 / 4`. -/
theorem supportedIn_narrowTwist :
    narrowTwist.SupportedIn {v | (v.re - 1 / 4) ^ 2 + v.im ^ 2 ≤ 9 / 10} :=
  fun z _ hv => narrowTwist_toFun_eq_self (.inr (not_le.1 hv).le) z

/-- The half turn about `(N + 2) / 2` makes the clasp of the slots `N + 1`, `N + 2` of the narrow
twist. -/
theorem changeCoordinates_narrowTwist (j : ℕ) :
    (narrowTwist.changeCoordinates (halfTurn (j + 2))).toFun = (claspMotion j).toFun := by
  funext z v
  have hc : PlaneMotion.middle j + ((1 / 4 : ℝ) : ℂ) =
      (((j + 2 : ℝ)) : ℂ) - ((1 / 4 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [PlaneMotion.middle]
    ring
  rw [PlaneMotion.changeCoordinates_toFun, PlaneMotion.halfTurn_toFun_one,
    PlaneMotion.halfTurn_invFun_one, claspMotion, hc]
  simp only [narrowTwist, PlaneMotion.twist, PlaneMotion.turn]
  rw [show ((j + 2 : ℝ) : ℂ) - v - ((1 / 4 : ℝ) : ℂ) =
      -(v - (((j + 2 : ℝ) : ℂ) - ((1 / 4 : ℝ) : ℂ))) by ring, norm_neg]
  ring

private lemma changeCoordinates_self {F G : PlaneMotion} {K : Set ℂ} (hF : F.SupportedIn K)
    (hG : ∀ v ∈ K, G.toFun 1 v = v) : (F.changeCoordinates G).toFun = F.toFun := by
  rw [PlaneMotion.changeCoordinates_toFun_congr hF (H := PlaneMotion.refl) fun v hv => hG v hv]
  rfl

private lemma mem_interior_rect {C : Set ℂ} (hC : stageWindow (n + 2) ⊆ C) {w : ℂ}
    (hx : w.re ∈ Icc (-1 : ℝ) (n + 2)) (hy : w.im ∈ Icc (-2 : ℝ) 2) : w ∈ interior C :=
  interior_mono hC <| interior_maximal (s := stageWindow (n + 2))
    (t := Complex.re ⁻¹' Ioo (-200 : ℝ) (n + 3) ∩ Complex.im ⁻¹' Ioo (-200 : ℝ) 200)
    (fun u hu => ⟨⟨hu.1.1.le, by push_cast; linarith [hu.1.2]⟩, Ioo_subset_Icc_self hu.2⟩)
    ((isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im))
    ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hy.1], by linarith [hy.2]⟩

/-- The word of the stage acts in the slots `1` to `n + 2`, near the axis. -/
theorem supportedIn_stageWord (pos : Bool) (n : ℕ) :
    (stageWord pos n).SupportedIn {u | u.re ∈ Icc (3 / 10 : ℝ) (n + 9 / 4) ∧ |u.im| ≤ 1} :=
  ((PlaneMotion.supportedIn_stageMotion pos n).changeCoordinates (halfTurn (n + 3))).mono <| by
    rintro _ ⟨u, ⟨⟨a0, a1⟩, b0, b1⟩, rfl⟩
    rw [PlaneMotion.halfTurn_toFun_one]
    refine ⟨⟨by simp; linarith, by simp; linarith⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> simp <;> linarith

/-- The word of the stage fixes the slots at the end. -/
theorem stageWord_toFun_one_slotPoint (pos : Bool) {n p : ℕ} (hp : p < n + 2) :
    (stageWord pos n).toFun 1 (slotPoint p) = slotPoint p := by
  rw [stageWord, PlaneMotion.changeCoordinates_toFun]
  have e : (halfTurn (n + 3 : ℝ)).invFun 1 (slotPoint p) = slotPoint (n + 1 - p) := by
    rw [PlaneMotion.halfTurn_invFun_one]
    apply Complex.ext <;> simp [slotPoint, Nat.cast_sub (show p ≤ n + 1 by omega)]
    ring
  rw [e, PlaneMotion.stageMotion_toFun_one, ← e, PlaneMotion.right_inv]

private lemma stemDrop_toFun_eq_self {u : ℂ} (hu : 1 / 4 ≤ u.re) :
    (stemDrop 2).toFun 1 u = u :=
  PlaneMotion.shearIm_toFun_of_eq_zero _ _ (by
    rw [PlaneMotion.stemBump_of_le_abs (le_abs.2 (.inl (by linarith))), mul_zero])

/-- A change of coordinates that carries a compact set into the rectangle of `n + 3` slots, the
first `n + 2` slots and `2i` onto the slots, and that turns the stage about once the stem is
dropped. -/
theorem exists_toSlots {A : Set ℂ} (hA : IsCompact A) (n : ℕ) :
    ∃ G : PlaneMotion, G.toFun 1 '' A ⊆ rect (n + 1 + 2) ∧
      G.toFun 1 '' (slots (n + 2) ∪ {⟨0, 2⟩}) = slots (n + 1 + 2) ∧
      ∀ u : ℂ, ((n + 3 : ℝ) : ℂ) - u ∈ stageArea (n + 1) →
        G.toFun 1 ((stemDrop 2).symm.toFun 1 u) = ((n + 3 : ℝ) : ℂ) - u := by
  set H := halfTurn (n + 3 : ℝ) with hH
  obtain ⟨Z, hZ, hZfix⟩ := PlaneMotion.exists_squeeze
    (hA.image ((stemDrop 2).trans H).endHomeomorph.continuous :
      IsCompact (((stemDrop 2).trans H).endHomeomorph '' A)) (n + 1 + 2)
  set G := ((stemDrop 2).trans H).trans Z with hG
  have hGdrop : ∀ u, G.toFun 1 u =
      Z.toFun 1 (((n + 3 : ℝ) : ℂ) - (stemDrop 2).toFun 1 u) := fun u => by
    rw [hG, PlaneMotion.trans_toFun_one, PlaneMotion.trans_toFun_one, hH,
      PlaneMotion.halfTurn_toFun_one]
  have hslot : ∀ p < n + 1 + 2, Z.toFun 1 (slotPoint p) = slotPoint p := fun p hp => by
    have : (p : ℝ) + 1 ≤ n + 3 := by exact_mod_cast (show p + 1 ≤ n + 3 by omega)
    refine hZfix 1 _ ⟨?_, ?_⟩ (by norm_num [slotPoint]) <;> simp [slotPoint] <;>
      linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hGw : G.toFun 1 ⟨0, 2⟩ = slotPoint (n + 2) := by
    rw [hGdrop, stemDrop, PlaneMotion.shearIm_toFun_one,
      PlaneMotion.stemBump_of_abs_le (by norm_num),
      show (⟨(0 : ℝ), 2 + -2 * 1⟩ : ℂ) = 0 by apply Complex.ext <;> norm_num]
    convert hslot (n + 2) (by omega) using 2
    apply Complex.ext <;> simp [slotPoint]
    ring
  have hGp : ∀ p < n + 2, G.toFun 1 (slotPoint p) = slotPoint (n + 1 - p) := fun p hp => by
    rw [hGdrop, stemDrop_toFun_eq_self
      (by simp [slotPoint]; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)])]
    convert hslot (n + 1 - p) (by omega) using 2
    apply Complex.ext <;> simp [slotPoint, Nat.cast_sub (show p ≤ n + 1 by omega)]
    ring
  refine ⟨G, ?_, Subset.antisymm ?_ ?_, fun u hu => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [hG, PlaneMotion.trans_toFun_one]
    exact interior_subset (hZ (mem_image_of_mem _ (mem_image_of_mem _ hu)))
  · rintro _ ⟨q, ⟨p, rfl⟩ | rfl, rfl⟩
    · exact ⟨⟨n + 1 - p, by omega⟩, (hGp p p.isLt).symm⟩
    · exact ⟨⟨n + 2, by omega⟩, hGw.symm⟩
  · rintro _ ⟨⟨p, hp⟩, rfl⟩
    rcases Nat.lt_or_ge p (n + 2) with h' | h'
    · refine ⟨slotPoint (n + 1 - p), .inl ⟨⟨n + 1 - p, by omega⟩, rfl⟩, ?_⟩
      rw [hGp _ (by omega), show n + 1 - (n + 1 - p) = p by omega]
    · obtain rfl : p = n + 2 := by omega
      exact ⟨⟨0, 2⟩, .inr rfl, hGw⟩
  · rw [hGdrop, PlaneMotion.symm_toFun_one, PlaneMotion.right_inv]
    obtain ⟨⟨a0, a1⟩, b⟩ := hu
    exact hZfix 1 _ ⟨a0, by push_cast at a1 ⊢; linarith⟩ b

/-- The class of the form of a stage seen from the stem: with its one point in the narrow twist
the wide twist is the narrow one moved to the stem, and the narrow one may be undone. -/
theorem mk_stageForm {A S : Set ℂ} (hA : Convex ℝ A)
    (hwin : Icc (-200 : ℝ) 2 ×ℂ Icc (-200 : ℝ) 200 ⊆ A) (hS : S ⊆ A)
    (hP : ∀ q ∈ S, q = 1 ∨ (2 ≤ q.re ∧ q.im = 0) ∨ q = ⟨0, 2⟩) {X : PlaneMotion}
    (hXA : X.SupportedIn A) (hX : IsTracks A S X.tracks)
    (hF : IsTracks A S (stageForm X).tracks) :
    ∃ hV : IsTracks A S (narrowTwist.changeCoordinates (stemDrop 2).symm).tracks,
      (TrackGroup.mk hF : TrackGroup hS) =
        (TrackGroup.mk hV)⁻¹ * (TrackGroup.mk hX)⁻¹ * TrackGroup.mk hV * TrackGroup.mk hX := by
  obtain ⟨hWA, hNA⟩ := supportedIn_twists hwin
  have hfix : ∀ q ∈ S, wideTwist.toFun 1 q = q ∧ narrowTwist.toFun 1 q = q := fun q hq => by
    rcases hP q hq with rfl | ⟨a, b⟩ | rfl
    · exact twists_toFun_one_one
    · exact ⟨wideTwist_toFun_eq_self (.inr (by rw [b]; nlinarith)) 1,
        narrowTwist_toFun_eq_self (.inr (by rw [b]; nlinarith)) 1⟩
    · exact ⟨wideTwist_toFun_eq_self (.inl (by norm_num)) 1,
        narrowTwist_toFun_eq_self (.inr (by norm_num)) 1⟩
  have hW := PlaneMotion.isTracks_tracks hWA hS fun q hq => (hfix q hq).1
  have hN := PlaneMotion.isTracks_tracks hNA hS fun q hq => (hfix q hq).2
  have hN1 : (TrackGroup.mk hN : TrackGroup hS) = 1 :=
    (TrackGroup.mk_eq_mk _ (PlaneMotion.isTracks_const hS)).2 <|
      homotopic_narrowTwist_const hwin hS fun q hq => by
        rcases hP q hq with e | ⟨a, b⟩ | rfl
        · exact .inl e
        · exact .inr (by rw [b]; nlinarith)
        · exact .inr (by norm_num)
  have hWV := homotopic_wideTwist_narrowTwist hA hwin hS (yp := 2) ⟨by norm_num, by norm_num⟩
    fun q hq => by
      rcases hP q hq with e | e | rfl
      exacts [.inl e, .inr (.inl e), .inr (.inr (.inl rfl))]
  have hXs := PlaneMotion.isTracks_tracks hXA.symm hS fun q hq => by
    rw [PlaneMotion.symm_toFun_one,
      PlaneMotion.invFun_one_eq_self (TrackGroup.toFun_one hX hq)]
  have h₁ := hXs.changeCoordinates hWA fun q hq => (hfix q hq).1
  have h₂ := hX.changeCoordinates hNA fun q hq => (hfix q hq).2
  refine ⟨hWV.right, ?_⟩
  rw [show (TrackGroup.mk hF : TrackGroup hS) = _ from TrackGroup.mk_trans h₁ h₂ hF,
    TrackGroup.mk_changeCoordinates hXs hW hXA.symm hWA h₁,
    TrackGroup.mk_changeCoordinates hX hN hXA hNA h₂, hN1, TrackGroup.mk_symm hX hXs,
    (TrackGroup.mk_eq_mk hW hWV.right).2 hWV]
  group

/-- On the slots the word of the stage is the motion of the stage, and the narrow twist at the
stem is the clasp of the last two slots. -/
theorem changeCoordinates_toSlots (pos : Bool) {n : ℕ} {G : PlaneMotion}
    (hG : ∀ u : ℂ, ((n + 3 : ℝ) : ℂ) - u ∈ stageArea (n + 1) →
      G.toFun 1 ((stemDrop 2).symm.toFun 1 u) = ((n + 3 : ℝ) : ℂ) - u) :
    ((stageWord pos n).changeCoordinates G).toFun = (stageMotion pos n).toFun ∧
      ((narrowTwist.changeCoordinates (stemDrop 2).symm).changeCoordinates G).toFun =
        (claspMotion (n + 1)).toFun := by
  constructor
  · rw [stageWord, PlaneMotion.changeCoordinates_changeCoordinates]
    refine changeCoordinates_self (PlaneMotion.supportedIn_stageMotion pos n) fun u hu => ?_
    rw [PlaneMotion.trans_toFun_one, PlaneMotion.halfTurn_toFun_one]
    have hr : 1 / 4 ≤ (((n + 3 : ℝ) : ℂ) - u).re := by simp; linarith [hu.1.2]
    have e := hG _ (by rw [sub_sub_cancel]; exact PlaneMotion.stageArea_mono n hu)
    rwa [sub_sub_cancel, PlaneMotion.symm_toFun_one,
      PlaneMotion.invFun_one_eq_self (stemDrop_toFun_eq_self hr)] at e
  · rw [PlaneMotion.changeCoordinates_changeCoordinates, ← changeCoordinates_narrowTwist,
      show ((n + 1 : ℕ) : ℝ) + 2 = n + 3 by push_cast; ring]
    refine PlaneMotion.changeCoordinates_toFun_congr supportedIn_narrowTwist fun u hu => ?_
    rw [PlaneMotion.trans_toFun_one, PlaneMotion.halfTurn_toFun_one]
    refine hG u ?_
    have h1 : |u.re - 1 / 4| ≤ 19 / 20 := abs_le_of_sq_le_sq (by nlinarith [hu.out]) (by norm_num)
    have h2 : |u.im| ≤ 19 / 20 := abs_le_of_sq_le_sq (by nlinarith [hu.out]) (by norm_num)
    rw [abs_le] at h1 h2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The tree of a stage has a change of coordinates that carries its window into the rectangle
and its lines onto the slots, where its class is that of the next stage backwards. -/
theorem IsStage.exists_toSlots_class {pos : Bool} {T : GraphClasper (standardOrientation 3)}
    {v : Fin T.numConstituents} {f : Fin 3 → ℝ → ℝ} (h : IsStage pos n T v f C) :
    ∃ (G : PlaneMotion) (hy : IsTracks (rect (n + 1 + 2)) (slots (n + 1 + 2))
        (G.mapTracks (stageForm (stageWord pos n)).tracks)),
      G.toFun 1 '' C ⊆ rect (n + 1 + 2) ∧ slots (n + 2) ∪ {⟨0, 2⟩} ⊆ interior C ∧
      G.toFun 1 '' (slots (n + 2) ∪ {⟨0, 2⟩}) = slots (n + 1 + 2) ∧
      (⟨0, 2⟩ : ℂ) ∈ leafAxis f ∧
      (TrackGroup.mk hy : TrackGroup (PlaneMotion.slots_subset (m := n + 1 + 2))) =
        (TrackGroup.mk (isTracks_stageMotion pos (n := n + 1) le_rfl))⁻¹ := by
  obtain ⟨hreal, hleaf, hwin, -⟩ := h
  set w : ℂ := ⟨0, 2⟩ with hw
  have hwf : (⟨f 0 0, f 1 0⟩ : ℂ) = w := by rw [hleaf.centre, hleaf.axis]
  have hwax : w ∈ leafAxis f := ⟨0, by norm_num, hwf⟩
  set S₀ := slots (n + 2) ∪ {w} with hS₀
  have hcases : ∀ q ∈ S₀, (∃ p : ℕ, p < n + 2 ∧ q = slotPoint p) ∨ q = w := by
    rintro q (⟨p, rfl⟩ | hq)
    exacts [.inl ⟨p, p.isLt, rfl⟩, .inr hq]
  have hin : S₀ ⊆ interior C := fun q hq => by
    rcases hcases q hq with ⟨p, hp, rfl⟩ | rfl
    · have : (p : ℝ) + 1 ≤ n + 2 := by exact_mod_cast hp
      exact mem_interior_rect hwin
        ⟨by simp [slotPoint]; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)], by simpa [slotPoint]⟩
        (by simp [slotPoint])
    · exact mem_interior_rect hwin
        ⟨by norm_num [hw], by simp [hw]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
        (by norm_num [hw])
  -- a ball that holds all
  obtain ⟨R, hR⟩ := hreal.upright.isCompact.isBounded.subset_closedBall 0
  set A := Metric.closedBall (0 : ℂ) (max R (max 400 (n + 5))) with hA
  have hwin' : Icc (-200 : ℝ) 2 ×ℂ Icc (-200 : ℝ) 200 ⊆ A := fun u ⟨⟨a0, a1⟩, b⟩ =>
    mem_closedBall_zero_iff.2 <| ((Complex.norm_le_abs_re_add_abs_im u).trans <| by
      linarith [abs_le.2 ⟨a0, a1.trans (by norm_num : (2 : ℝ) ≤ 200)⟩, abs_le.2 b]).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  have hCA : C ⊆ A := hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hS : S₀ ⊆ A := (hin.trans interior_subset).trans hCA
  have hAc : Convex ℝ A := convex_closedBall _ _
  -- the word of the stage
  set X := stageWord pos n
  have hXsupp := supportedIn_stageWord pos n
  have hXfix : ∀ q ∈ S₀, X.toFun 1 q = q := fun q hq => by
    rcases hcases q hq with ⟨p, hp, rfl⟩ | rfl
    · exact stageWord_toFun_one_slotPoint pos hp
    · exact hXsupp 1 w fun hm => by norm_num [hw] at hm
  have hXA : X.SupportedIn A := hXsupp.mono fun u hu => mem_closedBall_zero_iff.2 <|
    (Complex.norm_le_abs_re_add_abs_im u).trans <| by
      rw [abs_of_nonneg (by linarith [hu.1.1] : 0 ≤ u.re)]
      linarith [hu.1.2, hu.2, le_max_right (400 : ℝ) (n + 5),
        le_max_right R (max 400 ((n : ℝ) + 5))]
  have hXt := PlaneMotion.isTracks_tracks hXA hS hXfix
  have hP : ∀ q ∈ S₀, q = 1 ∨ (2 ≤ q.re ∧ q.im = 0) ∨ q = w := fun q hq => by
    rcases hcases q hq with ⟨p, -, rfl⟩ | rfl
    · rcases p with _ | p
      · exact .inl (by apply Complex.ext <;> simp [slotPoint])
      · exact .inr (.inl ⟨by simp [slotPoint]; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)],
          by simp [slotPoint]⟩)
    · exact .inr (.inr rfl)
  set F := stageForm X
  have hFA : F.SupportedIn A := hreal.supportedIn.mono (sdiff_subset.trans hCA)
  have hFfix : ∀ q ∈ S₀, F.toFun 1 q = q := by
    rintro q (hq | rfl)
    exacts [hreal.others_back q hq, hreal.rect_fixed 1 (leafAxis_subset_planRect hwax)]
  have hFt := PlaneMotion.isTracks_tracks hFA hS hFfix
  obtain ⟨hV, hy⟩ := mk_stageForm hAc hwin' hS hP hXA hXt hFt
  -- to the slots
  obtain ⟨G, hGA, hset, hGstage⟩ := exists_toSlots (isCompact_closedBall 0 _ : IsCompact A) n
  set φ : TrackGroup hS →* TrackGroup (PlaneMotion.slots_subset (m := n + 1 + 2)) :=
    TrackGroup.map G hGA hset
  -- the images of the two classes
  obtain ⟨hXG, hVG⟩ := changeCoordinates_toSlots pos hGstage
  have hyG : IsTracks (rect (n + 1 + 2)) (slots (n + 1 + 2)) (G.mapTracks F.tracks) :=
    hset ▸ (hFt.mapTracks G).mono hGA
  have hφ : ∀ {M M' : PlaneMotion} (ht : IsTracks A S₀ M.tracks)
      (ht' : IsTracks (rect (n + 1 + 2)) (slots (n + 1 + 2)) M'.tracks),
      (M.changeCoordinates G).toFun = M'.toFun → φ (TrackGroup.mk ht) = TrackGroup.mk ht' := by
    intro M M' ht ht' e
    have em : G.mapTracks M.tracks = M'.tracks := funext fun q => funext fun z => congrFun
      (congrFun e z) q
    exact (TrackGroup.map_mk hGA hset ht (em.symm ▸ ht')).trans
      ((TrackGroup.mk_eq_mk _ _).2 (.of_eq (em.symm ▸ ht') fun q _ => congrFun em q))
  have hclass : (TrackGroup.mk hyG : TrackGroup (PlaneMotion.slots_subset (m := n + 1 + 2))) =
      (TrackGroup.mk (isTracks_stageMotion pos (n := n + 1) le_rfl))⁻¹ := by
    rw [← TrackGroup.map_mk hGA hset hFt hyG, show TrackGroup.map G hGA hset = φ from rfl, hy,
      map_mul, map_mul, map_mul, map_inv, map_inv,
      hφ hV (isTracks_claspMotion (i := n + 1) le_rfl) hVG,
      hφ hXt (isTracks_stageMotion pos (show n + 2 ≤ n + 1 + 2 by omega)) hXG,
      PlaneMotion.mk_stageMotion_succ pos (show n + 2 ≤ n + 1 + 2 by omega) le_rfl, inv_inv,
      commutatorElement_def, inv_inv, inv_inv]
  exact ⟨G, hyG, (image_mono hCA).trans hGA, hin, hset, hwax, hclass⟩

/-- A tree in standard position makes moves `Mₙ₊₁` forwards or backwards, according to the class
of the next stage. -/
theorem IsStage.isSimpleCkMove {pos : Bool} {T : GraphClasper (standardOrientation 3)}
    {v : Fin T.numConstituents} {f : Fin 3 → ℝ → ℝ} (h : IsStage pos n T v f C) {a b : KnotType}
    (hab : BrunnianMove (n + 1) a b) :
    (IsConj (TrackGroup.mk (isTracks_stageMotion pos (n := n + 1) le_rfl) :
        TrackGroup (PlaneMotion.slots_subset (m := n + 1 + 2)))
      (TrackGroup.mk (isTracks_brunnian le_rfl)) → IsSimpleCkMove T.treeDegree a b) ∧
    (IsConj (TrackGroup.mk (isTracks_stageMotion pos (n := n + 1) le_rfl) :
        TrackGroup (PlaneMotion.slots_subset (m := n + 1 + 2)))
      (TrackGroup.mk (isTracks_brunnian le_rfl))⁻¹ → IsSimpleCkMove T.treeDegree b a) := by
  obtain ⟨G, hyG, hC, hin, hset, hwax, hclass⟩ := h.exists_toSlots_class
  obtain ⟨hback, hforth⟩ := h.realises.isSimpleCkMove_of_brunnianMove hwax G hC hin hset hyG hab
  rw [hclass] at hback hforth
  constructor <;> intro hc <;> obtain ⟨c, hc⟩ := isConj_iff.1 hc
  · exact hforth (isConj_iff.2 ⟨c, by rw [← conj_inv, hc]⟩)
  · exact hback (isConj_iff.2 ⟨c, by rw [← conj_inv, hc, inv_inv]⟩)

end Canon.Clasper

namespace Canon

open Clasper (Realises)
open PlaneMotion (IsTracks TrackGroup slots slotPoint rect claspMotion stageArea isTracks_brunnian)

namespace Clasper.ChordBundle

/-- A chord realises the clasp of the two slots or its inverse, and its window and lines are
carried into the rectangle and onto the slots, where the class is that of the first Brunnian word
or of its inverse. -/
theorem exists_toSlots_class (b : Bool) :
    ∃ (T : GraphClasper (standardOrientation 3)) (v : Fin T.numConstituents) (C : Set ℂ)
      (G F : PlaneMotion) (hy : IsTracks (rect 2) (slots 2) (G.mapTracks F.tracks)),
      T.treeDegree = 1 ∧ Realises T v leafMaps C {slotPoint 0} F ∧
      G.toFun 1 '' C ⊆ rect 2 ∧ {slotPoint 0} ∪ {slotPoint 1} ⊆ interior C ∧
      G.toFun 1 '' ({slotPoint 0} ∪ {slotPoint 1}) = slots 2 ∧ slotPoint 1 ∈ leafAxis leafMaps ∧
      (TrackGroup.mk hy : TrackGroup (PlaneMotion.slots_subset (m := 2))) =
        if b then TrackGroup.mk (isTracks_brunnian (n := 0) le_rfl)
        else (TrackGroup.mk (isTracks_brunnian (n := 0) le_rfl))⁻¹ := by
  obtain ⟨F, hFb⟩ : ∃ F, F = if b then claspMotion 0 else (claspMotion 0).symm := ⟨_, rfl⟩
  have hF : F = claspMotion 0 ∨ F = (claspMotion 0).symm := by cases b <;> simp [hFb]
  obtain ⟨T, v, C, hdeg, hball, h⟩ := Clasper.ChordBundle.exists_realises_claspMotion F hF
  obtain ⟨Z, hZ, hZfix⟩ := PlaneMotion.exists_squeeze h.upright.isCompact 2
  have hsupp : F.SupportedIn (stageArea 0) := by
    rcases hF with rfl | rfl
    exacts [PlaneMotion.supportedIn_claspMotion_stageArea 0,
      (PlaneMotion.supportedIn_claspMotion_stageArea 0).symm]
  have hslots : ∀ p < 2, Z.toFun 1 (slotPoint p) = slotPoint p := fun p hp => by
    have : (p : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hp
    refine hZfix 1 _ ⟨?_, ?_⟩ (by norm_num [slotPoint]) <;> simp [slotPoint] <;>
      linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hpair : ({slotPoint 0} ∪ {slotPoint 1} : Set ℂ) = slots 2 := by
    ext q
    simp [slots, Fin.exists_fin_two, eq_comm, or_comm]
  have hset : Z.toFun 1 '' ({slotPoint 0} ∪ {slotPoint 1}) = slots 2 := by
    rw [image_union, image_singleton, image_singleton, hslots 0 two_pos, hslots 1 one_lt_two, hpair]
  have hw : slotPoint 1 ∈ Clasper.leafAxis Clasper.ChordBundle.leafMaps := by
    refine ⟨1, by norm_num, ?_⟩
    apply Complex.ext <;> simp [Clasper.ChordBundle.leafMaps, slotPoint]
    · rw [Clasper.ChordBundle.placeX_eq.1 _ (by norm_num)]; norm_num
    · rw [Clasper.ChordBundle.placeY_eq.1 _ (by norm_num)]; norm_num
  have hin : ({slotPoint 0} ∪ {slotPoint 1} : Set ℂ) ⊆ interior C := by
    refine (?_ : _ ⊆ Metric.ball (2 : ℂ) 6).trans (interior_maximal
      (Metric.ball_subset_closedBall.trans hball) Metric.isOpen_ball)
    rintro q (rfl | rfl) <;> rw [Metric.mem_ball, dist_eq_norm] <;>
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_ <;> norm_num [slotPoint]
  have htr : Z.mapTracks F.tracks = F.tracks := funext fun q => funext fun z => by
    have := congrFun (congrFun (PlaneMotion.changeCoordinates_toFun_congr hsupp
      (G := Z) (H := PlaneMotion.refl) fun u hu =>
        hZfix 1 u ⟨hu.1.1, by linarith [hu.1.2]⟩ hu.2) z) q
    exact this
  have hFt : IsTracks (rect 2) (slots 2) (Z.mapTracks F.tracks) := by
    rw [htr]
    rcases hF with rfl | rfl
    · exact PlaneMotion.isTracks_claspMotion le_rfl
    · exact (PlaneMotion.isTracks_claspMotion (m := 2) le_rfl).reverse.congr fun q hq =>
        (PlaneMotion.tracks_symm _ (TrackGroup.toFun_one
          (PlaneMotion.isTracks_claspMotion le_rfl) hq)).symm
  have hclass : ∀ hS : slots 2 ⊆ rect 2,
      (F = claspMotion 0 → (TrackGroup.mk hFt : TrackGroup hS) =
          TrackGroup.mk (isTracks_brunnian (n := 0) le_rfl)) ∧
      (F = (claspMotion 0).symm → (TrackGroup.mk hFt : TrackGroup hS) =
          (TrackGroup.mk (isTracks_brunnian (n := 0) le_rfl))⁻¹) := fun hS => by
    constructor <;> rintro rfl
    · exact (TrackGroup.mk_eq_mk _ _).2 (.of_eq hFt fun q _ => congrFun htr q)
    · have hs : IsTracks (rect 2) (slots 2) (claspMotion 0).symm.tracks := htr ▸ hFt
      exact ((TrackGroup.mk_eq_mk hFt hs).2 (.of_eq hFt fun q _ => congrFun htr q)).trans
        (TrackGroup.mk_symm (PlaneMotion.isTracks_claspMotion (m := 2) le_rfl) hs)
  refine ⟨T, v, C, Z, F, hFt, hdeg, h, fun u hu => interior_subset (hZ hu), hin, hset, hw, ?_⟩
  cases b
  · exact (hclass _).2 hFb
  · exact (hclass _).1 hFb

end Clasper.ChordBundle

private theorem BrunnianMove.isSimpleCkMove_zero {a b : KnotType} (hab : BrunnianMove 0 a b) :
    IsSimpleCkMove 1 a b ∧ IsSimpleCkMove 1 b a := by
  constructor
  · obtain ⟨T, v, C, G, F, hy, hdeg, h, hC, hin, hset, hw, hclass⟩ :=
      Clasper.ChordBundle.exists_toSlots_class false
    obtain ⟨-, hforth⟩ := h.isSimpleCkMove_of_brunnianMove hw G hC hin hset hy
      (hS := PlaneMotion.slots_subset) hab
    exact hdeg ▸ hforth (hclass ▸ IsConj.refl _)
  · obtain ⟨T, v, C, G, F, hy, hdeg, h, hC, hin, hset, hw, hclass⟩ :=
      Clasper.ChordBundle.exists_toSlots_class true
    obtain ⟨hback, -⟩ := h.isSimpleCkMove_of_brunnianMove hw G hC hin hset hy
      (hS := PlaneMotion.slots_subset) hab
    exact hdeg ▸ hback (hclass ▸ IsConj.refl _)

/-- A move `Mₖ` is made by surgery along a simple tree of degree `k + 1`, in both directions. -/
theorem BrunnianMove.isSimpleCkMove {k : ℕ} {a b : KnotType} (hab : BrunnianMove k a b) :
    IsSimpleCkMove (k + 1) a b ∧ IsSimpleCkMove (k + 1) b a := by
  rcases k with _ | n
  · exact hab.isSimpleCkMove_zero
  obtain ⟨s, hs⟩ := PlaneMotion.isConj_stageMotion (n + 1)
  obtain ⟨K, hK, -, -⟩ := hab.exists_insert
  have key : ∀ pos, (pos = s → IsSimpleCkMove (n + 1 + 1) a b) ∧
      (pos ≠ s → IsSimpleCkMove (n + 1 + 1) b a) := fun pos => by
    obtain ⟨T, v, f, C, h⟩ := Clasper.exists_isStage pos n hK
    obtain ⟨h₁, h₂⟩ := h.isSimpleCkMove hab
    rw [h.degree] at h₁ h₂
    constructor <;> intro e <;> have hc := hs pos
    · exact h₁ (by rwa [if_pos e] at hc)
    · exact h₂ (by rwa [if_neg e] at hc)
  exact ⟨(key s).1 rfl, (key (!s)).2 (by simp)⟩

/-- A chain of moves `Mₖ` and their inverses is a chain of simple `C_(k+1)`-moves. -/
theorem reflTransGen_isSimpleCkMove_of_eqvGen {k : ℕ} {a b : KnotType}
    (h : Relation.EqvGen (BrunnianMove k) a b) :
    Relation.ReflTransGen (IsSimpleCkMove (k + 1)) a b ∧
      Relation.ReflTransGen (IsSimpleCkMove (k + 1)) b a := by
  induction h with
  | rel _ _ h => exact ⟨.single h.isSimpleCkMove.1, .single h.isSimpleCkMove.2⟩
  | refl _ => exact ⟨.refl, .refl⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩

end Canon
