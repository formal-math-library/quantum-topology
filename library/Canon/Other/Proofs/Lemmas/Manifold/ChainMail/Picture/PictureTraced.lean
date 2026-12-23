import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlocksTraced
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureCover
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.WordTraced

/-!
# The picture link projected

The projection of the picture link is immersed and every component has a double point, for each
piece reaches along its component the leg of a left side, which the meridian of its pair crosses.
So the chain-mail word is a diagram of the link.

## Main results

* `Canon.ChainMail.IsPictureLink.deriv_shadow_ne_zero`,
  `Canon.ChainMail.IsPictureLink.exists_isDoublePoint`;
* `Canon.ChainMail.IsPictureLink.isProjectionOf_word`.
-/

noncomputable section

namespace Canon.ChainMail

open Set Real SlicedTangle

attribute [local instance high] instBEqOfDecidableEq

universe v

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type} [DecidableEq V] [Fintype V]
  {T : OrientedSingularManifold V} {L : Link}

/-- A height at which a leg is the straight end of the arch of its pair. -/
def joiningHeight (x : T.Simplex 2 × Bool) (m : Fin 3) : ℝ :=
  archHeight (capRow T) - archRadius ((capRow T).idxOf x) (strandDisc m).1 * (5 / 4)

theorem joiningHeight_props (x : T.Simplex 2 × Bool) (m : Fin 3) :
    joiningHeight x m ∈ legInterval (blockRow T) (capRow T) x m ∧
      legStrand strandDisc (blockRow T) (capRow T) x m (joiningHeight x m) =
        archStrand strandDisc (capRow T) x m ((if (capRow T).idxOf x % 2 = 0 then -1 else 1) *
            (5 / 4)) := by
  obtain ⟨r0, r1⟩ := archRadius_mem ((capRow T).idxOf x) (abs_strandDisc_fst_le m)
  have h1 := (legHeight_one_mem (holeOf (blockRow T) x) (abs_strandDisc_fst_le m)).2
  have h25 := twentyFive_le_stepStart (capRow T).length
  have hge : stepStart (capRow T).length ≤ joiningHeight x m := by
    simp only [joiningHeight, archHeight]
    linarith
  have hlt : joiningHeight x m <
      archHeight (capRow T) - archRadius ((capRow T).idxOf x) (strandDisc m).1 := by
    simp only [joiningHeight]
    linarith
  refine ⟨⟨by linarith, hlt⟩, ?_⟩
  rw [legStrand_eq_archStrand isStrandPlacement_strandDisc (blockRow_perm_capRow T) x m hge hlt.le]
  congr 2
  rw [joiningHeight, sub_sub_cancel, mul_div_cancel_left₀ _ (by linarith)]

variable [Nontrivial V]

namespace IsPictureLink

variable (hL : IsPictureLink T L)
include hL

/-- **The projection is immersed.** -/
theorem deriv_shadow_ne_zero (i : Fin L.numComponents) (u : ℝ) : deriv (L.shadow i) u ≠ 0 := by
  have key : ∀ {d : Bool} {c : ℝ → E} {I : Set ℝ}, L.Follows d c I → ∀ {t : ℝ}, t ∈ I →
      L.curve i u = c t → ∀ {v : ℝ × ℝ}, HasDerivAt (fun s => groundPoint (c s)) v t → v ≠ 0 →
      deriv (L.shadow i) u ≠ 0 := by
    intro d c I h t ht e v hv hne h0
    obtain ⟨r, -, hr⟩ := h.exists_deriv_shadow ht hv
    have := hr i u e
    rw [h0, smul_zero] at this
    cases d
    · exact hne (neg_eq_zero.1 (by simpa using this))
    · exact hne (by simpa using this)
  rcases hL.pieces (mem_iUnion.2 ⟨i, u, rfl⟩) with
    ⟨x, m, h, hh, e⟩ | ⟨s, m, t, ht, e⟩ | ⟨s, θ, e⟩ | ⟨t, n, τ, hτ, e⟩
  · exact key (hL.follows_leg x m) hh e (hasDerivAt_groundPoint_legStrand x m h)
      fun h0 => one_ne_zero (congrArg Prod.snd h0)
  · refine key (hL.follows_arch s m) ht e
      (v := deriv (archShadow (archCentre ((capRow T).idxOf (s, true))) (archHeight (capRow T))
        (archRadius ((capRow T).idxOf (s, true)) (strandDisc m).1)) t) ?_
      (deriv_archShadow_ne_zero _ _ ?_ t)
    · simp only [groundPoint_archStrand]
      exact (hasDerivAt_archShadow _ _ _ _).differentiableAt.hasDerivAt
    · linarith [(archRadius_mem ((capRow T).idxOf (s, true)) (abs_strandDisc_fst_le m)).1]
  · refine key (hL.follows_meridian s) (mem_univ θ) e
      (v := deriv (meridianShadow (capRow T) ((capRow T).idxOf (s, true))) θ) ?_
      (deriv_meridianShadow_ne_zero _ _ θ)
    refine ((hasDerivAt_meridianShadow _ _ θ).differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (.of_forall fun a => ?_)
    rw [meridianShadow_eq]; rfl
  · set f := coreArc (isPositive T t) n with hf
    have hk : ∀ k : Fin 3, HasDerivAt (fun a => f a k) (deriv f τ k) τ := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt τ
        ((contDiff_coreArc _ n).differentiable (by simp) τ).hasDerivAt
    have hs := (contDiff_smoothAbs.differentiable (by simp) (f τ 0 + f τ 1)).hasDerivAt.comp τ
      ((hk 0).fun_add (hk 1))
    refine key (hL.follows_placedArc t n) hτ e (((((hk 0).fun_add (hk 1)).const_add
      (16 * (4 * (tetPlace T t : ℝ) + 3 / 2))).prodMk
        (((hk 1).fun_sub (hk 0)).fun_add (hs.const_mul 3))).congr_of_eventuallyEq
          (.of_forall fun a => ?_)) fun h0 => ?_
    · simp [groundPoint, placedArc, upturn, hf]
    · obtain ⟨ha, hb⟩ := Prod.mk_eq_zero.1 h0
      rw [ha, mul_zero, mul_zero, add_zero] at hb
      rcases coreArc_shadow_ne_zero (isPositive T t) n τ with hc | hc
      · exact hc (by rw [← hf]; linarith)
      · exact hc (by rw [← hf]; linarith)

/-- The meridian of a pair crosses the legs of its left side. -/
theorem not_isSimplePoint_ringedPoint (s : T.Simplex 2) (m : Fin 3) :
    ¬L.IsSimplePoint (ringedPoint strandDisc (blockRow T) (capRow T) (s, true)
        (crossingAngle strandDisc m) m) ∧
      ¬L.IsSimplePoint (pairMeridian (capRow T) ((capRow T).idxOf (s, true))
          (crossingAngle strandDisc m)) ∧
      meridianHeight (capRow T) (crossingAngle strandDisc m) ∈
        legInterval (blockRow T) (capRow T) (s, true) m := by
  set θ := crossingAngle strandDisc m
  obtain ⟨b0, b1⟩ := meridianHeight_mem (L' := capRow T) θ
  obtain ⟨r0, r1⟩ := archRadius_mem ((capRow T).idxOf (s, true)) (abs_strandDisc_fst_le m)
  have h1 := (legHeight_one_mem (holeOf (blockRow T) (s, true)) (abs_strandDisc_fst_le m)).2
  have h25 := twentyFive_le_stepStart (capRow T).length
  have hI : meridianHeight (capRow T) θ ∈ legInterval (blockRow T) (capRow T) (s, true) m :=
    ⟨by linarith, by simp only [archHeight]; linarith⟩
  have hp := (hL.follows_leg (s, true) m).mem_image hI
  have hq : meridianPath (capRow T) (s, true) (-θ) ∈ L.image :=
    (hL.follows_meridian s).mem_image (mem_univ (- -θ))
  obtain ⟨n₁, n₂⟩ := Canon.ChainMail.not_isSimplePoint_ringedPoint (m := m)
    isStrandPlacement_strandDisc (blockRow_perm_capRow T) (x := (s, true)) hp hq
  exact ⟨n₁, by simpa [meridianPath] using n₂, hI⟩

/-- **Every component has a double point.** -/
theorem exists_isDoublePoint (i : Fin L.numComponents) : ∃ u, L.IsDoublePoint (i, u) := by
  suffices ∃ q ∈ range (L.curve i), ¬L.IsSimplePoint q by
    obtain ⟨_, ⟨u, rfl⟩, hq⟩ := this
    refine ⟨u, by_contra fun hn => hq fun j w e hd => hn ?_⟩
    exact (Link.isDoublePoint_iff_of_curve_eq e).1 hd
  have left : ∀ s m, ∀ h ∈ legInterval (blockRow T) (capRow T) (s, true) m,
      legStrand strandDisc (blockRow T) (capRow T) (s, true) m h ∈ range (L.curve i) →
      ∃ q ∈ range (L.curve i), ¬L.IsSimplePoint q := fun s m h hh e =>
    ⟨_, (hL.follows_leg (s, true) m).mem_range isPreconnected_Ioo hh
      (hL.not_isSimplePoint_ringedPoint s m).2.2 e, (hL.not_isSimplePoint_ringedPoint s m).1⟩
  have arch : ∀ s m, ∀ t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2),
      archStrand strandDisc (capRow T) (s, true) m t ∈ range (L.curve i) →
      ∃ q ∈ range (L.curve i), ¬L.IsSimplePoint q := fun s m t ht e => by
    obtain ⟨hj, hje⟩ := joiningHeight_props (s, true) m
    rw [if_pos (idxOf_capRow s).1] at hje
    refine left s m _ hj ?_
    rw [hje]
    exact (hL.follows_arch s m).mem_range isPreconnected_Ioo ht
      ⟨by norm_num, by norm_num⟩ e
  have leg : ∀ x m, ∀ h ∈ legInterval (blockRow T) (capRow T) x m,
      legStrand strandDisc (blockRow T) (capRow T) x m h ∈ range (L.curve i) →
      ∃ q ∈ range (L.curve i), ¬L.IsSimplePoint q := by
    rintro ⟨s, _ | _⟩ m h hh e
    · obtain ⟨h2, h3⟩ := idxOf_capRow (T := T) s
      obtain ⟨hj, hje⟩ := joiningHeight_props (s, false) m
      have e' := archStrand_mirror isStrandPlacement_strandDisc h2 h3 m.rev
      rw [Fin.rev_rev] at e'
      rw [if_neg (by omega), one_mul, congrFun e'] at hje
      refine arch s m.rev (5 / 4) ⟨by norm_num, by norm_num⟩ ?_
      rw [← hje]
      exact (hL.follows_leg (s, false) m).mem_range isPreconnected_Ioo hh hj e
    · exact left s m h hh e
  rcases hL.pieces (q := L.curve i 0) (mem_iUnion.2 ⟨i, 0, rfl⟩) with
    ⟨x, m, h, hh, e⟩ | ⟨s, m, t, ht, e⟩ | ⟨s, θ, e⟩ | ⟨t, n, τ, hτ, e⟩
  · exact leg x m h hh ⟨0, e⟩
  · exact arch s m t ht ⟨0, e⟩
  · exact ⟨_, (hL.follows_meridian s).mem_range isPreconnected_univ (mem_univ θ)
      (mem_univ (crossingAngle strandDisc 0)) ⟨0, e⟩, (hL.not_isSimplePoint_ringedPoint s 0).2.1⟩
  · refine leg _ _ _ (legHeight_mem_legInterval t (blockArcEnds n).1.1 (blockArcEnds n).1.2
      (s := 9 / 8) (by norm_num) (by norm_num)) ?_
    have h := (hL.follows_placedArc t n).mem_range isPreconnected_Ioo hτ
      (t' := 7 / 32) ⟨by norm_num, by norm_num⟩ ⟨0, e⟩
    rw [placedArc_left t n (by norm_num) (by norm_num)] at h
    norm_num at h
    exact h

/-- **The chain-mail word is a diagram of the picture link.** -/
theorem isProjectionOf_word {κ : Type v} (ec : T.Simplex 1 → κ) (dc : T.Simplex 2 → κ) :
    (word (Coupon := NoCoupon κ) T ec dc).linkDiagram.IsProjectionOf L :=
  Canon.ChainMail.isProjectionOf_word ec dc hL.follows_leg
    (fun s m => (hL.follows_arch s m).mono fun t ht => by rwa [neg_div] at ht)
    hL.follows_meridian hL.exists_eq_legStrand_of_mid hL.exists_eq_of_high
    hL.deriv_shadow_ne_zero hL.exists_isDoublePoint
    (traced_blocks hL.follows_leg hL.follows_placedArc hL.placedArc_or_leg_of_low ec _)
    (fun q hq h hns => by
      obtain ⟨t, z, hz, e⟩ :=
        exists_mem_blockCrossings hL.placedArc_or_leg_of_low hq h.le hns
      exact ⟨z, List.mem_flatMap.2 ⟨t, by simp, hz⟩, e⟩)
    (blockCrossings_nodup (Finset.nodup_toList _))

end IsPictureLink

end Canon.ChainMail

end
