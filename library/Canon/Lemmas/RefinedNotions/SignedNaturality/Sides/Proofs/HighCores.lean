/-
Loops of steps of the complement of a lens are trivial off a high core.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Sides.Proofs.MovedComposites
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.CoreLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensExists
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Rolling

/-!
# High cores of the complement of a lens

The complement of a lens holds the part above the lens. A thin core of this part, with a way from
the basepoint over the edge of the lens, is the image of a core of the other side under a motion of
the complement of the lens to that of the lens of the other side. So loops of steps off it are
trivial.

## Main definitions

* `RefinedNotions.SignedNaturality.IsLensIn`: lenses whose edge and upper part are in a given set.

## Main results

* `RefinedNotions.SignedNaturality.isSimpleOff_core`: loops of steps off a core of a side;
* `RefinedNotions.SignedNaturality.IsLensIn.exists_isSimpleOff`: loops of steps off a high core.
-/

open CategoryTheory Set Filter Function Canon FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {R : SideReading S T} {U V : BasedSide X}

/-- **Loops of steps off a core of a side are trivial**, through whatever sides they lead. -/
theorem isSimpleOff_core (R : SideReading S T) (hT : T.TowersAgree) (hn : S.IsNatural)
    {f a k : X.carrier → ℝ} {Z : X.carrier → E3} (hf : IsMorseFunction (𝓡 3) f)
    (ha : IsSplitting f Z a) (hk : IsSplitting f Z k) (haw : a X.basepoint = 0)
    (hkw : k X.basepoint = 0) (hle : ∀ x, x ≠ X.basepoint → a x ≤ 0 → k x < 0)
    (hU : U.carrier = {x | k x < 0}) (P : BasedSide X → Prop) :
    S.IsSimpleOff P {x | a x ≤ 0} U := by
  refine isSimpleOff_of_isBendComposite hn (bendsCommute_of_bendsAgreeOff hn
    fun hf ha hh haw hhw hle hU => R.bendsAgreeOff hT hf ha hh haw hhw hle hU)
    (isClosed_le ha.cut.contMDiff.continuous continuous_const) haw.le
    (fun x hx => by_contra fun hne => (hle x hne hx.2).ne ?_)
    (R.bendsAgreeOff hT hf ha hk haw hkw hle hU) P
  exact frontier_lt_subset_eq hk.cut.contMDiff.continuous continuous_const (hU ▸ hx.1)

/-- Loops of steps are trivial off the preimage of a set when they are trivial off the set. -/
theorem isSimpleOff_preimage (hn : S.IsNatural) {d : BasedDiffeomorphism X X}
    (hd : d.IsIsotopicToId) (hV : d.toDiffeomorph '' U.carrier = V.carrier) {K : Set X.carrier}
    (h : S.IsSimpleOff (fun _ => True) K V) (P : BasedSide X → Prop) :
    S.IsSimpleOff P (d.toDiffeomorph ⁻¹' K) U := fun φ hφ => by
  obtain ⟨φ', h1, h2⟩ := exists_isCompositeOff_carry hn hd hV hV hφ
  rw [h φ' (h1.mono (fun _ _ => trivial) (image_preimage_eq K d.toDiffeomorph.surjective).ge),
    Iso.trans_refl] at h2
  rw [← Iso.trans_refl φ, ← Iso.self_symm_id (S.carry d hd hV), ← Iso.trans_assoc, h2]

/-- Above the collar, and over the part of the surface below the height `c`, everything is in the
set `N`. -/
structure IsLensIn (L : R.Lens U) (c : ℝ) (N : Set X.carrier) : Prop where
  pos : 0 < c
  mem_of_le : ∀ x, 1 / 4 ≤ L.time x → x ∈ N
  flow_mem : ∀ x, L.height x ≤ c → ∀ t ∈ Icc (-16 : ℝ) 16, L.flow t (R.incl U x) ∈ N

/-- **Loops of steps off a high core** of the complement of a lens are trivial. -/
theorem IsLensIn.exists_isSimpleOff {L : R.Lens U} {c : ℝ} {N : Set X.carrier}
    (h : IsLensIn L c N) (hT : T.TowersAgree) (hn : S.IsNatural) :
    ∃ K ⊆ N, X.basepoint ∈ K ∧ S.IsSimpleOff (fun _ => True) K L.side := by
  obtain ⟨L', σ, ho⟩ := L.exists_isOpposite
  -- a thin core of the other side
  set O : Set X.carrier := {x | 8 < L.time x} ∪
    (L.time ⁻¹' Ioo (-16) 16 ∩ (fun x => L.height (L.foot x)) ⁻¹' Iio c)
  have hO : IsOpen O := (isOpen_lt continuous_const L.contMDiff_time.continuous).union
    (((L.isLensHeight.isMorseFunction.1.continuous.comp_continuousOn L.continuousOn_foot).mono
      (preimage_mono Ioo_subset_Icc_self)).isOpen_inter_preimage
        (isOpen_Ioo.preimage L.contMDiff_time.continuous) isOpen_Iio)
  have hON : O ⊆ N := by
    rintro x (hx | ⟨hx, hxc⟩)
    · exact h.mem_of_le x (le_trans (by norm_num) (le_of_lt hx))
    · rw [← L.flow_foot (Ioo_subset_Icc_self hx)]
      exact h.flow_mem _ (le_of_lt hxc) _ (Ioo_subset_Icc_self hx)
  obtain ⟨a, ha, haO⟩ := L'.exists_isCore_subset hO
    (fun x hx => .inl (show 8 < L.time x by linarith [ho.time_eq x])) fun t ht => by
      have hI : -t ∈ Icc (-16 : ℝ) 16 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [ho.flow_eq, ← R.incl_point U]
      by_cases h8 : 8 < -t
      · exact .inl (by rwa [mem_ofPred_eq, L.time_flow hI])
      · refine .inr ⟨?_, ?_⟩
        · rw [mem_preimage, L.time_flow hI]
          constructor <;> linarith [ht.2]
        · rw [mem_preimage, L.foot_flow hI, L.isLensHeight.apply_point]
          exact h.pos
  -- loops off it are trivial at the complement of the other lens
  obtain ⟨g, Z, hg, hgs, hga⟩ := L'.exists_isOrdered_side
  have hw : L'.time X.basepoint = 0 := by rw [← R.incl_point (otherSide U), L'.time_incl]
  have hle : ∀ x, x ≠ X.basepoint → a x ≤ 0 → L'.time x < 0 := fun x hx h => ha.time_neg x h hx
  have hs := L'.isCollared.isOrdered
  obtain ⟨φ, hφ⟩ := exists_isCompositeOff_of_germ S hs hg ha.isSplitting ha.apply_basepoint hw hle
    (fun x => ha.eventuallyEq hga) L'.carrier_eq hgs
  have h1 := (isSimpleOff_core R hT hn hs.morse ha.isSplitting hs.splitting ha.apply_basepoint hw
    hle L'.carrier_eq _).of_composite hφ
  -- the core is moved back
  obtain ⟨r, hr, hrs, -, hr8, hrc⟩ := L.exists_roll L' ho.time_eq ho.flow_eq ho.fold_eq
    (fun x y h => by
      rw [ho.height_eq, (R.isSmoothEmbedding U).isEmbedding.injective ((ho.incl_eq y).trans h)])
    h.pos
  refine ⟨r.toDiffeomorph ⁻¹' {x | a x ≤ 0}, fun y hy => ?_, ?_,
    isSimpleOff_preimage hn hr hrs h1 _⟩
  · have hyO : r y ∈ O := haO _ hy
    by_cases h8 : 8 ≤ |L.time y|
    · exact hON (hr8 y h8 ▸ hyO)
    have h8' := abs_lt.1 (not_le.1 h8)
    have hyI : L.time y ∈ Icc (-16 : ℝ) 16 := ⟨by linarith [h8'.1], by linarith [h8'.2]⟩
    by_contra hyN
    have hc : c ≤ L.height (L.foot y) := le_of_not_ge fun hle =>
      hyN (L.flow_foot hyI ▸ h.flow_mem _ hle _ hyI)
    obtain ⟨t, ht, e⟩ := hrc _ hc _ hyI
    rw [L.flow_foot hyI] at e
    rcases hyO with h2 | ⟨-, h2⟩
    · have h3 := r.toDiffeomorph.injective (hr8 (r y) (h2.le.trans (le_abs_self _)))
      exact h8 (h3 ▸ h2.le.trans (le_abs_self _))
    · rw [mem_preimage, e, L.foot_flow ht] at h2
      exact hc.not_gt h2
  · exact (congrArg a r.map_basepoint).trans_le ha.apply_basepoint.le

end RefinedNotions.SignedNaturality

end
