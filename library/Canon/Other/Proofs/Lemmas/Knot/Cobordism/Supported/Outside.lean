import Canon.Other.Proofs.Knot.Cobordism.Supported
import Canon.Other.Proofs.Lemmas.Knot.PlaneMove.ArcSlots
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Collar
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SurfaceAgreement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Agrees

/-!
# Supported cobordisms outside their disc

A cobordism supported over a disc is, outside a smaller disc, the product of its first link, its
orientation included. So its two links agree there, and it is determined by its part over the
disc.

## Main results

* `LinkCobordism.IsSupportedOver.exists_agreeOff`: the product outside a smaller disc;
* `LinkCobordism.IsSupportedOver.agreesOn`: the two links agree there;
* `LinkCobordism.IsSupportedOver.eq_of_agreesOver`: the part over the disc determines the rest;
* `LinkCobordism.IsSupportedOver.of_subset`: support passes to discs that hold the disc.
-/

noncomputable section

open Set

namespace Canon

/-- Concentric open discs grow with the radius. -/
theorem openRoundDisc_mono (c : ℝ × ℝ) {a r : ℝ} (ha : 0 ≤ a) (h : a ≤ r) :
    openRoundDisc c a ⊆ openRoundDisc c r :=
  fun _ hx => lt_of_lt_of_le (show _ < a ^ 2 from hx) (pow_le_pow_left₀ ha h 2)

/-- A closed disc lies in each larger concentric open one. -/
theorem roundDisc_subset_openRoundDisc_of_lt (c : ℝ × ℝ) {a r : ℝ} (ha : 0 ≤ a) (h : a < r) :
    roundDisc c a ⊆ openRoundDisc c r :=
  fun _ hx => lt_of_le_of_lt (show _ ≤ a ^ 2 from hx) (pow_lt_pow_left₀ h ha two_ne_zero)

/-- A closed disc inside an open one lies inside a smaller concentric open one. -/
theorem exists_subset_openRoundDisc {c c' : ℝ × ℝ} {r r' : ℝ} (hr' : 0 < r')
    (hsub : roundDisc c r ⊆ openRoundDisc c' r') :
    ∃ a ∈ Ioo 0 r', roundDisc c r ⊆ openRoundDisc c' a := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_roundDisc c r).exists_isMaxOn
    ⟨c, show (c.1 - c.1) ^ 2 + (c.2 - c.2) ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg r]⟩
    ((by fun_prop : Continuous fun x : ℝ × ℝ =>
      (x.1 - c'.1) ^ 2 + (x.2 - c'.2) ^ 2).continuousOn)
  have hlt : (x.1 - c'.1) ^ 2 + (x.2 - c'.2) ^ 2 < r' ^ 2 := hsub hx
  set b := (x.1 - c'.1) ^ 2 + (x.2 - c'.2) ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  refine ⟨√((b + r' ^ 2) / 2), ⟨by positivity, (Real.sqrt_lt' hr').2 (by linarith)⟩,
    fun y hy => ?_⟩
  show _ < √((b + r' ^ 2) / 2) ^ 2
  rw [Real.sq_sqrt (by positivity)]
  exact (hmax hy).trans_lt (by linarith)

namespace LinkCobordism

variable {L₀ L₁ X Y : Link} {S S' : LinkCobordism X Y} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ}
  {r : ℝ}

/-- Cobordisms with the same frames at a point both pass it or both miss it. -/
theorem mem_carrier_iff_of_frames {p : SpaceTime}
    (h : ∀ u v, S.IsPositiveFrame p u v ↔ T.IsPositiveFrame p u v) :
    p ∈ S.carrier ↔ p ∈ T.carrier := by
  simp [mem_carrier_iff_exists_frame, h]

theorem AgreesOver.symm (h : S.AgreesOver T c r) : T.AgreesOver S c r :=
  ⟨fun p hp => (h.mem_iff p hp).symm, fun p u v hp => (h.isPositiveFrame_iff p u v hp).symm⟩

/-- Slices of cobordisms with the same frames over a part of the plane agree over it. -/
theorem agreesOn_of_frames {t : ℝ} {Ω : Set (ℝ × ℝ)} {L M : Link}
    (h : ∀ p u v, p.2 = t → shadowPoint p ∈ Ω →
      (S.IsPositiveFrame p u v ↔ T.IsPositiveFrame p u v))
    (hL : S.IsSliceAt t L) (hM : T.IsSliceAt t M) : L.AgreesOn M Ω where
  mem_iff x hx := (Set.ext_iff.1 hM.1 x).symm.trans
    ((mem_carrier_iff_of_frames (p := (x, t)) fun u v => h (x, t) u v rfl hx).symm.trans
      (Set.ext_iff.1 hL.1 x))
  exists_pos_smul i s hs j u he := by
    obtain ⟨w, hw, hpos⟩ := hL.2 i s
    obtain ⟨w', hw', hpos'⟩ := hM.2 j u
    rw [he, ← h (L.curve i s, t) _ _ rfl hs] at hpos'
    exact S.exists_pos_smul_of_isPositiveFrame hpos' hpos hw' hw

/-- The slices at one time of cobordisms that agree over the disc agree over the open disc. -/
theorem AgreesOver.agreesOn_slice (h : S.AgreesOver T c r) {t : ℝ} {L M : Link}
    (hL : S.IsSliceAt t L) (hM : T.IsSliceAt t M) : L.AgreesOn M (openRoundDisc c r) :=
  agreesOn_of_frames (fun p u v _ hp => h.isPositiveFrame_iff p u v hp) hL hM

/-- Agreement outside a disc is agreement outside each larger one. -/
theorem AgreeOff.mono_radius {a : ℝ} {I : Set ℝ} (h : AgreeOff S T c a I) (ha : 0 ≤ a)
    (har : a ≤ r) : AgreeOff S T c r I :=
  fun p u v hI hp => h p u v hI fun hmem => hp (openRoundDisc_mono c ha har hmem)

/-- Outside a smaller disc a supported cobordism is the product of its first link, orientation
included. -/
theorem IsSupportedOver.exists_agreeOff (hT : T.IsSupportedOver c r) :
    ∃ a ∈ Ioo 0 r, AgreeOff T (product L₀) c a univ := by
  obtain ⟨r', ⟨hr', hlt⟩, hcar⟩ := hT
  refine ⟨(r' + r) / 2, ⟨by linarith, by linarith⟩, fun p u v _ hp => ?_⟩
  obtain ⟨x, t⟩ := p
  let W : Set SpaceTime := {q | shadowPoint q ∉ roundDisc c r'}
  have hW : IsOpen W := by
    refine (IsClosed.preimage ?_
      (isClosed_le (by fun_prop) continuous_const : IsClosed (roundDisc c r'))).isOpen_compl
    unfold shadowPoint
    fun_prop
  have hmem : T.carrier ∩ W = L₀.image ×ˢ Icc (0 : ℝ) 1 ∩ W :=
    Set.ext fun q => and_congr_left fun hq =>
      (hcar q fun h => hq (le_of_lt (α := ℝ) h)).trans and_comm
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · refine T.isPositiveFrame_iff_of_cylinder hW hmem isPreconnected_Icc (t₀ := 0)
      (fun τ hτ => ⟨fun h => hp ?_, hτ⟩) (left_mem_Icc.2 zero_le_one)
      (fun i s hs => hs ▸ T.slice_zero.2 i s) ht u v
    exact roundDisc_subset_openRoundDisc_of_lt c hr'.le (by linarith) h
  · exact ⟨fun h => absurd (T.mem_slab _ (mem_carrier_of_isPositiveFrame T h)) ht,
      fun h => absurd h.1.2 ht⟩

/-- The two links of a supported cobordism agree outside a smaller disc. -/
theorem IsSupportedOver.agreesOn (hT : T.IsSupportedOver c r) :
    ∃ a ∈ Ioo 0 r, L₀.AgreesOn L₁ (openRoundDisc c a)ᶜ := by
  obtain ⟨a, ha, h⟩ := hT.exists_agreeOff
  exact ⟨a, ha, agreesOn_of_frames (S := product L₀) (t := 1)
    (fun p u v _ hp => (h p u v trivial hp).symm)
    (isSliceAt_product L₀ (right_mem_Icc.2 zero_le_one)) T.slice_one⟩

/-- A cobordism supported over a disc is supported over each disc whose interior holds that
disc. -/
theorem IsSupportedOver.of_subset {c' : ℝ × ℝ} {r' : ℝ} (hT : T.IsSupportedOver c r)
    (hr' : 0 < r') (hsub : roundDisc c r ⊆ openRoundDisc c' r') : T.IsSupportedOver c' r' :=
  let ⟨_, ha, h⟩ := hT
  let ⟨a', ha', hsub'⟩ := exists_subset_openRoundDisc hr' hsub
  ⟨a', ha', fun p hp => h p fun hm =>
    hp (hsub' (le_of_lt (α := ℝ) (openRoundDisc_mono c ha.1.le ha.2.le hm)))⟩

/-- Supported cobordisms between the same links with the same part over the disc are equal. -/
theorem IsSupportedOver.eq_of_agreesOver (hS : S.IsSupportedOver c r)
    (hS' : S'.IsSupportedOver c r) (h : S.AgreesOver S' c r) : S = S' := by
  obtain ⟨a, ⟨ha₀, ha⟩, hout⟩ := hS.exists_agreeOff
  obtain ⟨a', ⟨ha₀', ha'⟩, hout'⟩ := hS'.exists_agreeOff
  have key : ∀ p u v, S.IsPositiveFrame p u v ↔ S'.IsPositiveFrame p u v := fun p u v => by
    by_cases hp : shadowPoint p ∈ openRoundDisc c r
    · exact h.isPositiveFrame_iff p u v hp
    · exact (hout.mono_radius ha₀.le ha.le p u v trivial hp).trans
        (hout'.mono_radius ha₀'.le ha'.le p u v trivial hp).symm
  exact LinkCobordism.ext (Set.ext fun p => mem_carrier_iff_of_frames (key p))
    (funext fun p => funext fun u => funext fun v => propext (key p u v))

end LinkCobordism

end Canon

end
