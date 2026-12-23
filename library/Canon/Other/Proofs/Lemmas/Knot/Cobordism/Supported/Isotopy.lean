import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Transplant

/-!
# Transplanting isotopies over a disc

An isotopy over a disc rests outside a smaller disc, so it carries a cobordism that agrees over
the disc with the first surface to the one that agrees there with the second.

## Main results

* `LinkCobordism.IsIsotopicOver.transplant`, `LinkCobordism.IsIsotopicOver.exists_transplant`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ M₀ M₁ : Link} {S S' : LinkCobordism L₀ L₁} {T T' : LinkCobordism M₀ M₁}
  {c : ℝ × ℝ} {r : ℝ}

/-- An isotopy over the disc is one of the cobordisms that agree there with its two surfaces. -/
theorem IsIsotopicOver.transplant (h : T.IsIsotopicOver T' c r) (hS : S.IsSupportedOver c r)
    (hS' : S'.IsSupportedOver c r) (hag : S.AgreesOver T c r) (hag' : S'.AgreesOver T' c r) :
    S.IsIsotopicOver S' c r := by
  obtain ⟨r', ⟨hr', hlt⟩, F, h₁, h₂, h₃, h₄, h₅, hfix, himg, hpos⟩ := h
  obtain ⟨a, ⟨ha₀, ha⟩, hout⟩ := hS.exists_agreeOff
  obtain ⟨a', ⟨ha₀', ha'⟩, hout'⟩ := hS'.exists_agreeOff
  have hsame : ∀ p u v, shadowPoint p ∉ openRoundDisc c r →
      (S.IsPositiveFrame p u v ↔ S'.IsPositiveFrame p u v) := fun p u v hp =>
    (hout.mono_radius ha₀.le ha.le p u v trivial hp).trans
      (hout'.mono_radius ha₀'.le ha'.le p u v trivial hp).symm
  have hfix' : ∀ p, shadowPoint p ∉ openRoundDisc c r → F 1 p = p := fun p hp =>
    hfix 1 p fun hmem => hp (openRoundDisc_mono c hr'.le hlt.le hmem)
  have hin : ∀ p, shadowPoint p ∈ openRoundDisc c r → shadowPoint (F 1 p) ∈ openRoundDisc c r := by
    intro p hp
    by_contra hn
    rw [(F 1).injective (hfix' _ hn)] at hn
    exact hn hp
  refine ⟨r', ⟨hr', hlt⟩, F, h₁, h₂, h₃, h₄, h₅, hfix, ?_, fun p u v hf => ?_⟩
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      by_cases hpO : shadowPoint p ∈ openRoundDisc c r
      · have hmem : F 1 p ∈ T'.carrier :=
          himg ▸ mem_image_of_mem _ ((hag.mem_iff p (le_of_lt (α := ℝ) hpO)).1 hp)
        exact (hag'.mem_iff _ (le_of_lt (α := ℝ) (hin p hpO))).2 hmem
      · rw [hfix' p hpO]
        exact (mem_carrier_iff_of_frames fun u v => hsame p u v hpO).1 hp
    · intro hq
      by_cases hqO : shadowPoint q ∈ openRoundDisc c r
      · obtain ⟨p, hp, rfl⟩ := himg.symm.subset ((hag'.mem_iff q (le_of_lt (α := ℝ) hqO)).1 hq)
        have hpO : shadowPoint p ∈ openRoundDisc c r := by
          by_contra hn
          rw [hfix' p hn] at hqO
          exact hn hqO
        exact ⟨p, (hag.mem_iff p (le_of_lt (α := ℝ) hpO)).2 hp, rfl⟩
      · exact ⟨q, (mem_carrier_iff_of_frames fun u v => hsame q u v hqO).2 hq, hfix' q hqO⟩
  · by_cases hpO : shadowPoint p ∈ openRoundDisc c r
    · exact (hag'.isPositiveFrame_iff _ _ _ (hin p hpO)).2
        (hpos p u v ((hag.isPositiveFrame_iff p u v hpO).1 hf))
    · have hW : IsOpen (shadowPoint ⁻¹' (roundDisc c r')ᶜ) :=
        isOpen_shadowPoint_preimage (isCompact_roundDisc c r').isClosed.isOpen_compl
      have hid : F 1 =ᶠ[𝓝 p] id := eventually_of_mem
        (hW.mem_nhds fun hmem => hpO (roundDisc_subset_openRoundDisc_of_lt c hr'.le hlt hmem))
        fun q hq => hfix 1 q fun hmem => hq (le_of_lt (α := ℝ) hmem)
      rw [hfix' p hpO, hid.fderiv_eq, fderiv_id]
      exact (hsame p u v hpO).1 hf

/-- An isotopy over the disc is transplanted into the outside of a cobordism that agrees over the
disc with its first surface. -/
theorem IsIsotopicOver.exists_transplant (h : T.IsIsotopicOver T' c r)
    (hT' : T'.IsSupportedOver c r) (hS : S.IsSupportedOver c r) (hag : S.AgreesOver T c r) :
    ∃ S' : LinkCobordism L₀ L₁, S'.IsSupportedOver c r ∧ S'.AgreesOver T' c r ∧
      S.IsIsotopicRelBoundary S' := by
  have h₀ := (hag.agreesOn_slice S.slice_zero T.slice_zero).symm
  have h₁ := (hag.agreesOn_slice S.slice_one T.slice_one).symm
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∈ roundDisc c r →
      (x ∈ L₀.image ↔ x ∈ M₀.image) := fun x hx => (Set.ext_iff.1 S.slice_zero.1 x).symm.trans
    ((hag.mem_iff (x, 0) hx).trans (Set.ext_iff.1 T.slice_zero.1 x))
  obtain ⟨a, ⟨ha, har⟩, hout⟩ := hS.agreesOn
  obtain ⟨S', ⟨hS', hag'⟩, -⟩ := hT'.existsUnique_transplant h₀ h₁ hmem
    (hout.mono (compl_subset_compl.2 (openRoundDisc_mono c ha.le har.le)))
  exact ⟨S', hS', hag', (h.transplant hS hS' hag hag').isIsotopicRelBoundary⟩

end Canon.LinkCobordism

end
