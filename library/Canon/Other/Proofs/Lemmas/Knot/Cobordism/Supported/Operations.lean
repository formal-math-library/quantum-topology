import Canon.Other.Proofs.Knot.Cobordism.Category
import Canon.Other.Proofs.Lemmas.Knot.PlaneMove.ArcSlots
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Agrees
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.ProductFrames

/-!
# Products, stacks and smaller discs of cobordisms over a disc

Products of links that agree over a disc agree over it, and stacks of cobordisms that agree over
a disc agree over it. A stack of cobordisms supported over a disc is supported there, and so is,
over a second disc, a cobordism that agrees over the first with one supported over the second.

## Main results

* `Canon.LinkCobordism.agreesOver_product`, `Canon.LinkCobordism.AgreesOver.stack`;
* `Canon.LinkCobordism.IsSupportedOver.stack`, `Canon.LinkCobordism.IsSupportedOver.of_agreesOver`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.LinkCobordism

variable {c : ℝ × ℝ} {r : ℝ}

/-- Products of links that agree over a disc agree over it. -/
theorem agreesOver_product {L M : Link} (h : L.AgreesOn M (roundDisc c r)) :
    (product L).AgreesOver (product M) c r := by
  exact ⟨fun p hp => and_congr_left fun _ => (h.mem_iff p.1 hp).symm, fun p u v hp =>
    ((h.mono fun _ hx => le_of_lt (α := ℝ) hx).isPositive_iff
      (isOpen_openRoundDisc c r) hp u v).symm⟩

/-- Stacks of cobordisms that agree over a disc agree over it. -/
theorem AgreesOver.stack {L₀ L₁ L₂ M₀ M₁ M₂ : Link} {S : CollaredCobordism L₀ L₁}
    {S' : CollaredCobordism L₁ L₂} {T : CollaredCobordism M₀ M₁} {T' : CollaredCobordism M₁ M₂}
    (h : S.toLinkCobordism.AgreesOver T.toLinkCobordism c r)
    (h' : S'.toLinkCobordism.AgreesOver T'.toLinkCobordism c r) :
    (S.stack S').toLinkCobordism.AgreesOver (T.stack T').toLinkCobordism c r := by
  refine ⟨fun p hp => ?_, fun p u v hp => ?_⟩
  · show p ∈ stackCarrier S.toLinkCobordism S'.toLinkCobordism ↔
      p ∈ stackCarrier T.toLinkCobordism T'.toLinkCobordism
    rw [mem_stackCarrier, mem_stackCarrier]
    exact or_congr (h.mem_iff _ hp) (h'.mem_iff _ hp)
  · show stackPositive S.toLinkCobordism S'.toLinkCobordism p u v ↔
      stackPositive T.toLinkCobordism T'.toLinkCobordism p u v
    exact or_congr (h.isPositiveFrame_iff _ _ _ hp) (h'.isPositiveFrame_iff _ _ _ hp)

/-- A stack of cobordisms supported over a disc is supported over it. -/
theorem IsSupportedOver.stack {L₀ L₁ L₂ : Link} {S : CollaredCobordism L₀ L₁}
    {S' : CollaredCobordism L₁ L₂} (hS : S.IsSupportedOver c r) (hS' : S'.IsSupportedOver c r) :
    (S.stack S').IsSupportedOver c r := by
  obtain ⟨a, ⟨ha₀, ha⟩, hC⟩ := hS
  obtain ⟨a', ⟨ha₀', ha'⟩, hC'⟩ := hS'
  refine ⟨max a a', ⟨lt_max_of_lt_left ha₀, max_lt ha ha'⟩, fun p hp => ?_⟩
  have hsub : ∀ {s : ℝ}, 0 ≤ s → s ≤ max a a' → shadowPoint p ∉ openRoundDisc c s :=
    fun {s} hs hle hmem => hp (lt_of_lt_of_le hmem (pow_le_pow_left₀ hs hle 2))
  have h₁ := hsub ha₀.le (le_max_left _ _)
  have h₂ := hsub ha₀'.le (le_max_right _ _)
  have hY : p.1 ∈ L₁.image ↔ p.1 ∈ L₀.image := by
    rw [← S.slice_one.1, mem_ofPred_eq, hC (p.1, 1) h₁]
    simp
  show p ∈ stackCarrier S.toLinkCobordism S'.toLinkCobordism ↔ _
  rw [mem_stackCarrier, rescale_apply, rescale_apply, hC (p.1, 2 * p.2 - 0) h₁,
    hC' (p.1, 2 * p.2 - 1) h₂]
  simp only [mem_Icc, hY, ← or_and_right]
  refine and_congr_left fun _ => ⟨?_, fun h => ?_⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> constructor <;> linarith
  · rcases le_total p.2 (1 / 2) with h' | h'
    exacts [.inl ⟨by linarith [h.1], by linarith⟩, .inr ⟨by linarith, by linarith [h.2]⟩]

/-- A cobordism supported over a disc and agreeing over it with one supported over a second disc
is supported over the second. -/
theorem IsSupportedOver.of_agreesOver {L₀ L₁ M₀ M₁ : Link} {S : LinkCobordism L₀ L₁}
    {T : LinkCobordism M₀ M₁} {c' : ℝ × ℝ} {r' : ℝ} (hT : T.IsSupportedOver c r)
    (hS : S.IsSupportedOver c' r') (h : S.AgreesOver T c' r') : S.IsSupportedOver c r := by
  obtain ⟨a, ha, hT'⟩ := hT
  obtain ⟨a', ha', hS'⟩ := hS
  refine ⟨a, ha, fun p hp => ?_⟩
  by_cases hp' : shadowPoint p ∈ roundDisc c' r'
  · rw [h.mem_iff p hp', hT' p hp]
    refine and_congr_right fun _ => ?_
    rw [← T.slice_zero.1, ← S.slice_zero.1]
    exact (h.mem_iff (p.1, 0) hp').symm
  · refine hS' p fun hmem => hp' ?_
    exact le_of_lt (α := ℝ) (lt_of_lt_of_le hmem (pow_le_pow_left₀ ha'.1.le ha'.2.le 2))

end Canon.LinkCobordism

end
