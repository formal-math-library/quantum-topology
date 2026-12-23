/-
Exchanges of circles of the second handlebody whose ends determine the cobordism.
-/
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.NullExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.OneTorsionClass
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.CommonWindings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.TorsionSurgeries

/-!
# Pure exchanges

Some circles of the second handlebody of a pair are exchanged for dual ones.  The `Spin^c` structure
of the cobordism is determined by its restrictions to the two closed manifolds when a combination of
the exchanged circles is homologous to circles of the other two handlebodies as soon as a multiple
of it is.  This is so when the exchanged circles are null-homologous, and when they are linearly
independent in the homology of the second manifold.

## Main definitions

* `RefinedNotions.IsPureExchange`: the exchanges.
* `RefinedNotions.IsFreeExchange`: exchanges of linearly independent circles.

## Main results

* `RefinedNotions.IsNullExchange.isPureExchange`, `RefinedNotions.IsFreeExchange.isPureExchange`: both
  kinds are pure.
* `RefinedNotions.IsNullExchange.isPureExchange_trans`: one after the other.
-/

open Set Canon Bruschlinsky FloerAnalysis.BDC FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold

namespace RefinedNotions

variable {F F' : BasedSurface}

/-- A winding dies in a handlebody when a multiple does. -/
theorem isPureIn_windings {V : Body F}
    (hV : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), V.IsCompleteSystem a) :
    IsPureIn V.windings := by
  obtain ⟨g, a, ha⟩ := hV
  obtain ⟨S, _, _, _, w, d, hS, hd⟩ := BasedSurface.exists_reading ha.isOfType
  have := hS.compactSpace
  choose c hc hcr using fun i => Sutured.Slides.exists_circle_of_curve d (a i)
  have h : V.IsReadBy d c := ⟨a, ha, fun i => (hcr i).symm⟩
  refine fun L n hn hL => ?_
  have h₁ := h.mem_windingSpan_iff.1 (mem_windingSpan_of_smul hS (h.isAttachingFamily hd hc) hn
    (L := L ∘ₗ pullback (d.symm.toHomeomorph : C(F, S))) (h.comp_pullback_mem hL))
  convert h₁ using 1
  exact LinearMap.ext fun u => congrArg L ((pullbackEquiv d.toHomeomorph).symm_apply_apply u).symm

/-- The pairs have the same first handlebody, and some circles of a complete system of the second
handlebody are exchanged for dual ones.  A winding that dies in the second handlebody of the first
pair comes from the other two handlebodies when a multiple does. -/
structure IsPureExchange (P Q : BodyPair F) : Prop extends IsUpperExchange P Q where
  isPureIn : IsPureIn ((P.lower.windings ⊔ Q.upper.windings).submoduleOf P.upper.windings)

/-- The pairs have the same first handlebody, and some circles of a complete system of the second
handlebody are exchanged for dual ones.  A winding that dies in the second handlebody of the first
pair and comes from the other two handlebodies dies in both second ones. -/
structure IsFreeExchange (P Q : BodyPair F) : Prop extends IsUpperExchange P Q where
  inf_windings_le : P.upper.windings ⊓ (P.lower.windings ⊔ Q.upper.windings) ≤ Q.upper.windings

/-- **Null-homologous exchanges** are pure. -/
theorem IsNullExchange.isPureExchange {P Q : BodyPair F} (h : IsNullExchange P Q) :
    IsPureExchange P Q where
  toIsUpperExchange := h.toIsUpperExchange
  isPureIn L _ _ _ := h.windings_le.trans (sup_le_sup_left inf_le_right _) L.2

/-- **A null-homologous exchange before one of linearly independent circles** is pure. -/
theorem IsNullExchange.isPureExchange_trans {P Q R : BodyPair F} (h : IsNullExchange P Q)
    (h' : IsFreeExchange Q R) (h'' : IsUpperExchange P R) : IsPureExchange P R where
  toIsUpperExchange := h''
  isPureIn := by
    rintro ⟨L, hL⟩ n hn hL'
    obtain ⟨A, hA, U, hU, rfl⟩ := Submodule.mem_sup.1 (h.windings_le hL)
    refine Submodule.add_mem_sup hA (isPureIn_windings R.exists_upper U n hn
      (h'.inf_windings_le ⟨zsmul_mem hU.2 n, ?_⟩))
    rw [h.lower_eq]
    have h₁ : n • (A + U) ∈ P.lower.windings ⊔ R.upper.windings := hL'
    rw [smul_add] at h₁
    exact (add_mem_cancel_left (Submodule.mem_sup_left (zsmul_mem hA n))).1 h₁

namespace IsFreeExchange

/-- **Exchanges of linearly independent circles** are pure. -/
theorem isPureExchange {P Q : BodyPair F} (h : IsFreeExchange P Q) : IsPureExchange P Q where
  toIsUpperExchange := h.toIsUpperExchange
  isPureIn L n hn hL := Submodule.mem_sup_right (isPureIn_windings Q.exists_upper _ n hn
    (h.inf_windings_le ⟨zsmul_mem L.2 n, hL⟩))

/-- Diffeomorphisms carry exchanges of linearly independent circles along. -/
theorem move (g : Diffeo F F') {P Q : BodyPair F} (h : IsFreeExchange P Q) :
    IsFreeExchange (BodyPair.move g P) (BodyPair.move g Q) where
  toIsUpperExchange := h.toIsUpperExchange.move g
  inf_windings_le := by
    rintro L ⟨hL, hL'⟩
    obtain ⟨L₀, h₀, rfl⟩ := Body.mem_windings_map.1 hL
    obtain ⟨_, hA', _, hB', e⟩ := Submodule.mem_sup.1 hL'
    obtain ⟨A, hA, rfl⟩ := Body.mem_windings_map.1 hA'
    obtain ⟨B, hB, rfl⟩ := Body.mem_windings_map.1 hB'
    rw [← LinearMap.add_comp, LinearMap.cancel_right g.pullback_surjective] at e
    exact Body.mem_windings_map.2
      ⟨L₀, h.inf_windings_le ⟨h₀, e ▸ Submodule.add_mem_sup hA hB⟩, rfl⟩

/-- Exchanges of linearly independent circles of the second handlebody with one more handle. -/
theorem bend (K : Cut F) (e : K.Dual) {P Q : BodyPair K.base} (h : IsFreeExchange P Q) :
    IsFreeExchange (BodyPair.bend K e P) (BodyPair.bend K e Q) where
  toIsUpperExchange := h.toIsUpperExchange.bend K e
  inf_windings_le := by
    rintro L ⟨hL, hL'⟩
    obtain ⟨L₀, h₀, L₁, h₁, m, rfl⟩ := Cut.mem_windings_addDual.1 hL
    obtain ⟨A, hA, B, hB, e₁⟩ := Submodule.mem_sup.1 hL'
    obtain ⟨A₀, hA₀, hA⟩ := Cut.mem_windings_addCut.1 hA
    obtain ⟨B₀, hB₀, B₁, hB₁, m', rfl⟩ := Cut.mem_windings_addDual.1 hB
    have hB' := hA.add (hB₁.mono subset_union_left)
    have h₁' := h₁.mono (A := K.curve.range) subset_union_left
    have e₂ : L₁ = A + B₁ + (m' - m) • degree (curveMap e.curve) := by
      rw [sub_smul, ← add_sub_assoc, add_assoc, e₁, add_sub_cancel_right]
    have e₃ : m' - m = 0 := hB'.dual_eq_zero (e₂ ▸ h₁')
    rw [e₃, zero_smul, add_zero] at e₂
    obtain rfl := h₁'.unique (e₂ ▸ hB') subset_rfl subset_rfl
    exact Cut.mem_windings_addDual.2
      ⟨_, h.inf_windings_le ⟨h₀, Submodule.add_mem_sup hA₀ hB₀⟩, L₁, h₁, m, rfl⟩

end IsFreeExchange

end RefinedNotions
