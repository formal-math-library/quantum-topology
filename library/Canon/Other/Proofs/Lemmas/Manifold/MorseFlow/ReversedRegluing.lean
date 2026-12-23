import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Regions
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Tame
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Reverse
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CollarGluing

/-!
# A manifold as its two lower parts glued back

A middle surface of a flow is, with the time reversed, one of the reversed flow. Gluing the lower
part of the flow to that of the reversed flow by the identity of the surface gives back the
manifold.

## Main definitions

* `HeegaardFlow.MiddleSurface.reverse m`: the middle surface of the reversed flow.

## Main results

* `HeegaardFlow.MiddleSurface.isCollar_collarLow`: the collar in the lower part is a collar;
* `HeegaardFlow.MiddleSurface.isGluedAlong_reverse`: the manifold is glued from the lower parts.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The collar with the time reversed. -/
def reverseCollar : m.surface.carrier × ℝ → M.carrier :=
  m.collar ∘ collarTurn (Diffeomorph.refl (𝓡 2) m.surface.carrier ∞)

/-- The middle surface of the reversed flow: the same surface, the time reversed. -/
def reverse : H.reverse.MiddleSurface where
  surface := m.surface
  collar := m.reverseCollar
  connectedSpace := m.connectedSpace
  isLocalDiffeomorph z :=
    ((collarTurn (Diffeomorph.refl (𝓡 2) m.surface.carrier ∞)).isLocalDiffeomorph z).comp (K := 𝓡 3)
      (P := M.carrier) (m.isLocalDiffeomorph _)
  injective := m.injective.comp
    (collarTurn (Diffeomorph.refl (𝓡 2) m.surface.carrier ∞)).injective
  range_eq := by
    change range (m.collar ∘ _) = (H.toLinearZeroFlow.reverse.lowGraph ∪
      H.toLinearZeroFlow.reverse.highGraph)ᶜ
    rw [LinearZeroFlow.lowGraph_reverse, LinearZeroFlow.highGraph_reverse, union_comm,
      range_comp]
    erw [(collarTurn (Diffeomorph.refl (𝓡 2) m.surface.carrier ∞)).toEquiv.range_eq_univ]
    rw [image_univ, m.range_eq]
  flow_collar p s t := by
    change H.flow (-t) (m.collar (p, -s)) = m.collar (p, -(t + s))
    rw [m.flow_collar, neg_add]
  preservesOrientation z := by
    have h : PreservesOrientationAt (m.surface.orientation.prod ManifoldOrientation.real)
        (-M.orientation) m.reverseCollar z := by
      refine PreservesOrientationAt.comp ?_ (preservesOrientationAt_collarTurn
        (fun x => isOrientationPreserving_id _ x) z)
        (m.isLocalDiffeomorph.mdifferentiable (by simp) _)
        ((collarTurn _).mdifferentiable (by simp) _)
      exact preservesOrientationAt_neg_neg_iff.2 (m.preservesOrientation _)
    exact h

/-- The reversed collar. -/
theorem reverse_collar (p : m.surface.carrier) (t : ℝ) :
    m.reverse.collar (p, t) = m.collar (p, -t) := rfl

/-- The collar of a middle surface is closed towards its positive end in the lower part. -/
theorem isCollar_collarLow : IsCollar m.collarLow := by
  refine ⟨m.isLocalDiffeomorph_collarLow, m.injective_collarLow, fun a => ?_⟩
  have hc : Continuous fun x : H.lowPart => H.flow (-a) x :=
    H.isFlow.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  have e : m.collarLow '' (univ ×ˢ Ici a) =
      (fun x : H.lowPart => H.flow (-a) x) ⁻¹' m.reverse.upperHalfᶜ := by
    ext x
    have hup : H.reverse.highGraph = H.lowGraph := H.toLinearZeroFlow.highGraph_reverse
    constructor
    · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ (hh | ⟨⟨p', t'⟩, ⟨-, ht'⟩, he⟩)
      · have hl : H.flow (-a) (m.collar (p, t)) ∈ H.lowGraph := hup ▸ hh
        rw [m.flow_collar] at hl
        exact (m.range_eq ▸ mem_range_self _ :
          m.collar (p, -a + t) ∈ (H.lowGraph ∪ H.highGraph)ᶜ) (.inl hl)
      · change m.collar (p', -t') = H.flow (-a) (m.collar (p, t)) at he
        rw [m.flow_collar] at he
        have h2 : -t' = -a + t := congrArg Prod.snd (m.injective he)
        rw [mem_Ici] at ht
        rw [mem_Ioi] at ht'
        linarith
    · intro hx
      have hl : (x : M.carrier) ∉ H.lowGraph := fun hl => hx (Or.inl
        (show H.flow (-a) x ∈ H.reverse.highGraph from
          hup.symm ▸ (H.flow_mem_lowGraph_iff (-a)).2 hl))
      obtain ⟨⟨p, t⟩, hz⟩ : (x : M.carrier) ∈ range m.collar := by
        rw [m.range_eq]; simp [hl, m.isTame.notMem_highGraph x]
      refine ⟨(p, t), ⟨mem_univ _, ?_⟩, Subtype.ext hz⟩
      rw [mem_Ici]
      by_contra ht
      refine hx (Or.inr ⟨(p, a - t), ⟨mem_univ _, ?_⟩, ?_⟩)
      · rw [mem_Ioi]; linarith [not_le.1 ht]
      · change m.collar (p, -(a - t)) = H.flow (-a) x
        rw [← hz, m.flow_collar, neg_sub, sub_eq_add_neg, add_comm]
  rw [e]
  exact m.reverse.isTame.isOpen_upperHalf.isClosed_compl.preimage hc

/-- A manifold is the lower part of a flow glued to that of the reversed flow by the identity of
the middle surface. -/
theorem isGluedAlong_reverse :
    IsGluedAlong M (M.orientation.restrict H.lowPart)
      (-(M.reverse.orientation.restrict H.reverse.lowPart))
      m.collarLow m.reverse.collarLow id := by
  have hlow : ∀ b : H.reverse.lowPart, (b.1 : M.carrier) ∉ H.lowGraph := fun b hb =>
    m.reverse.isTame.notMem_highGraph b
      (show (b.1 : M.carrier) ∈ H.toLinearZeroFlow.reverse.highGraph from
        H.toLinearZeroFlow.highGraph_reverse.symm ▸ hb)
  refine ⟨Subtype.val, fun b => b.1, ⟨H.lowPart.isLocalDiffeomorph_val,
    H.reverse.lowPart.isLocalDiffeomorph_val, Subtype.val_injective, fun _ _ h => Subtype.ext h,
    M.orientation.isOrientationPreserving_restrict H.lowPart, fun b => ?_, ?_, fun a b => ?_⟩⟩
  · have h := preservesOrientationAt_neg_neg_iff.2
      (M.reverse.orientation.isOrientationPreserving_restrict H.reverse.lowPart b)
    rw [show -M.reverse.orientation = M.orientation from neg_neg M.orientation] at h
    exact h
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ H.highGraph
    · refine Or.inr ⟨⟨y, ?_⟩, rfl⟩
      change y ∈ (H.reverse.lowPart : Set M.carrier)
      rw [m.reverse.isTame.coe_lowPart]
      change y ∉ H.toLinearZeroFlow.reverse.highGraph
      rw [LinearZeroFlow.highGraph_reverse]
      exact fun h => m.isTame.disjoint.le_bot ⟨h, hy⟩
    · exact Or.inl ⟨⟨y, (Set.ext_iff.1 m.isTame.coe_lowPart y).2 hy⟩, rfl⟩
  · refine ⟨fun he => ?_, ?_⟩
    · obtain ⟨⟨p, t⟩, hz⟩ : (a.1 : M.carrier) ∈ range m.collar := by
        rw [m.range_eq]
        rintro (h | h)
        · exact hlow b (he ▸ h)
        · exact m.isTame.notMem_highGraph a h
      refine ⟨p, -t, Subtype.ext ?_, Subtype.ext ?_⟩
      · change b.1 = m.collar (p, -(-t))
        rw [neg_neg, hz]; exact he.symm
      · change a.1 = m.collar (p, -(-t))
        rw [neg_neg, hz]
    · rintro ⟨p, t, rfl, rfl⟩
      rfl

end Canon.HeegaardFlow.MiddleSurface
