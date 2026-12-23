import Canon.Other.Proofs.Knot.Link.Sublink
import Canon.Other.Proofs.Knot.Diagram.PicturePiece
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Family

/-!
# The components of a link that reach a disc

The picture of a link over a disc is that of the components with a point over it: a sublink that
keeps all of these has the same numbered rim and the same tangle code there. The same components
of a moving link form a moving link.

## Main definitions

* `Canon.CurveFamily.restrict`: some components of a moving link.

## Main results

* `Canon.Link.IsRimList.sublink`, `Canon.Link.IsTangleIn.sublink`.
-/

noncomputable section

open Set

namespace Canon

namespace Link

variable {L : Link} {C : Finset (Fin L.numComponents)}

theorem exists_orderEmbOfFin_eq {i : Fin L.numComponents} (hi : i ∈ C) :
    ∃ k, C.orderEmbOfFin rfl k = i :=
  (C.range_orderEmbOfFin rfl).symm.subset (Finset.mem_coe.2 hi)

theorem IsGeneric.sublink (hL : L.IsGeneric) : (L.sublink C).IsGeneric where
  immersed _ := hL.immersed _
  double p q r hp hq hr h₁ h₂ :=
    have hinj : Function.Injective (Prod.map (C.orderEmbOfFin rfl) id :
        Fin C.card × ℝ → Fin L.numComponents × ℝ) :=
      (C.orderEmbOfFin rfl).injective.prodMap Function.injective_id
    (hL.double (Prod.map (C.orderEmbOfFin rfl) id p) (Prod.map _ id q) (Prod.map _ id r)
      hp hq hr h₁ h₂).imp (fun h => hinj h) (Or.imp (fun h => hinj h) fun h => hinj h)
  transverse p q hp hq hne h :=
    hL.transverse (C.orderEmbOfFin rfl p.1, p.2) (C.orderEmbOfFin rfl q.1, q.2) hp hq
      (fun e => hne (Prod.ext ((C.orderEmbOfFin rfl).injective (congrArg Prod.fst e))
        (congrArg Prod.snd e :))) h

variable {c : ℝ × ℝ} {r : ℝ} (hC : ∀ i s, L.shadow i s ∈ roundDisc c r → i ∈ C)

include hC

theorem IsRimList.sublink {k : ℕ} {e : Fin k → PictureEnd} (he : L.IsRimList c r e) :
    (L.sublink C).IsRimList c r e := by
  refine ⟨fun j => ?_, fun i s => he.2.1 (C.orderEmbOfFin rfl i) s, he.2.2⟩
  obtain ⟨i, s, hs, hne, hflag⟩ := he.1 j
  obtain ⟨θ, -, -, hθ⟩ := he.2.2
  have hsh : L.shadow i s = (c.1 + r * Real.cos (θ j), c.2 + r * Real.sin (θ j)) := by
    rw [← hθ j, ← hs]
    rfl
  have hon : L.shadow i s ∈ roundDisc c r := by
    show _ ≤ r ^ 2
    rw [hsh]
    nlinarith [Real.cos_sq_add_sin_sq (θ j)]
  obtain ⟨k, rfl⟩ := exists_orderEmbOfFin_eq (hC i s hon)
  exact ⟨k, s, hs, hne, hflag⟩

theorem IsTangleIn.sublink {m : ℕ} {T : VirtualTangleDiagram m}
    {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
    {rim : Fin m → PictureEnd} {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (h : L.IsTangleIn c r T point ends rim circle) :
    (L.sublink C).IsTangleIn c r T point ends rim circle := by
  refine ⟨?_, h.isPositive_eq, h.isInward_eq⟩
  have hp := h.isPiece
  have hin : ∀ {U : Set (ℝ × ℝ)} {i s}, U ⊆ openRoundDisc c r → L.shadow i s ∈ U → i ∈ C :=
    fun hU hs => hC _ _ (show _ ≤ r ^ 2 from le_of_lt (hU hs))
  refine ⟨hp.proper, fun x => ?_, hp.isRimList.sublink hC,
    fun i j s t hs hst => hp.simple (C.orderEmbOfFin rfl i) (C.orderEmbOfFin rfl j) s t hs hst,
    hp.arc_arc, hp.arc_flag, fun x hx => ?_, hp.circle_injective, ?_⟩
  · obtain ⟨hk, ⟨i, s⟩, ⟨i', s'⟩, positive, hu, hw, hz, hcr, hpos, honly, hlist⟩ :=
      (show L.IsSlotList (point x) (ends x) from hp.isHoleList x)
    have hP := hp.proper.subset x (mem_singleton (point x))
    obtain ⟨k, rfl⟩ := exists_orderEmbOfFin_eq (hin subset_rfl (i := i) (s := s)
      (show L.shadow i s ∈ _ from (show L.shadow i s = point x from hu) ▸ hP))
    obtain ⟨k', rfl⟩ := exists_orderEmbOfFin_eq (hin subset_rfl (i := i') (s := s')
      (show L.shadow i' s' ∈ _ from (show L.shadow i' s' = point x from hw) ▸ hP))
    exact ⟨hk, (k, s), (k', s'), positive, hu, hw, hz, hcr, hpos,
      fun m t hm => honly (C.orderEmbOfFin rfl m) t hm, hlist⟩
  · obtain ⟨i, s, δ, hδ, hs, he, hs', he', hall⟩ := hp.runsThrough x hx
    obtain ⟨k, rfl⟩ := exists_orderEmbOfFin_eq (hin Set.sdiff_subset
      (hall (s + δ / 2) ⟨by linarith, by linarith⟩))
    exact ⟨k, s, δ, hδ, hs, he, hs', he', hall⟩
  · rw [hp.range_circle]
    ext X
    constructor
    · rintro ⟨i, rfl, hi⟩
      obtain ⟨k, rfl⟩ := exists_orderEmbOfFin_eq (hin Set.sdiff_subset (hi 0))
      exact ⟨k, rfl, hi⟩
    · rintro ⟨k, rfl, hk⟩
      exact ⟨_, rfl, hk⟩

end Link

namespace CurveFamily

/-- The moving link of the components in `C`, numbered in increasing order. -/
def restrict (F : CurveFamily) (C : Finset (Fin F.numComponents)) : CurveFamily where
  numComponents := C.card
  plane i := F.plane (C.orderEmbOfFin rfl i)
  height i := F.height (C.orderEmbOfFin rfl i)
  contDiff_plane _ := F.contDiff_plane _
  contDiff_height _ := F.contDiff_height _
  periodic_plane _ := F.periodic_plane _
  periodic_height _ := F.periodic_height _
  injective τ hτ _ _ s t hp hz :=
    ⟨(C.orderEmbOfFin rfl).injective (F.injective τ hτ _ _ s t hp hz).1,
      (F.injective τ hτ _ _ s t hp hz).2⟩
  immersed τ hτ _ := F.immersed τ hτ _

/-- The links of some components are sublinks. -/
theorem restrict_link (F : CurveFamily) (C : Finset (Fin F.numComponents)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : (F.restrict C).link hτ = (F.link hτ).sublink C :=
  rfl

end CurveFamily

end Canon

end
