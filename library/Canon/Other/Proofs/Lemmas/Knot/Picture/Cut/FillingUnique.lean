import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FillPiece
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateRenumbering

/-!
# Fillings of a hole are unique up to numbering

Two tangle codes that fill one hole of a region with the same ends differ by a renumbering of
crossings and circles, crossings corresponding by their places.

## Main results

* `Link.IsFilling.exists_renumbering`.
-/

noncomputable section

open Set Function Sum

namespace Canon.Link

open UnorientedVirtualTangleDiagram (IsRenumbering)

variable {L : Link}

variable {m : ℕ} {H : PictureHole} {e : Fin m → PictureEnd} {T T' : VirtualTangleDiagram m}
  {point : Fin T.numCrossings → ℝ × ℝ} {point' : Fin T'.numCrossings → ℝ × ℝ}
  {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
  {ends' : Fin T'.numCrossings → Fin 4 → PictureEnd}
  {inner : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {inner' : Fin T'.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- A renumbering of the crossings that carries the pairing of one code to that of another. -/
private theorem isRenumbering_of_tangleArc (σ : Fin T.numCrossings ≃ Fin T'.numCrossings)
    (h : ∀ p, tangleArc T' (Sum.map (fun y => ⟨σ y.1, y.2⟩) id p) =
      Sum.map (fun y => ⟨σ y.1, y.2⟩) id (tangleArc T p)) :
    IsRenumbering (D := T.toUnorientedVirtualTangleDiagram)
      (D' := T'.toUnorientedVirtualTangleDiagram) σ := by
  intro x
  have hE : ∀ p, ArcCode.crossingPointEquiv T'.numCrossings m
      (Sum.map (fun y => ⟨σ y.1, y.2⟩) id p) =
        Sum.map (Prod.map σ id) id (ArcCode.crossingPointEquiv T.numCrossings m p) := by
    rintro (⟨a, b⟩ | o) <;> rfl
  obtain ⟨p, rfl⟩ := (ArcCode.crossingPointEquiv T.numCrossings m).surjective x
  have := congrArg (ArcCode.crossingPointEquiv T'.numCrossings m) (h p)
  simp only [tangleArc, hE, Equiv.apply_symm_apply] at this
  exact this.symm

/-- **Fillings of a hole are unique up to numbering.** -/
theorem IsFilling.exists_renumbering (h : L.IsFilling H e T point ends inner)
    (h' : L.IsFilling H e T' point' ends' inner') :
    ∃ (σ : Fin T.numCrossings ≃ Fin T'.numCrossings)
      (τ : Fin T.numFreeCircles ≃ Fin T'.numFreeCircles),
      (∀ x, point' (σ x) = point x) ∧ (∀ x, ends' (σ x) = ends x) ∧
        (∀ a, inner' (τ a) = inner a) ∧ (∀ x, T'.isPositive (σ x) = T.isPositive x) ∧
        IsRenumbering (D := T.toUnorientedVirtualTangleDiagram)
          (D' := T'.toUnorientedVirtualTangleDiagram) σ := by
  suffices ∃ (σ : Fin T.numCrossings ≃ Fin T'.numCrossings)
      (τ : Fin T.numFreeCircles ≃ Fin T'.numFreeCircles),
      (∀ x, point' (σ x) = point x) ∧ (∀ x, ends' (σ x) = ends x) ∧ (∀ a, inner' (τ a) = inner a) ∧
        ∀ p, tangleArc T' (Sum.map (fun y => ⟨σ y.1, y.2⟩) id p) =
          Sum.map (fun y => ⟨σ y.1, y.2⟩) id (tangleArc T p) by
    obtain ⟨σ, τ, hp, he, hc, harc⟩ := this
    exact ⟨σ, τ, hp, he, hc, fun x => by rw [h'.isPositive_eq, h.isPositive_eq, he],
      isRenumbering_of_tangleArc σ harc⟩
  rcases h.refines with ⟨c, r, rfl, hp⟩ | ⟨hk, h0⟩
  · rcases h'.refines with ⟨c', r', hH, hp'⟩ | ⟨hk', -⟩
    swap
    · exact absurd (hk'.hole_eq (Fin.cast hk'.eq_one.symm 0)) (by simp)
    obtain ⟨rfl, rfl⟩ : c = c' ∧ r = r' := by simpa using hH
    obtain ⟨σ, hpt, hends⟩ := exists_crossingEquiv hp hp'
    have hint : (show PictureRegion T'.numCrossings from ⟨c, r, fun y => .crossing (point'
        y)⟩).interior =
        (show PictureRegion T.numCrossings from ⟨c, r, fun x => .crossing (point x)⟩).interior := by
      refine Set.ext fun P => ?_
      simp only [mem_interior_iff, PictureHole.carrier, mem_singleton_iff]
      refine and_congr_right fun _ => ⟨fun h x e => h (σ x) (e.trans (hpt x).symm), fun h y e => ?_⟩
      obtain ⟨x, rfl⟩ := σ.surjective y
      exact h x (e.trans (hpt x))
    obtain ⟨τ, hτ⟩ := hp.exists_circleEquiv hp' hint
    refine ⟨σ, τ, hpt, fun x => (hends x).symm, hτ,
      fun p => hp.arc_congr hp' hint _ (fun q => ?_) p⟩
    rcases q with ⟨x, j⟩ | o
    · exact congrFun (hends x).symm j
    · rfl
  · rcases h'.refines with ⟨c', r', rfl, -⟩ | ⟨hk', h0'⟩
    · exact absurd (hk.hole_eq (Fin.cast hk.eq_one.symm 0)) (by simp)
    have hx : ∀ (x : Fin T.numCrossings) (y : Fin T'.numCrossings),
        point' y = point x ∧ ends' y = ends x := fun x y => by
      refine ⟨by simpa using (hk'.hole_eq y).trans (hk.hole_eq x).symm, funext fun j => ?_⟩
      rw [hk.end_eq x j, hk'.end_eq y j]
    let σ : Fin T.numCrossings ≃ Fin T'.numCrossings := finCongr (hk.eq_one.trans hk'.eq_one.symm)
    refine ⟨σ, finCongr (h0.trans h0'.symm), fun x => (hx x _).1, fun x => (hx x _).2,
      fun a => (Fin.cast h0 a).elim0, ?_⟩
    have hinv : ∀ (U : VirtualTangleDiagram m), Involutive (tangleArc U) := fun U p => by
      simp [tangleArc, U.edge_edge]
    rintro (⟨x, j⟩ | o)
    · refine (hk'.arc_eq (σ x) j).trans ?_
      rw [hk.arc_eq x j]
      rfl
    · set x : Fin T.numCrossings := Fin.cast hk.eq_one.symm 0
      obtain ⟨j, rfl⟩ : ∃ j, Fin.cast (hk.card_eq x) j = o :=
        ⟨Fin.cast (hk.card_eq x).symm o, rfl⟩
      rw [← hk.arc_eq x j, hinv T, Sum.map_inl, hk.arc_eq x j, Sum.map_inr, id,
        ← hk'.arc_eq (σ x) j, hinv T']

end Canon.Link

end
