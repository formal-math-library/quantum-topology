import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FillingUnique
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.TangleCut

/-!
# A kept hole

Two fillings of one hole are the same code up to a numbering given by places, so an arc diagram
that keeps a hole cuts any filling of the hole along any other.

## Main results

* `Link.IsKept.exists_cut`, `Link.RefinesHole.exists_cut`;
* `ArcCode.eq_radial`
-/

noncomputable section

open Set Function Sum Relation

namespace Canon

namespace ArcCode

open UnorientedVirtualTangleDiagram (renumberPlace)

variable {m : ℕ} {E : ArcCode (fun _ : Fin 1 => m) m}
  {S : ∀ _ : Fin 1, UnorientedVirtualTangleDiagram m}

/-- A place of the tangle in the one hole as a remaining point of the filling. -/
def keptEnd (S : ∀ _ : Fin 1, UnorientedVirtualTangleDiagram m) :
    (S 0).Place → Remaining m fun j => Fin (S j).numCrossings × Fin 4 :=
  Sum.elim (fun y => inl ⟨0, y⟩) inr

theorem keptEnd_injective : Injective (keptEnd S) := by
  rintro (y | o) (y' | o') h <;> simp [keptEnd] at h <;> simp [h]

theorem keptEnd_surjective : Surjective (keptEnd S) := by
  rintro (⟨j, y⟩ | o)
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨inl y, rfl⟩
  · exact ⟨inr o, rfl⟩

theorem fillPlace_keptEnd (y : Fin (S 0).numCrossings) (s : Fin 4) :
    E.fillPlace S (keptEnd S (inl (y, s))) = inl (E.fillCrossing S ⟨0, y⟩, s) :=
  rfl

/-- A numbering of the crossings moves a place of the tangle in the kept hole as it does the
crossing. -/
theorem renumberPlace_keptEnd {T : UnorientedVirtualTangleDiagram m}
    (c : (Σ j, Fin (S j).numCrossings) ≃ Fin T.numCrossings) (w : (S 0).Place) :
    renumberPlace (D := E.fill S) (D' := T) ((E.fillCrossing S).symm.trans c)
        (E.fillPlace S (keptEnd S w)) = Sum.map (Prod.map (fun y => c ⟨0, y⟩) id) id w := by
  rcases w with ⟨y, s⟩ | o
  · rw [fillPlace_keptEnd]
    exact congrArg (fun q => Sum.inl (q, s))
      ((Equiv.trans_apply (E.fillCrossing S).symm c _).trans
        (congrArg c (Equiv.symm_apply_apply (E.fillCrossing S) _)))
  · rfl

variable (hE : ∀ o, E.arc (inr o) = inl ⟨0, o⟩)
include hE

theorem glueSetoid_keptEnd (w : (S 0).Place) :
    E.glueSetoid (fun j => (S j).edge) (remainingIncl (fun _ => m) (keptEnd S w))
      (inl ⟨0, w⟩) := by
  rcases w with y | o
  · exact .refl _
  · exact .trans _ (inr (inl ⟨0, o⟩)) _ (.rel _ _ (.inl (congrArg inr (hE o))))
      (.rel _ _ (.inr rfl))

/-- Filling the kept hole keeps the edges. -/
theorem pathPartner_keptEnd (w : (S 0).Place) :
    E.pathPartner (e := fun j => (S j).edge) (fun j => (S j).edge_edge) (fun j => (S j).edge_ne)
      (keptEnd S w) = keptEnd S ((S 0).edge w) :=
  (E.pathPartner_eq_iff _ _).2 ⟨fun he => (S 0).edge_ne w (keptEnd_injective he).symm,
    (E.mem_glueClass_iff fun j => (S j).edge_edge).2 (.trans _ _ _ (glueSetoid_keptEnd hE w)
      (.trans _ _ _ (.rel _ _ (.inl rfl)) (.symm _ _ (glueSetoid_keptEnd hE _))))⟩

/-- Filling the kept hole closes no loop. -/
theorem isEmpty_edgeLoop_kept : IsEmpty (E.EdgeLoop S) := ⟨fun X => by
  classical
  obtain ⟨z, hz⟩ := E.loops_nonempty (fun j => (S j).edge_edge) X.2
  have hrem : ∀ r, remainingIncl (fun _ : Fin 1 => m) r ∉ X.1 := by
    have h := X.2
    simp [loops] at h
    exact fun r => r.rec h.2.1 h.2.2
  have hmove : ∀ r, E.glueSetoid (fun j => (S j).edge) z (remainingIncl (fun _ => m) r) → False :=
    fun r hr => hrem r ((E.mem_loop_iff (fun j => (S j).edge_edge) X.2 hz).2 hr)
  rcases z with ⟨j, w⟩ | ⟨j, o⟩ | o
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact hmove _ (.symm _ _ (glueSetoid_keptEnd hE w))
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact hmove (inr o) (.symm _ _ (.rel _ _ (.inl (congrArg inr (hE o)))))
  · exact hmove (inr o) (.refl _)⟩

/-- An arc diagram without free circles that keeps its one hole is radial. -/
theorem eq_radial (hfree : E.numFreeCircles = 0) : E = radial m :=
  Prod.ext hfree (Subtype.ext (Equiv.ext fun x => by
    rcases x with ⟨j, o⟩ | o
    · obtain rfl := Subsingleton.elim j 0
      exact (congrArg E.arc (hE o).symm).trans (E.arc_arc _)
    · exact hE o))

end ArcCode

namespace Link

variable {L : Link} {m : ℕ} {H : PictureHole} {e : Fin m → PictureEnd}

/-- A hole that an arc diagram keeps cuts one filling of the hole along another. -/
theorem IsKept.exists_cut {d' : ℕ} {k' : Fin d' → ℕ} {E : ArcCode k' m}
    {H' : Fin d' → PictureHole} {e' : ∀ j, Fin (k' j) → PictureEnd}
    (hk : IsKept H e H' e' E.arc) (hfree : E.numFreeCircles = 0)
    {T : VirtualTangleDiagram m} {point : Fin T.numCrossings → ℝ × ℝ}
    {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hT : L.IsFilling H e T point ends circle) {S : ∀ j, VirtualTangleDiagram (k' j)}
    {point' : ∀ j, Fin (S j).numCrossings → ℝ × ℝ}
    {ends' : ∀ j, Fin (S j).numCrossings → Fin 4 → PictureEnd}
    {circle' : ∀ j, Fin (S j).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hS : ∀ j, L.IsFilling (H' j) (e' j) (S j) (point' j) (ends' j) (circle' j))
    (circ : Fin E.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))) :
    ∃ K : BarNatan.Cut E S T, (∀ j x, point (K.crossing ⟨j, x⟩) = point' j x) ∧
      ∀ z, circle (K.circle z) =
        L.filledCircle ends' e' e circ circle' (Equiv.sumAssoc _ _ _ z) := by
  obtain ⟨hd, hH, hcard, hends, harc⟩ := hk
  subst hd
  obtain rfl : k' = fun _ => m := funext hcard
  obtain rfl : H' = fun _ => H := funext hH
  obtain rfl : e' = fun _ => e := funext fun j => funext fun x => hends j x
  have harc' : ∀ o, E.arc (inr o) = inl ⟨0, o⟩ := fun o => by
    have h := harc 0 o
    rw [Fin.cast_eq_self] at h
    rw [← h, E.arc_arc]
  obtain ⟨σ, τ, hσ, -, hτ, hpos, hren⟩ := (hS 0).exists_renumbering hT
  have hedge : ∀ z, Sum.map (Prod.map σ id) id ((S 0).edge z) =
      T.edge (Sum.map (Prod.map σ id) id z) := fun z => by simpa using hren z
  let cr : (Σ j, Fin (S j).numCrossings) ≃ Fin T.numCrossings :=
    (Equiv.uniqueSigma fun j => Fin (S j).numCrossings).trans σ
  have := ArcCode.isEmpty_edgeLoop_kept (S := fun j => (S j).toUnorientedVirtualTangleDiagram) harc'
  have : IsEmpty (Fin E.numFreeCircles) := by rw [hfree]; infer_instance
  let fr : E.FillFree (fun j => (S j).toUnorientedVirtualTangleDiagram) ≃ Fin T.numFreeCircles :=
    ((Equiv.emptySum _ _).trans (Equiv.uniqueSigma fun j => Fin (S j).numFreeCircles)).trans τ
  refine ⟨{
    crossing := cr
    circle := (Equiv.sumEmpty _ _).trans fr
    isPositive_eq := fun j x => ?_
    isDirected := by
      rintro (⟨j, o⟩ | o)
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        rw [show E.arc (inl ⟨0, o⟩) = inr o by rw [← harc' o, E.arc_arc]]
        simp [(hS 0).isInward_eq o, hT.isInward_eq o]
      · rw [harc' o]
        simp [(hS 0).isInward_eq o, hT.isInward_eq o]
    isRenumbering := fun x => ?_ }, fun j x => ?_, fun z => ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact hpos x
  · obtain ⟨r, rfl⟩ :=
      (E.fillPlace fun j => (S j).toUnorientedVirtualTangleDiagram).surjective x
    obtain ⟨w, rfl⟩ := ArcCode.keptEnd_surjective r
    rw [E.fill_edge_fillPlace, ArcCode.pathPartner_keptEnd (S := fun j => (S j).toUnorientedVirtualTangleDiagram) harc' w]
    rw [ArcCode.renumberPlace_keptEnd, ArcCode.renumberPlace_keptEnd]
    exact hedge w
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact hσ x
  · rcases z with (a | ⟨j, g⟩) | X
    · exact isEmptyElim a
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact hτ g
    · exact isEmptyElim X

/-- A hole that is refined cuts any filling of it along fillings of the new holes. -/
theorem RefinesHole.exists_cut {d' : ℕ} {k' : Fin d' → ℕ} {E : ArcCode k' m}
    {H' : Fin d' → PictureHole} {e' : ∀ j, Fin (k' j) → PictureEnd}
    {circ : Fin E.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (h : L.RefinesHole H e H' e' circ E.arc)
    {T : VirtualTangleDiagram m} {point : Fin T.numCrossings → ℝ × ℝ}
    {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hT : L.IsFilling H e T point ends circle) {S : ∀ j, VirtualTangleDiagram (k' j)}
    (hplanar : ∀ j, (S j).IsPlanar) {point' : ∀ j, Fin (S j).numCrossings → ℝ × ℝ}
    {ends' : ∀ j, Fin (S j).numCrossings → Fin 4 → PictureEnd}
    {circle' : ∀ j, Fin (S j).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hS : ∀ j, L.IsFilling (H' j) (e' j) (S j) (point' j) (ends' j) (circle' j)) :
    ∃ K : BarNatan.Cut E S T, (∀ j x, point (K.crossing ⟨j, x⟩) = point' j x) ∧
      ∀ z, circle (K.circle z) =
        L.filledCircle ends' e' e circ circle' (Equiv.sumAssoc _ _ _ z) := by
  rcases h with ⟨c, r, hH, hp⟩ | ⟨hk, h0⟩
  · rcases hT.refines with ⟨c', r', hH', hpT⟩ | ⟨hkT, -⟩
    · obtain ⟨rfl, rfl⟩ : c' = c ∧ r' = r := by simpa using hH'.symm.trans hH
      exact IsTangleIn.exists_cut (R := ⟨c', r', H'⟩)
        ⟨hpT, hT.isPositive_eq, hT.isInward_eq⟩ hp hplanar hS
    · exact absurd ((hkT.hole_eq ⟨0, by rw [hkT.eq_one]; exact one_pos⟩).trans hH) (by simp)
  · exact hk.exists_cut h0 hT hS circ

end Link

end Canon

end
