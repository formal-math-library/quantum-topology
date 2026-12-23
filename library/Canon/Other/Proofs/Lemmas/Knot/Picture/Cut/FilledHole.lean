import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Regions

/-!
# The tangle in a hole

A hole of a region is filled with a tangle code: a disc with the tangle of the link over it, a
crossing with the code of one crossing.

## Main definitions

* `Link.IsFilling`: a tangle code fills a hole;
* `crossingTangle`: the code of one crossing in a disc.
-/

noncomputable section

open Set Function Sum

namespace Canon

/-- The pairing of a tangle code as that of an arc diagram with a hole at each crossing. -/
def tangleArc {m : ℕ} (T : VirtualTangleDiagram m) :
    ArcCode.Point (fun _ : Fin T.numCrossings => 4) m →
      ArcCode.Point (fun _ : Fin T.numCrossings => 4) m :=
  fun x => (ArcCode.crossingPointEquiv _ m).symm
    (T.edge (ArcCode.crossingPointEquiv _ m x))

theorem tangleArc_eq_arc {m : ℕ} {T : VirtualTangleDiagram m}
    {E : ArcCode (fun _ : Fin T.numCrossings => 4) m}
    (hE : E.toTangleCode = T.toUnorientedVirtualTangleDiagram) : tangleArc T = ⇑E.arc := by
  obtain ⟨⟨nc, nf, edge, h₁, h₂⟩, sign, inward, h₃⟩ := T
  have hedge : (ArcCode.crossingPointEquiv nc m).permCongr E.arc = edge := by
    simp only [ArcCode.toTangleCode] at hE
    injection hE
  funext x
  show (ArcCode.crossingPointEquiv nc m).symm (edge (ArcCode.crossingPointEquiv nc m x)) = E.arc x
  refine (congrArg (ArcCode.crossingPointEquiv nc m).symm
    (Equiv.congr_fun hedge (ArcCode.crossingPointEquiv nc m x)).symm).trans ?_
  simp [Equiv.permCongr_apply]

/-- The edges of a tangle code are the arcs of the arc diagram it comes from. -/
theorem edge_eq_arc {m : ℕ} {T : VirtualTangleDiagram m}
    {E : ArcCode (fun _ : Fin T.numCrossings => 4) m}
    (hE : E.toTangleCode = T.toUnorientedVirtualTangleDiagram)
    (x : ArcCode.Point (fun _ : Fin T.numCrossings => 4) m) :
    T.edge (ArcCode.crossingPointEquiv _ m x) = ArcCode.crossingPointEquiv _ m (E.arc x) :=
  (ArcCode.crossingPointEquiv _ m).symm_apply_eq.1 (congrFun (tangleArc_eq_arc hE) x)

namespace Link

/-- A tangle code fills a hole of a region: in a disc it is the tangle of the link over the disc,
at a crossing the code of that crossing with the same numbering. -/
structure IsFilling (L : Link) {k : ℕ} (H : PictureHole) (e : Fin k → PictureEnd)
    (T : VirtualTangleDiagram k) (point : Fin T.numCrossings → ℝ × ℝ)
    (ends : Fin T.numCrossings → Fin 4 → PictureEnd)
    (circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  refines : L.RefinesHole H e (fun x => .crossing (point x)) (fun x => ends x) circle (tangleArc T)
  isPositive_eq : ∀ x, T.isPositive x = (ends x 1).2
  isInward_eq : ∀ o, T.isInward o = !(e o).2

/-- The tangle of the link over a disc fills it. -/
theorem IsTangleIn.isFilling {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} {T : VirtualTangleDiagram m}
    {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
    {rim : Fin m → PictureEnd}
    {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (h : L.IsTangleIn c r T point ends rim circle) :
    L.IsFilling (.disc c r) rim T point ends circle :=
  ⟨.inl ⟨c, r, rfl, h.isPiece⟩, h.isPositive_eq, h.isInward_eq⟩

end Link

/-- The code of one crossing in a disc, its slots at the ends with the same numbers. -/
def crossingTangle (positive : Bool) : VirtualTangleDiagram 4 where
  toUnorientedVirtualTangleDiagram := ArcCode.oneCrossingCode
  isPositive _ := positive
  isInward := ![true, !positive, false, positive]
  edge_outgoing x := by
    rcases x with ⟨u, j⟩ | j
    · obtain rfl : u = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      cases positive <;> fin_cases j <;> rfl
    · cases positive <;> fin_cases j <;> rfl

theorem isPlanar_crossingTangle (positive : Bool) : (crossingTangle positive).IsPlanar :=
  ArcCode.isPlanar_toTangleCode _

/-- A crossing hole is filled with the code of its crossing. -/
theorem Link.IsSlotList.exists_isFilling {L : Link} {P : ℝ × ℝ} {e : Fin 4 → PictureEnd}
    (h : L.IsSlotList P e) :
    L.IsFilling (.crossing P) e (crossingTangle (e 1).2) (fun _ => P) (fun _ => e)
      fun a => (Fin.cast rfl a : Fin 0).elim0 := by
  obtain ⟨hk, u, w, positive, -, -, -, -, -, -, he⟩ := h
  have he' : ∀ j, e j = ![(L.curve w.1 w.2, false), (L.curve u.1 u.2, positive),
      (L.curve w.1 w.2, true), (L.curve u.1 u.2, !positive)] j := fun j => he j
  refine ⟨.inr ⟨⟨rfl, fun _ => rfl, fun _ => rfl, fun j x => rfl, fun j x => ?_⟩, rfl⟩,
    fun x => rfl, fun o => ?_⟩
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · show (crossingTangle (e 1).2).isInward o = _
    simp only [he', crossingTangle]
    fin_cases o <;> simp

end Canon
