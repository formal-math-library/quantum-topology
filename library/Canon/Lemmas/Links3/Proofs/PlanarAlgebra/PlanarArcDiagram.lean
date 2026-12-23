import Canon.Lemmas.Links3.Proofs.PlanarAlgebra.ArcCode

/-!
# Planar arc diagrams up to planar isotopy

Both versions of planar arc diagrams add to the arcs the regions into which they cut the disk, up to
the numbering of the regions and of the closed arcs.  `Canon.PlanarArcDiagram` records a tree of
regions with the circles that no arc meets, `BarNatan.PlanarArcDiagram` the regions at the base
points of all circles.  These are the same data, with and without directions.

## Main definitions and results

* `Published3.Links.PlanarArc.record`: the record of a drawing of a code;
* `Published3.Links.PlanarArc.mk_record_eq_iff`, `mk_orientedRecord_eq_iff`: planar isotopies of
  drawings are the same;
* `Published3.Links.PlanarArc.equiv`: planar arc diagrams are the same;
* `Published3.Links.PlanarArc.orientedEquiv`: oriented planar arc diagrams are the same.
-/

namespace Published3.Links.PlanarArc

open BarNatan ArcCode

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- The region at the base point of a circle: the one along a circle that no arc meets, and else
that between the last and the first marked point. -/
def baseRegion {D : Canon.ArcCode k l} (t : D.Regions) : Option (Fin d) → Fin t.numRegions
  | none => if h : l = 0 then t.emptyRegion ⟨none, h⟩ else t.region (.inr ⟨l - 1, by omega⟩)
  | some i => if h : k i = 0 then t.emptyRegion ⟨some i, h⟩ else t.region (.inl ⟨i, ⟨0, by omega⟩⟩)

/-- The faces of the wiring diagram of a code are those of the code. -/
theorem numFaces_toArcDiagram (D : Canon.ArcCode k l) :
    (toArcDiagram D).numFaces = Canon.RegionTree.numFaces D.arc (Canon.ArcCode.turn k l) := by
  rw [numFaces_eq, Canon.RegionTree.numFaces]
  simp only [congrFun (swap_pair_swap D)]

/-- The pieces of the wiring diagram of a code are those of the code. -/
theorem numPieces_toArcDiagram (D : Canon.ArcCode k l) :
    (toArcDiagram D).numPieces = Canon.RegionTree.numPieces D.arc (Canon.ArcCode.turn k l) := by
  rw [numPieces_eq, Canon.RegionTree.numPieces, swap_pair_swap]

/-- The regions of a drawing of a code are the regions of a picture in the disk. -/
theorem isRegions (D : Canon.ArcCode k l) (t : D.Regions) :
    (toArcDiagram D).IsRegions t.numRegions (fun x => t.region x.swap) (baseRegion t)
      t.circleSides := by
  obtain ⟨hface, hcount, hconn⟩ := t.isTree
  have hturn : ∀ x, t.region (Canon.ArcCode.turn k l x) = t.region (D.arc x) := fun x => by
    rw [← hface (D.arc x), D.arc_arc]
  refine ⟨isDrawable_toArcDiagram D, fun x => ?_, ⟨fun q hq => ?_, fun i p hp => ?_⟩,
    fun f hf hl a b => hconn f (fun x => ?_) (fun i => ?_) a b, ?_⟩
  · show t.region (ArcDiagram.rotPerm (Fin d) k l ((toArcDiagram D).pair x)).swap = t.region x.swap
    rw [swap_rotPerm, hturn]
    show t.region (D.arc (D.arc x.swap).swap.swap) = t.region x.swap
    rw [Sum.swap_swap, D.arc_arc]
  · rw [baseRegion, dif_neg (by omega)]
    exact congrArg (fun q => t.region (.inr q)) (Fin.ext (show (q : ℕ) = l - 1 by omega))
  · rw [baseRegion, dif_neg (Fin.pos p).ne']
    exact congrArg (fun p => t.region (.inl ⟨i, p⟩)) (Fin.ext hp)
  · have h := hf x.swap
    simp only [toArcDiagram, Sum.swap_swap] at h
    rw [hturn, h]
  · exact (Sym2.mk_isDiag_iff).1 (hl i)
  · rw [numFaces_toArcDiagram, numPieces_toArcDiagram]
    show _ + D.numFreeCircles + 1 = _
    omega

/-- The record of a drawing of a code. -/
def record (D : Canon.ArcCode k l) (t : D.Regions) : PlanarArcCode (Fin d) k l :=
  .mk (toArcDiagram D) t.numRegions (fun x => t.region x.swap) (baseRegion t) t.circleSides
    (isRegions D t)

theorem region_record (D : Canon.ArcCode k l) (t : D.Regions) (x : Canon.ArcCode.Point k l) :
    (record D t).region x.swap = t.region x :=
  congrArg t.region (Sum.swap_swap x)

theorem base_record (D : Canon.ArcCode k l) (t : D.Regions) : (record D t).base = baseRegion t :=
  rfl

/-- The region at the base point of a circle that no arc meets. -/
theorem baseRegion_empty {D : Canon.ArcCode k l} (t : D.Regions) (b : Option (Fin d))
    (h : b.elim l k = 0) : baseRegion t b = t.emptyRegion ⟨b, h⟩ := by
  rcases b with _ | i
  exacts [dif_pos h, dif_pos h]

/-- The region at the base point of the outer circle, when it has marked points. -/
theorem baseRegion_none {D : Canon.ArcCode k l} (t : D.Regions) (h : l ≠ 0) :
    baseRegion t none = t.region (.inr ⟨l - 1, by omega⟩) :=
  dif_neg h

/-- The region at the base point of a hole with marked points. -/
theorem baseRegion_some {D : Canon.ArcCode k l} (t : D.Regions) {i : Fin d} (h : k i ≠ 0) :
    baseRegion t (some i) = t.region (.inl ⟨i, ⟨0, by omega⟩⟩) :=
  dif_neg h

/-- Two pairs agree without their order exactly when one is the other, perhaps exchanged. -/
theorem exists_flip_iff {α : Type*} {f g : Bool → α} :
    (∃ b : Bool, ∀ s, f s = g (s ^^ b)) ↔ s(f false, f true) = s(g false, g true) := by
  constructor
  · rintro ⟨_ | _, h⟩
    exacts [by rw [h, h]; rfl, by rw [h, h]; exact Sym2.eq_swap]
  · intro h
    rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    exacts [⟨false, fun s => by cases s <;> assumption⟩, ⟨true, fun s => by cases s <;> assumption⟩]

/-- A renaming of the regions at the marked points and at the circles that no arc meets is one of
the regions at all base points. -/
theorem baseRegion_eq_iff {D : Canon.ArcCode k l} {t t' : D.Regions}
    {ρ : Fin t.numRegions → Fin t'.numRegions} (hr : ∀ x, t'.region x = ρ (t.region x)) :
    (∀ b, baseRegion t' b = ρ (baseRegion t b)) ↔
      ∀ b, t'.emptyRegion b = ρ (t.emptyRegion b) := by
  constructor
  · rintro h ⟨b, hb⟩
    rw [← baseRegion_empty, ← baseRegion_empty, h]
  · intro h b
    by_cases hb : b.elim l k = 0
    · rw [baseRegion_empty _ _ hb, baseRegion_empty _ _ hb, h]
    · rcases b with _ | i
      · have hb : l ≠ 0 := hb
        rw [baseRegion_none _ hb, baseRegion_none _ hb, hr]
      · have hb : k i ≠ 0 := hb
        rw [baseRegion_some _ hb, baseRegion_some _ hb, hr]

/-- Drawings of one code have records of one diagram exactly when they differ by a planar
isotopy. -/
theorem record_iso_iff {D : Canon.ArcCode k l} {t t' : D.Regions} :
    (record D t).Iso (record D t') ↔ Canon.RegionTree.isotopySetoid D.arc (Canon.ArcCode.turn k l)
      (Canon.ArcCode.EmptyComponent k l) D.numFreeCircles t t' := by
  constructor
  · rintro ⟨σ, ρ, -, hr, hb, hs⟩
    choose flip hflip using fun i => exists_flip_iff (f := t'.circleRegion (σ i))
      (g := fun s => ρ (t.circleRegion i s)).2 (hs i)
    have hr' : ∀ x, t'.region x = ρ (t.region x) := fun x => by
      rw [← region_record, hr, region_record]
    exact ⟨ρ, σ, flip, hr', (baseRegion_eq_iff hr').1 hb, hflip⟩
  · rintro ⟨ρ, σ, flip, hr, hb, hs⟩
    exact ⟨σ, ρ, fun _ => rfl, fun x => hr _, (baseRegion_eq_iff hr).2 hb, fun i =>
      (exists_flip_iff (f := t'.circleRegion (σ i))
        (g := fun s => ρ (t.circleRegion i s))).1 ⟨flip i, hs i⟩⟩

/-- Drawings of one code present the same planar arc diagram exactly when they differ by a planar
isotopy. -/
theorem mk_record_eq_iff {D : Canon.ArcCode k l} {t t' : D.Regions} :
    PlanarArcDiagram.mk (record D t) = PlanarArcDiagram.mk (record D t') ↔
      Canon.RegionTree.isotopySetoid D.arc (Canon.ArcCode.turn k l)
        (Canon.ArcCode.EmptyComponent k l) D.numFreeCircles t t' :=
  PlanarArcDiagram.mk_eq_mk_iff.trans record_iso_iff

/-- The code of a record. -/
def code (R : PlanarArcCode (Fin d) k l) : Canon.ArcCode k l :=
  equivDrawable.symm ⟨R.toArcDiagram, R.isRegions.1⟩

theorem toArcDiagram_code (R : PlanarArcCode (Fin d) k l) :
    toArcDiagram (code R) = R.toArcDiagram :=
  congrArg Subtype.val (equivDrawable.apply_symm_apply _)

/-- The regions of a record form a tree. -/
theorem isTree (R : PlanarArcCode (Fin d) k l)
    (f : Fin (code R).numFreeCircles → Bool → Fin R.regions)
    (hf : ∀ i, s(f i false, f i true) = R.sides i) :
    Canon.RegionTree.IsTree (code R).arc (Canon.ArcCode.turn k l) (code R).numFreeCircles
      (fun x => R.region x.swap) f := by
  obtain ⟨-, hface, -, hconn, hcount⟩ := R.isRegions
  have hturn : ∀ x, R.region (Canon.ArcCode.turn k l x).swap =
      R.region (ArcDiagram.rotPerm (Fin d) k l x.swap) := fun x => by
    rw [← Sum.swap_swap (ArcDiagram.rotPerm (Fin d) k l x.swap), swap_rotPerm, Sum.swap_swap]
  refine ⟨fun x => ?_, ?_, fun F hF hc => hconn F (fun x => ?_) fun i => ?_⟩
  · show R.region (Canon.ArcCode.turn k l (R.toArcDiagram.pair x.swap).swap).swap = _
    rw [hturn, Sum.swap_swap, hface]
  · rw [← numFaces_toArcDiagram, ← numPieces_toArcDiagram, toArcDiagram_code]
    have h : (code R).numFreeCircles = R.toArcDiagram.loops := rfl
    omega
  · have h : F (R.region x.swap.swap) = F (R.region (Canon.ArcCode.turn k l x.swap).swap) :=
      hF x.swap
    rw [hturn, Sum.swap_swap] at h
    rw [h, ← hface (R.toArcDiagram.pair x), R.toArcDiagram.pair_pair]
  · rw [← hf i]
    exact Sym2.mk_isDiag_iff.2 (hc i)

/-- A drawing of the code of a record, a side `false` and a side `true` of each closed arc being
chosen. -/
def drawing (R : PlanarArcCode (Fin d) k l)
    (f : Fin (code R).numFreeCircles → Bool → Fin R.regions)
    (hf : ∀ i, s(f i false, f i true) = R.sides i) : (code R).Regions :=
  .mk R.regions (fun x => R.region x.swap) (fun b => R.base b.1) f (isTree R f hf)

/-- Every record is the record of a drawing of its code. -/
theorem isRenaming_drawing (R : PlanarArcCode (Fin d) k l)
    (f : Fin (code R).numFreeCircles → Bool → Fin R.regions)
    (hf : ∀ i, s(f i false, f i true) = R.sides i) :
    (record _ (drawing R f hf)).IsRenaming R (Equiv.refl _) (Equiv.refl _) := by
  refine ⟨fun x => ?_, fun x => ?_, fun b => ?_, fun i => ?_⟩
  · exact congrFun (congrArg ArcDiagram.pair (toArcDiagram_code R).symm) x
  · exact congrArg R.region (Sum.swap_swap x).symm
  · show R.base b = baseRegion (drawing R f hf) b
    obtain ⟨-, -, ⟨hl, hk⟩, -⟩ := R.isRegions
    by_cases hb : b.elim l k = 0
    · exact (baseRegion_empty (drawing R f hf) b hb).symm
    · rcases b with _ | i
      · have hb : l ≠ 0 := hb
        exact (hl _ (Nat.sub_add_cancel (Nat.pos_of_ne_zero hb))).symm.trans
          (baseRegion_none (drawing R f hf) hb).symm
      · have hb : k i ≠ 0 := hb
        exact (hk i _ rfl).symm.trans (baseRegion_some (drawing R f hf) hb).symm
  · exact (hf i).symm.trans (congrFun Sym2.map_id _).symm

/-- The planar arc diagram of a drawing, in the official description. -/
def toDiagram (D : Canon.PlanarArcDiagram k l) : PlanarArcDiagram (Fin d) k l :=
  Quotient.lift (fun t => PlanarArcDiagram.mk (record D.1 t))
    (fun _ _ h => mk_record_eq_iff.2 h) D.2

theorem toArcDiagram_toDiagram (D : Canon.PlanarArcDiagram k l) :
    (toDiagram D).toArcDiagram = toArcDiagram D.toArcCode := by
  obtain ⟨D, t⟩ := D
  induction t using Quotient.inductionOn with | _ t => rfl

/-- **Planar arc diagrams are the same in both descriptions.** -/
noncomputable def equiv : Canon.PlanarArcDiagram k l ≃ PlanarArcDiagram (Fin d) k l :=
  Equiv.ofBijective toDiagram (by
    constructor
    · rintro ⟨D, t⟩ ⟨D', t'⟩ h
      induction t using Quotient.inductionOn with | _ t => ?_
      induction t' using Quotient.inductionOn with | _ t' => ?_
      have h' := PlanarArcDiagram.mk_eq_mk_iff.1 h
      obtain rfl : D = D' := equivDrawable.injective (Subtype.ext h'.toArcDiagram_eq)
      exact congrArg (Sigma.mk D) (Quotient.sound (record_iso_iff.1 h'))
    · intro D
      induction D using Quot.inductionOn with | _ R => ?_
      let f : Fin (code R).numFreeCircles → Bool → Fin R.regions := fun i s =>
        bif s then (R.sides i).out.2 else (R.sides i).out.1
      have hf : ∀ i, s(f i false, f i true) = R.sides i := fun i => Quot.out_eq _
      exact ⟨.ofRegions (code R) (drawing R f hf), Quot.sound ⟨_, _, isRenaming_drawing R f hf⟩⟩)

section Oriented

variable {ss : Fin d → List Bool} {s : List Bool}

/-- The record of a directed drawing: the side `true` of a closed arc is its left side. -/
def orientedRecord (D : Canon.ArcCode (fun i => (ss i).length) s.length)
    (hD : D.IsDirected (fun i => (ss i).get) s.get) (t : D.Regions) :
    OrientedPlanarArcCode (Fin d) ss s :=
  .mk (record D t) (fun i => t.circleRegion i true) (fun _ => Sym2.mem_mk_right _ _)
    ((isDirected_iff D).1 hD)

/-- Directed drawings of one code have records of one diagram exactly when they differ by a planar
isotopy that keeps the directions of the closed arcs. -/
theorem orientedRecord_iso_iff {D : Canon.ArcCode (fun i => (ss i).length) s.length}
    {hD : D.IsDirected (fun i => (ss i).get) s.get} {t t' : D.Regions} :
    (orientedRecord D hD t).Iso (orientedRecord D hD t') ↔
      Canon.RegionTree.orientedIsotopySetoid D.arc (Canon.ArcCode.turn _ _)
        (Canon.ArcCode.EmptyComponent _ _) D.numFreeCircles t t' := by
  constructor
  · rintro ⟨σ, ρ, ⟨-, hr, hb, hs⟩, hl⟩
    have hr' : ∀ x, t'.region x = ρ (t.region x) := fun x => by
      rw [← region_record, ← region_record]
      exact hr _
    refine ⟨ρ, σ, hr', (baseRegion_eq_iff hr').1 hb, fun i u => ?_⟩
    have h₁ : t'.circleRegion (σ i) true = ρ (t.circleRegion i true) := hl i
    have h₀ : s(t'.circleRegion (σ i) false, t'.circleRegion (σ i) true) =
      s(ρ (t.circleRegion i false), ρ (t.circleRegion i true)) := hs i
    rw [h₁] at h₀
    cases u
    exacts [Sym2.congr_left.1 h₀, h₁]
  · rintro ⟨ρ, σ, hr, hb, hs⟩
    exact ⟨σ, ρ, ⟨fun _ => rfl, fun x => hr _, (baseRegion_eq_iff hr).2 hb, fun i =>
      (exists_flip_iff (f := t'.circleRegion (σ i))
        (g := fun s => ρ (t.circleRegion i s))).1 ⟨false, hs i⟩⟩, fun i => hs i true⟩

/-- Directed drawings of one code present the same oriented planar arc diagram exactly when they
differ by a planar isotopy that keeps the directions of the closed arcs. -/
theorem mk_orientedRecord_eq_iff {D : Canon.ArcCode (fun i => (ss i).length) s.length}
    {hD : D.IsDirected (fun i => (ss i).get) s.get} {t t' : D.Regions} :
    OrientedPlanarArcDiagram.mk (orientedRecord D hD t) =
        OrientedPlanarArcDiagram.mk (orientedRecord D hD t') ↔
      Canon.RegionTree.orientedIsotopySetoid D.arc (Canon.ArcCode.turn _ _)
        (Canon.ArcCode.EmptyComponent _ _) D.numFreeCircles t t' :=
  OrientedPlanarArcDiagram.mk_eq_mk_iff.trans orientedRecord_iso_iff

/-- The oriented planar arc diagram of a directed drawing, in the official description. -/
def toOrientedDiagram (D : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get) :
    OrientedPlanarArcDiagram (Fin d) ss s :=
  Quotient.lift (fun t => OrientedPlanarArcDiagram.mk (orientedRecord D.1.1 D.1.2 t))
    (fun _ _ h => mk_orientedRecord_eq_iff.2 h) D.2

/-- Forgetting directions is the same in both descriptions. -/
theorem toPlanarArcDiagram_toOrientedDiagram
    (D : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get) :
    (toOrientedDiagram D).toPlanarArcDiagram = toDiagram D.toPlanarArcDiagram := by
  obtain ⟨D, t⟩ := D
  induction t using Quotient.inductionOn with | _ t => rfl

/-- **Oriented planar arc diagrams are the same in both descriptions.** -/
noncomputable def orientedEquiv : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get ≃
    OrientedPlanarArcDiagram (Fin d) ss s :=
  Equiv.ofBijective toOrientedDiagram (by
    constructor
    · rintro ⟨⟨D, hD⟩, t⟩ ⟨⟨D', hD'⟩, t'⟩ h
      induction t using Quotient.inductionOn with | _ t => ?_
      induction t' using Quotient.inductionOn with | _ t' => ?_
      have h' := OrientedPlanarArcDiagram.mk_eq_mk_iff.1 h
      obtain rfl : D = D' := equivDrawable.injective
        (Subtype.ext h'.toPlanarArcCode_iso.toArcDiagram_eq)
      exact congrArg (Sigma.mk (⟨D, hD⟩ : {D : Canon.ArcCode _ _ // D.IsDirected _ _}))
        (Quotient.sound (orientedRecord_iso_iff.1 h'))
    · intro D
      induction D using Quot.inductionOn with | _ R => ?_
      let P := R.toPlanarArcCode
      let f : Fin (code P).numFreeCircles → Bool → Fin P.regions := fun i s =>
        bif s then R.left i else Sym2.Mem.other (R.left_mem i)
      have hf : ∀ i, s(f i false, f i true) = P.sides i := fun i =>
        Sym2.eq_swap.trans (Sym2.other_spec (R.left_mem i))
      exact ⟨.ofRegions (code P) ((isDirected_iff _).2 ((toArcDiagram_code P).symm ▸ R.oriented))
        (drawing P f hf), Quot.sound ⟨_, _, isRenaming_drawing P f hf, fun _ => rfl⟩⟩)

end Oriented

end Published3.Links.PlanarArc
