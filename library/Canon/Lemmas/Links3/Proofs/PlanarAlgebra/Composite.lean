import Canon.Lemmas.BarNatan.OrientedSubstExists
import Canon.Lemmas.Links3.Proofs.PlanarAlgebra.HoleGluing
import Canon.Lemmas.Links3.Proofs.PlanarAlgebra.PlanarArcDiagram
import Canon.Other.Proofs.Knot.Tangle.PlanarArcDiagram

/-!
# Placing arc diagrams into the holes of an arc diagram

The composite of codes has the composition of the wiring diagrams as its wiring diagram, and a
planar arc diagram is a composite of others in the one description exactly when it is in the other,
with and without directions.

## Main results

* `Published3.Links.ArcCode.toArcDiagram_comp`: composites of codes;
* `Published3.Links.PlanarArc.isSubst_iff`: composites of planar arc diagrams;
* `Published3.Links.PlanarArc.oriented_isSubst_iff`: composites of oriented planar arc diagrams.
-/

namespace Published3.Links

open BarNatan BarNatan.ArcDiagram Canon.ArcCode

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}

namespace ArcCode

/-- The points that remain after gluing have the same numbers in both descriptions. -/
theorem swap_compPointEquiv (x : Remaining l fun i => Σ j, Fin (k' i j)) :
    (compPointEquiv k' l x).swap =
      reindexEnd finSigmaFinEquiv (HoleGluing.remainingEquiv l (fun _ => Equiv.refl _) x) := by
  obtain ⟨y, rfl⟩ := (compPointEquiv k' l).symm.surjective x
  rw [Equiv.apply_symm_apply]
  refine (reindexEnd_reindexEndSymm (ks := fun x : Σ i, Fin (d' i) => k' x.1 x.2)
    finSigmaFinEquiv y.swap).symm.trans (congrArg (reindexEnd finSigmaFinEquiv) ?_)
  rcases y with ⟨p, r⟩ | o <;> rfl

/-- The arcs of a wiring diagram are those of its code. -/
theorem pair_swap (D : Canon.ArcCode k l) (x : Canon.ArcCode.Point k l) :
    (toArcDiagram D).pair x.swap = (D.arc x).swap :=
  congrArg (fun y => (D.arc y).swap) (Sum.swap_swap x)

/-- The arcs of the wiring diagram of a piece are those of its code. -/
theorem pair_piecePoint (E : ∀ i, Canon.ArcCode (k' i) (k i)) (i : Fin d)
    (x : Canon.ArcCode.Point (k' i) (k i)) :
    (toArcDiagram (E i)).pair (HoleGluing.piecePoint (k i) (Equiv.refl (Σ j, Fin (k' i j))) x) =
      HoleGluing.piecePoint (k i) (Equiv.refl _) ((E i).arc x) := by
  have h : ∀ x, HoleGluing.piecePoint (k i) (Equiv.refl (Σ j, Fin (k' i j))) x = x.swap := by
    rintro (a | o) <;> rfl
  rw [h, h, pair_swap]

/-- The closed curves through the holes of a wiring diagram are the loops of its code. -/
theorem onSubstLoop_iff (D : Canon.ArcCode k l) (E : ∀ i, Canon.ArcCode (k' i) (k i)) (i : Fin d)
    (p : Fin (k i)) :
    PlanarArcCode.OnSubstLoop (toArcDiagram D) (fun i => toArcDiagram (E i)) i p ↔
      ∃ S : {S // S ∈ D.loops fun i => (E i).arc}, .inr (.inl ⟨i, p⟩) ∈ S.1 := by
  have he : ∀ i x, (E i).arc ((E i).arc x) = x := fun i => (E i).arc_arc
  let f := HoleGluing.loopEquiv (pair_swap D) (pair_piecePoint E) he
  constructor
  · intro h
    exact ⟨f ⟨Quotient.mk _ (.inl (.inr ⟨i, p⟩)), fun x hx => h x (Quotient.exact hx.symm)⟩,
      (HoleGluing.mem_loopEquiv_iff _ _ he _ _).2 rfl⟩
  · rintro ⟨S, hS⟩ x hx
    obtain ⟨c, rfl⟩ := f.surjective S
    exact c.2 x ((Quotient.sound hx).symm.trans ((HoleGluing.mem_loopEquiv_iff _ _ he _ _).1 hS))

/-- **The composite of codes is the composition of wiring diagrams.** -/
theorem toArcDiagram_comp (D : Canon.ArcCode k l) (E : ∀ i, Canon.ArcCode (k' i) (k i)) :
    toArcDiagram (D.comp E) =
      ((toArcDiagram D).subst fun i => toArcDiagram (E i)).reindex finSigmaFinEquiv := by
  have hD := pair_swap D
  have hE := pair_piecePoint E
  have he : ∀ i x, (E i).arc ((E i).arc x) = x := fun i => (E i).arc_arc
  refine ArcDiagram.ext (fun x => ?_) ?_
  · obtain ⟨z, hz⟩ := (compPointEquiv k' l).surjective x.swap
    obtain rfl : (compPointEquiv k' l z).swap = x := (congrArg Sum.swap hz).trans (Sum.swap_swap x)
    refine (congrArg (fun y => Sum.swap ((D.comp E).arc y)) (Sum.swap_swap _)).trans
      ((congrArg Sum.swap (D.compArc_apply E z)).trans ((swap_compPointEquiv _).trans ?_))
    refine congrArg (reindexEnd finSigmaFinEquiv) ?_
    rw [swap_compPointEquiv]
    refine (HoleGluing.subst_pair_remainingEquiv hD hE he (fun i => (E i).arc_ne) z).symm.trans ?_
    exact congrArg _ (reindexEndSymm_reindexEnd _ _).symm
  · exact congrArg (D.numFreeCircles + ∑ i, (E i).numFreeCircles + ·)
      (HoleGluing.card_substLoop hD hE he).symm

end ArcCode

namespace PlanarArc

open ArcCode

/-- The official diagram of a diagram drawn with given regions. -/
theorem toDiagram_eq {D : Canon.PlanarArcDiagram k l} {t : D.toArcCode.Regions}
    (h : D.IsDrawnWith t) : toDiagram D = PlanarArcDiagram.mk (record D.toArcCode t) := by
  have h' : Quotient.mk _ t = D.2 := h
  rw [toDiagram, ← h']
  rfl

/-- The regions of a composite record are glued as those of a composite diagram. -/
theorem isGluing_of_isGluing {C : Canon.ArcCode (compHoles k') l} {D : Canon.ArcCode k l}
    {E : ∀ i, Canon.ArcCode (k' i) (k i)} {t : C.Regions} {u : D.Regions} {v : ∀ i, (E i).Regions}
    {J : PlanarArcCode.SubstRegion (record D u) (fun i => record (E i) (v i)) →
      Fin (record C t).regions}
    (h : PlanarArcCode.IsGluing (record D u) (fun i => record (E i) (v i)) finSigmaFinEquiv
      (record C t) J) :
    Canon.ArcCode.IsGluing t u v (fun a => J (.inl a)) (fun i a => J (.inr ⟨i, a⟩)) := by
  obtain ⟨-, hseam, hbase, -, hout, hin, hbout, hbin, -⟩ := h
  refine ⟨fun i j => (hseam i j).symm, fun i hi => ?_, fun i j r => ?_, hout, fun p hp => ?_,
    fun hl => ?_⟩
  · have := hbase i
    rw [base_record, base_record, baseRegion_empty u (some i) hi,
      baseRegion_empty (v i) none hi] at this
    exact this.symm
  · have key : ∀ y : Canon.ArcCode.Point (compHoles k') l, ∀ a : Σ i, Σ j, Fin (k' i j),
        (compPointEquiv k' l).symm y = .inl a → t.region y =
          J (.inr ⟨a.1, (v a.1).region (.inl a.2)⟩) := by
      rintro (⟨p, r⟩ | o) a ha
      · obtain rfl := Sum.inl_injective ha
        exact hin p r
      · exact absurd ha Sum.inr_ne_inl
    exact key _ ⟨i, j, r⟩ (Equiv.symm_apply_apply _ _)
  · have := hbin p
    rw [base_record, base_record, baseRegion_empty t (some p) hp,
      baseRegion_empty (v _) (some _) hp] at this
    exact this
  · have := hbout
    rw [base_record, base_record, baseRegion_empty t none hl, baseRegion_empty u none hl] at this
    exact this

/-- Two numberings of the same values by types of one size correspond, when one of them has no
repetitions. -/
theorem exists_equiv_of_values {X Y β : Type*} [Finite X] {f : X → β} {g : Y → β} (e₀ : X ≃ Y)
    (hg : Function.Injective g) (h : ∀ b, (∃ y, g y = b) ↔ ∃ x, f x = b) :
    ∃ e : X ≃ Y, ∀ x, g (e x) = f x := by
  choose e he using fun x => (h (f x)).2 ⟨x, rfl⟩
  have hs : Function.Surjective e := fun y => by
    obtain ⟨x, hx⟩ := (h (g y)).1 ⟨y, rfl⟩
    exact ⟨x, hg ((he x).trans hx)⟩
  have hi : Function.Injective (e₀.symm ∘ e) :=
    Finite.injective_iff_surjective.2 (e₀.symm.surjective.comp hs)
  exact ⟨Equiv.ofBijective e ⟨hi.of_comp, hs⟩, he⟩

/-- The region beyond the arc at a marked point of a hole. -/
theorem region_pair {D : Canon.ArcCode k l} (u : D.Regions) (i : Fin d) (p : Fin (k i)) :
    (record D u).region ((record D u).toArcDiagram.pair (.inr ⟨i, p⟩)) =
      u.region (.inl ⟨i, finRotate (k i) p⟩) := by
  have h := u.isTree.1 (D.arc (.inl ⟨i, p⟩))
  rw [D.arc_arc] at h
  exact (region_record D u (D.arc (.inl ⟨i, p⟩))).trans h.symm

/-- A composite in the official description is one of diagrams with regions. -/
theorem isComposite_of_isSubst {C : Canon.PlanarArcDiagram (compHoles k') l}
    {D : Canon.PlanarArcDiagram k l} {E : ∀ i, Canon.PlanarArcDiagram (k' i) (k i)}
    (h : (toDiagram D).IsSubst (fun i => toDiagram (E i)) finSigmaFinEquiv (toDiagram C)) :
    C.IsComposite D E := by
  obtain ⟨t, ht⟩ := Quotient.exists_rep C.2
  obtain ⟨u, hu⟩ := Quotient.exists_rep D.2
  choose v hv using fun i => Quotient.exists_rep (E i).2
  rw [toDiagram_eq ht, toDiagram_eq hu, funext fun i => toDiagram_eq (hv i),
    PlanarArcDiagram.isSubst_mk_iff] at h
  obtain ⟨hcode, J, hJ⟩ := h
  have hC : C.toArcCode = D.toArcCode.comp fun i => (E i).toArcCode :=
    equivDrawable.injective (Subtype.ext (hcode.trans (toArcDiagram_comp _ _).symm))
  have hg := isGluing_of_isGluing hJ
  have hloop := Canon.ArcCode.compSides_loop u v (π := fun a => J (.inl a))
    (π' := fun i a => J (.inr ⟨i, a⟩)) ⟨hg.1, hg.2.1⟩
  obtain ⟨e, he⟩ := exists_equiv_of_values
    ((D.toArcCode.compClosedArcEquiv fun i => (E i).toArcCode).trans
      (finCongr (congrArg Canon.ArcCode.numFreeCircles hC.symm)))
    (g := t.circleSides) (f := Canon.ArcCode.compSides u v (fun a => J (.inl a))
      fun i a => J (.inr ⟨i, a⟩))
    (record C.toArcCode t).sides_injective fun b => by
      refine (hJ.2.2.2.2.2.2.2.2 b).trans ?_
      rw [Sum.exists, Sum.exists, Sigma.exists]
      refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
      constructor
      · rintro ⟨i, p, hp, rfl⟩
        obtain ⟨S, hS⟩ := (onSubstLoop_iff _ _ _ _).1 hp
        refine ⟨S, (hloop S hS).trans ?_⟩
        rw [region_pair]
        rfl
      · rintro ⟨S, rfl⟩
        obtain ⟨i, p, hS⟩ := D.toArcCode.exists_mem_gluedLoop _ S.2
        refine ⟨i, p, (onSubstLoop_iff _ _ _ _).2 ⟨S, hS⟩, ?_⟩
        rw [hloop S hS, region_pair]
        rfl
  exact ⟨hC, t, u, v, ht, hu, hv, _, _, e, hg, fun i => he _, fun i c => he _,
    fun S i j hS => (he _).trans (hloop S hS)⟩

/-- **Composites of planar arc diagrams are the same in both descriptions.** -/
theorem isSubst_iff {C : Canon.PlanarArcDiagram (compHoles k') l}
    {D : Canon.PlanarArcDiagram k l} {E : ∀ i, Canon.PlanarArcDiagram (k' i) (k i)} :
    (toDiagram D).IsSubst (fun i => toDiagram (E i)) finSigmaFinEquiv (toDiagram C) ↔
      C.IsComposite D E := by
  refine ⟨isComposite_of_isSubst, fun h => ?_⟩
  obtain ⟨F, hF⟩ := (toDiagram D).exists_isSubst (fun i => toDiagram (E i)) finSigmaFinEquiv
  obtain ⟨C', rfl⟩ := equiv.surjective F
  rwa [h.unique (isComposite_of_isSubst hF)]

section Oriented

open Canon.OrientedPlanarArcDiagram (glueOut orientedSide mk_orientedSide)

variable {ss : Fin d → List Bool} {s : List Bool} {ts : ∀ i, Fin (d' i) → List Bool}

/-- The official diagram of a directed diagram drawn with given regions. -/
theorem toOrientedDiagram_eq
    {D : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get} {t : D.toArcCode.Regions}
    (h : D.IsDrawnWith t) : toOrientedDiagram D =
      OrientedPlanarArcDiagram.mk (orientedRecord D.toArcCode D.isDirected t) := by
  have h' : Quotient.mk _ t = D.2 := h
  rw [toOrientedDiagram, ← h']
  rfl

/-- The region on one side of a strand at a point where it enters a hole or, if `o` is false, leaves
it. -/
theorem orientedSide_not {X Y : Type*} (o b : Bool) (f : X → Y) (p q : X) :
    orientedSide (!o) (f p, f q) b = f (if b = o then p else q) := by
  cases o <;> cases b <;> rfl

/-- A closed curve through the holes passes through a point at which it leaves a hole. -/
theorem exists_start_mem {D : Canon.ArcCode (fun i => (ss i).length) s.length}
    (hD : D.IsDirected (fun i => (ss i).get) s.get)
    {E : ∀ i, Canon.ArcCode (fun j => (ts i j).length) (ss i).length}
    (S : {S // S ∈ D.loops fun i => (E i).arc}) :
    ∃ i p, isStart ss s (.inr ⟨i, p⟩) = true ∧ .inr (.inl ⟨i, p⟩) ∈ S.1 := by
  obtain ⟨i, p, hS⟩ := D.exists_mem_gluedLoop E S.2
  by_cases hp : isStart ss s (.inr ⟨i, p⟩) = true
  · exact ⟨i, p, hp, hS⟩
  have hS' : .inr (D.arc (.inl ⟨i, p⟩)) ∈ S.1 :=
    (D.mem_loop_iff (fun i => (E i).arc_arc) S.2 hS).2 (.rel _ _ (.inl rfl))
  have hdir := hD (.inl ⟨i, p⟩)
  generalize D.arc (.inl ⟨i, p⟩) = y at hS' hdir
  rcases y with ⟨i', p'⟩ | o
  · exact ⟨i', p', hdir.trans (by simpa [isStart] using hp), hS'⟩
  · exact absurd hS' (((@Finset.mem_filter _ _ (_) _ _).1 S.2).2 (.inr o))

/-- A composite in the official description is one of directed diagrams with regions. -/
theorem oriented_isComposite_of_isSubst
    {C : Canon.OrientedPlanarArcDiagram (k := compHoles fun i j => (ts i j).length)
      (fun p => (ts (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2).get) s.get}
    {D : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get}
    {E : ∀ i, Canon.OrientedPlanarArcDiagram (fun j => (ts i j).get) (ss i).get}
    (h : (toOrientedDiagram D).IsSubst (fun i => toOrientedDiagram (E i)) finSigmaFinEquiv
      (toOrientedDiagram C)) :
    Canon.OrientedPlanarArcDiagram.IsComposite (s' := fun i j => (ts i j).get) C D E := by
  obtain ⟨t, ht⟩ := Quotient.exists_rep C.2
  obtain ⟨u, hu⟩ := Quotient.exists_rep D.2
  choose v hv using fun i => Quotient.exists_rep (E i).2
  rw [toOrientedDiagram_eq ht, toOrientedDiagram_eq hu, funext fun i => toOrientedDiagram_eq (hv i),
    OrientedPlanarArcDiagram.isSubst_mk_iff] at h
  obtain ⟨hcode, J, hJ, hL⟩ := h
  have hC : C.toArcCode = D.toArcCode.comp fun i => (E i).toArcCode :=
    equivDrawable.injective (Subtype.ext (hcode.trans (toArcDiagram_comp _ _).symm))
  have hg := isGluing_of_isGluing hJ
  let π := fun a => J (.inl a)
  let π' := fun i a => J (.inr ⟨i, a⟩)
  let side := fun z => orientedSide
    (glueOut (fun i => (ss i).get) s.get (fun i j => (ts i j).get) z)
    (sidesOf (τ := innerTurn fun i j => (ts i j).length) u.region (fun i => (v i).region) π π' z)
  let X := Fin D.toArcCode.numFreeCircles ⊕ (Σ i, Fin (E i).toArcCode.numFreeCircles) ⊕
    {S // S ∈ D.toArcCode.loops fun i => (E i).toArcCode.arc}
  let f : X → Bool → Fin t.numRegions := Sum.elim (fun i b => π (u.circleRegion i b))
    (Sum.elim (fun x b => π' x.1 ((v x.1).circleRegion x.2 b))
      fun S => side (D.toArcCode.gluedLoopPoint (fun i => (E i).toArcCode) S))
  have hloop : ∀ (S : {S // S ∈ D.toArcCode.loops fun i => (E i).toArcCode.arc}) (i p b),
      .inr (.inl ⟨i, p⟩) ∈ S.1 → f (.inr (.inr S)) b =
        π (u.region (.inl ⟨i, if b = (ss i).get p then p else finRotate _ p⟩)) := by
    intro S i p b hS
    refine (Canon.OrientedPlanarArcDiagram.orientedSide_of_glueSetoid D.isDirected
      (fun i => (E i).isDirected) (π := π) (π' := π') ⟨hg.1, hg.2.1⟩
      ((D.toArcCode.mem_loop_iff (fun i => (E i).toArcCode.arc_arc) S.2
        (D.toArcCode.gluedLoopPoint_mem _ S)).1 hS) b).trans ?_
    exact orientedSide_not _ b (fun q => π (u.region (.inl ⟨i, q⟩))) p _
  have hstarts : ∀ (S : {S // S ∈ D.toArcCode.loops fun i => (E i).toArcCode.arc}) (i p),
      isStart ss s (.inr ⟨i, p⟩) = true → .inr (.inl ⟨i, p⟩) ∈ S.1 →
        f (.inr (.inr S)) false = J (.inl ((record D.toArcCode u).region (.inr ⟨i, p⟩))) ∧
        f (.inr (.inr S)) true = J (.inl ((record D.toArcCode u).region
          ((record D.toArcCode u).toArcDiagram.pair (.inr ⟨i, p⟩)))) := by
    intro S i p hstart hS
    have hp : (ss i).get p = false := by simpa [isStart] using hstart
    rw [hloop S i p _ hS, hloop S i p _ hS, hp, region_pair]
    exact ⟨rfl, rfl⟩
  obtain ⟨e, he⟩ := exists_equiv_of_values (X := X)
    ((D.toArcCode.compClosedArcEquiv fun i => (E i).toArcCode).trans
      (finCongr (congrArg Canon.ArcCode.numFreeCircles hC.symm)))
    (g := fun i => (t.circleSides i, t.circleRegion i true))
    (f := fun x => (s(f x false, f x true), f x true))
    (fun i j h => (record C.toArcCode t).sides_injective (congrArg Prod.fst h)) fun b => by
      refine (exists_congr fun _ => Prod.ext_iff).trans ((hL b.1 b.2).trans ?_)
      rw [Sum.exists, Sum.exists, Sigma.exists]
      refine or_congr (exists_congr fun i => ⟨fun h => Prod.ext h.1 h.2,
        fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩) (or_congr (exists_congr fun i =>
          exists_congr fun c => ⟨fun h => Prod.ext h.1 h.2,
            fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩) ?_)
      constructor
      · rintro ⟨i, p, hp, hstart, h₁, h₂⟩
        obtain ⟨S, hS⟩ := (onSubstLoop_iff _ _ _ _).1 hp
        obtain ⟨h₃, h₄⟩ := hstarts S i p hstart hS
        refine ⟨S, Prod.ext ?_ (h₄.trans h₂)⟩
        rw [h₃, h₄]
        exact h₁
      · rintro ⟨S, rfl⟩
        obtain ⟨i, p, hstart, hS⟩ := exists_start_mem D.isDirected S
        obtain ⟨h₃, h₄⟩ := hstarts S i p hstart hS
        refine ⟨i, p, (onSubstLoop_iff _ _ _ _).2 ⟨S, hS⟩, hstart, ?_, h₄.symm⟩
        rw [h₃, h₄]
        rfl
  have he' : ∀ x b, t.circleRegion (e x) b = f x b := fun x b => by
    have h₁ : t.circleRegion (e x) true = f x true := congrArg Prod.snd (he x)
    have h₀ : s(t.circleRegion (e x) false, t.circleRegion (e x) true) = s(f x false, f x true) :=
      congrArg Prod.fst (he x)
    rw [h₁] at h₀
    cases b
    exacts [Sym2.congr_left.1 h₀, h₁]
  exact ⟨hC, t, u, v, ht, hu, hv, _, _, e, hg, fun i b => he' _ b, fun i c b => he' _ b,
    fun S i j b hS => (he' _ b).trans (hloop S i j b hS)⟩

/-- **Composites of oriented planar arc diagrams are the same in both descriptions.** -/
theorem oriented_isSubst_iff
    {C : Canon.OrientedPlanarArcDiagram (k := compHoles fun i j => (ts i j).length)
      (fun p => (ts (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2).get) s.get}
    {D : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get}
    {E : ∀ i, Canon.OrientedPlanarArcDiagram (fun j => (ts i j).get) (ss i).get} :
    (toOrientedDiagram D).IsSubst (fun i => toOrientedDiagram (E i)) finSigmaFinEquiv
        (toOrientedDiagram C) ↔
      Canon.OrientedPlanarArcDiagram.IsComposite (s' := fun i j => (ts i j).get) C D E := by
  refine ⟨oriented_isComposite_of_isSubst, fun h => ?_⟩
  obtain ⟨F, hF⟩ := (toOrientedDiagram D).exists_isSubst (fun i => toOrientedDiagram (E i))
    finSigmaFinEquiv
  obtain ⟨C', rfl⟩ := orientedEquiv.surjective F
  have h' : C = C' := Canon.OrientedPlanarArcDiagram.IsComposite.unique
    (s' := fun i j => (ts i j).get) h (oriented_isComposite_of_isSubst hF)
  rw [h']
  exact hF

/-- **The chosen composite of oriented planar arc diagrams is the result of placing them into the
holes.** -/
theorem oriented_isSubst_iff_eq_comp
    {F : OrientedPlanarArcDiagram (Fin (∑ i, d' i))
      (fun p => ts (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) s}
    {D : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get}
    {E : ∀ i, Canon.OrientedPlanarArcDiagram (fun j => (ts i j).get) (ss i).get} :
    (toOrientedDiagram D).IsSubst (fun i => toOrientedDiagram (E i)) finSigmaFinEquiv F ↔
      F = toOrientedDiagram
        (Canon.OrientedPlanarArcDiagram.comp (s' := fun i j => (ts i j).get) D E) := by
  have h := oriented_isSubst_iff.2 (Canon.OrientedPlanarArcDiagram.comp_isComposite
    (s' := fun i j => (ts i j).get) D E)
  exact ⟨fun hF => hF.unique h, fun hF => hF ▸ h⟩

end Oriented

end PlanarArc

end Published3.Links
