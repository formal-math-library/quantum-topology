import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimSplitting
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationWellPointed

/-!
# Subfunctors of cube functors and their cofibre sequences

Sets of generators of a cube functor that its spans lead only into themselves give a subfunctor,
and the other generators give a quotient functor. A refinement restricts to both, and the
realisations of the subfunctor, the functor and the quotient form a cofibre sequence.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval
open Set

namespace BurnsideCubeFunctor

variable {n : ℕ} (F : BurnsideCubeFunctor n)

/-- The spans lead from the chosen generators only to chosen generators. -/
def IsStable (S : ∀ v, Set (F.obj v)) : Prop :=
  ∀ {u v : CubeVertex n} {h : v < u} (a : F.hom u v h), F.src a ∈ S u → F.tgt a ∈ S v

variable {F} {S : ∀ v, Set (F.obj v)} (hS : F.IsStable S)

include hS in
/-- The middle of a composable pair from a chosen generator is chosen. -/
theorem IsStable.src_mem_left {u v w : CubeVertex n} {huv : v < u} {hvw : w < v}
    (p : {p : F.hom v w hvw × F.hom u v huv // F.src p.1 = F.tgt p.2})
    (h : F.src p.1.2 ∈ S u) : F.src p.1.1 ∈ S v :=
  p.2 ▸ hS _ h

/-- The subfunctor on a stable set of generators. -/
def sub : BurnsideCubeFunctor n where
  obj v := S v
  hom u v h := {a : F.hom u v h // F.src a ∈ S u}
  finite_obj v := inferInstanceAs (Finite {x : F.obj v // x ∈ S v})
  finite_hom u v h := inferInstanceAs (Finite {a : F.hom u v h // F.src a ∈ S u})
  src a := ⟨F.src a.1, a.2⟩
  tgt a := ⟨F.tgt a.1, hS a.1 a.2⟩
  comp huv hvw :=
    { toFun := fun p => ⟨F.comp huv hvw ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩, by
        rw [F.src_comp]; exact p.1.2.2⟩
      invFun := fun a =>
        ⟨(⟨((F.comp huv hvw).symm a.1).1.1, hS.src_mem_left _ (by
            rw [← F.src_comp huv hvw, Equiv.apply_symm_apply]; exact a.2)⟩,
          ⟨((F.comp huv hvw).symm a.1).1.2, by
            rw [← F.src_comp huv hvw, Equiv.apply_symm_apply]; exact a.2⟩),
          Subtype.ext ((F.comp huv hvw).symm a.1).2⟩
      left_inv := fun p => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;> simp
      right_inv := fun a => Subtype.ext ((F.comp huv hvw).apply_symm_apply a.1) }
  src_comp huv hvw p := Subtype.ext (F.src_comp huv hvw _)
  tgt_comp huv hvw p := Subtype.ext (F.tgt_comp huv hvw _)
  comp_assoc huv hvw hwx a b c hab hbc := Subtype.ext (F.comp_assoc huv hvw hwx a.1 b.1 c.1
    (congrArg Subtype.val hab) (congrArg Subtype.val hbc))

include hS in
/-- A span that ends outside the chosen generators begins outside them. -/
theorem IsStable.src_notMem {u v : CubeVertex n} {h : v < u} (a : F.hom u v h)
    (ha : F.tgt a ∉ S v) : F.src a ∉ S u :=
  fun hs => ha (hS a hs)

/-- The quotient functor on the other generators. -/
def quot : BurnsideCubeFunctor n where
  obj v := {x : F.obj v // x ∉ S v}
  hom u v h := {a : F.hom u v h // F.tgt a ∉ S v}
  finite_obj v := inferInstance
  finite_hom u v h := inferInstance
  src a := ⟨F.src a.1, hS.src_notMem a.1 a.2⟩
  tgt a := ⟨F.tgt a.1, a.2⟩
  comp huv hvw :=
    { toFun := fun p => ⟨F.comp huv hvw ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩, by
        rw [F.tgt_comp]; exact p.1.1.2⟩
      invFun := fun a =>
        ⟨(⟨((F.comp huv hvw).symm a.1).1.1, by
            rw [← F.tgt_comp huv hvw, Equiv.apply_symm_apply]; exact a.2⟩,
          ⟨((F.comp huv hvw).symm a.1).1.2, by
            rw [← ((F.comp huv hvw).symm a.1).2]
            refine hS.src_notMem _ ?_
            rw [← F.tgt_comp huv hvw, Equiv.apply_symm_apply]; exact a.2⟩),
          Subtype.ext ((F.comp huv hvw).symm a.1).2⟩
      left_inv := fun p => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;> simp
      right_inv := fun a => Subtype.ext ((F.comp huv hvw).apply_symm_apply a.1) }
  src_comp huv hvw p := Subtype.ext (F.src_comp huv hvw _)
  tgt_comp huv hvw p := Subtype.ext (F.tgt_comp huv hvw _)
  comp_assoc huv hvw hwx a b c hab hbc := Subtype.ext (F.comp_assoc huv hvw hwx a.1 b.1 c.1
    (congrArg Subtype.val hab) (congrArg Subtype.val hbc))

end BurnsideCubeFunctor

namespace SphereWedge

variable {k : ℕ} {A A' X X' Y Y' : Type}

/-- The map of wedges given by a partial map of the spheres; the others are collapsed. -/
def partialMap (f : X → Option X') : C(SphereWedge k X, SphereWedge k X') where
  toFun := Quot.lift
    (Sum.elim (fun z => (f z.1).elim base fun x => mk x z.2) fun _ => base) (by
    rintro _ _ ⟨⟨x, p⟩, rfl, rfl, hp⟩
    show (f x).elim base (fun x => mk x p) = base
    rcases f x with - | x'
    exacts [rfl, mk_eq_base hp])
  continuous_toFun := continuous_quot_lift _ (continuous_sum_dom.2
    ⟨continuous_sigma fun x => by
      show Continuous fun p : Fin k → I => (f x).elim base fun x => mk x p
      rcases f x with - | x'
      exacts [continuous_const, continuous_mk x'], continuous_const⟩)

/-- A partial map on a point of a sphere. -/
theorem partialMap_mk (f : X → Option X') (x : X) (p : Fin k → I) :
    partialMap f (mk x p) = (f x).elim base fun x => mk x p := rfl

/-- A partial map keeps the base point. -/
theorem partialMap_base (f : X → Option X') : partialMap (k := k) f base = base := rfl

/-- Partial maps of spheres that match the boxes commute with box maps. -/
theorem boxMap_partialMap {s : A → X} {s' : A' → X'} (t : A → Y) (t' : A' → Y')
    (e : BoxSpace k s) (e' : BoxSpace k s') (f : X → Option X') (g : Y → Option Y')
    (h₁ : ∀ a y', g (t a) = some y' → ∃ a', f (s a) = some (s' a') ∧ e'.box a' = e.box a)
    (h₂ : ∀ a' x, f x = some (s' a') →
      ∃ a, s a = x ∧ g (t a) = some (t' a') ∧ e.box a = e'.box a')
    (z : SphereWedge k X) :
    boxMap t' e' (partialMap f z) = partialMap g (boxMap t e z) := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨x, p⟩ | u
    swap
    · rfl
    show boxMap t' e' (partialMap f (mk x p)) = partialMap g (boxMap t e (mk x p))
    rw [partialMap_mk, boxMap_mk]
    rcases hfx : f x with - | x'
    · show base = partialMap g (boxMapAux t e x p)
      by_cases h : ∃ a, s a = x ∧ (fun i => (p i : ℝ)) ∈ (e.box a).openSet
      · obtain ⟨a, ha, hp⟩ := h
        rw [boxMapAux_of_mem t e ha (openSet_subset_toSet _ hp), partialMap_mk]
        rcases hg : g (t a) with - | y'
        · rfl
        · obtain ⟨a', ha', -⟩ := h₁ a y' hg
          rw [ha, hfx] at ha'
          cases ha'
      · rw [boxMapAux, dif_neg h, partialMap_base]
    · show boxMapAux t' e' x' p = partialMap g (boxMapAux t e x p)
      by_cases h : ∃ a', s' a' = x' ∧ (fun i => (p i : ℝ)) ∈ (e'.box a').openSet
      · obtain ⟨a', rfl, hp⟩ := h
        obtain ⟨a, ha, hg, hbox⟩ := h₂ a' x hfx
        rw [boxMapAux_of_mem t' e' rfl (openSet_subset_toSet _ hp),
          boxMapAux_of_mem t e ha (openSet_subset_toSet _ (hbox ▸ hp)), partialMap_mk, hg, hbox]
        rfl
      · rw [boxMapAux, dif_neg h]
        by_cases h' : ∃ a, s a = x ∧ (fun i => (p i : ℝ)) ∈ (e.box a).openSet
        · obtain ⟨a, ha, hp⟩ := h'
          rw [boxMapAux_of_mem t e ha (openSet_subset_toSet _ hp), partialMap_mk]
          rcases hg : g (t a) with - | y'
          · rfl
          · obtain ⟨a', ha', hbox⟩ := h₁ a y' hg
            rw [ha, hfx] at ha'
            exact absurd ⟨a', (Option.some.inj ha').symm, hbox ▸ hp⟩ h
        · rw [boxMapAux, dif_neg h', partialMap_base]

end SphereWedge

namespace SpatialRefinement

variable {n k : ℕ} {F : BurnsideCubeFunctor n} {S : ∀ v, Set (F.obj v)} (hS : F.IsStable S)

/-- The refinement of a subfunctor. -/
def sub (r : SpatialRefinement F k) : SpatialRefinement (BurnsideCubeFunctor.sub hS) k where
  boxes hc :=
    ⟨fun t => ⟨fun a => (r.boxes hc t).box a.1, fun _ => (r.boxes hc t).subset_unit _,
      fun _ _ hne hs => (r.boxes hc t).disjoint _ _ (fun e => hne (Subtype.ext e))
        (congrArg Subtype.val hs)⟩,
      BoxSpace.isInducing_box.continuous_iff.2 (continuous_pi fun a =>
        (BoxSpace.continuous_box a.1).comp (r.boxes hc).continuous)⟩
  boxes_one hc i t ht a := r.boxes_one hc i t ht a.1
  boxes_zero hc i t ht a b hab := r.boxes_zero hc i t ht a.1 b.1 (congrArg Subtype.val hab)

/-- The refinement of a quotient functor. -/
def quot (r : SpatialRefinement F k) : SpatialRefinement (BurnsideCubeFunctor.quot hS) k where
  boxes hc :=
    ⟨fun t => ⟨fun a => (r.boxes hc t).box a.1, fun _ => (r.boxes hc t).subset_unit _,
      fun _ _ hne hs => (r.boxes hc t).disjoint _ _ (fun e => hne (Subtype.ext e))
        (congrArg Subtype.val hs)⟩,
      BoxSpace.isInducing_box.continuous_iff.2 (continuous_pi fun a =>
        (BoxSpace.continuous_box a.1).comp (r.boxes hc).continuous)⟩
  boxes_one hc i t ht a := r.boxes_one hc i t ht a.1
  boxes_zero hc i t ht a b hab := r.boxes_zero hc i t ht a.1 b.1 (congrArg Subtype.val hab)

open Classical in
/-- The inclusion, the projection, the lift and the retraction at an object. -/
def splitMaps (r : SpatialRefinement F k) : ∀ x : CubePlus n,
    C((r.sub hS).diagram.space x, r.diagram.space x) ×
    C(r.diagram.space x, (r.quot hS).diagram.space x) ×
    C((r.quot hS).diagram.space x, r.diagram.space x) ×
    C(r.diagram.space x, (r.sub hS).diagram.space x)
  | some v => (SphereWedge.partialMap fun x => some x.1,
      SphereWedge.partialMap fun x => if h : x ∈ S v then none else some ⟨x, h⟩,
      SphereWedge.partialMap fun x => some x.1,
      SphereWedge.partialMap fun x => if h : x ∈ S v then some ⟨x, h⟩ else none)
  | none =>
    (@ContinuousMap.const _ _ ((r.sub hS).diagram.topologicalSpace none)
        (r.diagram.topologicalSpace none) PUnit.unit,
      @ContinuousMap.const _ _ (r.diagram.topologicalSpace none)
        ((r.quot hS).diagram.topologicalSpace none) PUnit.unit,
      @ContinuousMap.const _ _ ((r.quot hS).diagram.topologicalSpace none)
        (r.diagram.topologicalSpace none) PUnit.unit,
      @ContinuousMap.const _ _ (r.diagram.topologicalSpace none)
        ((r.sub hS).diagram.topologicalSpace none) PUnit.unit)

open HomotopyCoherentDiagram in
/-- The realisations of a subfunctor, the functor and the quotient functor split at each object. -/
def splitting (r : SpatialRefinement F k) :
    Splitting (r.sub hS).diagram r.diagram (r.quot hS).diagram where
  incl :=
    { app := fun x => (r.splitMaps hS x).1
      app_base := by rintro (- | v) <;> rfl
      natural := by
        rintro (- | u) (- | w) m c hc t p
        · exact absurd hc.1 CubePlus.not_lt_star
        · exact absurd hc.1 CubePlus.not_lt_star
        · rfl
        · refine SphereWedge.boxMap_partialMap (BurnsideCubeFunctor.sub hS).tgt F.tgt
            ((r.sub hS).boxes (CubePlus.isChainBetween_toVertex hc) t)
            (r.boxes (CubePlus.isChainBetween_toVertex hc) t)
            (fun x => some x.1) (fun x => some x.1) (fun a _ _ => ⟨a.1, rfl, rfl⟩)
            (fun a' x hx => ?_) p
          obtain hx : x.1 = F.src a' := Option.some.inj hx
          exact ⟨⟨a', hx ▸ x.2⟩, Subtype.ext hx.symm, rfl, rfl⟩ }
  proj :=
    { app := fun x => (r.splitMaps hS x).2.1
      app_base := by rintro (- | v) <;> rfl
      natural := by
        classical
        rintro (- | u) (- | w) m c hc t p
        · exact absurd hc.1 CubePlus.not_lt_star
        · exact absurd hc.1 CubePlus.not_lt_star
        · rfl
        · refine SphereWedge.boxMap_partialMap F.tgt (BurnsideCubeFunctor.quot hS).tgt
            (r.boxes (CubePlus.isChainBetween_toVertex hc) t)
            ((r.quot hS).boxes (CubePlus.isChainBetween_toVertex hc) t)
            (fun x => if h : x ∈ S u then none else some ⟨x, h⟩)
            (fun x => if h : x ∈ S w then none else some ⟨x, h⟩) (fun a y h => ?_)
            (fun a' x hx => ?_) p
          · by_cases ha : F.tgt a ∈ S _
            · rw [dif_pos ha] at h; cases h
            · exact ⟨⟨a, ha⟩, dif_neg (hS.src_notMem a ha), rfl⟩
          · by_cases hs : x ∈ S _
            · rw [dif_pos hs] at hx; cases hx
            · rw [dif_neg hs] at hx
              exact ⟨a'.1, (congrArg Subtype.val (Option.some.inj hx)).symm, dif_neg a'.2, rfl⟩ }
  sect x := (r.splitMaps hS x).2.2.1
  retr x := (r.splitMaps hS x).2.2.2
  retr_incl := by
    classical
    rintro (- | v) p
    · rfl
    induction p using Quot.ind with
    | mk q =>
      rcases q with ⟨x, z⟩ | u
      · exact congrArg (fun o => o.elim SphereWedge.base fun x => SphereWedge.mk x z)
          (dif_pos x.2 : (if h : x.1 ∈ S v then some (⟨x.1, h⟩ : S v) else none) = some x)
      · rfl
  proj_incl := by
    classical
    rintro (- | v) p
    · rfl
    induction p using Quot.ind with
    | mk q =>
      rcases q with ⟨x, z⟩ | u
      · exact congrArg (fun o => o.elim SphereWedge.base fun x => SphereWedge.mk x z)
          (dif_pos x.2 : (if h : x.1 ∈ S v then none
            else some (⟨x.1, h⟩ : {y // y ∉ S v})) = none)
      · rfl
  proj_sect := by
    classical
    rintro (- | v) p
    · rfl
    induction p using Quot.ind with
    | mk q =>
      rcases q with ⟨x, z⟩ | u
      · exact congrArg (fun o => o.elim SphereWedge.base fun x => SphereWedge.mk x z)
          (dif_neg x.2 : (if h : x.1 ∈ S v then none
            else some (⟨x.1, h⟩ : {y // y ∉ S v})) = some x)
      · rfl
  sect_base := by rintro (- | v) <;> rfl
  sect_proj := by
    classical
    rintro (- | v) p
    · exact .inr rfl
    induction p using Quot.ind with
    | mk q =>
      rcases q with ⟨x, z⟩ | u
      · by_cases hx : x ∈ S v
        · exact .inl ⟨SphereWedge.mk ⟨x, hx⟩ z, rfl⟩
        · exact .inr (congrArg (fun o => SphereWedge.partialMap (fun y : {y // y ∉ S v} => some y.1)
            (o.elim SphereWedge.base fun y => SphereWedge.mk y z)) (dif_neg hx :
              (if h : x ∈ S v then none else some (⟨x, h⟩ : {y // y ∉ S v})) = some ⟨x, hx⟩))
      · exact .inr rfl

/-- The realisations of a subfunctor, the functor and the quotient functor form a cofibre
sequence. -/
theorem isCofibreSequence (r : SpatialRefinement F k) :
    IsCofibreSequence (r.splitting hS).incl.hocolimMap (r.splitting hS).proj.hocolimMap
      (Realization.basePoint (r.sub hS)) (Realization.basePoint r)
      (Realization.basePoint (r.quot hS)) :=
  (r.splitting hS).isCofibreSequence r.radialCells

end SpatialRefinement

end Canon.LinkHomology

end
