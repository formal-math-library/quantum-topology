import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CloseUpEquiv
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CupFilling
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.CutSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelIso
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MirrorCurves
import Canon.Other.Proofs.LinkHomology.BarNatan.ArcDiagramAction

/-!
# Bending cobordisms round the mirror of a state

The cobordisms from a state of a tangle code to any smoothing are those from nothing to the mirror
outside filled with that smoothing, curve by curve. The bend of the identity is the cap, and the
bend of a cobordism is the cap followed by the cobordism inserted beside identities.

## Main definitions

* `Canon.BarNatan.bendCobordism`, `Canon.BarNatan.bendLinear`: the bijections;

## Main results

* `Canon.BarNatan.bendCobordism_eq_comp`: bending is insertion beside the cap.
-/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Canon.BarNatan

open ComponentData Sum Cobordism UnorientedVirtualTangleDiagram ArcCode

/-- The curves of a cobordism from nothing to circles are these circles. -/
def closedCurveEquiv (F : Smoothing 0) : BoundaryCurve Smoothing.empty F ≃ F.Circle where
  toFun := Sum.elim (fun c : Fin 0 => c.elim0) (Sum.elim id fun C => False.elim
    (by obtain ⟨i, -, -⟩ := Finset.mem_image.1 C.2; exact i.elim0))
  invFun c := inr (inl c)
  left_inv := by
    rintro (c | c | ⟨C, hC⟩)
    · exact c.elim0
    · rfl
    · obtain ⟨i, -, -⟩ := Finset.mem_image.1 hC
      exact i.elim0
  right_inv _ := rfl

variable {b N : ℕ} {W : VirtualTangleDiagram b} (hW : W.IsPlanar)
  {e : Fin W.numCrossings ≃ Fin N} (A : ArcCode (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0)
  {B : Finset (Fin W.numCrossings)} {E : Fin N → Smoothing 4} (T : Smoothing b)
  (hA : W.IsMirrorAlong e A) (hE : IsMirrorState W e B E)

/-- The curves seen from the filled mirror are those of the cobordisms. -/
def bendCurveEquiv :
    BoundaryCurve Smoothing.empty (A.fillSmoothing (mirrorFamily T E)) ≃
      BoundaryCurve (stateSmoothing hW B) T :=
  (closedCurveEquiv _).trans (Equiv.ofBijective _ (mirrorCurve_bijective hW hA hE))

/-- A cobordism from the state bent round the mirror. -/
def bendCobordism (f : Cobordism (stateSmoothing hW B) T) :
    Cobordism Smoothing.empty (A.fillSmoothing (mirrorFamily T E)) :=
  ((relabel (S := Smoothing.ofCircles _) (T := Smoothing.ofCircles _)
    (bendCurveEquiv hW A T hA hE) rfl).comp f.closeUp).openDown

/-- The atom standing for a label of the filled mirror. -/
def mirrorAtom : Atom Smoothing.empty (A.fillSmoothing (mirrorFamily T E)) →
    Atom (stateSmoothing hW B) T :=
  Sum.elim (fun c : Fin 0 => c.elim0) (Sum.elim (circleAtom hW A T hA hE) fun i => i.elim0)

theorem exists_curveLabel_mirrorAtom (x : Atom (stateSmoothing hW B) T) :
    ∃ a, curveLabel (mirrorAtom hW A T hA hE a) = curveLabel x := by
  obtain ⟨z, hz⟩ := (mirrorCurve_bijective hW hA hE).2 (curveOf x)
  exact ⟨inr (inl z), congrArg inl hz⟩

theorem bendCobordism_components (f : Cobordism (stateSmoothing hW B) T) :
    (bendCobordism hW A T hA hE f).components =
      f.components.map fun p => p.closeUp.comap (curveLabel ∘ mirrorAtom hW A T hA hE) := by
  show Multiset.map _ (Cobordism.comp _ _).components = _
  rw [relabel_comp_components, Multiset.map_map]
  show (f.components.map ComponentData.closeUp).map _ = _
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ComponentData.ext (Finset.ext fun a => ?_) ?_ rfl
  · rcases a with a | a | a
    · exact a.elim0
    · simp only [Function.comp_apply, ComponentData.openDown, openBoundary, Finset.mem_filter,
        Finset.mem_univ, true_and, map_boundary, Finset.mem_image, mem_comap_boundary]
      constructor
      · rintro ⟨x, hx, hxa⟩
        rcases x with x | x | x
        · have : x = mirrorCurve hW A T hA hE a := by
            have h := inl_injective hxa
            rw [Equiv.symm_apply_eq] at h
            exact h
          subst this
          exact hx
        all_goals exact x.elim0
      · exact fun h => ⟨_, h, congrArg inl ((Equiv.symm_apply_eq _).2 rfl)⟩
    · exact a.elim0
  · simp only [Function.comp_apply, ComponentData.openDown, ComponentData.numArcs]
    rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun i _ => i.elim0)]
    simp

theorem bendCobordism_bijective : Function.Bijective (bendCobordism hW A T hA hE) := by
  let ε := bendCurveEquiv hW A T hA hE
  let pre := fun g : Cobordism (Smoothing.ofCircles (BoundaryCurve (stateSmoothing hW B) T))
      Smoothing.empty => (relabel (S := Smoothing.ofCircles _) (T := Smoothing.ofCircles _) ε
        rfl).comp g
  suffices Function.Bijective pre from
    closeUpEquiv.symm.bijective.comp (this.comp closeUpEquiv.bijective)
  exact Function.bijective_iff_has_inverse.2
    ⟨fun g => (relabel (S := Smoothing.ofCircles _) (T := Smoothing.ofCircles _) ε.symm rfl).comp g,
      fun g => (Cobordism.assoc _ _ g).symm.trans
        ((congrArg (Cobordism.comp · g) (relabel_comp_symm (S := Smoothing.ofCircles _)
          (T := Smoothing.ofCircles _) ε.symm rfl)).trans (Cobordism.id_comp g)),
      fun g => (Cobordism.assoc _ _ g).symm.trans
        ((congrArg (Cobordism.comp · g) (relabel_comp_symm (S := Smoothing.ofCircles _)
          (T := Smoothing.ofCircles _) ε rfl)).trans (Cobordism.id_comp g))⟩

theorem isUndotted_bendCobordism_iff (f : Cobordism (stateSmoothing hW B) T) :
    (bendCobordism hW A T hA hE f).IsUndotted ↔ f.IsUndotted := by
  rw [IsUndotted, bendCobordism_components]
  exact Multiset.forall_mem_map_iff

section comp

/-- An atom of the identity read as one of the cobordisms out of its smoothing. -/
def liftSource {n : ℕ} {S U : Smoothing n} : Atom S S → Atom S U :=
  Sum.elim inl (Sum.elim inl (inr ∘ inr))

theorem curveOf_liftSource {n : ℕ} {S U : Smoothing n} {a a' : Atom S S}
    (h : curveOf a = curveOf a') :
    curveOf (liftSource (U := U) a) = curveOf (liftSource (U := U) a') := by
  rcases a with c | c | i <;> rcases a' with c' | c' | j
  case inr.inr.inr.inr =>
    refine curveOf_wall_eq ?_
    have h' : closureUnder S.arc S.arc i = closureUnder S.arc S.arc j :=
      congrArg Subtype.val (inr_injective (inr_injective h))
    have hij : generatedSetoid S.arc S.arc i j := by
      rw [← mem_closureUnder_iff S.arc.injective S.arc.injective, h',
        mem_closureUnder_iff S.arc.injective S.arc.injective]
    exact hij.mono fun _ _ hxy => .inl (hxy.elim id id)
  all_goals first | (cases h; rfl) | nomatch h

theorem numArcs_cylinder {n : ℕ} {S : Smoothing n} (c : S.Circle) :
    (cylinder c).numArcs = 0 := by
  simp [ComponentData.numArcs, show walls (cylinder c) = ∅ by ext; simp [walls, cylinder]]

theorem numArcs_curtain {n : ℕ} {S : Smoothing n} {i : Fin n} (hi : i < S.arc i) :
    (curtain (S := S) i).numArcs = 1 := by
  have hw : walls (curtain (S := S) i) = {i, S.arc i} := by ext; simp [walls, curtain]
  rw [ComponentData.numArcs, hw, Finset.filter_insert, if_pos hi, Finset.filter_singleton,
    if_neg (by rw [Smoothing.arc_arc]; exact hi.asymm)]
  simp

/-- The pieces of the cap, read on values that are constant on curves. -/
theorem map_bendCobordism_id {V : Type*} [DecidableEq V]
    (ψ : Atom (stateSmoothing hW B) (stateSmoothing hW B) → V)
    (hψ : ∀ a a', curveOf a = curveOf a' → ψ a = ψ a') :
    (bendCobordism hW A (stateSmoothing hW B) hA hE (Cobordism.id _)).components.map
        (ComponentData.map (ψ ∘ mirrorAtom hW A (stateSmoothing hW B) hA hE)) =
      (idComponents (stateSmoothing hW B)).map fun q =>
        ⟨q.boundary.image ψ, q.degree + q.numArcs, q.dots⟩ := by
  rw [bendCobordism_components, Multiset.map_map, id_components]
  refine Multiset.map_congr rfl fun q hq => ComponentData.ext (Finset.ext fun v => ?_) rfl rfl
  have hs := isSurface_idComponents hq
  simp only [Function.comp_apply, map_boundary, Finset.mem_image, mem_comap_boundary]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, (hs.mem_closeUp _).1 ha, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := exists_curveLabel_mirrorAtom hW A _ hA hE x
    exact ⟨a, ha ▸ (hs.mem_closeUp x).2 hx, hψ _ _ (inl_injective ha)⟩

/-- A circle of the smoothing in the hole lies with one outside on a piece of the cap. -/
theorem exists_cap_piece (c : (stateSmoothing hW B).Circle) :
    ∃ p ∈ (bendCobordism hW A (stateSmoothing hW B) hA hE (Cobordism.id _)).components, ∃ w,
      mirrorCurve hW A (stateSmoothing hW B) hA hE (inr w) = inl c ∧
        (inr (inl (inl ⟨0, c⟩)) : Atom Smoothing.empty _) ∈ p.boundary ∧
          (inr (inl (inr w)) : Atom Smoothing.empty _) ∈ p.boundary := by
  obtain ⟨z, hz⟩ := (mirrorCurve_bijective hW hA hE (T := stateSmoothing hW B)).2 (inl c)
  obtain ⟨w, rfl⟩ : ∃ w, inr w = z := by
    rcases z with ⟨i, c'⟩ | w
    · induction i using Fin.cases with
      | zero => nomatch hz
      | succ y => exact ((hE.isEmpty y).false c').elim
    · exact ⟨w, rfl⟩
  have hc : cylinder c ∈ idComponents (stateSmoothing hW B) :=
    Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem cylinder (Finset.mem_univ c)))
  have hs := isSurface_idComponents hc
  refine ⟨(cylinder c).closeUp.comap (curveLabel ∘ mirrorAtom hW A _ hA hE), ?_, w, hz,
    (mem_comap_boundary _).2 ?_, (mem_comap_boundary _).2 ?_⟩
  · rw [bendCobordism_components]
    exact Multiset.mem_map_of_mem _ hc
  · exact (hs.mem_closeUp (inr (inl c))).2 (by simp [cylinder])
  · show (inl (mirrorCurve hW A _ hA hE (inr w)) : CurveAtom _ _) ∈ _
    rw [hz]
    exact (hs.mem_closeUp (inl c)).2 (by simp [cylinder])

/-- Cobordisms at the tangle and at the crossings outside. -/
def mirrorCobordisms {S U : Smoothing b} {E E' : Fin N → Smoothing 4}
    (f : Cobordism S U)
    (F : ∀ y, Cobordism (E y) (E' y)) :
    ∀ i, Cobordism (mirrorFamily S E i) (mirrorFamily U E' i) :=
  Fin.cases f F

/-- A label at the tangle among those of the filled mirror. -/
def tangleLabel {S U : Smoothing b} {E E' : Fin N → Smoothing 4} :
    Atom S U → A.FillLabel (mirrorFamily S E) (mirrorFamily U E') :=
  A.holeLabel (mirrorFamily S E) (mirrorFamily U E') 0

/-- A label at a crossing outside among those of the filled mirror. -/
def outerLabel {S U : Smoothing b} {E E' : Fin N → Smoothing 4}
    (y : Fin N) :
    Atom (E y) (E' y) → A.FillLabel (mirrorFamily S E) (mirrorFamily U E') :=
  A.holeLabel (mirrorFamily S E) (mirrorFamily U E') y.succ

theorem holePieces_mirrorCobordisms {S U : Smoothing b} {E E' : Fin N → Smoothing 4}
    (f : Cobordism S U) (F : ∀ y, Cobordism (E y) (E' y)) :
    A.holePieces (mirrorFamily S E) (mirrorFamily U E')
        (fun i => (mirrorCobordisms f F i).components) =
      f.components.map (ComponentData.map (tangleLabel A (E := E) (E' := E'))) +
        (Finset.univ : Finset (Fin N)).val.bind fun y => (F y).components.map
          (ComponentData.map (outerLabel A (E := E) (E' := E') (S := S) (U := U) y)) := by
  rw [holePieces, Fin.univ_succ, Finset.cons_val, Multiset.cons_bind, Finset.map_val,
    Multiset.bind_map]
  rfl

/-- The curve at a label of the cap with a cobordism inserted beside it. -/
def bendNode : A.FillLabel (mirrorFamily (stateSmoothing hW B) E) (mirrorFamily T E) →
    BoundaryCurve (stateSmoothing hW B) T :=
  Sum.elim (Sum.elim (fun z => curveOf (liftSource (circleAtom hW A _ hA hE z)))
    (Sum.elim (mirrorCurve hW A T hA hE) fun o => o.elim0))
    fun x => curveOf (pointAtom hW e B T (inl x))

theorem bendNode_pointLabel (x : Point (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0) :
    bendNode hW A T hA hE (A.pointLabel _ _ x) = curveOf (pointAtom hW e B T x) := by
  rcases x with x | o
  exacts [rfl, o.elim0]

theorem bendNode_holeLabel (a : Atom (stateSmoothing hW B) T) :
    bendNode hW A T hA hE (tangleLabel A (S := stateSmoothing hW B) (U := T) (E := E) (E' := E) a)
        = curveOf a := by
  rcases a with c | c | i
  exacts [rfl, rfl, curveOf_pointAtom_end hW  i]

theorem bendNode_comp_tangleLabel :
    bendNode hW A T hA hE ∘ tangleLabel A (S := stateSmoothing hW B) (U := T) (E := E) (E' := E) =
        curveOf :=
  funext (bendNode_holeLabel hW A T hA hE)

theorem bendNode_capLabel (a : Atom Smoothing.empty (A.fillSmoothing (mirrorFamily T E))) :
    bendNode hW A T hA hE (A.capLabel a) = curveOf (mirrorAtom hW A T hA hE a) := by
  rcases a with c | c | i
  exacts [c.elim0, rfl, i.elim0]

theorem bendNode_comp_cupLabel :
    bendNode hW A T hA hE ∘ A.cupLabel = (curveOf ∘ liftSource) ∘ mirrorAtom hW A
        (stateSmoothing hW B) hA hE := by
  funext a
  rcases a with c | c | i
  exacts [c.elim0, rfl, i.elim0]

theorem bendNode_loop {C : A.HoleLoop (mirrorFamily (stateSmoothing hW B) E)}
    {x : Point (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0} (hx : x ∈ A.loopPoints _ C) :
    bendNode hW A T hA hE (inl (inl (inr (inl C)))) = curveOf (pointAtom hW e B T x) := by
  have hlift : liftSource (pointAtom hW e B (stateSmoothing hW B) x) = pointAtom hW e B T x := by
    unfold pointAtom
    rcases stateAtom hW B (placeAt W e x) with y | y <;> rfl
  rw [← hlift]
  exact curveOf_liftSource (curveOf_loop hW hA hE hx)

variable (f : Cobordism (stateSmoothing hW B) T)

/-- The pieces of the cap and of the outside, which lie on one curve each. -/
def bendPieces : Multiset (ComponentData
    (A.FillLabel (mirrorFamily (stateSmoothing hW B) E) (mirrorFamily T E))) :=
  (bendCobordism hW A (stateSmoothing hW B) hA hE (Cobordism.id _)).components.map
      (ComponentData.map A.cupLabel) +
    ((Finset.univ : Finset (Fin N)).val.bind (fun y =>
      (Cobordism.id (E y)).components.map
      (ComponentData.map (outerLabel A (S := stateSmoothing hW B) (U := T) (E := E) (E' := E) y)))
      + A.joiningPieces _ _)

theorem bendPieces_add :
    bendPieces hW A T hA hE +
        f.components.map (ComponentData.map
          (tangleLabel A (S := stateSmoothing hW B) (U := T) (E := E) (E' := E))) =
      (bendCobordism hW A (stateSmoothing hW B) hA hE (Cobordism.id _)).components.map
        (ComponentData.map A.cupLabel) +
        A.gluingPieces (mirrorCobordisms f fun y => Cobordism.id (E y)) := by
  show _ = _ + (_ + _)
  rw [holePieces_mirrorCobordisms, bendPieces]
  abel

/-- Beside the cap only the outside adds pieces without degree, each on one curve. -/
theorem bendPieces_rest {z : ComponentData _}
    (hz : z ∈ (Finset.univ : Finset (Fin N)).val.bind (fun y =>
      (Cobordism.id (E y)).components.map
      (ComponentData.map (outerLabel A (S := stateSmoothing hW B) (U := T) (E := E) (E' := E) y)))
      + A.joiningPieces _ _) :
    z.degree = 0 ∧ z.dots = 0 ∧ ∃ v, z.boundary.image (bendNode hW A T hA hE) = {v} := by
  rcases Multiset.mem_add.1 hz with hz | hz
  · obtain ⟨y, -, hz⟩ := Multiset.mem_bind.1 hz
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hz
    rw [id_components] at hq
    rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hq
    · exact ((hE.isEmpty y).false j).elim
    refine ⟨rfl, rfl, curveOf (pointAtom hW e B T (inl ⟨y.succ, j⟩)), ?_⟩
    rw [map_boundary, Finset.image_image, curtain, Finset.image_insert, Finset.image_singleton]
    have h : curveOf (pointAtom hW e B T (inl ⟨y.succ, j⟩)) =
        curveOf (pointAtom hW e B T (inl ⟨y.succ, (E y).arc j⟩)) :=
      (eqvGen_iff_curveOf hW hA hE (T := T)).1
        (.rel _ _ ⟨holePartner (mirrorFamily T E), by simp, rfl⟩)
    show ({curveOf (pointAtom hW e B T (inl ⟨y.succ, j⟩)),
      curveOf (pointAtom hW e B T (inl ⟨y.succ, (E y).arc j⟩))} : Finset _) = _
    rw [← h]
    exact Finset.insert_eq_of_mem (Finset.mem_singleton_self _)
  · exact A.joiningPieces_constant (bendNode hW A T hA hE) (fun x => curveOf (pointAtom hW e B T x))
      (bendNode_pointLabel hW A T hA hE)
      (fun x => ((eqvGen_iff_curveOf hW hA hE (T := T)).1
        (.rel _ _ ⟨A.arc, by simp, rfl⟩)).symm)
      (fun _ => rfl) (fun _ _ => bendNode_loop hW A T hA hE) (fun _ _ => curveOf_loop hW hA hE) hz

theorem exists_gluedTogether_cap (a : A.FillLabel (mirrorFamily (stateSmoothing hW B) E)
    (mirrorFamily T E)) :
    ∃ z, bendNode hW A T hA hE a = mirrorCurve hW A T hA hE z ∧ GluedTogether
      (bendPieces hW A T hA hE + f.components.map (ComponentData.map
        (tangleLabel A (S := stateSmoothing hW B) (U := T) (E := E) (E' := E))))
      a (inl (inr (inl z))) := by
  set X := bendPieces hW A T hA hE + f.components.map (ComponentData.map
    (tangleLabel A (S := stateSmoothing hW B) (U := T) (E := E) (E' := E))) with hXdef
  have hJ : A.joiningPieces _ _ ≤ X :=
    ((Multiset.le_add_left _ _).trans (Multiset.le_add_left _ _)).trans (Multiset.le_add_right _ _)
  have of_point : ∀ x, ∃ z, bendNode hW A T hA hE (A.pointLabel _ _ x) =
      mirrorCurve hW A T hA hE z ∧
      GluedTogether X (A.pointLabel _ _ x) (inl (inr (inl z))) := fun x => by
    obtain ⟨C, hC⟩ := exists_loopPoints_eq (D := A) (S := mirrorFamily T E) (x := x)
      fun o => o.elim0
    have hx : x ∈ A.loopPoints (mirrorFamily T E) C := hC ▸ mem_orbitSet_self
    exact ⟨inr (inl C), (bendNode_pointLabel hW A T hA hE x).trans (curveOf_loop hW hA hE hx).symm,
      fun Q hQ => (A.gluedTogether_loop_right hJ hx Q hQ).symm⟩
  have outer : ∀ w, ∃ z, bendNode hW A T hA hE (inl (inl (inr w))) = mirrorCurve hW A T hA hE z ∧
      GluedTogether X (inl (inl (inr w))) (inl (inr (inl z))) := by
    rintro (C | c)
    · obtain ⟨x, hx⟩ := A.loopPoints_nonempty C
      obtain ⟨z, hz, hg⟩ := of_point x
      exact ⟨z, (bendNode_loop hW A T hA hE hx).trans
        ((bendNode_pointLabel hW A T hA hE x).symm.trans hz),
        fun Q hQ => (A.gluedTogether_loop_left hJ hx Q hQ).trans (hg Q hQ)⟩
    · exact ⟨inr (inr c), rfl, A.gluedTogether_free hJ c⟩
  rcases a with (w | z | o) | x
  · rcases w with ⟨i, c⟩ | w
    swap
    · exact outer w
    induction i using Fin.cases with
    | zero =>
      obtain ⟨p, hp, w, hw, hc, hw'⟩ := exists_cap_piece hW A hA hE c
      obtain ⟨z, hz, hg⟩ := outer w
      have hpX : p.map A.cupLabel ∈ X :=
        Multiset.mem_add.2 (.inl (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hp))))
      refine ⟨z, ?_, fun Q hQ => (GluedTogether.of_mem hpX (Finset.mem_image_of_mem _ hc)
        (Finset.mem_image_of_mem _ hw') Q hQ).trans (hg Q hQ)⟩
      rw [← hz]
      exact (curveOf_liftSource (a := circleAtom hW A _ hA hE (inr w)) (a' := inl c) hw).symm
    | succ y => exact ((hE.isEmpty y).false c).elim
  · exact ⟨z, rfl, fun _ _ => Iff.rfl⟩
  · exact o.elim0
  · exact of_point (inl x)

/-- Bending is inserting beside the cap. -/
theorem bendCobordism_eq_comp :
    bendCobordism hW A T hA hE f =
      (bendCobordism hW A (stateSmoothing hW B) hA hE (Cobordism.id _)).comp
        (A.fillCobordism (mirrorCobordisms f fun y => Cobordism.id (E y))) := by
  classical
  let S := stateSmoothing hW B
  let g := bendCobordism hW A S hA hE (Cobordism.id _)
  have hG : (g.components.map (ComponentData.map A.cupLabel)).map
      (ComponentData.map (bendNode hW A T hA hE)) =
      (idComponents S).map fun q =>
        ⟨q.boundary.image (curveOf ∘ liftSource), q.degree + q.numArcs, q.dots⟩ := by
    rw [Multiset.map_map, ← map_bendCobordism_id hW A hA hE (curveOf ∘ liftSource)
      fun _ _ => curveOf_liftSource]
    refine Multiset.map_congr rfl fun p _ => ?_
    rw [Function.comp_apply, ComponentData.map_map, bendNode_comp_cupLabel]
  have hzero : ∀ z ∈ bendPieces hW A T hA hE, ∃ v, z.boundary.image (bendNode hW A T hA hE) =
      {v} := by
    intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    · have h := Multiset.mem_map_of_mem (ComponentData.map (bendNode hW A T hA hE)) hz
      rw [hG] at h
      obtain ⟨q, hq, e'⟩ := Multiset.mem_map.1 h
      rw [show z.boundary.image (bendNode hW A T hA hE) =
          (z.map (bendNode hW A T hA hE)).boundary from rfl, ← e']
      rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hq <;>
        simp only [cylinder, curtain, Finset.image_insert, Finset.image_singleton]
      · exact ⟨inl i, Finset.insert_eq_of_mem (Finset.mem_singleton.2 rfl)⟩
      · exact ⟨_, Finset.insert_eq_of_mem (Finset.mem_singleton.2
          (curveOf_wall_eq (.rel _ _ (.inl rfl))))⟩
    · exact (bendPieces_rest hW A T hA hE hz).2.2
  have hmem : ∀ p ∈ f.components, ∀ x : Atom S T,
      curveOf x ∈ p.boundary.image curveOf ↔ x ∈ p.boundary := fun p hp x => by
    refine Iff.trans ?_ ((f.isSurface p hp).mem_closeUp x)
    simp only [ComponentData.closeUp, Finset.mem_image, curveLabel_eq, inl.injEq]
  have hone : ∀ v, (f.components.map (ComponentData.map
      (tangleLabel A (S := S) (U := T) (E := E) (E' := E)))).countP
        (fun p => v ∈ p.boundary.image (bendNode hW A T hA hE)) = 1 := by
    intro v
    obtain ⟨a, rfl⟩ := curveOf_surjective v
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    refine Eq.trans ?_ (f.countP_eq_one a)
    refine Multiset.countP_congr rfl fun p hp => propext ?_
    rw [map_boundary, Finset.image_image, bendNode_comp_tangleLabel]
    exact hmem p hp a
  refine Cobordism.ext ?_
  rw [comp_fillCobordism_components, ← bendPieces_add hW A T hA hE f,
    amalgamate_constant_add (bendNode hW A T hA hE) (fun a a' h => ?_) hzero hone,
        bendCobordism_components,
    Multiset.map_map, Multiset.map_map]
  · refine Multiset.map_congr rfl fun p hp => ?_
    have himage : (p.boundary.image (tangleLabel A (S := S) (U := T) (E := E) (E' := E))).image
        (bendNode hW A T hA hE) =
        p.boundary.image curveOf := by
      rw [Finset.image_image, bendNode_comp_tangleLabel]
    have hsum : ∀ (w : ComponentData _ → ℤ), (∀ z, z.degree = 0 ∧ z.dots = 0 → w z = 0) →
        (((bendPieces hW A T hA hE).filter fun z => z.boundary.image (bendNode hW A T hA hE) ⊆
          p.boundary.image curveOf).map w).sum =
        (((g.components.map (ComponentData.map A.cupLabel)).filter fun z =>
            z.boundary.image (bendNode hW A T hA hE) ⊆
          p.boundary.image curveOf).map w).sum := fun w hw => by
      rw [bendPieces, Multiset.filter_add, Multiset.map_add, Multiset.sum_add, add_eq_left]
      refine Multiset.sum_eq_zero fun d hd => ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hd
      obtain ⟨h, h', -⟩ := bendPieces_rest hW A T hA hE (Multiset.mem_filter.1 hz).1
      exact hw z ⟨h, h'⟩
    refine ComponentData.ext (Finset.ext fun a => ?_) ?_ ?_
    · simp only [Function.comp_apply, mem_comap_boundary, bendNode_capLabel, map_boundary, himage,
        ComponentData.closeUp, Finset.mem_image, curveLabel_eq, inl.injEq]
    · simp only [Function.comp_apply, comap_degree, map_degree, map_boundary, himage]
      show p.degree + (p.numArcs : ℤ) = p.degree + _
      rw [hsum _ fun z hz => hz.1, add_right_inj]
      have key : (((g.components.map (ComponentData.map A.cupLabel)).filter fun z =>
          z.boundary.image (bendNode hW A T hA hE) ⊆ p.boundary.image curveOf).map (·.degree)).sum =
          (((idComponents S).filter fun q => q.boundary.image (curveOf ∘ liftSource) ⊆
            p.boundary.image curveOf).map fun q => q.degree + (q.numArcs : ℤ)).sum := by
        have h := congrArg (fun s => (((s.filter fun z => z.boundary ⊆ p.boundary.image curveOf).map
          (·.degree)).sum)) hG
        simp only [Multiset.filter_map, Multiset.map_map, Function.comp_def, map_boundary,
          map_degree] at h ⊢
        convert h using 4
        congr!
      rw [key, ComponentData.numArcs, idComponents, Multiset.filter_add, Multiset.map_add,
        Multiset.sum_add, Multiset.filter_map, Multiset.map_map, Multiset.filter_map,
        Multiset.map_map, ← Finset.filter_val, ← Finset.filter_val, Finset.filter_filter]
      show _ = ∑ c ∈ _, ((cylinder c).degree + ((cylinder c).numArcs : ℤ)) +
        ∑ i ∈ _, ((curtain (S := S) i).degree + ((curtain (S := S) i).numArcs : ℤ))
      rw [Finset.sum_eq_zero fun c _ => by rw [numArcs_cylinder]; rfl, zero_add,
        Finset.sum_congr rfl fun i hi => show _ = (1 : ℤ) by
          rw [numArcs_curtain (Finset.mem_filter.1 hi).2.1]
          rfl]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
      refine congrArg Finset.card (Finset.ext fun i => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, curtain,
        Finset.image_insert, Finset.image_singleton, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      rw [show curveOf (liftSource (inr (inr (S.arc i)) : Atom S S) : Atom S T) =
        curveOf (inr (inr i)) from curveOf_wall_eq (.symm _ _ (.rel _ _ (.inl rfl))), mem_walls]
      exact ⟨fun h => ⟨h.2, (hmem p hp _).2 h.1, (hmem p hp _).2 h.1⟩,
        fun h => ⟨(hmem p hp _).1 h.2.2, h.1⟩⟩
    · simp only [Function.comp_apply, comap_dots, map_dots, map_boundary, himage]
      show p.dots = p.dots + _
      refine (Nat.add_zero _).symm.trans (congrArg _ (Multiset.sum_eq_zero fun d hd => ?_).symm)
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hd
      rcases Multiset.mem_add.1 (Multiset.mem_filter.1 hz).1 with hz | hz
      · have h := Multiset.mem_map_of_mem (ComponentData.map (bendNode hW A T hA hE)) hz
        rw [hG] at h
        obtain ⟨q, hq, e'⟩ := Multiset.mem_map.1 h
        exact (congrArg ComponentData.dots e').symm.trans (isUndotted_id S q hq)
      · exact (bendPieces_rest hW A T hA hE hz).2.1
  · obtain ⟨z, hz, hg₁⟩ := exists_gluedTogether_cap hW A T hA hE f a
    obtain ⟨z', hz', hg₂⟩ := exists_gluedTogether_cap hW A T hA hE f a'
    obtain rfl := (mirrorCurve_bijective hW hA hE).1 (hz.symm.trans (h.trans hz'))
    exact fun Q hQ => (hg₁ Q hQ).trans (hg₂ Q hQ).symm

end comp


section linear

variable {k : Type*} [CommRing k] (R : Set (LocalPicture k))

/-- Renaming circles first is an isomorphism of morphisms. -/
def relabelLinear {S S' U : Smoothing 0} (ε : S.Circle ≃ S'.Circle) :
    LocalHom R S' U ≃ₗ[k] LocalHom R S U :=
  LinearEquiv.ofLinearMap
      (localComp (localClass R (relabel ε (Cobordism.matching_eq_of_isEmpty _ _))))
    (localComp (localClass R (relabel ε.symm (Cobordism.matching_eq_of_isEmpty _ _))))
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, ← localComp_assoc, localComp_localClass]
      exact (congrArg (fun g => localComp (localClass R g) x) (relabel_comp_symm ε _)).trans
        (id_localComp x))
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, ← localComp_assoc, localComp_localClass]
      exact (congrArg (fun g => localComp (localClass R g) x)
        (relabel_comp_symm ε.symm _)).trans (id_localComp x))

/-- Morphisms modulo local relations bent round the mirror. -/
def bendLinear : LocalHom R (stateSmoothing hW B) T ≃ₗ[k]
    LocalHom R Smoothing.empty (A.fillSmoothing (mirrorFamily T E)) :=
  (closeUpLinear _ _ R).trans
    ((relabelLinear R (S := Smoothing.ofCircles _) (S' := Smoothing.ofCircles _)
      (bendCurveEquiv hW A T hA hE)).trans (closeUpLinear _ _ R).symm)

theorem bendLinear_localClass (f : Cobordism (stateSmoothing hW B) T) :
    bendLinear hW A T hA hE R (localClass R f) = localClass R (bendCobordism hW A T hA hE f) := by
  rw [bendLinear, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq,
    closeUpLinear_localClass, closeUpLinear_localClass, bendCobordism,
    Cobordism.closeUp_openDown]
  exact localComp_localClass _ _

end linear

end Canon.BarNatan
