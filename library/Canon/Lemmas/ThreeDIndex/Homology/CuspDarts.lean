/-
The cusp triangulations of an ideal triangulation as dart surfaces, with their normal curves.
-/
import Canon.Lemmas.ThreeDIndex.EdgeEnds
import Canon.Lemmas.ThreeDIndex.Homology.LevelStrip
import Mathlib.Data.Rat.Floor

/-!
# Cusp triangulations as dart surfaces

A wedge is a dart of the cusp triangulation: the corner at the start of its edge.  A normal
multicurve is a system of curves on this surface, and if it is essential no component has the
flux of a rational combination of vertex links.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The cycle of the three last vertices of an ordering. -/
def turnCycle : Perm (Fin 4) :=
  swap 1 2 * swap 2 3

@[simp] theorem turnCycle_zero : turnCycle 0 = 0 := by decide

@[simp] theorem turnCycle_one : turnCycle 1 = 2 := by decide

@[simp] theorem turnCycle_two : turnCycle 2 = 3 := by decide

@[simp] theorem turnCycle_three : turnCycle 3 = 1 := by decide

/-- The next wedge in the same truncation triangle. -/
def turnWedge : Perm T.Wedge where
  toFun s := (s.1, ⟨s.2.1 * turnCycle, by
    rw [Perm.sign_mul, s.2.2, one_mul]; decide⟩)
  invFun s := (s.1, ⟨s.2.1 * turnCycle⁻¹, by
    rw [Perm.sign_mul, s.2.2, one_mul, Perm.sign_inv]; decide⟩)
  left_inv s := Prod.ext rfl (Subtype.ext (by simp))
  right_inv s := Prod.ext rfl (Subtype.ext (by simp))

variable (h : T.IsOrientedIdeal)

/-- The wedge across the side of the truncation triangle opposite to the corner of a wedge. -/
def crossWedge (s : T.Wedge) : T.Wedge :=
  ((T.neighbourSide s.1 (s.2.1 1)).1,
    ⟨T.gluingPerm s.1 (s.2.1 1) * s.2.1 * swap 2 3, by
      rw [Perm.sign_mul, Perm.sign_mul, s.2.2, h.sign_gluingPerm, Perm.sign_swap (by decide)]
      rfl⟩)

/-- The side of the wedge across a side is the neighbouring side. -/
theorem crossWedge_one (s : T.Wedge) :
    ((crossWedge h s).1, (crossWedge h s).2.1 1) = T.neighbourSide s.1 (s.2.1 1) := by
  refine Prod.ext rfl ?_
  simp [crossWedge, Perm.mul_apply, show swap (2 : Fin 4) 3 1 = 1 by decide, gluingPerm_apply_self]

/-- Crossing a side twice gives the wedge back. -/
theorem crossWedge_crossWedge (s : T.Wedge) : crossWedge h (crossWedge h s) = s := by
  have e := crossWedge_one h s
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only at e1 e2
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show (T.neighbourSide (crossWedge h s).1 ((crossWedge h s).2.1 1)).1 = s.1
    rw [e1, e2, neighbourSide_neighbourSide]
  · show T.gluingPerm (crossWedge h s).1 ((crossWedge h s).2.1 1) * (crossWedge h s).2.1 *
      swap 2 3 = s.2.1
    rw [e1, e2, gluingPerm_neighbourSide]
    simp [crossWedge, ← Perm.inv_def, mul_assoc]

/-- The corner of the wedge reached by crossing the side after a corner and turning back. -/
theorem corner_rotate (s : T.Wedge) :
    Wedge.corner T (turnWedge (turnWedge (crossWedge h (turnWedge (turnWedge s))))) =
      ⟨((T.neighbourSide s.1 (s.2.1 3)).1, T.gluingPerm s.1 (s.2.1 3) (s.2.1 0),
        T.gluingPerm s.1 (s.2.1 3) (s.2.1 1)),
        (T.gluingPerm _ _).injective.ne (s.2.1.injective.ne (by decide : (0 : Fin 4) ≠ 1))⟩ := by
  refine Subtype.ext ?_
  simp [Wedge.corner, turnWedge, crossWedge, Perm.mul_apply,
    show swap (2 : Fin 4) 3 0 = 0 by decide, show swap (2 : Fin 4) 3 3 = 2 by decide]

include h in
/-- Gluing a corner across a side keeps its vertex. -/
theorem vertexAt_gluing (t : T.Tet) (b a c : Fin 4) (ha : a ≠ b) (hc : c ≠ b) (hac : a ≠ c) :
    T.vertexAt ⟨((T.neighbourSide t b).1, T.gluingPerm t b a, T.gluingPerm t b c),
      (T.gluingPerm t b).injective.ne hac⟩ = T.vertexAt ⟨(t, a, c), hac⟩ := by
  have := h.2
  obtain ⟨f, β, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, β)).1 = t ∧ (T.side (f, β)).2 = b := by simp [hf]
  cases β
  · exact (Quot.sound ⟨f, rfl, ha, hc, by
      rw [neighbourSide_side_false, gluingPerm_side_false]⟩).symm
  · refine Quot.sound ⟨f, ?_, ?_, ?_, ?_⟩
    · simp [neighbourSide_side_true]
    · simp only [gluingPerm_side_true]
      rw [Ne, Equiv.symm_apply_eq, T.perm_apex]
      exact ha
    · simp only [gluingPerm_side_true]
      rw [Ne, Equiv.symm_apply_eq, T.perm_apex]
      exact hc
    · simp [gluingPerm_side_true]

/-- The cusp triangulations as a dart surface. -/
def cuspDarts : DartSurface T.Wedge (T.Tet × Fin 4) T.CuspVertex where
  next := turnWedge
  glue := crossWedge h
  tri s := (s.1, s.2.1 0)
  vert s := T.vertexAt (Wedge.corner T s)
  next_three s := Prod.ext rfl (Subtype.ext (by
    simp only [turnWedge, Equiv.coe_fn_mk, mul_assoc]
    rw [show turnCycle * (turnCycle * turnCycle) = 1 by decide, mul_one]))
  next_ne s he := by
    have := congrArg (fun x : T.Wedge => x.2.1 1) he
    simp [turnWedge, Perm.mul_apply] at this
  glue_glue := crossWedge_crossWedge h
  glue_ne s he := by
    refine T.neighbourSide_ne s.1 (s.2.1 1) ?_
    rw [← crossWedge_one h s, he]
  tri_next s := by simp [turnWedge, Perm.mul_apply]
  tri_surjective := fun ⟨t, a⟩ => by
    obtain ⟨c, hc⟩ := exists_ne a
    obtain ⟨π, hπ, h0, -⟩ := exists_even_ordering a c hc.symm
    exact ⟨(t, ⟨π, hπ⟩), by simp [h0]⟩
  eq_of_tri_eq := by
    rintro ⟨t, π, hπ⟩ ⟨t', π', hπ'⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    have key : ∀ π π' : Perm (Fin 4), Perm.sign π = 1 → Perm.sign π' = 1 → π 0 = π' 0 →
        π' 1 = π 1 ∨ π' 1 = π 2 ∨ π' 1 = π 3 := by
      intro π π' _ _ h0
      obtain ⟨i, hi⟩ := π.surjective (π' 1)
      fin_cases i
      · exact absurd (π'.injective (hi.symm.trans h0)) (by decide)
      exacts [Or.inl hi.symm, Or.inr (Or.inl hi.symm), Or.inr (Or.inr hi.symm)]
    have hc : Perm.sign turnCycle = 1 := by decide
    rcases key π π' hπ hπ' he with e | e | e
    · exact Or.inl (Prod.ext rfl (Subtype.ext (eq_of_sign_eq_one _ _ hπ' hπ he.symm e)))
    · refine Or.inr (Or.inl (Prod.ext rfl (Subtype.ext
        (eq_of_sign_eq_one _ _ hπ' ?_ ?_ ?_))))
      · simp [turnWedge, hπ, hc]
      · simp [turnWedge, he, Perm.mul_apply]
      · simp [turnWedge, e, Perm.mul_apply]
    · refine Or.inr (Or.inr (Prod.ext rfl (Subtype.ext
        (eq_of_sign_eq_one _ _ hπ' ?_ ?_ ?_))))
      · simp [turnWedge, hπ, hc]
      · simp [turnWedge, he, Perm.mul_apply]
      · simp [turnWedge, e, Perm.mul_apply]
  vert_glue s := by
    have hne : ∀ i j : Fin 4, i ≠ j → s.2.1 i ≠ s.2.1 j := fun i j hij => s.2.1.injective.ne hij
    refine Eq.trans (congrArg T.vertexAt (Subtype.ext ?_)) ((vertexAt_gluing h s.1 (s.2.1 1)
      (s.2.1 0) (s.2.1 2) (hne 0 1 (by decide)) (hne 2 1 (by decide)) (hne 0 2 (by decide))).trans
      (congrArg T.vertexAt (Subtype.ext ?_)))
    · simp [Wedge.corner, turnWedge, crossWedge, Perm.mul_apply,
        show swap (2 : Fin 4) 3 0 = 0 by decide, show swap (2 : Fin 4) 3 3 = 2 by decide]
    · simp [Wedge.corner, turnWedge, Perm.mul_apply]
  vert_surjective v := by
    obtain ⟨x, rfl⟩ := Quot.mk_surjective v
    obtain ⟨s, rfl⟩ := (Wedge.corner_bijective T).2 x
    exact ⟨s, rfl⟩
  vert_connected a b hab := by
    let R : T.Wedge → T.Wedge → Prop := fun x y =>
      y = turnWedge (turnWedge (crossWedge h (turnWedge (turnWedge x))))
    let w : T.Corner → T.Wedge := fun x =>
      (Equiv.ofBijective _ (Wedge.corner_bijective T)).symm x
    have hw : ∀ x, Wedge.corner T (w x) = x := fun x =>
      (Equiv.ofBijective _ (Wedge.corner_bijective T)).apply_symm_apply x
    have hw' : ∀ r, w (Wedge.corner T r) = r := fun r =>
      (Equiv.ofBijective _ (Wedge.corner_bijective T)).symm_apply_apply r
    have hstep : ∀ x y, T.CornerStep x y → Relation.EqvGen R (w x) (w y) := by
      intro x y hxy
      obtain ⟨s, rfl⟩ := (Wedge.corner_bijective T).2 x
      obtain ⟨r, rfl⟩ := (Wedge.corner_bijective T).2 y
      rw [hw', hw']
      obtain ⟨f, ht, ha, hc, hy⟩ := hxy
      simp only [Wedge.corner, Prod.mk.injEq] at ht ha hc hy
      obtain ⟨ht', h0, h1⟩ := hy
      obtain ⟨i, hi⟩ := s.2.1.surjective (T.side (f, false)).2
      have hperm : r.2.1 = T.perm f * s.2.1 * swap 2 3 := by
        refine eq_of_sign_eq_one _ _ r.2.2 ?_ ?_ ?_
        · rw [Perm.sign_mul, Perm.sign_mul, s.2.2, h.2, Perm.sign_swap (by decide)]; rfl
        · simp [h0, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide]
        · simp [h1, Perm.mul_apply, show swap (2 : Fin 4) 3 1 = 1 by decide]
      fin_cases i
      · exact absurd hi ha
      · exact absurd hi hc
      · refine .symm _ _ (.rel _ _ ((Wedge.corner_bijective T).1 ?_))
        have h3 : r.2.1 3 = (T.side (f, true)).2 := by
          rw [hperm]
          simp [Perm.mul_apply, show swap (2 : Fin 4) 3 3 = 2 by decide]
          rw [show s.2.1 2 = _ from hi, T.perm_apex]
        rw [corner_rotate]
        refine Subtype.ext ?_
        simp [Wedge.corner, h3, ht', h0, h1, ht, neighbourSide_side_true, gluingPerm_side_true]
      · refine .rel _ _ ((Wedge.corner_bijective T).1 ?_)
        rw [corner_rotate]
        refine Subtype.ext ?_
        simp [Wedge.corner, show s.2.1 3 = _ from hi, ht', h0, h1, ht, neighbourSide_side_false,
          gluingPerm_side_false]
    suffices ∀ x y, Relation.EqvGen T.CornerStep x y → Relation.EqvGen R (w x) (w y) by
      simpa only [hw'] using this _ _ (Quot.eqvGen_exact hab)
    intro x y hxy
    induction hxy with
    | rel x y hxy => exact hstep x y hxy
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

open Classical in
/-- The cusp triangulations of torus cusps are flat. -/
theorem IsTorusCusped.isFlat_cuspDarts (hT : T.IsTorusCusped) : (cuspDarts hT.1).IsFlat := by
  intro Z hZ
  have hclosed : ∀ x y : T.Tet × Fin 4, Relation.EqvGen T.VertexStep x y → (x ∈ Z ↔ y ∈ Z) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨f, ht, ha, hy⟩ := hxy
      obtain ⟨t, a⟩ := x
      simp only at ht ha hy
      subst ht
      obtain ⟨π, hπ, rfl, h1⟩ := exists_even_ordering a _ ha
      have key : ∀ s : T.Wedge,
          (cuspDarts hT.1).tri s ∈ Z ↔ (cuspDarts hT.1).tri ((cuspDarts hT.1).glue s) ∈ Z := by
        refine fun s => ⟨hZ s, fun hs => ?_⟩
        have := hZ _ hs
        rwa [(cuspDarts hT.1).glue_glue] at this
      have := key ((T.side (f, false)).1, ⟨π, hπ⟩)
      simp only [cuspDarts, crossWedge, h1, neighbourSide_side_false, gluingPerm_side_false,
        Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide] at this
      rw [hy]
      exact this
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  set H := Z.image fun x => T.cuspAt x.1 x.2
  have hmem : ∀ x : T.Tet × Fin 4, x ∈ Z ↔ T.cuspAt x.1 x.2 ∈ H := fun x => by
    refine ⟨fun hx => mem_image_of_mem _ hx, fun hx => ?_⟩
    obtain ⟨y, hy, he⟩ := mem_image.1 hx
    exact (hclosed _ _ (Quot.eqvGen_exact he)).1 hy
  have hV : (univ.filter fun s => (cuspDarts hT.1).tri s ∈ Z).image (cuspDarts hT.1).vert =
      univ.filter fun v => CuspVertex.cusp T v ∈ H := by
    ext v
    obtain ⟨s, rfl⟩ := (cuspDarts hT.1).vert_surjective v
    simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨r, hr, he⟩ => ?_, fun hs => ⟨s, (hmem _).2 hs, rfl⟩⟩
    rw [← he]
    exact (hmem _).1 hr
  have hZ' : Z = univ.filter fun x => T.cuspAt x.1 x.2 ∈ H := by ext x; simpa using hmem x
  rw [hV]
  conv_rhs => rw [hZ']
  rw [card_eq_sum_card_fiberwise (s := univ.filter fun v => CuspVertex.cusp T v ∈ H)
      (f := CuspVertex.cusp T) (t := H) (fun v hv => (mem_filter.1 hv).2),
    card_eq_sum_card_fiberwise (s := univ.filter fun x : T.Tet × Fin 4 => T.cuspAt x.1 x.2 ∈ H)
      (f := fun x => T.cuspAt x.1 x.2) (t := H) (fun v hv => (mem_filter.1 hv).2), mul_sum]
  refine sum_congr rfl fun c hc => ?_
  simp only [filter_filter]
  refine Eq.trans ?_ ((hT.2 c).trans ?_)
  · exact congrArg (2 * ·) (congrArg card (filter_congr fun v _ =>
      and_iff_right_iff_imp.2 fun e => e ▸ hc))
  · exact congrArg card (filter_congr fun x _ =>
      (and_iff_right_iff_imp.2 fun e => e ▸ hc).symm)

namespace NormalMulticurve

variable (γ : T.NormalMulticurve)

/-- A normal multicurve as a system of curves on the cusp triangulations. -/
def toCurves : (cuspDarts h).Curves where
  arcs s := γ.arcs s.1 (s.2.1 0) (s.2.1 1)
  arcs_glue s := by
    have hlist : ∀ r : T.Wedge, (cuspDarts h).sideList not
        (fun s : T.Wedge => γ.arcs s.1 (s.2.1 0) (s.2.1 1)) r =
          sideCrossings γ.arcs r.1 r.2.1 := fun r => by
      simp [DartSurface.sideList, sideCrossings, cuspDarts, turnWedge, Perm.mul_apply]
    rw [hlist, hlist]
    obtain ⟨f, β, hf⟩ := T.exists_side_eq (s.1, s.2.1 1)
    have e1 : s.1 = (T.side (f, β)).1 := by rw [hf]
    have e2 : s.2.1 1 = (T.side (f, β)).2 := by rw [hf]
    cases β
    · have := γ.glue f s.2.1 s.2.2 e2
      simp only [cuspDarts, crossWedge, e2]
      rw [e1, neighbourSide_side_false, gluingPerm_side_false]
      exact this
    · have hπ : Perm.sign ((T.perm f).symm * s.2.1 * swap 2 3) = 1 := by
        rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_symm, s.2.2, h.2,
          Perm.sign_swap (by decide)]
        rfl
      have h1 : ((T.perm f).symm * s.2.1 * swap 2 3 : Perm (Fin 4)) 1 = (T.side (f, false)).2 := by
        simp only [Perm.mul_apply, show swap (2 : Fin 4) 3 1 = 1 by decide, e2,
          Equiv.symm_apply_eq, T.perm_apex]
      have := γ.glue f _ hπ h1
      have hP : T.perm f * ((T.perm f).symm * s.2.1 * swap 2 3) * swap 2 3 = s.2.1 := by
        rw [← Perm.inv_def]; simp [mul_assoc]
      rw [hP] at this
      simp only [cuspDarts, crossWedge, e2]
      rw [e1, neighbourSide_side_true, gluingPerm_side_true, this]
      simp [List.map_reverse, List.map_map, Function.comp_def]

/-- The turning at a wedge is the signed number of arcs at its corner. -/
theorem turn_toCurves (s : T.Wedge) :
    (γ.toCurves h).turn s = γ.cornerTurning s.1 (s.2.1 0) (s.2.1 1) :=
  rfl

/-- The arc of a triangle, a corner and a position, at a wedge. -/
def arcTuple (a : T.Wedge × ℕ) : T.Tet × Fin 4 × Fin 4 × ℕ :=
  (a.1.1, a.1.2.1 0, a.1.2.1 1, a.2)

/-- An arc has one wedge. -/
theorem arcTuple_injective : Function.Injective (arcTuple (T := T)) := by
  intro a b hab
  simp only [arcTuple, Prod.mk.injEq] at hab
  obtain ⟨h1, h2, h3, h4⟩ := hab
  exact Prod.ext
    ((Wedge.corner_bijective T).1 (Subtype.ext (by simp [Wedge.corner, h1, h2, h3]))) h4

/-- The arcs at a crossing, in the two notations. -/
theorem getElem?_crossingArcs (s : T.Wedge) (j : ℕ)
    (hj : j < (γ.toCurves h).counts.sideLen s) :
    ((γ.crossingArcs s.1 s.2.1)[j]?).map (fun p => (s.1, s.2.1 0, p)) =
      some (arcTuple (DartSurface.crossingArc (γ.toCurves h) s j)) := by
  have hlen : (γ.crossingArcs s.1 s.2.1).length = (γ.toCurves h).counts.sideLen s := by
    simp [crossingArcs, DartSurface.ArcCounts.sideLen, DartSurface.Curves.counts, toCurves,
      cuspDarts, turnWedge, Perm.mul_apply]
  rw [List.getElem?_eq_getElem (by omega), Option.map_some]
  refine congrArg some ?_
  simp only [DartSurface.ArcCounts.sideLen, DartSurface.Curves.counts, toCurves, cuspDarts,
    turnWedge, Equiv.coe_fn_mk, Perm.mul_apply, turnCycle_zero, turnCycle_one,
    turnCycle_two] at hj
  by_cases hlt : j < (γ.arcs s.1 (s.2.1 0) (s.2.1 2)).length
  · simp [crossingArcs, DartSurface.crossingArc, toCurves, cuspDarts, turnWedge, arcTuple,
      Perm.mul_apply, hlt, List.getElem_append_left]
  · simp [crossingArcs, DartSurface.crossingArc, toCurves, cuspDarts, turnWedge, arcTuple,
      Perm.mul_apply, hlt, DartSurface.ArcCounts.sideLen,
      DartSurface.Curves.counts]
    rw [List.getElem_append_right (by simpa using not_lt.1 hlt), List.getElem_reverse]
    simp
    omega

/-- Linked arcs in one notation are linked in the other. -/
theorem sameComponent_iff (a b : T.Wedge × ℕ) :
    γ.SameComponent (arcTuple a) (arcTuple b) ↔
      Relation.EqvGen (DartSurface.ArcStep (γ.toCurves h)) a b := by
  have hlen : ∀ r : T.Wedge, (γ.crossingArcs r.1 r.2.1).length =
      (γ.toCurves h).counts.sideLen r := fun r => by
    simp [crossingArcs, DartSurface.ArcCounts.sideLen, DartSurface.Curves.counts, toCurves,
      cuspDarts, turnWedge, Perm.mul_apply]
  have hcross : ∀ f (π : Perm (Fin 4)) (hπ : Perm.sign π = 1), π 1 = (T.side (f, false)).2 →
      (cuspDarts h).glue ((T.side (f, false)).1, ⟨π, hπ⟩) =
        ((T.side (f, true)).1, ⟨T.perm f * π * swap 2 3, by
          rw [Perm.sign_mul, Perm.sign_mul, hπ, h.2, Perm.sign_swap (by decide)]; rfl⟩) := by
    intro f π hπ h1
    simp [cuspDarts, crossWedge, h1, neighbourSide_side_false, gluingPerm_side_false]
  -- links are steps
  have hlink : ∀ x y, γ.ArcLink x y →
      ∃ a b, arcTuple a = x ∧ arcTuple b = y ∧ DartSurface.ArcStep (γ.toCurves h) a b := by
    rintro ⟨t, v, p⟩ ⟨t', v', q⟩ ⟨f, π, hπ, h1, rfl, rfl, rfl, rfl, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    rw [List.getElem_zip, Prod.mk.injEq] at hget
    have hg := hcross f π hπ h1
    simp only [List.length_zip, List.length_reverse, lt_inf_iff] at hj
    have hl0 := hlen ((T.side (f, false)).1, ⟨π, hπ⟩)
    simp only at hl0
    have hn : j < (γ.toCurves h).counts.sideLen ((T.side (f, false)).1, ⟨π, hπ⟩) := by omega
    refine ⟨_, _, ?_, ?_, ⟨((T.side (f, false)).1, ⟨π, hπ⟩), j, hn, rfl, rfl⟩⟩
    · have := γ.getElem?_crossingArcs h ((T.side (f, false)).1, ⟨π, hπ⟩) j hn
      rw [List.getElem?_eq_getElem hj.1, Option.map_some, Option.some.injEq] at this
      simp only at hget this
      rw [← this, hget.1]
    · have hn' := (γ.toCurves h).counts.sideLen_glue ((T.side (f, false)).1, ⟨π, hπ⟩)
      have hl := hlen ((cuspDarts h).glue ((T.side (f, false)).1, ⟨π, hπ⟩))
      have := γ.getElem?_crossingArcs h ((cuspDarts h).glue ((T.side (f, false)).1, ⟨π, hπ⟩))
        ((γ.toCurves h).counts.sideLen ((T.side (f, false)).1, ⟨π, hπ⟩) - 1 - j) (by omega)
      rw [List.getElem?_eq_getElem (by omega), Option.map_some, Option.some.injEq] at this
      rw [← this]
      simp only [hg] at hl ⊢
      simp only [hg] at hn hn'
      simp only at hget
      rw [← hget.2, List.getElem_reverse]
      simp only [Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide]
      congr 3
      omega
  -- steps are links
  have hstep : ∀ a b, DartSurface.ArcStep (γ.toCurves h) a b →
      γ.SameComponent (arcTuple a) (arcTuple b) := by
    rintro a b ⟨s, j, hj, rfl, rfl⟩
    have mk : ∀ (r : T.Wedge) (j : ℕ) f, r.1 = (T.side (f, false)).1 →
        r.2.1 1 = (T.side (f, false)).2 → j < (γ.toCurves h).counts.sideLen r →
        γ.ArcLink (arcTuple (DartSurface.crossingArc (γ.toCurves h) r j))
          (arcTuple (DartSurface.crossingArc (γ.toCurves h) ((cuspDarts h).glue r)
            ((γ.toCurves h).counts.sideLen r - 1 - j))) := by
      rintro ⟨t, π, hπ⟩ j f ht h1 hj
      simp only at ht h1
      subst ht
      have hg := hcross f π hπ h1
      have hn' := (γ.toCurves h).counts.sideLen_glue ((T.side (f, false)).1, ⟨π, hπ⟩)
      have hl := hlen ((cuspDarts h).glue ((T.side (f, false)).1, ⟨π, hπ⟩))
      have hl0 := hlen ((T.side (f, false)).1, ⟨π, hπ⟩)
      have e1 := γ.getElem?_crossingArcs h _ j hj
      have e2 := γ.getElem?_crossingArcs h ((cuspDarts h).glue ((T.side (f, false)).1, ⟨π, hπ⟩))
        ((γ.toCurves h).counts.sideLen ((T.side (f, false)).1, ⟨π, hπ⟩) - 1 - j) (by omega)
      rw [List.getElem?_eq_getElem (by omega), Option.map_some, Option.some.injEq] at e1 e2
      rw [← e1, ← e2]
      simp only [hg] at hl hn' ⊢
      simp only at hl hl0
      refine ⟨f, π, hπ, h1, rfl, rfl, rfl,
        by simp [Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide], List.mem_iff_getElem.2
        ⟨j, by simp [List.length_zip]; omega, ?_⟩⟩
      rw [List.getElem_zip, List.getElem_reverse]
      congr 2
      omega
    obtain ⟨f, β, hf⟩ := T.exists_side_eq (s.1, s.2.1 1)
    cases β
    · exact .rel _ _ (mk s j f (by rw [hf]) (by rw [hf]) hj)
    · refine .symm _ _ (.rel _ _ ?_)
      have hc := crossWedge_one h s
      have hs1 : s.1 = (T.side (f, true)).1 := by rw [hf]
      have hs2 : s.2.1 1 = (T.side (f, true)).2 := by rw [hf]
      rw [hs1, hs2, neighbourSide_side_true] at hc
      have hn := (γ.toCurves h).counts.sideLen_glue s
      have := mk ((cuspDarts h).glue s) ((γ.toCurves h).counts.sideLen s - 1 - j) f
        (congrArg Prod.fst hc) (congrArg Prod.snd hc) (by omega)
      rw [(cuspDarts h).glue_glue, hn,
        show (γ.toCurves h).counts.sideLen s - 1 -
          ((γ.toCurves h).counts.sideLen s - 1 - j) = j by omega] at this
      exact this
  constructor
  · intro hab
    suffices ∀ x y, Relation.EqvGen γ.ArcLink x y → x = y ∨ ∃ a b, arcTuple a = x ∧
        arcTuple b = y ∧ Relation.EqvGen (DartSurface.ArcStep (γ.toCurves h)) a b by
      rcases this _ _ hab with e | ⟨a', b', ha, hb, hr⟩
      · rw [arcTuple_injective e]; exact .refl _
      · rwa [arcTuple_injective ha, arcTuple_injective hb] at hr
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨a, b, ha, hb, hs⟩ := hlink x y hxy
      exact Or.inr ⟨a, b, ha, hb, .rel _ _ hs⟩
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      exact ih.imp Eq.symm fun ⟨a, b, ha, hb, hr⟩ => ⟨b, a, hb, ha, hr.symm⟩
    | trans x y z _ _ ih ih' =>
      rcases ih with rfl | ⟨a, b, ha, hb, hr⟩
      · exact ih'
      rcases ih' with rfl | ⟨b', c, hb', hc, hr'⟩
      · exact Or.inr ⟨a, b, ha, hb, hr⟩
      rw [← hb] at hb'
      obtain rfl := arcTuple_injective hb'
      exact Or.inr ⟨a, c, ha, hc, hr.trans _ _ _ hr'⟩
  · intro hab
    induction hab with
    | rel a b hab => exact hstep a b hab
    | refl a => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

open Classical in
/-- The flux of a component in the two notations. -/
theorem componentFlux_eq (a : T.Wedge × ℕ) (ε : Bool) (s : T.Wedge) :
    DartSurface.componentFlux (γ.toCurves h) a ε s =
      (if ε then 1 else -1) *
        T.sideFlux (γ.componentTurning (arcTuple a)) s.1 (s.2.1 0) (s.2.1 1) := by
  have hsum : ∀ r : T.Wedge,
      ((DartSurface.weightedArcs (γ.toCurves h) a ε r).map Prod.snd).sum =
        (if ε then 1 else -1) * γ.componentTurning (arcTuple a) r.1 (r.2.1 0) (r.2.1 1) := by
    intro r
    have hlist : (DartSurface.weightedArcs (γ.toCurves h) a ε r).map Prod.snd =
        List.ofFn fun i : Fin (γ.arcs r.1 (r.2.1 0) (r.2.1 1)).length =>
          DartSurface.componentWeight (γ.toCurves h) a ε r i
            (γ.arcs r.1 (r.2.1 0) (r.2.1 1))[i] :=
      List.ext_getElem (by simp [DartSurface.weightedArcs, toCurves])
        (by simp [DartSurface.weightedArcs, toCurves])
    rw [componentTurning, mul_sum, hlist, List.sum_ofFn]
    refine sum_congr rfl fun i _ => ?_
    simp only [DartSurface.componentWeight]
    have hiff := γ.sameComponent_iff h a (r, i)
    simp only [arcTuple] at hiff
    by_cases hc : γ.SameComponent (arcTuple a) (r.1, r.2.1 0, r.2.1 1, i)
    · rw [if_pos hc, if_pos (hiff.1 hc)]
      cases ε <;> cases (γ.arcs r.1 (r.2.1 0) (r.2.1 1))[i.1]'i.2 <;> simp_all
    · rw [if_neg hc, if_neg fun h' => hc (hiff.2 h'), mul_zero]
  rw [DartSurface.componentFlux, DartSurface.sideList, List.map_append, List.sum_append,
    List.map_map, List.map_reverse, List.sum_reverse, ← List.map_map]
  have hneg : ∀ l : List (Bool × ℤ), ((l.map DartSurface.negItem).map Prod.snd).sum =
      -(l.map Prod.snd).sum := fun l => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      simp [DartSurface.negItem]
      ring
  rw [hneg, hsum, hsum]
  conv_rhs => rw [sideFlux_eq _ _ _ s.2.2]
  cases ε <;> simp [cuspDarts, turnWedge, Perm.mul_apply] <;> ring

open Classical in
/-- Fluxes are rational combinations of vertex links only when they are boundaries. -/
theorem mem_peripheralBoundaries_of_mem_span (w : T.Tet → Fin 4 → Fin 4 → ℤ)
    (hw : (fun s : T.Wedge => (T.sideFlux w s.1 (s.2.1 0) (s.2.1 1) : ℚ)) ∈
      Submodule.span ℚ (Set.range (cuspDarts h).linkFlux)) :
    T.sideFlux w ∈ T.peripheralBoundaries := by
  classical
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hw
  refine ⟨fun v => ⌊q v⌋, ?_⟩
  funext t a b
  by_cases hab : a = b
  · subst hab
    have : ∀ v : T.Tet → Fin 4 → Fin 4 → ℤ, T.sideFlux v t a a = 0 := fun v => by
      refine sum_eq_zero fun π hπ => ?_
      simp only [mem_filter, mem_univ, true_and] at hπ
      exact absurd (π.injective (hπ.2.1.trans hπ.2.2.symm)) (by decide)
    simp [this]
  obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
  show T.sideFlux (T.vertexWeight fun v => ⌊q v⌋) t (π 0) (π 1) = _
  rw [sideFlux_eq _ _ _ hπ]
  have h2 : π 0 ≠ π 2 := π.injective.ne (by decide)
  have h3 : π 0 ≠ π 3 := π.injective.ne (by decide)
  simp only [vertexWeight, dif_pos h2, dif_pos h3]
  have := congrFun hq (t, ⟨π, hπ⟩)
  simp only [Finset.sum_apply, Pi.smul_apply, DartSurface.linkFlux, smul_eq_mul, mul_sub, mul_ite,
    mul_one, mul_zero, sum_sub_distrib, sum_ite_eq, mem_univ, if_true] at this
  have e : q (T.vertexAt ⟨(t, π 0, π 2), h2⟩) =
      q (T.vertexAt ⟨(t, π 0, π 3), h3⟩) + (T.sideFlux w t (π 0) (π 1) : ℤ) := by
    have e' : q (T.vertexAt ⟨(t, π 0, π 2), h2⟩) - q (T.vertexAt ⟨(t, π 0, π 3), h3⟩) =
        (T.sideFlux w t (π 0) (π 1) : ℚ) := by
      rw [← this]
      simp [cuspDarts, turnWedge, Wedge.corner, Perm.mul_apply]
    linarith
  rw [e, Int.floor_add_intCast]
  ring

open Classical in
/-- An essential multicurve is an essential system of curves. -/
theorem IsEssential.isEssential_toCurves {γ : T.NormalMulticurve} (hγ : γ.IsEssential) :
    (γ.toCurves h).IsEssential := by
  intro c i hi ε hmem
  refine hγ c.1 (c.2.1 0) (c.2.1 1) i hi (mem_peripheralBoundaries_of_mem_span h _ ?_)
  cases ε
  · have := neg_mem hmem
    convert this using 1
    funext s
    simp [componentFlux_eq h γ (c, i), arcTuple]
  · convert hmem using 1
    funext s
    simp [componentFlux_eq h γ (c, i), arcTuple]

end NormalMulticurve

end TuraevViro.GluedTetrahedra

end
