/-
The disc round a vertex of the boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Beside
import Canon.Lemmas.NormalSurfaces.Knottedness.BoundarySurface
import Canon.Lemmas.NormalSurfaces.Knottedness.RunSign

/-!
# The disc round a vertex

Next to a vertex of the boundary whose link is a disc lies the link itself, a surface with a point
near every end of an edge at the vertex and short arcs round the corners. It is a disc of null
class, its cost is the number of the marked ends there, and it may be put outside any surface.

## Main definitions

* `PatternedComplex.vertexDisc`, with `PatternedComplex.vertexLow`.

## Main results

* `PatternedComplex.cost_vertexDisc`, `PatternedComplex.isOuter_vertexDisc`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex}

/-- The head of a dart is the tail of its flip. -/
theorem vertexSetoid_next (d : Fin C.size) : C.vertexSetoid (C.flip d) (C.next d) :=
  vertexSetoid_rot _

/-- A vertex of a lake has no cap. -/
theorem kind_ne_cap_of_vertexSetoid (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    {v e : Fin C.size} (hv : C.kind v = .lake) (h : C.vertexSetoid v e) : C.kind e ≠ .cap := by
  intro he
  let φ : C.BoundaryFlag := (⟨v, by rw [hv]; decide⟩, false)
  let ψ : C.BoundaryFlag := (⟨e, by rw [he]; decide⟩, false)
  have hc : circleSetoid C.cornerPerm C.matePerm φ ψ := hreg φ ψ h
  have := hsep.kind_eq_of_flagSetoid ((le_sup_right : circleSetoid C.cornerPerm C.matePerm ≤
    FlagSurface.flagSetoid C.endPerm C.cornerPerm C.matePerm) hc)
  exact absurd ((hv.symm.trans this.symm).trans he) (by decide)

/-- The head of a dart is at a vertex. -/
def IsVertexHead (v d : Fin C.size) : Prop :=
  C.vertexSetoid v (C.next d)

variable (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices) {v : Fin C.size}
  (hv : C.kind v = .lake)
include hsep hreg hv

/-- The marks round a vertex. -/
theorem isRunMarking_vertex :
    C.IsRunMarking (fun _ => False) (C.vertexSetoid v) (IsVertexHead v) := by
  have hcap := @kind_ne_cap_of_vertexSetoid C hsep hreg v
  refine
    { not_band_of_tail := fun _ => id
      not_band_of_head := fun _ => id
      tail_firstReturn := fun {d} hd => ?_
      head_firstReturn := fun {d} hd => ?_
      tail_flip := fun d => ⟨fun h => Setoid.trans' _ h (vertexSetoid_next d),
        fun h => Setoid.trans' _ h (Setoid.symm' _ (vertexSetoid_next d))⟩
      tail_glue := fun {d} hd => ⟨fun h => Setoid.trans' _ h (vertexSetoid_glue hd),
        fun h => Setoid.trans' _ h (Setoid.symm' _ (vertexSetoid_glue hd))⟩
      band_glue := fun _ => Iff.rfl
      not_tail_of_cap := fun hd h => hcap hv h hd
      not_head_of_cap := fun {d} hd h => hcap hv h (by rw [next_apply, C.kind_next, hd]) }
  · show C.vertexSetoid v ((C.next ^ (returnTime _ _ _ + 1)) d)
    rw [returnTime_eq (k := 0) not_false (fun j hj => absurd hj (Nat.not_lt_zero _))]
    simpa [-next_apply, IsVertexHead] using hd
  · show C.vertexSetoid v (C.next ((C.next⁻¹ ^ (returnTime _ _ _ + 1)) d))
    rw [returnTime_eq (k := 0) not_false (fun j hj => absurd hj (Nat.not_lt_zero _))]
    simpa [-next_apply, IsVertexHead] using hd

/-- **The disc round a vertex.** -/
noncomputable def vertexDisc : C.Pattern :=
  runPattern (isRunMarking_vertex hsep hreg hv)

omit hsep hreg hv in
open Classical in
/-- The points of the disc that come first on a dart: one at a tail at the vertex. -/
noncomputable def vertexLow (v e : Fin C.size) : ℕ :=
  if C.vertexSetoid v e then 1 else 0

open Classical in
/-- A point at every end at the vertex. -/
theorem count_vertexDisc (e : Fin C.size) :
    (vertexDisc hsep hreg hv).count e = vertexLow v e + vertexLow v (C.next e) := by
  show markCount _ _ e = _
  simp only [markCount, IsVertexHead, vertexLow]
  congr 1

/-- The tail point of a tail at the vertex. -/
noncomputable def vertexPoint {e : Fin C.size} (he : C.vertexSetoid v e) :
    Point (vertexDisc hsep hreg hv).count :=
  tailPoint he

/-- The arcs go from the tail to the head before it. -/
theorem arc_vertexPoint {e : Fin C.size} (he : C.vertexSetoid v e) :
    ∃ hh : IsVertexHead v (C.next.symm e),
      (vertexDisc hsep hreg hv).arc (vertexPoint hsep hreg hv he) = headPoint hh := by
  have hh : IsVertexHead v (C.next.symm e) := by
    unfold IsVertexHead
    rwa [Equiv.apply_symm_apply]
  refine ⟨hh, ((isRunMarking_vertex hsep hreg hv).markArc_tailPoint he).trans
    (headPoint_congr ?_ _ hh)⟩
  show (C.next⁻¹ ^ (returnTime _ _ _ + 1)) e = _
  rw [returnTime_eq (k := 0) not_false (fun j hj => absurd hj (Nat.not_lt_zero _))]
  simp [-next_apply]

/-- The flip of a tail point is a head point. -/
theorem flipPoint_vertexPoint {e : Fin C.size} (he : C.vertexSetoid v e) :
    ∃ hh : IsVertexHead v (C.flip e),
      (vertexDisc hsep hreg hv).flipPoint (vertexPoint hsep hreg hv he) = headPoint hh :=
  ⟨((isRunMarking_vertex hsep hreg hv).head_flip e).2 he,
    reversePoint_tailPoint C.flip C.flip_flip (isRunMarking_vertex hsep hreg hv).markCount_flip
      (C.flip_ne e) he _⟩

/-- Every point is one at a tail or the other end of its arc. -/
theorem exists_vertexPoint (p : Point (vertexDisc hsep hreg hv).count) :
    ∃ e, ∃ he : C.vertexSetoid v e, p = vertexPoint hsep hreg hv he ∨
      p = (vertexDisc hsep hreg hv).arc (vertexPoint hsep hreg hv he) := by
  rcases eq_tailPoint_or_headPoint p with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · exact ⟨e, he, Or.inl rfl⟩
  · refine ⟨C.next e, he, Or.inr ?_⟩
    obtain ⟨hh, e'⟩ := arc_vertexPoint hsep hreg hv (e := C.next e) he
    rw [e']
    exact headPoint_congr (Equiv.symm_apply_apply _ _).symm he hh

/-- The points at one corner are one circle. -/
theorem sameCurve_vertexPoint_rot {e : Fin C.size} (he : C.vertexSetoid v e)
    (he' : C.vertexSetoid v (C.rot e)) :
    (vertexDisc hsep hreg hv).SameCurve (vertexPoint hsep hreg hv he)
      (vertexPoint hsep hreg hv he') := by
  obtain ⟨hh, e₁⟩ := flipPoint_vertexPoint hsep hreg hv he
  obtain ⟨hh', e₂⟩ := arc_vertexPoint hsep hreg hv he'
  have h₁ := (vertexDisc hsep hreg hv).sameCurve_flipPoint (vertexPoint hsep hreg hv he)
  have h₂ := (vertexDisc hsep hreg hv).sameCurve_arc (vertexPoint hsep hreg hv he')
  rw [e₁] at h₁
  rw [e₂] at h₂
  refine h₁.trans (Eq.subst (motive := fun x => _ ) (headPoint_congr ?_ hh' hh) h₂).symm
  rw [Equiv.symm_apply_eq, next_flip]

/-- The disc may be put outside. -/
theorem isOuter_vertexDisc : (vertexDisc hsep hreg hv).IsOuter (vertexLow v) where
  le e := by
    rw [count_vertexDisc]
    omega
  flip e := by
    have hiff : C.vertexSetoid v (C.flip e) ↔ C.vertexSetoid v (C.next e) :=
      (isRunMarking_vertex hsep hreg hv).tail_flip e
    rw [count_vertexDisc, Nat.add_sub_cancel_left]
    classical exact if_congr hiff rfl rfl
  glue e hk := by
    have hiff : C.vertexSetoid v (C.glue e) ↔ C.vertexSetoid v (C.next e) :=
      (isRunMarking_vertex hsep hreg hv).tail_glue hk
    rw [count_vertexDisc, Nat.add_sub_cancel_left]
    classical exact if_congr hiff rfl rfl
  short p := by
    obtain ⟨e, he, hp⟩ := exists_vertexPoint hsep hreg hv p
    obtain ⟨hh, e'⟩ := arc_vertexPoint hsep hreg hv he
    refine ⟨(vertexDisc hsep hreg hv).arc (vertexPoint hsep hreg hv he),
      vertexPoint hsep hreg hv he, ?_, Or.inr ?_⟩
    · rcases hp with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, ((vertexDisc hsep hreg hv).arc_arc _).symm⟩
    rw [e']
    have hc : (vertexDisc hsep hreg hv).count (C.next.symm e) =
        vertexLow v (C.next.symm e) + 1 := by
      rw [count_vertexDisc, Equiv.apply_symm_apply]
      simp [vertexLow, he]
    refine ⟨(Equiv.apply_symm_apply _ _).symm, ?_, ?_, rfl, ?_⟩
    · show markCount _ _ (C.next.symm e) - 1 + 1 = markCount _ _ (C.next.symm e)
      exact Nat.sub_add_cancel (le_of_le_of_eq (Nat.le_add_left _ _) hc.symm)
    · show vertexLow v (C.next.symm e) ≤ markCount _ _ (C.next.symm e) - 1
      exact Nat.le_sub_one_of_lt (lt_of_lt_of_eq (Nat.lt_succ_self _) hc.symm)
    · show 0 < vertexLow v e
      simp [vertexLow, he]

/-- The disc is connected. -/
theorem isConnected_vertexDisc : (vertexDisc hsep hreg hv).IsConnected := by
  classical
  let D := vertexDisc hsep hreg hv
  let r : Setoid (Point D.count) := Relation.EqvGen.setoid fun x y =>
    y = D.arc x ∨ y = D.flipPoint x ∨ y = D.gluePoint x
  have step₀ : ∀ x, r x (D.arc x) := fun x => Relation.EqvGen.rel _ _ (Or.inl rfl)
  have step₁ : ∀ x, r x (D.flipPoint x) := fun x => Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
  have step₂ : ∀ x, r x (D.gluePoint x) := fun x => Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
  let g : Fin C.size → Option (Quotient r) := fun e =>
    if he : C.vertexSetoid v e then some ⟦vertexPoint hsep hreg hv he⟧ else none
  have hval : ∀ {e} (he : C.vertexSetoid v e),
      g e = some ⟦vertexPoint hsep hreg hv he⟧ := fun he => dif_pos he
  have hrot : ∀ d, g (C.rot d) = g d := fun d => by
    by_cases hd : C.vertexSetoid v d
    · have hd' : C.vertexSetoid v (C.rot d) := Setoid.trans' _ hd (vertexSetoid_rot d)
      rw [hval hd, hval hd']
      refine congrArg some (Quotient.sound ?_)
      exact circleSetoid_le (r := r) step₀ step₁
        (sameCurve_vertexPoint_rot hsep hreg hv hd hd').symm
    · have hd' : ¬ C.vertexSetoid v (C.rot d) := fun e =>
        hd (Setoid.trans' _ e (Setoid.symm' _ (vertexSetoid_rot d)))
      simp only [g, dif_neg hd, dif_neg hd']
  have hglue : ∀ d, C.kind d = .glued → g (C.next (C.glue d)) = g d := fun d hk => by
    have hstep : C.vertexSetoid d (C.next (C.glue d)) :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨hk, rfl⟩)
    by_cases hd : C.vertexSetoid v d
    · have hd' := Setoid.trans' _ hd hstep
      rw [hval hd, hval hd']
      refine congrArg some (Quotient.sound (Setoid.symm' r ?_))
      obtain ⟨hh, e₁⟩ := arc_vertexPoint hsep hreg hv hd'
      have e₂ : D.gluePoint (vertexPoint hsep hreg hv hd) =
          headPoint ((((isRunMarking_vertex hsep hreg hv)).head_glue hk).2 hd) :=
        reversePoint_tailPoint C.glue C.glue_glue (isRunMarking_vertex hsep hreg hv).markCount_glue
          ((C.glue_ne_iff d).2 hk) hd _
      have h₁ := step₂ (vertexPoint hsep hreg hv hd)
      rw [e₂] at h₁
      have h₂ := step₀ (vertexPoint hsep hreg hv hd')
      rw [e₁] at h₂
      refine Setoid.trans' r h₁ (Setoid.symm' r ?_)
      rwa [headPoint_congr (C.next.symm_apply_apply (C.glue d)) hh
        ((((isRunMarking_vertex hsep hreg hv)).head_glue hk).2 hd)] at h₂
    · have hd' : ¬ C.vertexSetoid v (C.next (C.glue d)) := fun e =>
        hd (Setoid.trans' _ e (Setoid.symm' _ hstep))
      simp only [g, dif_neg hd, dif_neg hd']
  intro p q
  obtain ⟨a, ha, hp⟩ := exists_vertexPoint hsep hreg hv p
  obtain ⟨b, hb, hq⟩ := exists_vertexPoint hsep hreg hv q
  have hab : r (vertexPoint hsep hreg hv ha) (vertexPoint hsep hreg hv hb) := by
    have := eq_of_vertexSetoid hrot hglue (Setoid.trans' _ (Setoid.symm' _ ha) hb)
    rw [hval ha, hval hb] at this
    exact Quotient.exact (Option.some.inj this)
  have hp' : r p (vertexPoint hsep hreg hv ha) := by
    rcases hp with rfl | rfl
    exacts [Setoid.refl' r _, Setoid.symm' r (step₀ _)]
  have hq' : r q (vertexPoint hsep hreg hv hb) := by
    rcases hq with rfl | rfl
    exacts [Setoid.refl' r _, Setoid.symm' r (step₀ _)]
  exact Setoid.trans' r hp' (Setoid.trans' r hab (Setoid.symm' r hq'))

/-- The disc is exact. -/
theorem isExact_vertexDisc (hlinks : C.HasDiscLinks) : (vertexDisc hsep hreg hv).IsExact := by
  classical
  intro z hz
  let D := vertexDisc hsep hreg hv
  let zc : Fin C.size → ZMod 2 := fun d =>
    if hd : C.vertexSetoid v d then z (vertexPoint hsep hreg hv hd) else 0
  have hzc : ∀ {d} (hd : C.vertexSetoid v d), zc d = z (vertexPoint hsep hreg hv hd) :=
    fun hd => dif_pos hd
  have hglue : ∀ d, C.kind d = .glued → zc (C.next (C.glue d)) = zc d := fun d hk => by
    have hstep : C.vertexSetoid d (C.next (C.glue d)) :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨hk, rfl⟩)
    by_cases hd : C.vertexSetoid v d
    · have hd' := Setoid.trans' _ hd hstep
      rw [hzc hd, hzc hd', ← hz.glue (vertexPoint hsep hreg hv hd)]
      obtain ⟨hh, e₁⟩ := arc_vertexPoint hsep hreg hv hd'
      rw [← hz.arc (vertexPoint hsep hreg hv hd'), e₁]
      refine congrArg z ((headPoint_congr (C.next.symm_apply_apply (C.glue d)) hh
        ((((isRunMarking_vertex hsep hreg hv)).head_glue hk).2 hd)).trans ?_)
      exact (reversePoint_tailPoint C.glue C.glue_glue
        (isRunMarking_vertex hsep hreg hv).markCount_glue ((C.glue_ne_iff d).2 hk) hd _).symm
    · have hd' : ¬ C.vertexSetoid v (C.next (C.glue d)) := fun e =>
        hd (Setoid.trans' _ e (Setoid.symm' _ hstep))
      simp only [zc, dif_neg hd, dif_neg hd']
  -- the corner equation is that of the polygon at the corner
  have hcorner : ∀ d, zc d + zc (C.rot d) + zc (C.rot (C.rot d)) = 0 := fun d => by
    let at_ : Fin C.size → Prop := fun e => C.rot.SameCycle d e
    let ed : Point D.count → Fin C.size := fun p =>
      if C.vertexSetoid v p.1 ∧ p.2.1 = 0 then p.1 else C.next p.1
    let m : Point D.count → ZMod 2 := fun p => if at_ (ed p) then 1 else 0
    have hmt : ∀ {e} (he : C.vertexSetoid v e),
        m (vertexPoint hsep hreg hv he) = if at_ e then 1 else 0 := fun {e} he => by
      have : ed (vertexPoint hsep hreg hv he) = e := if_pos ⟨he, rfl⟩
      simp only [m, this]
    have hmh : ∀ {e} (he : IsVertexHead v e),
        m (headPoint he) = if at_ (C.next e) then 1 else 0 := fun {e} he => by
      have : ed (headPoint he) = C.next e :=
        if_neg fun h0 => tailPoint_ne_headPoint h0.1 he (Point.ext_val rfl h0.2.symm)
      simp only [m, this]
    have harc : ∀ p, m (D.arc p) = m p := fun p => by
      obtain ⟨e, he, hp⟩ := exists_vertexPoint hsep hreg hv p
      obtain ⟨hh, e'⟩ := arc_vertexPoint hsep hreg hv he
      have key : m (D.arc (vertexPoint hsep hreg hv he)) = m (vertexPoint hsep hreg hv he) := by
        rw [e', hmt, hmh, Equiv.apply_symm_apply]
      rcases hp with rfl | rfl
      · exact key
      · rw [D.arc_arc]
        exact key.symm
    have hflip : ∀ p, m (D.flipPoint p) = m p := fun p => by
      have key : ∀ {e} (he : C.vertexSetoid v e),
          m (D.flipPoint (vertexPoint hsep hreg hv he)) = m (vertexPoint hsep hreg hv he) :=
        fun {e} he => by
          obtain ⟨hh, e'⟩ := flipPoint_vertexPoint hsep hreg hv he
          rw [e', hmt, hmh, next_flip]
          exact if_congr Perm.sameCycle_apply_right rfl rfl
      rcases eq_tailPoint_or_headPoint p with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact key he
      · have ht : C.vertexSetoid v (C.flip e) :=
          ((isRunMarking_vertex hsep hreg hv).tail_flip e).2 he
        obtain ⟨hh, e'⟩ := flipPoint_vertexPoint hsep hreg hv ht
        have hback : D.flipPoint (vertexPoint hsep hreg hv ht) = headPoint he :=
          e'.trans (headPoint_congr (C.flip_flip e) hh he)
        have := key ht
        rw [hback] at this
        show m (D.flipPoint (headPoint he)) = m (headPoint he)
        rw [← hback, D.flipPoint_flipPoint]
        rw [hback]
        exact this.symm
    have hsum := Pattern.IsClosedCochain.sum_mul_eq_zero D hz harc hflip
    let tp : {e // C.vertexSetoid v e} → Point D.count := fun e => vertexPoint hsep hreg hv e.2
    have hbij : Function.Bijective (Sum.elim tp fun e => D.arc (tp e)) := by
      constructor
      · rintro (a | a) (b | b) hab
        · exact congrArg Sum.inl (Subtype.ext (congrArg Sigma.fst (show tp a = tp b from hab)))
        · obtain ⟨hh, e'⟩ := arc_vertexPoint hsep hreg hv b.2
          exact absurd ((hab : tp a = D.arc (tp b)).trans e') (tailPoint_ne_headPoint a.2 hh)
        · obtain ⟨hh, e'⟩ := arc_vertexPoint hsep hreg hv a.2
          exact absurd ((hab : D.arc (tp a) = tp b).symm.trans e') (tailPoint_ne_headPoint b.2 hh)
        · exact congrArg Sum.inr (Subtype.ext (congrArg Sigma.fst
            (D.arc.injective (show D.arc (tp a) = D.arc (tp b) from hab))))
      · intro p
        obtain ⟨e, he, hp | hp⟩ := exists_vertexPoint hsep hreg hv p
        exacts [⟨Sum.inl ⟨e, he⟩, hp.symm⟩, ⟨Sum.inr ⟨e, he⟩, hp.symm⟩]
    rw [← (Equiv.ofBijective _ hbij).sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      at hsum
    have hterm : ∀ e : {e // C.vertexSetoid v e}, m (tp e) * D.halfValue z (tp e) +
        m (D.arc (tp e)) * D.halfValue z (D.arc (tp e)) = if at_ e.1 then zc e.1 else 0 :=
      fun e => by
        rw [harc, ← mul_add, D.halfValue_add_arc hz.arc, hmt, hzc e.2, ite_mul, one_mul, zero_mul]
    simp only [Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, hterm] at hsum
    rw [← Finset.sum_subtype (p := C.vertexSetoid v)
      (Finset.univ.filter (C.vertexSetoid v)) (by simp) fun e => if at_ e then zc e else 0,
      Finset.sum_filter] at hsum
    have hset : ∀ e, (if C.vertexSetoid v e then (if at_ e then zc e else 0) else 0) =
        if at_ e then zc e else 0 := fun e => by
      split_ifs with h₁ h₂ <;> try rfl
      simp only [zc, dif_neg h₁]
    rw [Finset.sum_congr rfl fun e _ => hset e, ← Finset.sum_filter,
      show Finset.univ.filter at_ = {d, C.rot d, C.rot (C.rot d)} by
        ext e
        simp [at_, sameCycle_rot_iff],
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(C.rot_ne d).symm, fun e => C.rot_ne d (by
          conv_lhs => rw [e, C.rot_rot_rot])⟩),
      Finset.sum_pair (C.rot_ne _).symm, ← add_assoc] at hsum
    exact hsum
  obtain ⟨g, hgend, hg⟩ := hlinks.exists_potential hglue hcorner
  let G : Point D.count → ZMod 2 := fun p =>
    if C.vertexSetoid v p.1 ∧ p.2.1 = 0 then g p.1 else g (C.flip p.1)
  have hGt : ∀ {e} (he : C.vertexSetoid v e), G (vertexPoint hsep hreg hv he) = g e :=
    fun he => if_pos ⟨he, rfl⟩
  have hGh : ∀ {e} (he : IsVertexHead v e), G (headPoint he) = g (C.flip e) := fun he =>
    if_neg fun h0 => tailPoint_ne_headPoint h0.1 he (Point.ext_val rfl h0.2.symm)
  refine ⟨G, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · rcases eq_tailPoint_or_headPoint p with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · obtain ⟨hh, e'⟩ := flipPoint_vertexPoint hsep hreg hv he
      show G (D.flipPoint (vertexPoint hsep hreg hv he)) = G (vertexPoint hsep hreg hv he)
      rw [e', hGt, hGh, C.flip_flip]
    · have ht : C.vertexSetoid v (C.flip e) :=
        ((isRunMarking_vertex hsep hreg hv).tail_flip e).2 he
      obtain ⟨hh, e'⟩ := flipPoint_vertexPoint hsep hreg hv ht
      have hback : D.flipPoint (vertexPoint hsep hreg hv ht) = headPoint he :=
        e'.trans (headPoint_congr (C.flip_flip e) hh he)
      rw [show D.flipPoint (headPoint he) = vertexPoint hsep hreg hv ht by
        rw [← hback, D.flipPoint_flipPoint], hGt, hGh]
  · by_cases hk : C.kind p.1 = .glued
    swap
    · rw [D.gluePoint_eq_self hk]
    rcases eq_tailPoint_or_headPoint p with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · show G (D.gluePoint (vertexPoint hsep hreg hv he)) = G (vertexPoint hsep hreg hv he)
      rw [show D.gluePoint (vertexPoint hsep hreg hv he) =
          headPoint (((isRunMarking_vertex hsep hreg hv).head_glue hk).2 he) from
        reversePoint_tailPoint C.glue C.glue_glue
          (isRunMarking_vertex hsep hreg hv).markCount_glue ((C.glue_ne_iff e).2 hk) he _,
        hGh, hGt]
      exact hgend e hk
    · change C.kind e = .glued at hk
      have hk' : C.kind (C.glue e) = .glued := (C.kind_glue e).trans hk
      have ht : C.vertexSetoid v (C.glue e) :=
        ((isRunMarking_vertex hsep hreg hv).tail_glue hk).2 he
      have hback : D.gluePoint (vertexPoint hsep hreg hv ht) = headPoint he :=
        (reversePoint_tailPoint C.glue C.glue_glue
          (isRunMarking_vertex hsep hreg hv).markCount_glue ((C.glue_ne_iff _).2 hk') ht
          (((isRunMarking_vertex hsep hreg hv).head_glue hk').2 ht)).trans
          (headPoint_congr (C.glue_glue e) _ he)
      rw [show D.gluePoint (headPoint he) = vertexPoint hsep hreg hv ht by
        rw [← hback, D.gluePoint_gluePoint], hGt, hGh]
      have := hgend _ hk'
      rw [C.glue_glue] at this
      exact this.symm
  · obtain ⟨e, he, hp⟩ := exists_vertexPoint hsep hreg hv p
    obtain ⟨hh, e'⟩ := arc_vertexPoint hsep hreg hv he
    have key : zc e = G (vertexPoint hsep hreg hv he) +
        G (D.arc (vertexPoint hsep hreg hv he)) := by
      rw [hGt, e', hGh, hg]
      refine congrArg (g e + g ·) ?_
      rw [← C.flip_flip (C.rot⁻¹ e), ← next_inv_apply]
      rfl
    rcases hp with rfl | rfl
    · rw [← hzc he, key]
    · rw [hz.arc, ← hzc he, key, D.arc_arc, add_comm]

/-- **The cost of the disc is its crossings.** -/
theorem cost_vertexDisc (hlinks : C.HasDiscLinks) :
    (vertexDisc hsep hreg hv).cost = (vertexDisc hsep hreg hv).crossings := by
  let p := vertexPoint hsep hreg hv (Setoid.refl' _ v)
  have hp : C.kind p.1 ≠ .glued := by
    show C.kind v ≠ _
    rw [hv]
    decide
  have hdisc := (isExact_vertexDisc hsep hreg hv hlinks).isDisc
    (isConnected_vertexDisc hsep hreg hv) ⟨p, hv⟩
  rw [Pattern.cost_eq_of_isConnected hdisc.1 hp, hdisc.2.1]
  ring

/-- The disc is two-sided. -/
theorem isCoorientation_vertexDisc : (vertexDisc hsep hreg hv).IsCoorientation markSide :=
  (isRunMarking_vertex hsep hreg hv).isCoorientation

/-- The disc has null class. -/
theorem isNull_signedCount_vertexDisc :
    C.IsNull ((vertexDisc hsep hreg hv).signedCount markSide) := by
  classical
  refine ⟨fun d => -(if C.vertexSetoid v d then (1 : ℤ) else 0), fun d e hde => ?_, fun d => ?_⟩
  · have hiff : C.vertexSetoid v d ↔ C.vertexSetoid v e :=
      ⟨fun h => Setoid.trans' _ h hde, fun h => Setoid.trans' _ h (Setoid.symm' _ hde)⟩
    simp only [hiff]
  · rw [show (vertexDisc hsep hreg hv).signedCount markSide d = _ from
      signedCount_markSide (isRunMarking_vertex hsep hreg hv) d]
    by_cases h₁ : C.vertexSetoid v d <;> by_cases h₂ : C.vertexSetoid v (C.next d) <;>
      simp [IsVertexHead, h₁, h₂, -next_apply]

end NormalSurfaces.Knottedness.PatternedComplex
