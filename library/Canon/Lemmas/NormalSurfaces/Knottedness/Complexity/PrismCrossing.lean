/-
Curves on the sphere of a prism.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutDescent

/-!
# Curves on prisms

A normal curve on the sphere of a prism either misses both ends, and then both its sides are prism
sides, or crosses both ends, and then no vertical.

## Main results

* `PatternedComplex.IsPrism.notMem_of_crosses`: a curve through both ends crosses no vertical.
* `PatternedComplex.IsPrism.isPrismSide`: a curve that misses the ends cuts off prism sides.
* `PatternedComplex.IsPrism.crosses_of_crosses`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex}

/-- The dart before the one at a tail runs in its region. -/
theorem sameRegion_flip_rot_rot (e : Fin C.size) :
    C.SameRegion (C.flip (C.rot (C.rot e))) e := by
  simpa only [C.rot_rot_rot] using sameRegion_flip_rot (C.rot (C.rot e))

/-- The rim of an uncrossed region on a side is on the side. -/
theorem IsCurveSide.mem_of_sameRegion {X T : Finset (Fin C.size)} (hT : C.IsCurveSide X T)
    {d e : Fin C.size} (hd : d ∈ T) (hn : ¬ C.Crosses X d) (h : C.SameRegion d e) : e ∈ T := by
  obtain ⟨n, rfl⟩ := SameRegion.exists_iterate h
  exact hT.iterate_next_mem hd hn n

/-- Darts at one tail are on one side together. -/
theorem IsCurveSide.mem_iff_of_atTail {X T : Finset (Fin C.size)} (hT : C.IsCurveSide X T)
    {d e : Fin C.size} (h : AtTail d e) : e ∈ T ↔ d ∈ T := by
  rcases h with rfl | rfl | rfl
  · rfl
  · exact hT.rot_mem_iff d
  · rw [hT.rot_mem_iff, hT.rot_mem_iff]

namespace IsPrism

variable {d : Fin C.size} {V : Finset (Fin C.size)} (h : IsPrism d V)
include h

/-- At a tail there is one end dart. -/
theorem eq_of_atTail {e e' : Fin C.size} (he : C.rot e ∈ V) (he' : C.rot e' ∈ V)
    (ht : AtTail e e') : e' = e := by
  rcases ht with rfl | rfl | rfl
  · rfl
  · exact absurd he' (h.rot_notMem he)
  · rw [C.rot_rot_rot] at he'
    exact absurd he (h.rot_notMem he')

/-- An end dart is no vertical. -/
theorem notMem_of_rot_mem {e : Fin C.size} (he : C.rot e ∈ V) : e ∉ V := fun hv =>
  h.rot_notMem hv he

/-- The other direction of an end edge is no end dart. -/
theorem rot_flip_notMem {e : Fin C.size} (he : C.rot e ∈ V) : C.rot (C.flip e) ∉ V := fun hf => by
  refine h.rot_notMem hf ?_
  rw [← next_apply]
  exact h.rot_mem_of_sameRegion he (sameRegion_iterate_next 1 e)

/-- An edge of a prism is a vertical or, in one direction, an edge of an end. -/
theorem cases_of_mem {x : Fin C.size} (hx : x ∈ cellDarts d) :
    C.rot x ∈ V ∨ x ∈ V ∨ C.rot (C.flip x) ∈ V := by
  obtain ⟨e, hxe, he⟩ := h.exists_end_atTail hx
  rcases hxe with rfl | rfl | rfl
  · exact Or.inl he
  · have := h.rot_pred_mem he
    rw [C.rot_rot_rot] at this
    exact Or.inr (Or.inr this)
  · rw [C.rot_rot_rot] at he
    exact Or.inr (Or.inl he)

variable {X T : Finset (Fin C.size)} (hX : C.IsNormalCrossing X)
include hX

/-- **A curve through the ends crosses no vertical**, as a corner, a finger or a parallel run
would arise. -/
theorem notMem_of_crosses {s : Fin C.size → ZMod 2} (hs : IsCrossingPotential X s)
    (hcr : ∀ e, C.rot e ∈ V → C.Crosses X e) {v : Fin C.size} (hv : v ∈ V) : v ∉ X := by
  suffices key : ∀ w ∈ V, w ∈ X → C.kind w = .glued → False by
    intro hvX
    rcases hk : C.kind v with _ | _ | _
    · exact key v hv hvX hk
    · rcases hk' : C.kind (C.flip v) with _ | _ | _
      · exact key _ (h.flip_mem v hv) (hX.flip_mem v hvX) hk'
      · have he : C.rot (C.rot (C.rot v)) ∈ V := by rwa [C.rot_rot_rot]
        refine hX.corner (C.rot (C.rot v)) (h.kind_end_dart he) ?_ ?_
          ⟨hcr _ he, ?_, ?_⟩ <;> rw [C.rot_rot_rot]
        · exact hk
        · rwa [kind_rot]
        · exact crosses_of_mem hvX
        · exact crosses_rot_iff.2 (crosses_of_mem (hX.flip_mem v hvX))
      · exact hX.kind_ne_cap _ (hX.flip_mem v hvX) hk'
    · exact hX.kind_ne_cap v hvX hk
  intro v hv hvX hk
  have hend : ∀ w ∈ V, C.kind (C.rot (C.rot w)) = .lake ∧ C.Crosses X (C.rot (C.rot w)) :=
    fun w hw => by
      have he : C.rot (C.rot (C.rot w)) ∈ V := by rwa [C.rot_rot_rot]
      exact ⟨h.kind_end_dart he, hcr _ he⟩
  have hlake : ∀ w ∈ V, w ∈ X → C.kind w = .glued → C.kind (C.flip w) = .lake := by
    intro w hw hwX hwk
    rcases hk' : C.kind (C.flip w) with _ | _ | _
    · exact absurd (hend w hw).2 (hX.finger w hwX ⟨hwk, hk'⟩ (hend w hw).1)
    · rfl
    · exact absurd hk' (hX.kind_ne_cap _ (hX.flip_mem w hwX))
  have hk₀ := hlake v hv hvX hk
  have hk₁ := h.kind_end v hv
  have h₂ := h.next_next_mem v hv
  have h₁ : C.next v ∉ X := fun hn => hX.not_parallelRun v 0
    ⟨hk, hvX, by simpa using hn, fun i hi => by
      match i, hi with
      | 0, _ => exact hk₀
      | 1, _ => simpa using hk₁,
      fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => by
      match i, hi with
      | 0, _ => exact crosses_of_mem (hX.flip_mem v hvX)
      | 1, _ => simpa using crosses_of_mem (hX.flip_mem _ hn)⟩
  have hrim := h.rim v hv
  have h₃ : C.next (C.next (C.next v)) ∉ X := fun hn =>
      hX.not_parallelRun (C.next (C.next (C.next v))) 0
    ⟨((C.kind_next _).trans ((C.kind_next _).trans (C.kind_next v))).trans hk, hn,
      by rwa [zero_add, iterate_one, hrim], fun i hi => by
      match i, hi with
      | 0, _ => exact h.kind_end _ h₂
      | 1, _ => rwa [iterate_one, hrim],
      fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => by
      match i, hi with
      | 0, _ => exact crosses_of_mem (hX.flip_mem _ hn)
      | 1, _ =>
        rw [iterate_one, hrim]
        exact crosses_of_mem (hX.flip_mem v hvX)⟩
  have hnext : ∀ e, s (C.next e) = s e + if e ∈ X then 1 else 0 := fun e => by
    rw [next_apply, hs.1, hs.2]
  have h₂X : C.next (C.next v) ∈ X := by
    by_contra hn
    have := hnext (C.next (C.next (C.next v)))
    rw [hrim, hnext, hnext, hnext v, if_pos hvX, if_neg h₁, if_neg hn, if_neg h₃] at this
    simp only [add_zero] at this
    exact one_ne_zero (add_left_cancel (((add_zero _).trans this).symm))
  refine hX.not_parallelRun v 1 ⟨hk, hvX, by simpa using h₂X, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_⟩
  · match i, hi with
    | 0, _ => exact hk₀
    | 1, _ => simpa using hk₁
    | 2, _ => simpa using hlake _ h₂ h₂X (((C.kind_next _).trans (C.kind_next v)).trans hk)
  · obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    simpa using h₁
  · match i, hi with
    | 0, _ => exact crosses_of_mem (hX.flip_mem v hvX)
    | 1, _ =>
      have he := h.rot_pred_mem (e := C.rot (C.rot (C.flip v)))
        (by rw [C.rot_rot_rot]; exact h.flip_mem v hv)
      simp only [C.rot_rot_rot] at he
      simpa [next_apply] using hcr _ he
    | 2, _ => simpa using crosses_of_mem (hX.flip_mem _ h₂X)

omit hX in
/-- **A curve that misses the ends cuts off a prism over one of them.** -/
theorem isPrismSide (hC : C.IsSpherical) (hT : C.IsCurveSide X T) (hsub : T ⊆ cellDarts d)
    (hne : T.Nonempty) (hne' : ¬ cellDarts d ⊆ T)
    (hcr : ∀ e, C.rot e ∈ V → ¬ C.Crosses X e) : IsPrismSide X T := by
  obtain ⟨a, b, -, -, -, -, -, hends, hA, hB⟩ := h.exists_ends hC
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e, hxe, he⟩ := h.exists_end_atTail (hsub hx)
  have heT := (hT.mem_iff_of_atTail hxe).2 hx
  -- the other end is beyond
  have hover : ∀ e', C.rot e' ∈ V → e' ∈ T → crossEnd e' ∉ T := fun e' he' hT' hc => by
    refine hne' fun z hz => ?_
    obtain ⟨g, hzg, hg⟩ := h.exists_end_atTail hz
    refine (hT.mem_iff_of_atTail hzg).1 ?_
    have hc' := h.rot_crossEnd_mem he'
    rcases (hends e').1 he' with ha | hb <;> rcases (hends g).1 hg with ga | gb
    · exact hT.mem_of_sameRegion hT' (hcr _ he') (ha.symm.trans ga)
    · exact hT.mem_of_sameRegion hc (hcr _ hc') ((hA _ ha).symm.trans gb)
    · exact hT.mem_of_sameRegion hc (hcr _ hc') ((hB _ hb).symm.trans ga)
    · exact hT.mem_of_sameRegion hT' (hcr _ he') (hb.symm.trans gb)
  refine ⟨e, heT, h.kind_end_dart he, hcr e he, fun y hy => ?_⟩
  obtain ⟨g, hyg, hg⟩ := h.exists_end_atTail (hsub hy)
  have hgT := (hT.mem_iff_of_atTail hyg).2 hy
  refine ⟨g, hyg, ?_, ?_⟩
  · by_contra hne
    refine hover e he heT (hT.mem_of_sameRegion hgT (hcr g hg) ?_)
    rcases (hends e).1 he with ha | hb <;> rcases (hends g).1 hg with ga | gb
    · exact absurd (ha.symm.trans ga) hne
    · exact gb.symm.trans (hA _ ha)
    · exact ga.symm.trans (hB _ hb)
    · exact absurd (hb.symm.trans gb) hne
  · by_contra hr
    refine hover g hg hgT ((hT.rot_mem_iff _).1 ?_)
    rw [← flip_rot_eq]
    exact (hT.flip_mem_iff _ (hT.rot_mem g hgT)).2 hr

/-- **A curve does not cross one end alone.** -/
theorem crosses_of_crosses (hV : C.IsVertexCapped) (hT : C.IsCurveSide X T)
    (hsub : T ⊆ cellDarts d) (hne : T.Nonempty) {a b : Fin C.size}
    (hends : ∀ e, C.rot e ∈ V ↔ C.SameRegion a e ∨ C.SameRegion b e)
    (hab : ¬ C.SameRegion a b) (hB : ∀ e, C.SameRegion b e → C.SameRegion a (crossEnd e))
    (haT : a ∉ T) (hb : C.Crosses X b) : C.Crosses X a := by
  by_contra ha
  let Tb : Finset (Fin C.size) := {x | ∃ e, AtTail x e ∧ C.SameRegion b e}
  have hTb : ∀ {x : Fin C.size}, x ∈ Tb ↔ ∃ e, AtTail x e ∧ C.SameRegion b e :=
    fun {x} => by simp [Tb]
  have hside : C.IsCurveSide V Tb := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨e, hxe, hbe⟩ := hTb.1 hx
    · exact hTb.2 ⟨e, atTail_rot.2 hxe, hbe⟩
    · have he : C.rot e ∈ V := (hends e).2 (Or.inr hbe)
      rcases hxe with rfl | rfl | rfl
      · refine iff_of_true (hTb.2 ⟨C.next e, Or.inr (Or.inl rfl), hbe.apply_right⟩) ?_
        exact h.notMem_of_rot_mem he
      · refine iff_of_true (hTb.2 ⟨C.flip x, Or.inl rfl, hbe.trans ?_⟩) fun hxV => ?_
        · have := sameRegion_flip_rot_rot (C.rot x)
          rw [C.rot_rot_rot] at this
          exact this.symm
        · exact h.rot_rot_notMem hxV he
      · rw [C.rot_rot_rot] at he
        refine iff_of_false (fun hf => hab ?_) (not_not.2 he)
        obtain ⟨g, hfg, hbg⟩ := hTb.1 hf
        have hx' : C.rot (C.rot (C.rot x)) = x := C.rot_rot_rot x
        have hc := h.rot_crossEnd_mem (e := C.rot (C.rot x)) (by rwa [hx'])
        have ht : AtTail (crossEnd (C.rot (C.rot x))) g := by
          have e₁ := flip_rot_eq (C.rot (C.rot x))
          rw [hx'] at e₁
          rwa [e₁, atTail_rot] at hfg
        have hg := h.eq_of_atTail hc ((hends g).2 (Or.inr hbg)) ht
        exact (hB _ hbe).trans ((hg ▸ hbg).symm)
  have hp : IsPrismSide V Tb := by
    refine ⟨b, hTb.2 ⟨b, Or.inl rfl, Perm.SameCycle.refl _ _⟩,
      h.kind_end_dart ((hends b).2 (Or.inr (Perm.SameCycle.refl _ _))), ?_, fun x hx => ?_⟩
    · rintro ⟨v, hv, hbv⟩
      exact h.notMem_of_rot_mem ((hends v).2 (Or.inr hbv)) hv
    · obtain ⟨e, hxe, hbe⟩ := hTb.1 hx
      exact ⟨e, hxe, hbe, (hends e).2 (Or.inr hbe)⟩
  have hT' : T ⊆ Tb := fun x hx => by
    obtain ⟨e, hxe, he⟩ := h.exists_end_atTail (hsub hx)
    refine hTb.2 ⟨e, hxe, ((hends e).1 he).resolve_left fun hae => haT ?_⟩
    exact hT.mem_of_sameRegion ((hT.mem_iff_of_atTail hxe).2 hx)
      (fun hc => ha (hc.congr hae.symm)) hae.symm
  obtain ⟨rfl, -⟩ := hp.eq_of_subset hV hX hside hT hT' hne
  obtain ⟨x, hxX, hbx⟩ := hb
  exact hT.next_notMem (hTb.2 ⟨x, Or.inl rfl, hbx⟩) hxX
    (hTb.2 ⟨_, Or.inl rfl, hbx.apply_right⟩)

end IsPrism

end NormalSurfaces.Knottedness.PatternedComplex
