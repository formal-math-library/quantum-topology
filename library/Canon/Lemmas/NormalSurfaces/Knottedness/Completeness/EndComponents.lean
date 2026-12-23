/-
The components of the end lakes of a surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Corners

/-!
# Components of end lakes

Along the rim of an end lake and across the glued regions at it the nearest points on the edges
leaving the lakes are crossed with one sign. So every end lake of a two-sided surface is in one of
the components of end lakes, on one side.

## Main results

* `PatternedComplex.Pattern.IsEndLake.exists_isEndLakes`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- The edges leaving two following lakes of a component are crossed with one sign at the nearest
points. -/
theorem IsEndLake.sign_eq_of_step {e e' : Fin C.size} (h : P.IsEndLake e) (h' : P.IsEndLake e')
    (hs : P.IsCoorientation s) (hstep : IsEndStep e e') :
    s ⟨C.rot e', ⟨0, h'.count_pos e' (Perm.SameCycle.refl _ _)⟩⟩ =
      s ⟨C.rot e, ⟨0, h.count_pos e (Perm.SameCycle.refl _ _)⟩⟩ := by
  have hself : C.SameRegion e e := Perm.SameCycle.refl _ _
  have hnext : C.SameRegion e (C.next e) := hself.apply_right
  have key : ∀ a : 0 < P.count (C.rot (C.next e)),
      s ⟨C.rot (C.next e), ⟨0, a⟩⟩ = s ⟨C.rot e, ⟨0, h.count_pos e hself⟩⟩ := fun a => by
    have := congrArg s (h.arc_eq e hself (h.count_pos e hself) a)
    rw [hs.arc, hs.flip] at this
    exact (Bool.not_inj this).symm
  rcases hstep with rfl | ⟨hk, rfl⟩
  · exact key _
  · refine Eq.trans ?_ (key (h.count_pos _ hnext))
    set w := C.rot (C.next e)
    have hw : C.flip w = C.next.symm (C.flip e) := by
      rw [Equiv.eq_symm_apply]
      simp [w, next_apply, C.flip_flip, C.rot_rot_rot]
    have hfw : C.kind (C.flip w) = .glued := by
      rw [hw, ← C.kind_next, ← next_apply, Equiv.apply_symm_apply]
      exact hk
    have hd : C.rot (C.flip (C.glue (C.flip e))) = C.glue (C.flip w) := by
      have hn : C.rot w = C.flip e := by simp [w, next_apply, C.rot_rot_rot]
      have := C.next_glue_next _ hfw
      simp only [C.flip_flip, hn] at this
      exact this
    have a' : 0 < P.count (C.rot (C.flip (C.glue (C.flip e)))) :=
      h'.count_pos _ (Perm.SameCycle.refl _ _)
    have hp : (⟨C.rot (C.flip (C.glue (C.flip e))), ⟨0, a'⟩⟩ : Point P.count) =
          P.gluePoint (P.flipPoint ⟨w, ⟨0, h.count_pos _ hnext⟩⟩) := by
      refine Point.ext_val ?_ ?_
      · simp only [fst_gluePoint, fst_flipPoint, hd]
      · rw [P.val_gluePoint (by rw [P.fst_flipPoint]; exact hfw), P.val_flipPoint,
          P.fst_flipPoint, P.count_flip]
        simp
    rw [hp, hs.glue _ (by rw [P.fst_flipPoint]; exact hfw), hs.flip, Bool.not_not]

/-- **Every end lake is in a component of end lakes on one side.** -/
theorem IsEndLake.exists_isEndLakes {e : Fin C.size} (he : P.IsEndLake e)
    (hs : P.IsCoorientation s) :
    ∃ b K, e ∈ K ∧ P.IsEndLakes s b K := by
  classical
  let R := fun x y : Fin C.size => P.IsEndLake x ∧ P.IsEndLake y ∧ IsEndStep x y
  let sign := fun x : Fin C.size =>
    if a : 0 < P.count (C.rot x) then s ⟨C.rot x, ⟨0, a⟩⟩ else false
  let K : Finset (Fin C.size) := Finset.univ.filter (Relation.EqvGen R e)
  have hmem : ∀ {x}, x ∈ K ↔ Relation.EqvGen R e x := by simp [K]
  have hinv : ∀ x y, Relation.EqvGen R x y →
      (P.IsEndLake x ↔ P.IsEndLake y) ∧ sign x = sign y := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      refine ⟨iff_of_true hxy.1 hxy.2.1, ?_⟩
      simp only [sign, dif_pos (hxy.1.count_pos x (Perm.SameCycle.refl _ _)),
        dif_pos (hxy.2.1.count_pos y (Perm.SameCycle.refl _ _))]
      exact (hxy.1.sign_eq_of_step hxy.2.1 hs hxy.2.2).symm
    | refl => exact ⟨Iff.rfl, rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩
  have hlake : ∀ x ∈ K, P.IsEndLake x := fun x hx => (hinv e x (hmem.1 hx)).1.1 he
  have hstep : ∀ x y, x ∈ K → P.IsEndLake y → IsEndStep x y → y ∈ K := fun x y hx hy hxy =>
    hmem.2 (.trans _ _ _ (hmem.1 hx) (.rel _ _ ⟨hlake x hx, hy, hxy⟩))
  refine ⟨sign e, K, hmem.2 (.refl e), ⟨⟨e, hmem.2 (.refl e)⟩, hlake, fun x hx =>
    hstep x _ hx ((hlake x hx).congr (Perm.SameCycle.refl C.next x).apply_right) (Or.inl rfl),
    fun x hx a => ?_, fun x hx hk hy => hstep x _ hx hy (Or.inr ⟨hk, rfl⟩), ?_⟩⟩
  · rw [(hinv e x (hmem.1 hx)).2]
    simp only [sign, dif_pos a]
  · let Q := fun x y : Fin C.size => x ∈ K ∧ y ∈ K ∧ IsEndStep x y
    have hK : ∀ {u v}, Relation.EqvGen R u v → (u ∈ K ↔ v ∈ K) := fun {u v} huv =>
      ⟨fun h => hmem.2 (.trans _ _ _ (hmem.1 h) huv),
        fun h => hmem.2 (.trans _ _ _ (hmem.1 h) (.symm _ _ huv))⟩
    have hQ : ∀ x y, Relation.EqvGen R x y → x ∈ K → Relation.EqvGen Q x y := by
      intro x y hxy
      induction hxy with
      | rel x y hxy => exact fun hx => .rel _ _ ⟨hx, (hK (.rel _ _ hxy)).1 hx, hxy.2.2⟩
      | refl x => exact fun _ => .refl x
      | symm u v huv ih => exact fun hv => .symm _ _ (ih ((hK huv).2 hv))
      | trans u v w huv _ ih ih' =>
        exact fun hu => .trans _ _ _ (ih hu) (ih' ((hK huv).1 hu))
    exact fun x hx y hy => hQ x y (.trans _ _ _ (.symm _ _ (hmem.1 hx)) (hmem.1 hy)) hx

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
