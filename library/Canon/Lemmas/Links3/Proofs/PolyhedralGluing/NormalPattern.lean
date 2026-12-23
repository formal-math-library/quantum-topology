/-
Normal patterns of the certificate of knottedness against normal surfaces.
-/
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.SurfaceOfPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.Normal
import Canon.Published3.PolyhedralGluing.Normal
import Mathlib.Data.Fin.VecNotation

/-!
# Normal patterns

The certificate of knottedness calls a pattern in a patterned cell complex normal when its curves
obey the rules that hold for surfaces of least complexity.  Such a pattern is an official normal
surface, and the rules ask for more: a disc that cuts off a corner between three faces in the
boundary is normal, but it does not obey them.

## Main results

* `Published3.Links.PatternedComplex.isNormal_iff`: if no region is on both sides of an edge, the
  normal patterns are the official normal surfaces that obey the rules.
* `Published3.Links.PatternedComplex.exists_isNormal_and_not_isNormal`: an official normal surface
  that does not obey the rules.
-/

namespace Published3.Links.PatternedComplex

open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex PolyhedralGluing

variable {C : PatternedComplex} (P : C.Pattern)

/-- Two points are on one official disc when they are on one curve. -/
theorem disc_eq_disc_iff (p q : Point P.count) :
    (surface P).disc p = (surface P).disc q ↔ P.SameCurve p q := by
  have h : (fun p q : Point P.count => q = P.arc p ∨ q = Crossing.reverse C.flip P.count_flip p) =
      fun p q => q = P.arc p ∨ q = P.flipPoint p := by
    simp only [reverse_flip]
  refine (Quot.eq (r := fun p q : Point P.count =>
    q = P.arc p ∨ q = Crossing.reverse C.flip P.count_flip p)).trans ?_
  rw [h]
  rfl

variable {P}

/-- The darts of a curve. -/
theorem mem_curveDarts {p q : Point P.count} (h : P.SameCurve p q) : q.1 ∈ P.curveDarts p := by
  classical
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, q.2, h⟩

/-- **Normal patterns** are the official normal surfaces that obey the rules of least complexity, if
no edge has one region on both sides. -/
theorem isNormal_iff (hC : C.IsBridgeless) : P.IsNormal ↔
    (surface P).toDiscSystem.IsNormal ∧ ∀ p, C.IsNormalCrossing (P.curveDarts p) := by
  refine ⟨fun h => ⟨?_, h.isNormalCrossing⟩, fun h => ⟨fun d i j hij => ?_, h.2⟩⟩
  · have once (p q : Point P.count) (h₁ : p.1 = q.1) (h₂ : P.SameCurve p q) : p = q := by
      obtain ⟨d, i⟩ := p
      obtain ⟨e, j⟩ := q
      obtain rfl : d = e := h₁
      exact congrArg _ (h.edge_once d i j h₂)
    have lake (p : Point P.count) {d : Fin C.size} (hd : d ∈ P.curveDarts p) (h₁ : C.glue d = d) :
        C.kind d = .lake := by
      have h₂ := (h.isNormalCrossing p).kind_ne_cap d hd
      have h₃ := (C.glue_ne_iff d).not.1 (not_not.2 h₁)
      cases hk : C.kind d <;> simp_all
    have adjacent (p : Point P.count) (h₁ : C.IsBridge p.1)
        (h₂ : C.glue (C.flip (P.arc p).1) = C.flip (P.arc p).1) :
        (P.arc p).1 ≠ C.next p.1 ∧ C.next (P.arc p).1 ≠ p.1 := by
      have hX := h.isNormalCrossing p
      have hp := mem_curveDarts (Pattern.SameCurve.refl p)
      have ha := hX.flip_mem _ (mem_curveDarts (P.sameCurve_arc p))
      constructor <;> intro hn
      · refine hX.finger (C.flip p.1) (hX.flip_mem _ hp) ⟨h₁.2, by rw [C.flip_flip, h₁.1]⟩ ?_ ?_ <;>
          rw [← next_apply, ← hn]
        · rw [kind_rot, lake p ha h₂]
        · exact crosses_rot_iff.2 (crosses_of_mem ha)
      · have hr : C.rot (C.rot p.1) = C.flip (P.arc p).1 := by
          rw [← hn, next_apply, C.rot_rot_rot]
        refine hX.finger p.1 hp h₁ ?_ ?_ <;> rw [hr]
        · exact lake p ha h₂
        · exact crosses_of_mem ha
    have twice (p q : Point P.count) (h₁ : C.glue p.1 = p.1) (h₂ : C.SameRegion p.1 q.1)
        (h₃ : P.SameCurve p q) : q = p ∨ q = P.arc p := by
      have hp := mem_curveDarts (Pattern.SameCurve.refl p)
      have ha := P.sameCurve_arc p
      obtain h' | h' | h' := (h.isNormalCrossing p).lake_once p.1 hp (P.arc p).1 (mem_curveDarts ha)
        q.1 (mem_curveDarts h₃) (lake p hp h₁) (P.sameRegion_arc p) h₂
      · exact absurd (once p _ h' ha).symm (P.arc_ne p)
      · exact .inl (once p q h' h₃).symm
      · exact .inr (once _ q h' (ha.symm.trans h₃)).symm
    exact ⟨fun p q h₁ h₂ => once p q h₁ ((disc_eq_disc_iff P p q).1 h₂),
      fun p hp => hC p.1 (hp ▸ P.sameRegion_arc p),
      fun p h₁ h₂ => adjacent p ⟨(C.glue_ne_iff _).1 h₁, (C.glue_ne_iff _).1 h₂⟩,
      fun p q h₁ h₂ h₃ => twice p q h₁ h₂ ((disc_eq_disc_iff P p q).1 h₃)⟩
  · exact eq_of_heq (Sigma.mk.inj (h.1.eq_of_disc_eq ⟨d, i⟩ ⟨d, j⟩ rfl
      ((disc_eq_disc_iff P _ _).2 hij))).2

/-- A ball whose boundary sphere is divided into three faces by two corners and three edges between
them, as a complex without gluings. -/
def threeLakes : PatternedComplex where
  size := 6
  rot := ⟨![1, 2, 0, 5, 3, 4], ![2, 0, 1, 4, 5, 3], by decide, by decide⟩
  flip := ⟨![3, 4, 5, 0, 1, 2], ![3, 4, 5, 0, 1, 2], by decide, by decide⟩
  kind _ := .lake
  glue := 1
  mark _ := false
  rot_rot_rot := by decide
  rot_ne := by decide
  flip_flip := by decide
  flip_ne := by decide
  kind_next _ := rfl
  glue_glue _ := rfl
  glue_ne_iff _ := by simp
  kind_glue _ := rfl
  next_glue_next _ h := nomatch h
  glue_not_sameCycle _ h := nomatch h
  mark_flip _ := rfl
  mark_glue _ := rfl
  kind_ne_cap_of_mark _ h := nomatch h

/-- The disc that separates the two corners. -/
def cornerDisc : threeLakes.Pattern where
  count _ := 1
  count_flip _ := rfl
  count_glue _ := rfl
  count_eq_zero_of_cap _ h := nomatch h
  arc :=
    { toFun p := ⟨threeLakes.next p.1, p.2⟩
      invFun p := ⟨threeLakes.next p.1, p.2⟩
      left_inv := by decide
      right_inv := by decide }
  arc_arc := by decide
  arc_ne := by decide
  sameRegion_arc p := ⟨1, by simp⟩
  between_arc p q h := by
    obtain ⟨k, hk, h₁, h₂⟩ := h
    obtain _ | _ | k := k
    · exact absurd hk (lt_irrefl 0)
    · refine absurd h₁ ?_
      clear h₁ h₂
      revert p q
      decide
    · refine absurd ?_ (h₂ 2 (by omega))
      clear h₁ h₂
      revert p
      decide
  arc_glue p := by
    revert p
    decide

/-- **An official normal surface that does not obey the rules** of least complexity: it cuts off a
corner between three faces in the boundary of a ball. -/
theorem exists_isNormal_and_not_isNormal : ∃ (C : PatternedComplex) (P : C.Pattern),
    C.IsBridgeless ∧ (surface P).toDiscSystem.IsNormal ∧ ¬ P.IsNormal := by
  have region {d e : Fin threeLakes.size} (h : threeLakes.SameRegion d e) :
      e = d ∨ e = threeLakes.next d := by
    have hi : ∀ d, threeLakes.next (threeLakes.next d) = d := by decide
    obtain ⟨n, rfl⟩ := SameRegion.exists_iterate h
    obtain hn | hn := Nat.even_or_odd n
    · exact .inl (congrFun (Function.Involutive.iterate_even hi hn) d)
    · exact .inr (congrFun (Function.Involutive.iterate_odd hi hn) d)
  have h₁ : ∀ d, ¬ (threeLakes.flip d = d ∨ threeLakes.flip d = threeLakes.next d) := by decide
  have h₂ : ∀ p q : Point cornerDisc.count, p.1 = q.1 → p = q := fun p q h =>
    Point.ext_val h (congrArg Fin.val (Subsingleton.elim (α := Fin 1) p.2 q.2))
  refine ⟨threeLakes, cornerDisc, fun d h => h₁ d (region h), ⟨fun p q h _ => h₂ p q h,
    fun p h => h₁ p.1 (.inr h.symm), fun _ h => absurd rfl h,
    fun p q _ h _ => (region h).imp (h₂ q p) (h₂ q _)⟩, fun h => ?_⟩
  let p : Point cornerDisc.count := ⟨(0 : Fin 6), (0 : Fin 1)⟩
  have hX := h.isNormalCrossing p
  have hp := mem_curveDarts (Pattern.SameCurve.refl p)
  exact hX.corner (0 : Fin 6) rfl rfl rfl ⟨crosses_of_mem hp,
    crosses_rot_iff.2 (crosses_of_mem (hX.flip_mem _ hp)),
    crosses_of_mem (hX.flip_mem _ (mem_curveDarts (cornerDisc.sameCurve_arc p)))⟩

end Published3.Links.PatternedComplex
