/-
Families of circles that cross, without triple points.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.FramedQuadruple
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.CrossingFields

/-!
# Crossing families

Finitely many smooth families of circles, the circles of any two of which cross and no three of the
tori of which have a common point, have rigid frames for all the others.  So any two, three or four
of their tori are framed with one frame for each torus.

## Main definitions

* `RefinedNotions.SignedNaturality.AreCrossing`: such families.
* `RefinedNotions.SignedNaturality.AreCrossing.tori`,
  `RefinedNotions.SignedNaturality.AreCrossing.triple`,
  `RefinedNotions.SignedNaturality.AreCrossing.quadruple`: the framed tori of two, three and four.

## Main results

* `RefinedNotions.SignedNaturality.AreCrossing.nonempty_frame`: their rigid frames.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FarFloer.Signs FloerAnalysis
open FloerTheory.RectangleSigns FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d n : ℕ}

/-- Smooth families of circles that cross, no three of the tori of which have a common point. -/
structure AreCrossing (C : Fin n → Fin d → Circle → S) : Prop where
  isSmoothFamily : ∀ i, IsSmoothFamily (C i)
  crosses : ∀ i j, i < j → Crosses (C i) (C j)
  disjoint : ∀ i j l, i < j → j < l →
    torus (range ∘ C i) ∩ torus (range ∘ C j) ∩ torus (range ∘ C l) = ∅

namespace AreCrossing

variable {C : Fin n → Fin d → Circle → S} (h : AreCrossing C)
include h

omit [RiemannSurface S] [Nonempty S] in
/-- Some of the families, in their order. -/
theorem comp {m : ℕ} {e : Fin m → Fin n} (he : StrictMono e) : AreCrossing (C ∘ e) :=
  ⟨fun _ => h.isSmoothFamily _, fun _ _ hij => h.crosses _ _ (he hij),
    fun _ _ _ hij hjl => h.disjoint _ _ _ (he hij) (he hjl)⟩

omit [RiemannSurface S] [Nonempty S] in
/-- No three of the tori have a common point, in any order. -/
theorem inter_eq_empty {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    torus (range ∘ C i) ∩ torus (range ∘ C j) ∩ torus (range ∘ C l) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x ⟨⟨hi, hj⟩, hl⟩ => ?_
  rcases hij.lt_or_gt with h₁ | h₁ <;> rcases hjl.lt_or_gt with h₂ | h₂ <;>
    rcases hil.lt_or_gt with h₃ | h₃
  all_goals first
    | exact (h.disjoint i j l ‹_› ‹_›).le ⟨⟨hi, hj⟩, hl⟩
    | exact (h.disjoint i l j ‹_› ‹_›).le ⟨⟨hi, hl⟩, hj⟩
    | exact (h.disjoint j i l ‹_› ‹_›).le ⟨⟨hj, hi⟩, hl⟩
    | exact (h.disjoint j l i ‹_› ‹_›).le ⟨⟨hj, hl⟩, hi⟩
    | exact (h.disjoint l i j ‹_› ‹_›).le ⟨⟨hl, hi⟩, hj⟩
    | exact (h.disjoint l j i ‹_› ‹_›).le ⟨⟨hl, hj⟩, hi⟩

omit [RiemannSurface S] [Nonempty S] in
/-- Families on the two sides of a third one are different. -/
theorem ne_of_lt {i j l : Fin n} (hij : i < j) (hjl : j < l) : C i ≠ C l := fun e => by
  obtain _ | d := d
  · have hm (k : Fin n) : SymmetricProductSpace.mk Fin.elim0 ∈ torus (range ∘ C k) :=
      ⟨_, fun m => m.elim0, rfl⟩
    exact (h.disjoint i j l hij hjl).le ⟨⟨hm i, hm j⟩, hm l⟩
  · have hc := h.crosses i l (hij.trans hjl) 0 0 1 1 (by rw [e])
    rw [← e] at hc
    exact hc (by simp [Complex.mul_im, mul_comm])

/-- **Rigid frames** of each of the families for all the others. -/
theorem nonempty_frame (i : Fin n) :
    Nonempty (RigidFrame (C i) (C '' {j | j < i}) (C '' {j | i < j})) := by
  have hm {c : Fin d → Circle → S} (hc : c ∈ C '' {j | j < i} ∪ C '' {j | i < j}) :
      ∃ j ≠ i, C j = c := by
    rcases hc with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    exacts [⟨j, hj.ne, rfl⟩, ⟨j, hj.ne', rfl⟩]
  refine nonempty_rigidFrame (h.isSmoothFamily i).1 (toFinite _) (toFinite _) ?_ ?_ ?_ ?_
  · refine disjoint_left.2 ?_
    rintro _ ⟨j, hj, rfl⟩ ⟨l, hl, e⟩
    exact h.ne_of_lt hj hl e.symm
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨(h.isSmoothFamily j).1, h.crosses _ _ hj⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨(h.isSmoothFamily j).1, h.crosses _ _ hj⟩
  · intro a ha b hb hab
    obtain ⟨j, hj, rfl⟩ := hm ha
    obtain ⟨l, hl, rfl⟩ := hm hb
    exact h.inter_eq_empty (fun e => hab (e ▸ rfl)) hl hj

/-- A rigid frame of each of the families for all the others. -/
def frame (i : Fin n) : RigidFrame (C i) (C '' {j | j < i}) (C '' {j | i < j}) :=
  (h.nonempty_frame i).some

variable {i j l o : Fin n} (hij : i < j) (hjl : j < l) (hlo : l < o)

include hij hjl in
omit [RiemannSurface S] [Nonempty S] in
/-- Three of the families, in their order. -/
theorem three : AreCrossing ![C i, C j, C l] := by
  have he : StrictMono ![i, j, l] := Fin.strictMono_iff_lt_succ.2 fun k => by
    fin_cases k
    exacts [hij, hjl]
  convert h.comp he
  funext k
  fin_cases k <;> rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]

/-- The framed tori of two of the families. -/
def tori : FramedTori (d := d) (torus (range ∘ C i)) (torus (range ∘ C j)) :=
  (h.frame i).field.tori (h.frame j).field (h.isSmoothFamily i) (h.isSmoothFamily j)
    (h.crosses i j hij) ⟨j, hij, rfl⟩ ⟨i, hij, rfl⟩

/-- The frames extend smoothly near each point. -/
theorem extendsLocally_tori : (h.tori hij).ExtendsLocally :=
  (h.frame i).field.extendsLocally_tori (h.frame j).field (h.isSmoothFamily i) (h.isSmoothFamily j)
    (h.crosses i j hij) ⟨j, hij, rfl⟩ ⟨i, hij, rfl⟩

/-- The framed triple of three of the families. -/
def triple : FramedTriple (d := d) (torus (range ∘ C i)) (torus (range ∘ C j))
    (torus (range ∘ C l)) where
  ab := h.tori hij
  bc := h.tori hjl
  ac := h.tori (hij.trans hjl)
  frame_α _ _ := rfl
  frame_β _ _ := rfl
  frame_γ _ _ := rfl

/-- The frames extend smoothly near each point. -/
theorem extendsLocally_triple : (h.triple hij hjl).ExtendsLocally :=
  ⟨h.extendsLocally_tori hij, h.extendsLocally_tori hjl, h.extendsLocally_tori (hij.trans hjl)⟩

/-- The framed quadruple of four of the families. -/
def quadruple : FramedQuadruple (d := d) (torus (range ∘ C i)) (torus (range ∘ C j))
    (torus (range ∘ C l)) (torus (range ∘ C o)) where
  abc := h.triple hij hjl
  acd := h.triple (hij.trans hjl) hlo
  bd := h.tori (hjl.trans hlo)
  ac_eq := rfl
  frame_b _ _ := rfl
  frame_d _ _ := rfl

/-- The frames extend smoothly near each point. -/
theorem extendsLocally_quadruple : (h.quadruple hij hjl hlo).ExtendsLocally :=
  ⟨h.extendsLocally_triple hij hjl, h.extendsLocally_triple (hij.trans hjl) hlo,
    h.extendsLocally_tori (hjl.trans hlo)⟩

end AreCrossing

end RefinedNotions.SignedNaturality

end
