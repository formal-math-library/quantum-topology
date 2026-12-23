/-
Paths of pushed projections along the lifted arcs of a side, and homotopies off finitely many
points.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PushedPoint

/-!
# Pushed paths

The lifted arcs of a side, pushed and projected, give paths in a level off the knot which follow
one another as the arcs do. Pushing less and less, their first points go to the crossings of the
knot. Two paths of a level are homotopic off a set if a homotopy with fixed ends keeps their
inner points off it, so paths that end at crossings may be compared.

## Main definitions

* `Manifold3.SeifertIsotopy.IsHomotopicOff`
* `Manifold3.SeifertIsotopy.LevelOff`
* `Manifold3.SeifertIsotopy.IsPushed`
* `Manifold3.SeifertIsotopy.IsPushed.arc`, `Manifold3.SeifertIsotopy.IsPushed.run`
* `Manifold3.SeifertIsotopy.IsPushed.germ`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- The paths are homotopic with fixed ends by a homotopy whose inner points avoid `P`. -/
def IsHomotopicOff {Y : Type*} [TopologicalSpace Y] (P : Set Y) {x y : Y} (p q : Path x y) :
    Prop :=
  ∃ H : Path.Homotopy p q, ∀ s u : I, 0 < u → u < 1 → H (s, u) ∉ P

namespace IsHomotopicOff

variable {Y : Type*} [TopologicalSpace Y] {P : Set Y} {x y : Y} {p q r : Path x y}

theorem refl (h : ∀ u : I, 0 < u → u < 1 → p u ∉ P) : IsHomotopicOff P p p :=
  ⟨Path.Homotopy.refl p, fun _ u h0 h1 => h u h0 h1⟩

theorem symm (h : IsHomotopicOff P p q) : IsHomotopicOff P q p :=
  h.elim fun H hH => ⟨H.symm, fun _ u h0 h1 => hH _ u h0 h1⟩

theorem trans (h : IsHomotopicOff P p q) (h' : IsHomotopicOff P q r) : IsHomotopicOff P p r := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨H', hH'⟩ := h'
  refine ⟨H.trans H', fun s u h0 h1 => ?_⟩
  rw [Path.Homotopy.trans_apply]
  split_ifs
  exacts [hH _ u h0 h1, hH' _ u h0 h1]

theorem mono {P' : Set Y} (h : IsHomotopicOff P p q) (hP : P' ⊆ P) : IsHomotopicOff P' p q :=
  h.elim fun H hH => ⟨H, fun s u h0 h1 hm => hH s u h0 h1 (hP hm)⟩

end IsHomotopicOff

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A level less the knot. -/
abbrev LevelOff (h : M → ℝ) (γ : ℝ → M) (t : ℝ) : Type :=
  ↥{y : {y : M // h y = t} | (y : M) ∉ range γ}

/-- The lifts `b` of the arcs of a side with shift `sh` and turn `t'` are pushed by every part of
the radius up to `η` into the slab, off the knot, and project to the level `t`. -/
structure IsPushed (h : M → ℝ) (γ : ℝ → M) (Θ : ℝ → M → M) (c d t : ℝ) (Φ : C(SolidTorus, M))
    (b : ℤ → C(I, Cover)) (sh t' : ℤ) (η : I) : Prop where
  continuous : Continuous h
  flow : IsKnotFlow h γ Θ c d
  level : t ∈ Icc c d
  pos : 0 < η
  height : ∀ η' ≤ η, ∀ l s, h (pushPoint Φ η' (b l s)) ∈ Icc c d
  off : ∀ η', 0 < η' → η' ≤ η → ∀ l s, pushPoint Φ η' (b l s) ∉ range γ
  glue : ∀ l, b l 1 = shift t' (b (l + sh) 0)

namespace IsPushed

variable {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M} {c d t : ℝ} {Φ : C(SolidTorus, M)}
  {b : ℤ → C(I, Cover)} {sh t' : ℤ} {η : I} (hp : IsPushed h γ Θ c d t Φ b sh t' η)
include hp

theorem pushProj_mem (l : ℤ) (s : I) :
    h (pushProj h Θ t Φ η (b l s)) = t ∧ pushProj h Θ t Φ η (b l s) ∉ range γ := by
  have hI := hp.height η le_rfl l s
  exact ⟨hp.flow.height_levelProj hp.level hI, fun hm =>
    hp.off η hp.pos le_rfl l s ((hp.flow.levelProj_mem_range_iff hp.level hI).1 hm)⟩

/-- The pushed projection of the first point of an arc. -/
def base (l : ℤ) : LevelOff h γ t :=
  ⟨⟨pushProj h Θ t Φ η (b l 0), (hp.pushProj_mem l 0).1⟩, (hp.pushProj_mem l 0).2⟩

theorem pushProj_one (l : ℤ) (η' : I) :
    pushProj h Θ t Φ η' (b l 1) = pushProj h Θ t Φ η' (b (l + sh) 0) := by
  simp only [pushProj, hp.glue, pushPoint_shift]

/-- The pushed projection of an arc, up to where the next begins. -/
def arc (l : ℤ) : Path (hp.base l) (hp.base (l + sh)) where
  toFun s := ⟨⟨pushProj h Θ t Φ η (b l s), (hp.pushProj_mem l s).1⟩, (hp.pushProj_mem l s).2⟩
  continuous_toFun :=
    (((hp.flow.continuous_levelProj hp.continuous).comp
      ((pushPoint Φ η).continuous.comp (b l).continuous)).subtype_mk _).subtype_mk _
  source' := rfl
  target' := Subtype.ext (Subtype.ext (hp.pushProj_one l η))

theorem coe_arc (l : ℤ) (s : I) :
    ((hp.arc l s : {y : M // h y = t}) : M) = pushProj h Θ t Φ η (b l s) :=
  rfl

/-- The pushed projections of `k` arcs that follow one another. -/
def run (l : ℤ) : (k : ℕ) → Path (hp.base l) (hp.base (l + k * sh))
  | 0 => (Path.refl _).cast rfl (by simp)
  | k + 1 => ((run l k).trans (hp.arc (l + k * sh))).cast rfl
      (by rw [Nat.cast_succ, add_mul, one_mul, add_assoc])

/-- The crossing of the knot from which the pushes of the first point of an arc start. -/
def corner (l : ℤ) : {y : M // h y = t} :=
  ⟨pushProj h Θ t Φ 0 (b l 0),
    hp.flow.height_levelProj hp.level (hp.height 0 η.2.1 l 0)⟩

/-- The path of pushes from the crossing to the first point of an arc. -/
def germ (l : ℤ) : Path (hp.corner l) (hp.base l : {y : M // h y = t}) where
  toFun s := ⟨pushProj h Θ t Φ (s * η) (b l 0), hp.flow.height_levelProj hp.level
    (hp.height _ (mul_le_of_le_one_left η.2.1 s.2.2) l 0)⟩
  continuous_toFun := by
    refine ((hp.flow.continuous_levelProj hp.continuous).comp (Φ.continuous.comp
      (coverMap.continuous.comp ?_))).subtype_mk _
    exact continuous_const.prodMk
      ((((continuous_const.sub (continuous_subtype_val.comp
        (continuous_id.mul continuous_const)))).smul continuous_const).subtype_mk _)
  source' := by
    refine Subtype.ext ?_
    show pushProj h Θ t Φ (0 * η) (b l 0) = _
    rw [zero_mul]
    rfl
  target' := by
    refine Subtype.ext ?_
    show pushProj h Θ t Φ (1 * η) (b l 0) = _
    rw [one_mul]
    rfl

/-- Its inner points are off the knot. -/
theorem germ_notMem (l : ℤ) {s : I} (hs : 0 < s) :
    ((hp.germ l s : {y : M // h y = t}) : M) ∉ range γ := fun hm => by
  have hle : s * η ≤ η := mul_le_of_le_one_left η.2.1 s.2.2
  refine hp.off (s * η) ?_ hle l 0 ((hp.flow.levelProj_mem_range_iff hp.level
    (hp.height _ hle l 0)).1 hm)
  exact mul_pos (show (0 : ℝ) < s from hs) (show (0 : ℝ) < η from hp.pos)

end IsPushed

end Manifold3.SeifertIsotopy

end
