import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Knot.Diagram.Projection
import Mathlib.Topology.Connected.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Diagrams in the plane

A plane diagram is a family of immersed closed curves in `ℝ × ℝ` that meet themselves and each
other in transversal double points only, with the branch that passes over chosen at each of them.
This is the geometric form of a link diagram: unlike a planar diagram code it remembers the
position in the plane, so that ambient isotopy of the plane makes sense for it.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- Two parameters on numbered circles `ℝ/ℤ` name the same point: same circle, and an integral
difference. -/
def SameParam {n : ℕ} (p q : Fin n × ℝ) : Prop := p.1 = q.1 ∧ ∃ k : ℤ, q.2 = p.2 + k

lemma SameParam.symm {n : ℕ} {p q : Fin n × ℝ} (h : SameParam p q) : SameParam q p := by
  obtain ⟨h₁, k, hk⟩ := h
  exact ⟨h₁.symm, -k, by push_cast; linarith⟩

lemma SameParam.trans {n : ℕ} {p q r : Fin n × ℝ} (h : SameParam p q) (h' : SameParam q r) :
    SameParam p r := by
  obtain ⟨h₁, k, hk⟩ := h
  obtain ⟨h₂, l, hl⟩ := h'
  exact ⟨h₁.trans h₂, k + l, by push_cast; linarith⟩

/-- An oriented link diagram in the plane: closed curves of period one, smooth with non-zero
velocity, whose only singularities are transversal double points, together with a choice of the
branch passing over at each double point.

-/
structure PlaneDiagram where
  /-- The number of components. -/
  numComponents : ℕ
  /-- The components, as periodic curves. -/
  curve : Fin numComponents → ℝ → ℝ × ℝ
  /-- The parameter is that of an overcrossing branch. -/
  IsOver : Fin numComponents → ℝ → Prop
  smooth : ∀ i, ContDiff ℝ ∞ (curve i)
  periodic : ∀ i, Function.Periodic (curve i) 1
  deriv_ne_zero : ∀ i t, deriv (curve i) t ≠ 0
  no_triple : ∀ p q r : Fin numComponents × ℝ, curve p.1 p.2 = curve q.1 q.2 →
    curve p.1 p.2 = curve r.1 r.2 → SameParam p q ∨ SameParam p r ∨ SameParam q r
  transverse : ∀ p q : Fin numComponents × ℝ, curve p.1 p.2 = curve q.1 q.2 →
    ¬ SameParam p q → Link.planeCross (deriv (curve p.1) p.2) (deriv (curve q.1) q.2) ≠ 0
  over_iff : ∀ p q : Fin numComponents × ℝ, curve p.1 p.2 = curve q.1 q.2 →
    ¬ SameParam p q → (IsOver p.1 p.2 ↔ ¬ IsOver q.1 q.2)
  over_double : ∀ p : Fin numComponents × ℝ, IsOver p.1 p.2 →
    ∃ q : Fin numComponents × ℝ, curve p.1 p.2 = curve q.1 q.2 ∧ ¬ SameParam p q

namespace PlaneDiagram

variable (D : PlaneDiagram)

/-- A diagram with exactly one component.
-/
def IsKnotDiagram : Prop := D.numComponents = 1

/-- The subset of the plane covered by a diagram. -/
def image : Set (ℝ × ℝ) := ⋃ i, Set.range (D.curve i)

/-- A connected diagram: the underlying plane figure is a connected non-empty set.

-/
def IsConnected : Prop := _root_.IsConnected D.image

/-- The crossings of a diagram: the points of the plane reached by two branches.
-/
def crossings : Set (ℝ × ℝ) :=
  {x | ∃ p q : Fin D.numComponents × ℝ,
    D.curve p.1 p.2 = x ∧ D.curve q.1 q.2 = x ∧ ¬ SameParam p q}

/-- The number of crossings of a diagram.

-/
def numCrossings : ℕ := D.crossings.ncard

/-- The crossing at which the branch `p` passes over the branch `q` is positive: the velocity of
the upper branch followed by that of the lower one is an anticlockwise pair.

-/
def IsPositiveCrossing (p q : Fin D.numComponents × ℝ) : Prop :=
  0 < Link.planeCross (deriv (D.curve p.1) p.2) (deriv (D.curve q.1) q.2)

/-- A trivial diagram: one component and no crossings, that is a simple closed curve.
-/
def IsTrivial : Prop := D.IsKnotDiagram ∧ D.crossings = ∅

/-- The direction of a parameter: `-t` if `b` holds and `t` otherwise. -/
def flipParam (b : Bool) (t : ℝ) : ℝ := if b then -t else t

@[simp] lemma flipParam_flipParam (b : Bool) (t : ℝ) : flipParam b (flipParam b t) = t := by
  cases b <;> simp [flipParam]

lemma sameParam_flip {n : ℕ} (r : Fin n → Bool) (p q : Fin n × ℝ) :
    SameParam (p.1, flipParam (r p.1) p.2) (q.1, flipParam (r q.1) q.2) ↔ SameParam p q := by
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  simp only [SameParam, and_congr_right_iff]
  rintro rfl
  cases r i
  · simp [flipParam]
  · simp only [flipParam, if_true]
    constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨-k, by push_cast; linarith⟩

lemma deriv_flip (i : Fin D.numComponents) (b : Bool) (t : ℝ) :
    deriv (fun u => D.curve i (flipParam b u)) t =
      (if b then (-1 : ℝ) else 1) • deriv (D.curve i) (flipParam b t) := by
  cases b
  · simp [flipParam]
  · simp [flipParam, deriv_comp_neg]

/-- The diagram with the components singled out by `r` run backwards; the crossings keep their
over branches.
-/
def reverseComponents (r : Fin D.numComponents → Bool) : PlaneDiagram where
  numComponents := D.numComponents
  curve i t := D.curve i (flipParam (r i) t)
  IsOver i t := D.IsOver i (flipParam (r i) t)
  smooth i := by
    cases r i <;> simp only [flipParam, Bool.false_eq_true, if_false, if_true]
    · exact D.smooth i
    · exact (D.smooth i).comp contDiff_neg
  periodic i t := by
    cases r i <;> simp only [flipParam, Bool.false_eq_true, if_false, if_true]
    · exact D.periodic i t
    · rw [neg_add, ← sub_eq_add_neg]; exact (D.periodic i).sub_eq (-t)
  deriv_ne_zero i t := by
    rw [D.deriv_flip]
    cases r i <;> simpa using D.deriv_ne_zero i _
  no_triple p q s h₁ h₂ := by
    simpa [sameParam_flip] using D.no_triple (p.1, flipParam (r p.1) p.2)
      (q.1, flipParam (r q.1) q.2) (s.1, flipParam (r s.1) s.2) h₁ h₂
  transverse p q h hne := by
    have := D.transverse (p.1, flipParam (r p.1) p.2) (q.1, flipParam (r q.1) q.2) h
      (by rwa [sameParam_flip])
    rw [D.deriv_flip, D.deriv_flip]
    generalize deriv (D.curve p.1) (flipParam (r p.1) p.2) = u at this ⊢
    generalize deriv (D.curve q.1) (flipParam (r q.1) q.2) = v at this ⊢
    simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at this ⊢
    intro h0
    apply this
    generalize r p.1 = a at h0
    generalize r q.1 = b at h0
    cases a <;> cases b <;> simp at h0 <;> linarith
  over_iff p q h hne := D.over_iff (p.1, flipParam (r p.1) p.2) (q.1, flipParam (r q.1) q.2) h
    (by rwa [sameParam_flip])
  over_double p hp := by
    obtain ⟨q, hq, hne⟩ := D.over_double (p.1, flipParam (r p.1) p.2) hp
    refine ⟨(q.1, flipParam (r q.1) q.2), by simpa using hq, fun h => hne ?_⟩
    have := (sameParam_flip r p (q.1, flipParam (r q.1) q.2)).2 h
    simpa using this

/-- A plane diagram is the vertical projection of a link: its components are the projected
components of the link, direction-preservingly reparametrised, and at every double point the
branch that passes over is the higher one.

-/
def IsProjectionOf (L : Link) : Prop :=
  ∃ (e : Fin D.numComponents ≃ Fin L.numComponents) (h : Fin D.numComponents → CircleReparam),
    (∀ i t, L.shadow (e i) ((h i).toFun t) = D.curve i t) ∧
      ∀ p q : Fin D.numComponents × ℝ, D.curve p.1 p.2 = D.curve q.1 q.2 → ¬ SameParam p q →
        (D.IsOver p.1 p.2 ↔
          L.curve (e q.1) ((h q.1).toFun q.2) 2 < L.curve (e p.1) ((h p.1).toFun p.2) 2)

/-- A diagram presents an oriented link when it is the projection of an ambient isotopic link.
-/
def Presents (L : Link) : Prop := ∃ L' : Link, L.IsIsotopic L' ∧ D.IsProjectionOf L'

/-- A diagram presents an unoriented link when, after reversing some components of the link, it
presents it as an oriented link.
-/
def PresentsUnoriented (L : Link) : Prop :=
  ∃ r : Fin L.numComponents → Bool, D.Presents (L.reverseComponents r)

end PlaneDiagram

/-- An ambient isotopy of the plane: a smooth family of diffeomorphisms starting at the identity,
with the inverse family also smooth.

-/
structure PlaneIsotopy where
  /-- The family. -/
  toFun : ℝ → ℝ × ℝ → ℝ × ℝ
  /-- The family of inverses. -/
  invFun : ℝ → ℝ × ℝ → ℝ × ℝ
  smooth : ContDiff ℝ ∞ (Function.uncurry toFun)
  smooth_inv : ContDiff ℝ ∞ (Function.uncurry invFun)
  left_inv : ∀ t x, invFun t (toFun t x) = x
  right_inv : ∀ t x, toFun t (invFun t x) = x
  map_zero : ∀ x, toFun 0 x = x

namespace PlaneIsotopy

/-- The constant isotopy. -/
protected def refl : PlaneIsotopy where
  toFun _ x := x
  invFun _ x := x
  smooth := by fun_prop
  smooth_inv := by fun_prop
  left_inv := by intros; rfl
  right_inv := by intros; rfl
  map_zero _ := rfl

/-- The inverse isotopy. -/
def symm (ψ : PlaneIsotopy) : PlaneIsotopy where
  toFun := ψ.invFun
  invFun := ψ.toFun
  smooth := ψ.smooth_inv
  smooth_inv := ψ.smooth
  left_inv := ψ.right_inv
  right_inv := ψ.left_inv
  map_zero x := by simpa [ψ.right_inv] using (ψ.map_zero (ψ.invFun 0 x)).symm

/-- The pointwise composite of two isotopies. -/
def trans (φ ψ : PlaneIsotopy) : PlaneIsotopy where
  toFun t x := ψ.toFun t (φ.toFun t x)
  invFun t x := φ.invFun t (ψ.invFun t x)
  smooth := ψ.smooth.comp (contDiff_fst.prodMk φ.smooth)
  smooth_inv := φ.smooth_inv.comp (contDiff_fst.prodMk ψ.smooth_inv)
  left_inv := by intros; simp [ψ.left_inv, φ.left_inv]
  right_inv := by intros; simp [φ.right_inv, ψ.right_inv]
  map_zero x := by simp [φ.map_zero, ψ.map_zero]

end PlaneIsotopy

namespace PlaneDiagram

/-- Plane isotopy of oriented diagrams: an ambient isotopy of the plane carries every component
of one diagram onto one of the other, direction included, and over branches to over branches.

-/
def IsIsotopic (D D' : PlaneDiagram) : Prop :=
  ∃ (e : Fin D.numComponents ≃ Fin D'.numComponents) (ψ : PlaneIsotopy)
    (h : Fin D.numComponents → CircleReparam),
    ∀ i t, ψ.toFun 1 (D.curve i t) = D'.curve (e i) ((h i).toFun t) ∧
      (D.IsOver i t ↔ D'.IsOver (e i) ((h i).toFun t))

lemma isIsotopic_refl (D : PlaneDiagram) : D.IsIsotopic D :=
  ⟨Equiv.refl _, .refl, fun _ => .id, fun _ _ => ⟨rfl, Iff.rfl⟩⟩

lemma IsIsotopic.symm {D D' : PlaneDiagram} (hD : D.IsIsotopic D') : D'.IsIsotopic D := by
  obtain ⟨e, ψ, h, H⟩ := hD
  refine ⟨e.symm, ψ.symm, fun j => (h (e.symm j)).symm, fun j t => ?_⟩
  have := H (e.symm j) (((h (e.symm j)).symm).toFun t)
  rw [Equiv.apply_symm_apply, show (h (e.symm j)).toFun ((h (e.symm j)).symm.toFun t) = t from
    (h (e.symm j)).toFun_symm t] at this
  exact ⟨by rw [← this.1]; exact ψ.left_inv 1 _, this.2.symm⟩

lemma IsIsotopic.trans {D D' D'' : PlaneDiagram} (h₁ : D.IsIsotopic D')
    (h₂ : D'.IsIsotopic D'') : D.IsIsotopic D'' := by
  obtain ⟨e, φ, g, G⟩ := h₁
  obtain ⟨e', ψ, h, H⟩ := h₂
  refine ⟨e.trans e', φ.trans ψ, fun i => (g i).trans (h (e i)), fun i t => ⟨?_, ?_⟩⟩
  · show ψ.toFun 1 (φ.toFun 1 (D.curve i t)) = _
    rw [(G i t).1, (H _ _).1]
    rfl
  · exact (G i t).2.trans (H _ _).2

end PlaneDiagram

end Canon
