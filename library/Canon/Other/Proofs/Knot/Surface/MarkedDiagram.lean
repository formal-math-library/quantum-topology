import Canon.Other.Proofs.Knot.Diagram.Plane
import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Marked diagrams on a surface

A marked diagram on a surface, which may be non-orientable, is a family of immersed closed curves
with transverse double points, at each of which a pair of opposite corners is marked. The marked
corners stand for the crossing data, which on a non-orientable surface cannot be given as *over*
and *under*.

## Main definitions

* `Canon.MarkedDiagram`, `Canon.MarkedDiagram.reverseComponents`;
* `Canon.MarkedDiagram.taitNumber`;
* `Canon.MarkedDiagram.IsIsotopicVia`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

variable (I F) in
/-- A marked link diagram on a surface, a smooth Hausdorff manifold of dimension two, with or
without boundary and orientable or not: finitely many, possibly no, immersed closed curves in the
interior whose only singularities are transverse double points, and at every double point a
marked pair of opposite corners; parameters have period one and give each component a direction.

-/
structure MarkedDiagram [IsManifold I ∞ F] [T2Space F] where
  /-- The number of components. -/
  numComponents : ℕ
  /-- The components, as periodic curves. -/
  curve : Fin numComponents → ℝ → F
  /-- The corner spanned by the velocities of the two branches is marked. -/
  IsMarked : Fin numComponents × ℝ → Fin numComponents × ℝ → Prop
  /-- The manifold is a surface. -/
  finrank_eq : Module.finrank ℝ E = 2
  smooth : ∀ i, ContMDiff 𝓘(ℝ) I ∞ (curve i)
  periodic : ∀ i, Function.Periodic (curve i) 1
  velocity_ne_zero : ∀ i t, curveVelocity I (curve i) t ≠ 0
  isInteriorPoint : ∀ i t, I.IsInteriorPoint (curve i t)
  no_triple : ∀ p q r : Fin numComponents × ℝ, curve p.1 p.2 = curve q.1 q.2 →
    curve p.1 p.2 = curve r.1 r.2 → SameParam p q ∨ SameParam p r ∨ SameParam q r
  transverse : ∀ p q : Fin numComponents × ℝ, curve p.1 p.2 = curve q.1 q.2 → ¬SameParam p q →
    LinearIndependent ℝ (M := E)
      ![curveVelocity I (curve p.1) p.2, curveVelocity I (curve q.1) q.2]
  marked_symm : ∀ p q, IsMarked p q → IsMarked q p
  marked_congr : ∀ p q p' q', SameParam p p' → SameParam q q' →
    IsMarked p q → IsMarked p' q'
  marked_double : ∀ p q, IsMarked p q → curve p.1 p.2 = curve q.1 q.2 ∧ ¬SameParam p q

namespace MarkedDiagram

variable [IsManifold I ∞ F] [T2Space F] (D : MarkedDiagram I F)

/-- Two parameters name the two branches at a double point. -/
def IsDouble (p q : Fin D.numComponents × ℝ) : Prop :=
  D.curve p.1 p.2 = D.curve q.1 q.2 ∧ ¬SameParam p q

open PlaneDiagram (flipParam)

lemma curveVelocity_flip (i : Fin D.numComponents) (b : Bool) (t : ℝ) :
    curveVelocity I (fun u => D.curve i (flipParam b u)) t =
      ((if b then (-1 : ℝ) else 1) • curveVelocity I (D.curve i) (flipParam b t) : E) := by
  cases b
  · show curveVelocity I (D.curve i) t = ((1 : ℝ) • curveVelocity I (D.curve i) t : E)
    exact (one_smul ℝ (curveVelocity I (D.curve i) t : E)).symm
  · have h : HasMFDerivAt 𝓘(ℝ) I (fun u => D.curve i (-u)) t
        ((mfderiv 𝓘(ℝ) I (D.curve i) (-t)).comp (-ContinuousLinearMap.id ℝ ℝ)) :=
      (((D.smooth i).mdifferentiable (by simp)) (-t)).hasMFDerivAt.comp t
        (hasFDerivAt_id t).neg.hasMFDerivAt
    show mfderiv 𝓘(ℝ) I (fun u => D.curve i (-u)) t (1 : ℝ) =
      ((-1 : ℝ) • curveVelocity I (D.curve i) (-t) : E)
    rw [h.mfderiv]
    exact (map_neg (mfderiv 𝓘(ℝ) I (D.curve i) (-t)) (1 : ℝ)).trans
      (neg_one_smul ℝ (curveVelocity I (D.curve i) (-t) : E)).symm

/-- The diagram with the components singled out by `r` run backwards; the marked corners are
unchanged, so the spanning test at a double point flips when just one of its branches is reversed.
-/
def reverseComponents (r : Fin D.numComponents → Bool) : MarkedDiagram I F where
  numComponents := D.numComponents
  curve i t := D.curve i (flipParam (r i) t)
  IsMarked p q := D.IsDouble (p.1, flipParam (r p.1) p.2) (q.1, flipParam (r q.1) q.2) ∧
    (D.IsMarked (p.1, flipParam (r p.1) p.2) (q.1, flipParam (r q.1) q.2) ↔ r p.1 = r q.1)
  finrank_eq := D.finrank_eq
  smooth i := by
    cases r i <;> simp only [flipParam, Bool.false_eq_true, if_false, if_true]
    · exact D.smooth i
    · exact (D.smooth i).comp contDiff_neg.contMDiff
  periodic i t := by
    cases r i <;> simp only [flipParam, Bool.false_eq_true, if_false, if_true]
    · exact D.periodic i t
    · rw [neg_add, ← sub_eq_add_neg]; exact (D.periodic i).sub_eq (-t)
  velocity_ne_zero i t := by
    rw [D.curveVelocity_flip]
    exact smul_ne_zero (M := E) (by cases r i <;> norm_num) (D.velocity_ne_zero i _)
  isInteriorPoint i t := D.isInteriorPoint i _
  no_triple p q s h₁ h₂ := by
    simpa [PlaneDiagram.sameParam_flip] using D.no_triple (p.1, flipParam (r p.1) p.2)
      (q.1, flipParam (r q.1) q.2) (s.1, flipParam (r s.1) s.2) h₁ h₂
  transverse p q h hne := by
    have h' := D.transverse (p.1, flipParam (r p.1) p.2) (q.1, flipParam (r q.1) q.2) h
      (by rwa [PlaneDiagram.sameParam_flip])
    rw [D.curveVelocity_flip, D.curveVelocity_flip]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 h' (a * if r p.1 then -1 else 1)
      (b * if r q.1 then -1 else 1)
      ((congrArg₂ (· + ·) (mul_smul _ _ _) (mul_smul _ _ _)).trans hab)
    constructor
    · exact (mul_eq_zero.1 ha).resolve_right (by cases r p.1 <;> norm_num)
    · exact (mul_eq_zero.1 hb).resolve_right (by cases r q.1 <;> norm_num)
  marked_symm p q := fun ⟨⟨h, hne⟩, hm⟩ => ⟨⟨h.symm, fun h' => hne h'.symm⟩,
    ⟨fun h' => (hm.1 (D.marked_symm _ _ h')).symm, fun h' => D.marked_symm _ _ (hm.2 h'.symm)⟩⟩
  marked_congr p q p' q' hp hq := fun ⟨⟨h, hne⟩, hm⟩ => by
    have hp' := (PlaneDiagram.sameParam_flip r p p').2 hp
    have hq' := (PlaneDiagram.sameParam_flip r q q').2 hq
    have key : ∀ a b : Fin D.numComponents × ℝ, SameParam a b →
        D.curve a.1 a.2 = D.curve b.1 b.2 := fun a b hab => by
      obtain ⟨h₁, k, hk⟩ := hab
      rw [← h₁, hk]
      exact (((D.periodic a.1).int_mul k) a.2 |> fun e => by simpa using e.symm)
    refine ⟨⟨(key _ _ hp').symm.trans (h.trans (key _ _ hq')), fun h' =>
      hne (hp'.trans (h'.trans hq'.symm))⟩, ?_⟩
    rw [← hp.1, ← hq.1]
    rw [← hp.1] at hp'
    rw [← hq.1] at hq'
    exact ⟨fun h' => hm.1 (D.marked_congr _ _ _ _ hp'.symm hq'.symm h'),
      fun h' => D.marked_congr _ _ _ _ hp' hq' (hm.2 h')⟩
  marked_double p q := fun ⟨⟨h, hne⟩, _⟩ =>
    ⟨h, fun h' => hne ((PlaneDiagram.sameParam_flip r p q).2 h')⟩

open Classical in
/-- The Tait number of a component: the sum, over the crossings of the component with itself, of
`+1` where the two forward velocities span a marked corner and `-1` where they do not. It does
not depend on the direction of the component.

-/
def taitNumber (i : Fin D.numComponents) : ℤ :=
  ∑ᶠ st ∈ {st : ℝ × ℝ | 0 ≤ st.1 ∧ st.1 < st.2 ∧ st.2 < 1 ∧ D.curve i st.1 = D.curve i st.2},
    if D.IsMarked (i, st.1) (i, st.2) then (1 : ℤ) else -1

/-- An isotopy of the surface carries one unoriented diagram onto the other, matching the
components by `e`: a smooth family of diffeomorphisms starting at the identity ends at one that
takes every component onto its partner, up to a change of parameter and direction, and marked
corners to marked corners.

-/
def IsIsotopicVia (D D' : MarkedDiagram I F)
    (e : Fin D.numComponents ≃ Fin D'.numComponents) : Prop :=
  ∃ (ψ χ : ℝ × F → F) (h : Fin D.numComponents → CircleReparam)
    (r : Fin D.numComponents → Bool),
    ContMDiff (𝓘(ℝ).prod I) I ∞ ψ ∧ ContMDiff (𝓘(ℝ).prod I) I ∞ χ ∧
    (∀ s x, χ (s, ψ (s, x)) = x ∧ ψ (s, χ (s, x)) = x) ∧ (∀ x, ψ (0, x) = x) ∧
    (∀ i t, ψ (1, D.curve i t) = D'.curve (e i) (flipParam (r i) ((h i).toFun t))) ∧
    ∀ p q, D.IsDouble p q → (D.IsMarked p q ↔
      (D'.IsMarked (e p.1, flipParam (r p.1) ((h p.1).toFun p.2))
        (e q.1, flipParam (r q.1) ((h q.1).toFun q.2)) ↔ r p.1 = r q.1))

end MarkedDiagram

end Canon
