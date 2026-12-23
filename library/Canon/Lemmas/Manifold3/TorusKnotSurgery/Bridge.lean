/-
A surgery on a torus knot in its invariant tube.
-/
import Canon.DehnSurgery.Knot
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TorusKnotFraming
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Manifold3.DehnSurgeryTube
import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Fibration
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Unoriented

/-!
# From a zero-framed tube of a torus knot to its invariant tube

A surgery on the torus knot `T(p, q)` with coefficient `P / Q` in a zero-framed tube that preserves
orientation is the surgery with coefficient `(P - p q Q) / Q` in the invariant tube, and is
homeomorphic to a smooth manifold that carries gluing data along the invariant tube.

## Main results

* `Knot.Tube.isDehnSurgery_of_sphereLinkingNumber_eq`: surgery in the 3-sphere depends on the
  tube only through orientation and framing.
* `Manifold3.TorusKnotSurgery.isDehnSurgery_tube_zero`: the change of coefficient.
* `Manifold3.TorusKnotSurgery.exists_model`: the model with gluing data.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Surgery in the 3-sphere along two tubes that preserve orientation and have the same framing
gives the same spaces. -/
theorem isDehnSurgery_of_sphereLinkingNumber_eq (A B : Tube L)
    (hA : A.PreservesOrientation (Manifold.sphereOrientation 3))
    (hB : B.PreservesOrientation (Manifold.sphereOrientation 3))
    (h : ∀ i, (A.corePair i).sphereLinkingNumber 0 1 = (B.corePair i).sphereLinkingNumber 0 1)
    {p q : Fin n → ℤ} {W : Type*} [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgery A p q W) : Manifold3.IsDehnSurgery B p q W := by
  obtain ⟨Ξ, -, hΞ⟩ := A.exists_diffeomorph_of_sphereLinkingNumber_eq B hA hB h
  have himage : ∀ (i : Fin n) (S : Set ℂ), S ⊆ closedBall 0 1 →
      ∀ x, Ξ x ∈ B i '' (univ ×ˢ S) ↔ x ∈ A i '' (univ ×ˢ S) := by
    intro i S hS x
    constructor
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, hx⟩
      exact ⟨(t, w), ⟨mem_univ _, hw⟩,
        Ξ.toEquiv.injective ((hΞ i t w (mem_closedBall_zero_iff.1 (hS hw))).trans hx)⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨(t, w), ⟨mem_univ _, hw⟩, (hΞ i t w (mem_closedBall_zero_iff.1 (hS hw))).symm⟩
  refine hW.of_ambient_homeomorph Ξ.toHomeomorph (fun x => ?_)
    (fun i x => himage i _ sphere_subset_closedBall x) fun i u => ?_
  · simp only [openTube, mem_iUnion]
    exact exists_congr fun i => himage i _ ball_subset_closedBall x
  · exact (hΞ i _ _ (le_of_eq (Circle.norm_coe _))).symm

end Knot.Tube

namespace Manifold3.TorusKnotSurgery

open Knot

variable {p q : ℤ} {hpq : Int.gcd p q = 1}

/-- The coefficient `P / Q` in a zero-framed tube of the torus knot is `(P - p q Q) / Q` in the
invariant tube. -/
theorem isDehnSurgery_tube_zero {T : Tube (torusKnot p q hpq)} (hT : T.IsZeroFramed)
    (hTo : T.PreservesOrientation (Manifold.sphereOrientation 3)) {P Q : ℤ} {W : Type*}
    [TopologicalSpace W] (hW : IsDehnSurgery T (fun _ => P) (fun _ => Q) W) :
    IsDehnSurgery (TorusKnotTube.tube p q hpq 0) (fun _ => P - p * q * Q) (fun _ => Q) W := by
  have h1 := T.isDehnSurgery_of_sphereLinkingNumber_eq (TorusKnotTube.tube p q hpq (-(p * q)))
    hTo (TorusKnotTube.preservesOrientation_tube p q hpq _) (fun i => by
      rw [(T.abelianization_parallel_eq_one_iff i (T.parallelLoop i) fun _ => rfl).1 (hT i),
        ((TorusKnotTube.tube p q hpq (-(p * q))).abelianization_parallel_eq_one_iff i _
          fun _ => rfl).1 (TorusKnotTube.isZeroFramed_tube p q hpq i)]) hW
  rw [isDehnSurgery_iff_of_twist (fun _ => -(p * q)) (fun i t w =>
    tube_apply_eq_tube_zero hpq _ i t w)] at h1
  simpa [sub_eq_add_neg] using h1

/-- Every surgery along the invariant tube is homeomorphic to a compact oriented smooth manifold
with gluing data. -/
theorem exists_model {m Q : ℤ} {W : Type*} [TopologicalSpace W]
    (hW : IsDehnSurgery (TorusKnotTube.tube p q hpq 0) (fun _ => m) (fun _ => Q) W) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : T2Space M) (_ : CompactSpace M)
      (_oM : Manifold.Orientation (𝓡 3) M) (e : (torusKnot p q hpq).complement → M)
      (h : ℝ × ℂ → M) (r s : ℤ), Topology.IsOpenEmbedding e ∧
      ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h ∧
      (∀ x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) h x)) ∧
      range e ∪ range h = univ ∧ s * m - Q * r = 1 ∧ IsGlued e h m Q r s ∧
      Nonempty (M ≃ₜ W) := by
  obtain ⟨M, i1, i2, i3, oM, hs⟩ := exists_isOrientedDehnSurgery_sphere
    (TorusKnotTube.tube p q hpq 0) (TorusKnotTube.preservesOrientation_tube p q hpq 0)
    (p := fun _ => m) (q := fun _ => Q) hW.isCoprime
  obtain ⟨φ⟩ := (isDehnSurgery_of_isOrientedDehnSurgery hs).nonempty_homeomorph hW
  obtain ⟨hM, -, e, g, r, s, he, -, -, hgs, hgo, hcov, hdet, hglue⟩ := hs
  have hbh := fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hgo i x)
  have hc : CompactSpace M :=
    SurgeryData.compactSpace he.isEmbedding hgs hbh hcov hdet hglue
  refine ⟨M, i1, i2, i3, hM, hc, oM, e, g 0, r 0, s 0, he, hgs 0, hbh 0, ?_, hdet 0,
    fun y t u θ hy => hglue 0 y t u θ hy, ⟨φ⟩⟩
  rw [← hcov]
  congr 1
  exact (iUnion_eq_const fun i => by rw [Subsingleton.elim i 0]).symm

end Manifold3.TorusKnotSurgery
