/-
Framed tubes of one link of the 3-sphere correspond under a diffeomorphism that moves only
their solid tori.
-/
import Canon.Lemmas.Export.CGP.SphereGluing.Change
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Knot.TubeAmbientSphere

/-!
# Change of tube with support

Two orientation-preserving tubes of one link of the 3-sphere whose parallels link the components
equally often are carried onto one another by a diffeomorphism which is the identity outside the
two tubes.  So a surgery map along one of them gives a surgery map along the other which differs
from it inside the tubes alone.

## Main results

* `Knot.Tube.exists_diffeomorph_supported`
* `Knot.Tube.exists_isSurgeryMap_eqOn`
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Uniqueness of framed tubes, with support.** The diffeomorphism that carries the solid tori
of `A` onto those of `B` fixes every point outside both tubes. -/
theorem exists_diffeomorph_supported (A B : Tube L)
    (hA : A.PreservesOrientation (Manifold.sphereOrientation 3))
    (hB : B.PreservesOrientation (Manifold.sphereOrientation 3))
    (h : ∀ i, (A.corePair i).sphereLinkingNumber 0 1 = (B.corePair i).sphereLinkingNumber 0 1) :
    ∃ Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ ∧
      (∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (A i (t, w)) = B i (t, w)) ∧
      ∀ x, (∀ i p, A i p ≠ x) → (∀ i p, B i p ≠ x) → Ξ x = x := by
  choose S G k ε Γ₃ Γ₄ hS hG hAG hε hΓ₃ hΓ₄ h3G h43 h4 using A.exists_isCoreFamily_change B
  obtain ⟨Ξ₄, ho₄, hΞ₄, hs₄⟩ := A.exists_diffeomorph_of_isCoreFamily_supported hΓ₄
  obtain ⟨Ξ₃, ho₃, hΞ₃, hs₃⟩ := A.exists_diffeomorph_of_isCoreFamily_supported hΓ₃
  obtain ⟨Ξ₁, ho₁, hΞ₁, hs₁⟩ := B.exists_diffeomorph_of_isCoreFamily_supported fun i =>
    isCoreFamily_radialShrink (hS i)
  have hmove : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ₄.symm.trans (Ξ₃.trans Ξ₁.symm)
      (A.twist k i (t, w)) = B i (t, w) := fun i t w hw => by
    have hε' : ε i = true :=
      (hε i).2 fun t => coreDet_pos_of_preservesOrientation hA hB i (hG i) (hAG i) t
    show Ξ₁.symm (Ξ₃ (Ξ₄.symm _)) = _
    have e4 := hΞ₄ i (t, w) hw
    rw [h4, h43, hε'] at e4
    have e1 := hΞ₁ i (t, w) hw
    simp only [Real.smoothTransition.zero, mul_zero, radialShrink_zero_left,
      Real.smoothTransition.one, mul_one] at e1
    have et : A.twist k i (t, w) = A i (t, Complex.exp (k i * t * Complex.I) * w) := by
      rw [twist_apply]
    rw [et, show A i (t, Complex.exp (k i * t * Complex.I) * w) =
        Ξ₄ (A i (Γ₃ i 0 (t, w))) by simpa using e4.symm, Ξ₄.symm_apply_apply,
      hΞ₃ i (t, w) hw, h3G, hAG, ← e1, Ξ₁.symm_apply_apply]
  have hk : ∀ i, k i = 0 := fun i => by
    have h1 := sphereLinkingNumber_corePair_eq_of_homeomorph (fun i => twist_preserves k (hA i)) hB
      (Ξ₄.symm.trans (Ξ₃.trans Ξ₁.symm)).toHomeomorph hmove i
    rw [sphereLinkingNumber_corePair_twist_of_preservesOrientation hA k i, h i] at h1
    linarith
  refine ⟨_, (ho₄ _).diffeomorph_symm.diffeomorph_trans
    ((ho₃ _).diffeomorph_trans (ho₁ _).diffeomorph_symm), fun i t w hw => ?_, fun x hxA hxB => ?_⟩
  · have := hmove i t w hw
    rw [twist_apply, hk i] at this
    simpa using this
  · have e4 : Ξ₄.symm x = x := Ξ₄.injective ((Ξ₄.apply_symm_apply x).trans (hs₄ x hxA).symm)
    have e1 : Ξ₁.symm x = x := Ξ₁.injective ((Ξ₁.apply_symm_apply x).trans (hs₁ x hxB).symm)
    show Ξ₁.symm (Ξ₃ (Ξ₄.symm x)) = x
    rw [e4, hs₃ x hxA, e1]

/-- **A surgery map for another tube.** If `A` and `B` are orientation-preserving tubes of one
link with the same framings, a surgery map along `B` is changed to one along `A` by a change
inside the two tubes. -/
theorem exists_isSurgeryMap_eqOn {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (A B : Tube L)
    (hA : A.PreservesOrientation (Manifold.sphereOrientation 3))
    (h : ∀ i, (A.corePair i).sphereLinkingNumber 0 1 = (B.corePair i).sphereLinkingNumber 0 1)
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) B 0 1 o g) :
    ∃ g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) A 0 1 o g' ∧
      ∀ x, (∀ i p, A i p ≠ x) → (∀ i p, B i p ≠ x) → g' x = g x := by
  obtain ⟨Ξ, hΞo, hΞ, hs⟩ := exists_diffeomorph_supported A B hA hg.2.1 h
  exact ⟨g ∘ Ξ, Export.SphereGluing.isSurgeryMap_comp_of_eqOn hg hA Ξ hΞo hΞ,
    fun x hxA hxB => congrArg g (hs x hxA hxB)⟩

end Knot.Tube
