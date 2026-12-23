/-
A tube off the new solid tori of a surgery comes from a tube off the link.
-/
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgerySplit
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.ProductCurve
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# Tubes in the image of the complement

A surgery map is a diffeomorphism of the complement of the link onto an open subset of the new
manifold, so a tube in this subset is the image of a tube.

## Main results

* `Manifold3.IsSurgeryMap.exists_tube_preimage`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold3

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {n : ℕ} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {p q : Fin n → ℤ} {g : Y → M}

/-- **Tubes off the new solid tori.**  An oriented tube of a knot inside the image of the
complement of the link is the image of an oriented tube of a knot of the complement. -/
theorem IsSurgeryMap.exists_tube_preimage (hg : IsSurgeryMap oY T p q oM g)
    {K : Knot.Link (𝓡 3) M 1} (U : Knot.Tube K) (hU : U.PreservesOrientation oM)
    (hmem : ∀ x, ∃ y ∈ L.complement, g y = U 0 x) :
    ∃ (K' : Knot.Link (𝓡 3) Y 1) (U' : Knot.Tube K'), U'.PreservesOrientation oY ∧
      ∀ x, U' 0 x ∈ L.complement ∧ g (U' 0 x) = U 0 x := by
  have hsm := fun {x} (hx : x ∈ L.complement) => hg.contMDiffAt_preservesAt hx
  obtain ⟨-, -, -, -, -, he, hes, -⟩ := hg
  have : Nonempty L.complement := let ⟨y, hy, _⟩ := hmem (0, 0); ⟨⟨y, hy⟩⟩
  set e : L.complement → M := fun y => g y
  set ψ : M → L.complement := Function.invFun e with hψdef
  have hψe : ∀ y, ψ (e y) = y := Function.leftInverse_invFun he.injective
  set f : ℝ × ℂ → Y := fun x => (ψ (U 0 x) : Y) with hfdef
  have hf : ∀ x, f x ∈ L.complement ∧ g (f x) = U 0 x := fun x => by
    obtain ⟨y, hy, hgy⟩ := hmem x
    have h : ψ (U 0 x) = ⟨y, hy⟩ := by rw [← hgy]; exact hψe ⟨y, hy⟩
    simp [hfdef, h, hy, hgy]
  have hψs : ∀ y : L.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ (e y) := by
    intro y
    refine Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (hes y)
      (SurgeryData.bijective_mfderiv_of_preservesAt (o := oY.restrictOpens L.complement)
        (o' := oM) ?_) contMDiffAt_id (.of_forall hψe)
    exact (hsm y.2).2.comp (g := g) (f := Subtype.val) (oY.restrictOpens_preserves _ y)
      ((hsm y.2).1.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  have hfs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f := fun x => by
    obtain ⟨y, hy, hgy⟩ := hmem x
    have h : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ (U 0 x) := hgy ▸ hψs ⟨y, hy⟩
    exact ((contMDiff_subtype_val (n := ∞)) _).comp x (h.comp x (U.contMDiff_self 0 x))
  have hfp : ∀ x, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      stdOrientationRealComplex).PreservesAt oY f x := fun x => by
    have h : g ∘ f = U 0 := funext fun x => (hf x).2
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := g) (hsm (hf x).1).2 ?_
      ((hsm (hf x).1).1.mdifferentiableAt (by simp)) (hfs.mdifferentiableAt (by simp))
    rw [h]
    exact hU 0 x
  have hper : ∀ t w, f (t + 2 * Real.pi, w) = f (t, w) := fun t w => by
    simp only [hfdef, U.periodic]
  have hinj : ∀ s t w w', f (s, w) = f (t, w') → w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun s t w w' e' => by
      have h := congrArg g e'
      rw [(hf _).2, (hf _).2] at h
      exact (U.injective h).2
  have hmf : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f x) := fun x =>
    (SurgeryData.bijective_mfderiv_of_preservesAt (hfp x)).1
  let K' : Knot.Link (𝓡 3) Y 1 :=
    { toFun := fun _ t => f (t, 0)
      contMDiff' := fun _ => hfs.comp (contDiff_id.prodMk contDiff_const).contMDiff
      periodic' := fun _ t => hper t 0
      mfderiv_ne_zero' := fun _ t => Knot.Tube.mfderiv_comp_ne_zero
        (by
          have h := hfs
          rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
          exact h)
        (hasDerivAt_id t) (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero)
        (by
          have h := hmf (t, 0)
          rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
          exact h)
      injective' := fun _ _ s t h => ⟨Subsingleton.elim _ _, (hinj s t 0 0 h).2⟩ }
  refine ⟨K', {
    toFun := fun _ => f
    contMDiff' := fun _ => by
      have h := hfs
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      exact h
    periodic' := fun _ => hper
    mfderiv_injective' := fun _ x => by
      have h := hmf x
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      exact h
    injective' := fun _ _ s t w w' h => ⟨Subsingleton.elim _ _, hinj s t w w' h⟩
    core' := fun _ _ => rfl }, fun _ => hfp, hf⟩

end Manifold3
