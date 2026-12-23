/-
From a projection of the sphere of `ℂ²` onto a lens space to an oriented presentation on the
sphere of `ℝ⁴`.
-/
import Canon.Lemmas.Skein.LensSpace.Cover
import Canon.Lemmas.Skein.ProjectiveSpace.Symmetries
import Canon.Lemmas.Manifold3.LensSpace.ProjectionSplitting
import Canon.Lemmas.Manifold3.ProjectiveSplitting
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Oriented presentations of a lens space

A smooth manifold `M` is given as the lens space `L(p, q)` by a projection `π` of the unit sphere
of `ℂ²` onto `M` (`Manifold3.IsLensSpaceProjection`).  The skein module of `M` is computed with a
presentation on the unit sphere of `ℝ⁴` that preserves orientation (`Skein.Lens.IsCover`).  This
file passes from the first to the second.

The identification `(z, w) ↦ (re z, im z, re w, im w)` of the two spheres is a diffeomorphism,
so `π` read on the sphere of `ℝ⁴` is a local diffeomorphism.  The sphere being connected, it
preserves or reverses a given orientation of `M`; in the second case its composite with the
reflection `(z, w) ↦ (z, conj w)` preserves orientation, and presents `M` as `L(p, -q)`.  The
two cores and the two solid tori are the same subsets of `M` for the three maps.

## Main results

* `Skein.Lens.contMDiff_complexSphereHomeomorph`,
  `Skein.Lens.contMDiff_complexSphereHomeomorph_symm`.
* `Skein.Lens.exists_isCover_of_isLensSpaceProjection`: an oriented manifold with a projection
  onto `L(p, q)`, `p ≥ 1`, has a presentation `Skein.Lens.IsCover p q'` with `q' = q` or
  `q' = -q`, whose cores and solid tori are the images under the projection of the circles
  `w = 0`, `z = 0` and of the pieces `|w| ≤ |z|`, `|z| ≤ |w|` of the sphere.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Lens

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four
attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

/-! ### The two spheres -/

/-- The first complex coordinate of the point of the sphere of `ℝ⁴` under a point `(z, w)` of the
sphere of `ℂ²` is `z`. -/
theorem fstC_complexSphereHomeomorph (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    fstC (Manifold3.complexSphereHomeomorph x : EuclideanSpace ℝ (Fin 4)) =
      (x : EuclideanSpace ℂ (Fin 2)) 0 := by
  rw [Manifold3.coe_complexSphereHomeomorph]
  apply Complex.ext <;> simp [fstC]

/-- The second complex coordinate of the point of the sphere of `ℝ⁴` under a point `(z, w)` of
the sphere of `ℂ²` is `w`. -/
theorem sndC_complexSphereHomeomorph (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sndC (Manifold3.complexSphereHomeomorph x : EuclideanSpace ℝ (Fin 4)) =
      (x : EuclideanSpace ℂ (Fin 2)) 1 := by
  rw [Manifold3.coe_complexSphereHomeomorph]
  apply Complex.ext <;> simp [sndC]

/-- The first coordinate of the point of the sphere of `ℂ²` over a point of the sphere of `ℝ⁴`
is its first complex coordinate. -/
theorem complexSphereHomeomorph_symm_zero (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (Manifold3.complexSphereHomeomorph.symm y : EuclideanSpace ℂ (Fin 2)) 0 =
      fstC (y : EuclideanSpace ℝ (Fin 4)) := by
  rw [← fstC_complexSphereHomeomorph, Homeomorph.apply_symm_apply]

/-- The second coordinate of the point of the sphere of `ℂ²` over a point of the sphere of `ℝ⁴`
is its second complex coordinate. -/
theorem complexSphereHomeomorph_symm_one (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (Manifold3.complexSphereHomeomorph.symm y : EuclideanSpace ℂ (Fin 2)) 1 =
      sndC (y : EuclideanSpace ℝ (Fin 4)) := by
  rw [← sndC_complexSphereHomeomorph, Homeomorph.apply_symm_apply]

/-- The identification of the sphere of `ℂ²` with the sphere of `ℝ⁴` is smooth. -/
theorem contMDiff_complexSphereHomeomorph :
    ContMDiff (𝓡 3) (𝓡 3) ∞ Manifold3.complexSphereHomeomorph := by
  have h0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℂ (Fin 2) => v 0 := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℂ (Fin 2) => v 1 := contDiff_piLp_apply 2
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
        vec ((x : EuclideanSpace ℂ (Fin 2)) 0) ((x : EuclideanSpace ℂ (Fin 2)) 1)) :=
    (contDiff_vec h0 h1).contMDiff.comp contMDiff_coe_sphere
  exact hg.codRestrict_sphere fun x => (Manifold3.complexSphereHomeomorph x).2

/-- The identification of the sphere of `ℝ⁴` with the sphere of `ℂ²` is smooth. -/
theorem contMDiff_complexSphereHomeomorph_symm :
    ContMDiff (𝓡 3) (𝓡 3) ∞ Manifold3.complexSphereHomeomorph.symm := by
  have h0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 4) => fstC v := by
    have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 4) =>
        Complex.equivRealProdCLM.symm (v 0, v 1) :=
      Complex.equivRealProdCLM.symm.contDiff.comp
        ((contDiff_piLp_apply 2).prodMk (contDiff_piLp_apply 2))
    exact h
  have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 4) => sndC v := by
    have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 4) =>
        Complex.equivRealProdCLM.symm (v 2, v 3) :=
      Complex.equivRealProdCLM.symm.contDiff.comp
        ((contDiff_piLp_apply 2).prodMk (contDiff_piLp_apply 2))
    exact h
  have hg0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 4) =>
      (WithLp.toLp 2 ![fstC v, sndC v] : EuclideanSpace ℂ (Fin 2)) := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i
    · exact h0
    · exact h1
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (WithLp.toLp 2 ![fstC (y : EuclideanSpace ℝ (Fin 4)),
          sndC (y : EuclideanSpace ℝ (Fin 4))] : EuclideanSpace ℂ (Fin 2))) :=
    hg0.contMDiff.comp contMDiff_coe_sphere
  exact hg.codRestrict_sphere fun y => (Manifold3.complexSphereHomeomorph.symm y).2

/-- The identification of the sphere of `ℂ²` with the sphere of `ℝ⁴`, as a diffeomorphism. -/
def complexSphereDiffeomorph :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold3.complexSphereHomeomorph.toEquiv
  contMDiff_toFun := contMDiff_complexSphereHomeomorph
  contMDiff_invFun := contMDiff_complexSphereHomeomorph_symm

/-- A subset of the sphere of `ℝ⁴` cut out by a condition on the two complex coordinates is the
image of the subset of the sphere of `ℂ²` cut out by the same condition. -/
theorem image_symm_setOf (P : ℂ → ℂ → Prop) :
    Manifold3.complexSphereHomeomorph.symm ''
        {y | P (fstC (y : EuclideanSpace ℝ (Fin 4))) (sndC (y : EuclideanSpace ℝ (Fin 4)))} =
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        P ((x : EuclideanSpace ℂ (Fin 2)) 0) ((x : EuclideanSpace ℂ (Fin 2)) 1)} := by
  rw [Homeomorph.image_symm]
  ext x
  simp only [mem_preimage, mem_ofPred_eq, fstC_complexSphereHomeomorph,
    sndC_complexSphereHomeomorph]

/-! ### The reflection -/

/-- The first complex coordinate of the reflected vector is unchanged. -/
theorem fstC_conjLast (v : EuclideanSpace ℝ (Fin 4)) : fstC (RP3.conjLast v) = fstC v := by
  rw [RP3.conjLast_apply]
  apply Complex.ext <;> simp [fstC]

/-- The second complex coordinate of the reflected vector is the conjugate. -/
theorem sndC_conjLast (v : EuclideanSpace ℝ (Fin 4)) :
    sndC (RP3.conjLast v) = (starRingEnd ℂ) (sndC v) := by
  rw [RP3.conjLast_apply]
  apply Complex.ext <;> simp [sndC]

/-- The reflection `(z, w) ↦ (z, conj w)` of the unit sphere of `ℝ⁴ = ℂ²`. -/
def reflect (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold.sphereEquiv RP3.conjLast x

/-- The first complex coordinate of the reflected point is unchanged. -/
theorem fstC_reflect (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    fstC (reflect x : EuclideanSpace ℝ (Fin 4)) = fstC (x : EuclideanSpace ℝ (Fin 4)) := by
  rw [reflect, Manifold.coe_sphereEquiv, fstC_conjLast]

/-- The second complex coordinate of the reflected point is the conjugate. -/
theorem sndC_reflect (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sndC (reflect x : EuclideanSpace ℝ (Fin 4)) =
      (starRingEnd ℂ) (sndC (x : EuclideanSpace ℝ (Fin 4))) := by
  rw [reflect, Manifold.coe_sphereEquiv, sndC_conjLast]

/-- The reflection is an involution of the sphere. -/
theorem reflect_reflect (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    reflect (reflect x) = x := by
  apply Subtype.ext
  refine ext_coords ?_ ?_
  · rw [fstC_reflect, fstC_reflect]
  · rw [sndC_reflect, sndC_reflect, starRingEnd_self_apply]

/-- The reflection is onto. -/
theorem surjective_reflect : Surjective reflect :=
  fun x => ⟨reflect x, reflect_reflect x⟩

/-- The reflection is a smooth map of the sphere. -/
theorem contMDiff_reflect : ContMDiff (𝓡 3) (𝓡 3) ∞ reflect :=
  (Manifold.contMDiff_sphereEquiv (n := 3) RP3.conjLast).of_le le_top

/-- The reflection reverses the orientation of the sphere. -/
theorem reverses_reflect :
    (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) reflect :=
  (Manifold.reverses_sphereEquiv_iff 3 RP3.conjLast).2 RP3.det_conjLast_neg

/-- A subset of the sphere cut out by a condition on the two complex coordinates that does not
change when the second coordinate is conjugated has the same image under a map and under its
composite with the reflection. -/
theorem image_comp_reflect_setOf {X : Type*} (ρ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X)
    (P : ℂ → ℂ → Prop) (hP : ∀ z w, P z ((starRingEnd ℂ) w) ↔ P z w) :
    (ρ ∘ reflect) ''
        {y | P (fstC (y : EuclideanSpace ℝ (Fin 4))) (sndC (y : EuclideanSpace ℝ (Fin 4)))} =
      ρ '' {y | P (fstC (y : EuclideanSpace ℝ (Fin 4))) (sndC (y : EuclideanSpace ℝ (Fin 4)))} := by
  rw [image_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change P (fstC (reflect y : EuclideanSpace ℝ (Fin 4)))
      (sndC (reflect y : EuclideanSpace ℝ (Fin 4)))
    rw [fstC_reflect, sndC_reflect, hP]
    exact hy
  · intro hx
    refine ⟨reflect x, ?_, reflect_reflect x⟩
    change P (fstC (reflect x : EuclideanSpace ℝ (Fin 4)))
      (sndC (reflect x : EuclideanSpace ℝ (Fin 4)))
    rw [fstC_reflect, sndC_reflect, hP]
    exact hx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### Presentations from local diffeomorphisms -/

/-- A local diffeomorphism of the sphere of `ℝ⁴` onto an oriented manifold `M` whose fibres are
the orbits of `(z, w) ↦ (ζ z, ζ ^ q w)`, `ζ = exp (2πi/p)`, presents `M` as the lens space
`L(p, q)` if it preserves orientation; otherwise its composite with the reflection
`(z, w) ↦ (z, conj w)` presents `M` as `L(p, -q)`. -/
theorem isCover_or_isCover_comp_reflect {p : ℕ} {q : ℤ} (o : Manifold.Orientation I M)
    {ρ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (hρ : IsLocalDiffeomorph (𝓡 3) I ∞ ρ)
    (hsurj : Surjective ρ)
    (hfib : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ρ x = ρ y ↔ ∃ k : ℤ,
      fstC (y : EuclideanSpace ℝ (Fin 4)) =
          ((Circle.exp (2 * Real.pi / p) ^ k : Circle) : ℂ) *
            fstC (x : EuclideanSpace ℝ (Fin 4)) ∧
        sndC (y : EuclideanSpace ℝ (Fin 4)) =
          ((Circle.exp (2 * Real.pi / p) ^ (q * k) : Circle) : ℂ) *
            sndC (x : EuclideanSpace ℝ (Fin 4))) :
    IsCover p q o ρ ∨ IsCover p (-q) o (ρ ∘ reflect) := by
  have hconn : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  obtain ⟨x₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := inferInstance
  have hbij : Bijective (mfderiv (𝓡 3) I ρ x₀) :=
    ((hρ x₀).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hsm : ContMDiff (𝓡 3) I ∞ ρ := hρ.contMDiff
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.sphereOrientation 3) o hbij with h | h
  · left
    exact ⟨hsm, hsurj, fun x => h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun y _ => hρ y) (mem_univ x₀) (mem_univ x), hfib⟩
  · right
    have hrev : ∀ x, (Manifold.sphereOrientation 3).PreservesAt (-o) ρ x := fun x =>
      h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        isPreconnected_univ (fun y _ => hρ y) (mem_univ x₀) (mem_univ x)
    refine ⟨hsm.comp contMDiff_reflect, hsurj.comp surjective_reflect, fun x => ?_, fun x y => ?_⟩
    · have h1 := (hrev (reflect x)).neg_neg
      rw [Manifold.Orientation.neg_neg] at h1
      exact h1.comp (reverses_reflect x) (hsm.mdifferentiableAt (by simp))
        (contMDiff_reflect.mdifferentiableAt (by simp))
    · rw [Function.comp_apply, Function.comp_apply, hfib]
      simp only [fstC_reflect, sndC_reflect]
      refine exists_congr fun k => and_congr_right fun _ => ?_
      have e : ((Circle.exp (2 * Real.pi / p) ^ (-q * k) : Circle) : ℂ) =
          (starRingEnd ℂ) ((Circle.exp (2 * Real.pi / p) ^ (q * k) : Circle) : ℂ) := by
        rw [neg_mul, zpow_neg, Circle.coe_inv_eq_conj]
      rw [e]
      constructor
      · intro h2
        have h3 := congrArg (starRingEnd ℂ) h2
        rwa [starRingEnd_self_apply, map_mul, starRingEnd_self_apply] at h3
      · intro h2
        rw [h2, map_mul, starRingEnd_self_apply]

/-! ### From a projection onto a lens space -/

/-- The image under `π ∘ e⁻¹` of a subset of the sphere of `ℝ⁴` cut out by a condition on the two
complex coordinates is the image under `π` of the subset of the sphere of `ℂ²` cut out by the
same condition, `e` being the identification of the two spheres. -/
theorem image_comp_symm_setOf {X : Type*} (π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X)
    (P : ℂ → ℂ → Prop) :
    (π ∘ Manifold3.complexSphereHomeomorph.symm) ''
        {y | P (fstC (y : EuclideanSpace ℝ (Fin 4))) (sndC (y : EuclideanSpace ℝ (Fin 4)))} =
      π '' {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        P ((x : EuclideanSpace ℂ (Fin 2)) 0) ((x : EuclideanSpace ℂ (Fin 2)) 1)} := by
  rw [image_comp, image_symm_setOf]

/-- **From a projection onto a lens space to an oriented presentation.**  Let `π` be a projection
of the sphere of `ℂ²` onto the manifold `M` presenting it as the lens space `L(p, q)`, `p ≥ 1`,
and let `o` be an orientation of `M`.  Then `M` has a presentation `π'` on the sphere of `ℝ⁴`
as the lens space `L(p, q')`, with `q' = q` or `q' = -q` coprime to `p`, which preserves
orientation and whose cores and solid tori are the images under `π` of the circles `w = 0`,
`z = 0` and of the pieces `|w| ≤ |z|`, `|z| ≤ |w|` of the sphere. -/
theorem exists_isCover_of_isLensSpaceProjection {p : ℕ} {q : ℤ} (hp : 0 < p)
    (o : Manifold.Orientation I M) {π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}
    (hπ : Manifold3.IsLensSpaceProjection I p q π) :
    ∃ (q' : ℤ) (π' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      IsCover p q' o π' ∧ IsCoprime (p : ℤ) q' ∧
      coreA π' = π '' {x | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0} ∧
      coreB π' = π '' {x | (x : EuclideanSpace ℂ (Fin 2)) 0 = 0} ∧
      solidA π' =
        π '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} ∧
      solidB π' =
        π '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} := by
  have hρ : IsLocalDiffeomorph (𝓡 3) I ∞ (π ∘ Manifold3.complexSphereHomeomorph.symm) :=
    fun y => (complexSphereDiffeomorph.symm.isLocalDiffeomorph y).comp I M (hπ.1 _)
  have hsurj : Surjective (π ∘ Manifold3.complexSphereHomeomorph.symm) :=
    hπ.2.1.comp Manifold3.complexSphereHomeomorph.symm.surjective
  have hfib : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (π ∘ Manifold3.complexSphereHomeomorph.symm) x =
        (π ∘ Manifold3.complexSphereHomeomorph.symm) y ↔ ∃ k : ℤ,
      fstC (y : EuclideanSpace ℝ (Fin 4)) =
          ((Circle.exp (2 * Real.pi / p) ^ k : Circle) : ℂ) *
            fstC (x : EuclideanSpace ℝ (Fin 4)) ∧
        sndC (y : EuclideanSpace ℝ (Fin 4)) =
          ((Circle.exp (2 * Real.pi / p) ^ (q * k) : Circle) : ℂ) *
            sndC (x : EuclideanSpace ℝ (Fin 4)) := fun x y => by
    rw [Function.comp_apply, Function.comp_apply, hπ.eq_iff_exists_zpow]
    simp only [complexSphereHomeomorph_symm_zero, complexSphereHomeomorph_symm_one]
  have hcop := hπ.isCoprime hp
  have hA := image_comp_symm_setOf π fun _ w => w = 0
  have hB := image_comp_symm_setOf π fun z _ => z = 0
  have hVA := image_comp_symm_setOf π fun z w => ‖w‖ ≤ ‖z‖
  have hVB := image_comp_symm_setOf π fun z w => ‖z‖ ≤ ‖w‖
  rcases isCover_or_isCover_comp_reflect o hρ hsurj hfib with h | h
  · exact ⟨q, _, h, hcop, hA, hB, hVA, hVB⟩
  · refine ⟨-q, _, h, hcop.neg_right, ?_, ?_, ?_, ?_⟩
    · exact (image_comp_reflect_setOf _ (fun _ w => w = 0) fun z w => by simp).trans hA
    · exact (image_comp_reflect_setOf _ (fun z _ => z = 0) fun z w => Iff.rfl).trans hB
    · exact (image_comp_reflect_setOf _ (fun z w => ‖w‖ ≤ ‖z‖) fun z w => by
        rw [RCLike.norm_conj]).trans hVA
    · exact (image_comp_reflect_setOf _ (fun z w => ‖z‖ ≤ ‖w‖) fun z w => by
        rw [RCLike.norm_conj]).trans hVB

end Skein.Lens
