/-
The negation of the classes of a product of two spheres by a diffeomorphism.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyHyperbolic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologySweepDisc
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SphereSum
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# Negating the classes of `S² × S²`

The reflection of the sphere in its equator exchanges the two hemispheres, so it negates second
homology.  The two projections tell the classes of a product of two spheres apart, so the product
of two reflections is a positive diffeomorphism which negates them all.

## Main results

* `HandleCalculus.Wall.push₂_flipSphere`: the reflection negates.
* `HandleCalculus.Wall.injective_projections`: the projections tell classes apart.
* `HandleCalculus.Wall.exists_diffeomorph_sphereProduct_neg`: the negation.
-/

open Set Function Metric Manifold
open Manifold.CircleSurgery (flipSphere coe_flipSphere negCoord negCoord_apply)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The reflection of the sphere in the equator. -/
private abbrev equatorFlip : C(S2, S2) :=
  ⟨flipSphere 2, (flipSphere 2).continuous⟩

/-- A section of the projection of the sphere over the disc, above for `σ = 1` and below for
`σ = -1`. -/
private def hemisphereVector (σ : ℝ) (v : R2) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(max 1 ‖v‖)⁻¹ * v 0, (max 1 ‖v‖)⁻¹ * v 1, σ * √(1 - ((max 1 ‖v‖)⁻¹ * ‖v‖) ^ 2)]

/-- The section lies in the sphere. -/
private theorem hemisphereVector_mem {σ : ℝ} (hσ : σ ^ 2 = 1) (v : R2) :
    hemisphereVector σ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hv := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_two] at hv
  simp only [Real.norm_eq_abs, sq_abs] at hv
  have hc : ((max 1 ‖v‖)⁻¹ * ‖v‖) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (by positivity),
      inv_mul_le_iff₀ (lt_max_of_lt_left one_pos), mul_one]
    exact le_max_right _ _
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  set c := (max 1 ‖v‖)⁻¹ with hcdef
  have e0 : hemisphereVector σ v 0 = c * v 0 := rfl
  have e1 : hemisphereVector σ v 1 = c * v 1 := rfl
  have e2 : hemisphereVector σ v 2 = σ * √(1 - (c * ‖v‖) ^ 2) := rfl
  simp only [Real.norm_eq_abs, sq_abs, e0, e1, e2]
  rw [mul_pow σ, Real.sq_sqrt (sub_nonneg.2 hc), hσ, mul_pow c ‖v‖, hv]
  ring

/-- The section as a map. -/
private def hemisphere (σ : ℝ) (hσ : σ ^ 2 = 1) : C(R2, S2) :=
  ⟨fun v => ⟨hemisphereVector σ v, hemisphereVector_mem hσ v⟩, by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun v : R2 => (max 1 ‖v‖)⁻¹ :=
      (continuous_const.max continuous_norm).inv₀ fun v => (lt_max_of_lt_left one_pos).ne'
    unfold hemisphereVector
    fun_prop⟩

/-- The section over the projection of a point. -/
private theorem hemisphere_capProj {σ : ℝ} (hσ : σ ^ 2 = 1) (p : S2) :
    (hemisphere σ hσ (capProj p) : EuclideanSpace ℝ (Fin 3)) =
      !₂[(p : EuclideanSpace ℝ (Fin 3)) 0, (p : EuclideanSpace ℝ (Fin 3)) 1,
        σ * |(p : EuclideanSpace ℝ (Fin 3)) 2|] := by
  have h1 := norm_capProj_le p
  have h := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 3))
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at h
  have hq : 1 - ‖capProj p‖ ^ 2 = (p : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [capProj] at h ⊢
    linarith
  show hemisphereVector σ (capProj p) = _
  simp only [hemisphereVector, max_eq_left h1, inv_one, one_mul, hq, Real.sqrt_sq_eq_abs]
  simp [capProj]

/-- **The reflection of the sphere negates its second homology.** -/
theorem push₂_flipSphere (γ : H₂ S2) :
    push₂ (⟨flipSphere 2, (flipSphere 2).continuous⟩ : C(S2, S2)) γ = -γ := by
  have hb : ∀ v : R2, ‖v‖ = 1 → hemisphere 1 (one_pow 2) v = hemisphere (-1) (by norm_num) v :=
    fun v hv => Subtype.ext (by
      show hemisphereVector 1 v = hemisphereVector (-1) v
      simp [hemisphereVector, hv])
  have hid : glueCaps (hemisphere 1 (one_pow 2)) (hemisphere (-1) (by norm_num)) hb =
      ContinuousMap.id S2 := ContinuousMap.ext fun p => Subtype.ext (by
    rcases le_total 0 ((p : EuclideanSpace ℝ (Fin 3)) 2) with hp | hp
    · rw [glueCaps_of_nonneg hb hp, hemisphere_capProj]
      ext i; fin_cases i <;> simp [abs_of_nonneg hp]
    · rw [glueCaps_of_nonpos hb hp, hemisphere_capProj]
      ext i; fin_cases i <;> simp [abs_of_nonpos hp])
  have hflip : glueCaps (hemisphere (-1) (by norm_num)) (hemisphere 1 (one_pow 2))
      (fun v hv => (hb v hv).symm) = equatorFlip := ContinuousMap.ext fun p => Subtype.ext (by
    rcases le_total 0 ((p : EuclideanSpace ℝ (Fin 3)) 2) with hp | hp
    · rw [glueCaps_of_nonneg (fun v hv => (hb v hv).symm) hp, hemisphere_capProj]
      ext i; fin_cases i <;> simp [coe_flipSphere, negCoord_apply, abs_of_nonneg hp]
    · rw [glueCaps_of_nonpos (fun v hv => (hb v hv).symm) hp, hemisphere_capProj]
      ext i; fin_cases i <;> simp [coe_flipSphere, negCoord_apply, abs_of_nonpos hp])
  have h := push₂_glueCaps_add hb (fun v hv => (hb v hv).symm) γ
  rw [push₂_glueCaps_self, hid, hflip, push₂_id] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The reflection in the equator reverses the orientation of the sphere. -/
theorem reverses_flipSphere :
    (sphereOrientation 2).Reverses (sphereOrientation 2) (flipSphere 2) := by
  refine (reverses_sphereEquiv_iff 2 (negCoord 2)).2 ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, negCoord_apply]

/-- **The projections tell the classes of a product of two spheres apart.** -/
theorem injective_projections {S : ClosedFour}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ S2 × S2)
    (hψ : S.orientation.Preserves ((sphereOrientation 2).prod (sphereOrientation 2)) ψ)
    (x : H₂ S.carrier)
    (h₁ : push₂ (⟨fun y => (ψ y).1, continuous_fst.comp ψ.continuous⟩ : C(S.carrier, S2)) x = 0)
    (h₂ : push₂ (⟨fun y => (ψ y).2, continuous_snd.comp ψ.continuous⟩ : C(S.carrier, S2)) x = 0) :
    x = 0 := by
  obtain ⟨Q, e, f, -, -, -, -, hspan⟩ := exists_hyperbolicBasis ψ hψ
  obtain ⟨φ⟩ := AlgebraicTopology.nonempty_singularHomology_sphere_linearEquiv
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2) two_ne_zero
  let ε : H₂ S2 ≃ₗ[ℤ] ℤ := φ.trans ULift.moduleEquiv
  let pr₁ : C(S.carrier, S2) := ⟨fun y => (ψ y).1, continuous_fst.comp ψ.continuous⟩
  let pr₂ : C(S.carrier, S2) := ⟨fun y => (ψ y).2, continuous_snd.comp ψ.continuous⟩
  -- the pairs of projections of a combination
  let P : ℤ × ℤ →+ ℤ × ℤ := AddMonoidHom.mk'
    (fun c => (c.1 * ε (push₂ pr₁ e) + c.2 * ε (push₂ pr₁ f),
      c.1 * ε (push₂ pr₂ e) + c.2 * ε (push₂ pr₂ f)))
    fun a b => Prod.ext (by simp; ring) (by simp; ring)
  have hP : ∀ c : ℤ × ℤ,
      P c = (ε (push₂ pr₁ (c.1 • e + c.2 • f)), ε (push₂ pr₂ (c.1 • e + c.2 • f))) := fun c => by
    simp [P, map_zsmul]
  -- the spheres of the factors
  let o : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hval : ∀ (g : C(S2, S.carrier)) (γ : H₂ S2),
      ∃ c, P c = (ε (push₂ (pr₁.comp g) γ), ε (push₂ (pr₂.comp g) γ)) := fun g γ => by
    obtain ⟨m, n, hmn⟩ := hspan (push₂ g γ)
    exact ⟨(m, n), by rw [hP, ← push₂_comp, ← push₂_comp, hmn]⟩
  have hconst : ∀ γ, push₂ (ContinuousMap.const S2 o) γ = 0 := fun γ => by
    have : ContractibleSpace ↥({o} : Set S2) :=
      (Homeomorph.homeomorphOfUnique PUnit.{1} ↥({o} : Set S2)).symm.contractibleSpace
    exact LinearMap.congr_fun (push₂_eq_zero (D := {o}) fun s => by simp) γ
  have hsurj : Surjective P := by
    rintro ⟨a, b⟩
    let g₁ : C(S2, S.carrier) := ⟨fun s => ψ.symm (s, o), by fun_prop⟩
    let g₂ : C(S2, S.carrier) := ⟨fun s => ψ.symm (o, s), by fun_prop⟩
    have e11 : pr₁.comp g₁ = ContinuousMap.id S2 := ContinuousMap.ext fun s => by simp [pr₁, g₁]
    have e21 : pr₂.comp g₁ = ContinuousMap.const S2 o :=
      ContinuousMap.ext fun s => by simp [pr₂, g₁]
    have e12 : pr₁.comp g₂ = ContinuousMap.const S2 o :=
      ContinuousMap.ext fun s => by simp [pr₁, g₂]
    have e22 : pr₂.comp g₂ = ContinuousMap.id S2 := ContinuousMap.ext fun s => by simp [pr₂, g₂]
    obtain ⟨c, hc⟩ := hval g₁ (ε.symm a)
    obtain ⟨c', hc'⟩ := hval g₂ (ε.symm b)
    refine ⟨c + c', ?_⟩
    rw [map_add, hc, hc', e11, e21, e12, e22, hconst, hconst, push₂_id, push₂_id]
    simp
  have hinj : Injective P :=
    OrzechProperty.injective_of_surjective_endomorphism P.toIntLinearMap hsurj
  obtain ⟨m, n, rfl⟩ := hspan x
  have h0 : ((m, n) : ℤ × ℤ) = 0 := hinj (by
    rw [hP, map_zero]
    exact Prod.ext ((congrArg ε h₁).trans (map_zero ε)) ((congrArg ε h₂).trans (map_zero ε)))
  simp only [Prod.mk_eq_zero] at h0
  simp [h0.1, h0.2]

/-- **A product of two spheres has a positive diffeomorphism negating its classes.** -/
theorem exists_diffeomorph_sphereProduct_neg {S : ClosedFour}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ S2 × S2)
    (hψ : S.orientation.Preserves ((sphereOrientation 2).prod (sphereOrientation 2)) ψ) :
    ∃ φ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ S.carrier, S.orientation.Preserves S.orientation φ ∧
      ∀ x, push₂ (⟨φ, φ.continuous⟩ : C(S.carrier, S.carrier)) x = -x := by
  let R := (flipSphere 2).prodCongr (flipSphere 2)
  have hR : ((sphereOrientation 2).prod (sphereOrientation 2)).Preserves
      ((sphereOrientation 2).prod (sphereOrientation 2)) R := by
    have h := reverses_flipSphere.prodMap reverses_flipSphere
      ((flipSphere 2).contMDiff.mdifferentiable (by simp))
      ((flipSphere 2).contMDiff.mdifferentiable (by simp))
    rwa [Manifold.Orientation.neg_prod_neg] at h
  refine ⟨(ψ.trans R).trans ψ.symm,
    fun x => ((hψ.diffeomorph_trans hR).diffeomorph_trans hψ.diffeomorph_symm) x, fun x => ?_⟩
  set φ : C(S.carrier, S.carrier) :=
    ⟨(ψ.trans R).trans ψ.symm, ((ψ.trans R).trans ψ.symm).continuous⟩
  rw [← add_eq_zero_iff_eq_neg]
  refine injective_projections ψ hψ _ ?_ ?_
  · rw [map_add, push₂_comp]
    have e : (⟨fun y => (ψ y).1, continuous_fst.comp ψ.continuous⟩ : C(S.carrier, S2)).comp φ =
        equatorFlip.comp ⟨fun y => (ψ y).1, continuous_fst.comp ψ.continuous⟩ :=
      ContinuousMap.ext fun y => by simp [φ, R]
    rw [e, ← push₂_comp, push₂_flipSphere, neg_add_cancel]
  · rw [map_add, push₂_comp]
    have e : (⟨fun y => (ψ y).2, continuous_snd.comp ψ.continuous⟩ : C(S.carrier, S2)).comp φ =
        equatorFlip.comp ⟨fun y => (ψ y).2, continuous_snd.comp ψ.continuous⟩ :=
      ContinuousMap.ext fun y => by simp [φ, R]
    rw [e, ← push₂_comp, push₂_flipSphere, neg_add_cancel]

end HandleCalculus.Wall
