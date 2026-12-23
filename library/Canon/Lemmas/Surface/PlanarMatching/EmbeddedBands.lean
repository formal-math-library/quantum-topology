/-
Embedded annuli as bands.
-/
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Surface.PlanarMatching.Bands

/-!
# Embedded annuli as bands

A smooth embedding `e` of `Circle × ℝ` into a surface gives the band
`(t, s) ↦ e (exp (2π i t), s)`; the complement of the cores of these bands is the complement of
the core circles of the embeddings.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace PlanarMatching

/-- The covering of the annulus by the plane, one turn for each unit of the first variable. -/
def annulusCover (p : ℝ × ℝ) : Circle × ℝ := (Circle.exp (2 * Real.pi * p.1), p.2)

/-- The covering of the annulus by the plane is smooth. -/
theorem contMDiff_annulusCover :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ annulusCover :=
  (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).prodMk
    contDiff_snd.contMDiff

/-- The covering of the annulus by the plane has injective differentials. -/
theorem injective_mfderiv_annulusCover (p : ℝ × ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) annulusCover p) := by
  have hd : HasFDerivAt (fun x : ℝ => 2 * Real.pi * x)
      ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) p.1 := (hasFDerivAt_id p.1).const_mul _
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun x : ℝ => Circle.exp (2 * Real.pi * x)) p.1 :=
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).comp p.1
      hd.differentiableAt.mdifferentiableAt
  have hne : Injective
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun x : ℝ => Circle.exp (2 * Real.pi * x)) p.1) := by
    let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * Real.pi * p.1)
    have hA : Injective A := Manifold.injective_of_ne_zero_of_finrank_eq_one
      (Module.finrank_self ℝ) (Manifold.mfderiv_circleExp_ne_zero _)
    have h1 := mfderiv_comp p.1
      ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero (x := 2 * Real.pi * p.1))
      hd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hd.fderiv] at h1
    rw [show (fun x : ℝ => Circle.exp (2 * Real.pi * x)) =
      Circle.exp ∘ fun x : ℝ => 2 * Real.pi * x from rfl, h1]
    have h2 : Injective fun v : ℝ => A (2 * Real.pi * v) :=
      hA.comp (mul_right_injective₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero))
    exact h2
  have hmap : annulusCover =
      Prod.map (fun x : ℝ => Circle.exp (2 * Real.pi * x)) id := rfl
  rw [hmap, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
    mfderiv_prodMap hf mdifferentiableAt_id, mfderiv_id]
  rintro ⟨v₁, v₂⟩ ⟨w₁, w₂⟩ h
  exact Prod.ext (hne (congrArg Prod.fst h)) (congrArg Prod.snd h :)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The band of an embedded annulus. -/
def bandOf (e : Circle × ℝ → S) (p : ℝ × ℝ) : S := e (annulusCover p)

/-- An embedded annulus gives a band. -/
theorem isAnnularBand_bandOf {e : Circle × ℝ → S}
    (he : Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ e) :
    IsAnnularBand (𝓡 2) (bandOf e) where
  contMDiff := he.contMDiff.comp contMDiff_annulusCover
  periodic x s := by
    show e _ = e _
    congr 1
    refine Prod.ext ?_ rfl
    show Circle.exp (2 * Real.pi * (x + 1)) = Circle.exp (2 * Real.pi * x)
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  injective_mod p q h := by
    have h' : annulusCover p = annulusCover q := he.isEmbedding.injective h
    refine ⟨congrArg Prod.snd (α := Circle × ℝ) h', ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (α := Circle × ℝ) h')
    refine ⟨-m, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_⟩
    push_cast
    linear_combination -hm
  bijective_mfderiv q := by
    have hi : Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) e (annulusCover q)) :=
      (he.isImmersion.isImmersionAt _).mfderiv_injective (by simp)
    have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (bandOf e) q) := by
      rw [show bandOf e = e ∘ annulusCover from rfl,
        mfderiv_comp q (he.contMDiff.mdifferentiableAt (by simp))
          (contMDiff_annulusCover.mdifferentiableAt (by simp))]
      exact hi.comp (injective_mfderiv_annulusCover q)
    let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (bandOf e) q
    have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) hdim).1 hinj⟩

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] in
/-- The images of an annulus and of its band agree. -/
theorem range_bandOf (e : Circle × ℝ → S) : range (bandOf e) = range e := by
  refine Subset.antisymm (range_comp_subset_range annulusCover e) ?_
  rintro _ ⟨⟨z, s⟩, rfl⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  refine ⟨(θ / (2 * Real.pi), s), ?_⟩
  show e _ = e _
  rw [annulusCover, mul_div_cancel₀ θ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] in
/-- The complement of the cores of the bands is that of the core circles. -/
theorem coreCompl_bandOf {ι : Type*} (e : ι → Circle × ℝ → S) :
    coreCompl (fun i => bandOf (e i)) = (⋃ i, range fun z : Circle => e i (z, 0))ᶜ := by
  ext y
  simp only [coreCompl, mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_range, not_exists]
  refine ⟨fun h i z hz => ?_, fun h i t => h i _⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  refine h i (θ / (2 * Real.pi)) ?_
  show e i (annulusCover _) = y
  rw [annulusCover, mul_div_cancel₀ θ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  exact hz

end PlanarMatching

end
