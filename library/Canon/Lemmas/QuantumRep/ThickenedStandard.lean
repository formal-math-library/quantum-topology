/-
The thickened standard surface of genus `g` inside three-space.
-/
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.StandardSurface
import Canon.Lemmas.Manifold.GradientPush
import Canon.Lemmas.QuantumRep.Plane
import Canon.Lemmas.QuantumRep.Radical

/-!
# The thickened standard surface in three-space

Tests of the operator space of a closed surface of genus `g` need a smooth injective
orientation-preserving map of its thickening into `ℝ³`.  For the standard surface
`Surface.standard g`, the zero set of the polynomial `G = Surface.StandardModel.defect g`, such
a map is the gradient push `(x, t) ↦ x + δ arctan t • ∇ G x` for a small `δ > 0`: it moves each
point of the surface along the normal line through it, by a multiple of the gradient that stays
below `δ π / 2` in absolute value.

## Main definitions and statements

* `QuantumRep.standardThickening g δ`: the gradient push on the thickened standard surface.
* `QuantumRep.contMDiff_standardThickening`: it is smooth.
* `QuantumRep.mfderiv_standardThickening_apply`: its differential, in terms of the derivative of
  the gradient push of `ℝ³ × ℝ`.
* `QuantumRep.exists_pos_standardThickening`: for some `δ > 0` it is injective with bijective
  differentials.
* `QuantumRep.exists_embedding_thickened_standard`: for every orientation of the standard
  surface of genus `g`, its thickening has a smooth injective orientation-preserving map into
  `ℝ³`.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_standard_of_even`: so on the standard surface of
  genus `g` with any set of marked points of even colours, the class of the empty link in the
  operator space is not zero when `A⁴ = -1`.
-/

open Set Function Module
open scoped Manifold ContDiff Gradient

noncomputable section

namespace QuantumRep

/-- The gradient push on the thickened standard surface of genus `g`: the point `(x, t)` goes to
`x + δ arctan t • ∇ G x`, where `G` is the polynomial cutting out the surface. -/
def standardThickening (g : ℕ) (δ : ℝ) (q : Surface.standard g × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Manifold.gradientPush (Surface.StandardModel.defect g) δ
    ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2)

/-- The gradient push on the thickened standard surface is smooth. -/
theorem contMDiff_standardThickening (g : ℕ) (δ : ℝ) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (standardThickening g δ) := by
  have h1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun q : Surface.standard g × ℝ => (q.1 : EuclideanSpace ℝ (Fin 3))) :=
    (Surface.contMDiff_standard_val g).comp contMDiff_fst
  have h2 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : Surface.standard g × ℝ => δ * Real.arctan q.2) :=
    (contDiff_const.mul Real.contDiff_arctan).contMDiff.comp contMDiff_snd
  have h3 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun q : Surface.standard g × ℝ =>
        ∇ (Surface.StandardModel.defect g) (q.1 : EuclideanSpace ℝ (Fin 3))) :=
    (Manifold.contDiff_gradient (Surface.contDiff_defect g) (m := ∞) le_rfl).contMDiff.comp h1
  exact h1.add (h2.smul h3)

/-- The differential of the gradient push on the thickened standard surface at `(x, t)` sends a
tangent vector `(v, τ)` to the value at `(dι v, τ)` of the derivative of the gradient push of
`ℝ³ × ℝ`, where `dι` is the differential of the inclusion of the surface. -/
theorem mfderiv_standardThickening_apply (g : ℕ) (δ : ℝ) (q : Surface.standard g × ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (standardThickening g δ) q :
        EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (v, τ) =
      fderiv ℝ (Manifold.gradientPush (Surface.StandardModel.defect g) δ)
        ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2)
        ((mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (Subtype.val : Surface.standard g → EuclideanSpace ℝ (Fin 3)) q.1 :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v, τ) := by
  set F := Manifold.gradientPush (Surface.StandardModel.defect g) δ with hF
  have hFd : ContDiff ℝ ∞ F := Manifold.contDiff_gradientPush (Surface.contDiff_defect g) δ
  have hFdiff : DifferentiableAt ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2) :=
    hFd.differentiable (by simp) _
  set dι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : Surface.standard g → EuclideanSpace ℝ (Fin 3)) q.1 with hdι
  -- the partial differential along the surface
  have hA : (mfderiv (𝓡 2) (𝓡 3) (fun z : Surface.standard g => standardThickening g δ (z, q.2))
      q.1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v =
        fderiv ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2) (dι v, 0) := by
    have e : (fun z : Surface.standard g => standardThickening g δ (z, q.2)) =
        (F ∘ fun y : EuclideanSpace ℝ (Fin 3) => (y, q.2)) ∘
          (Subtype.val : Surface.standard g → EuclideanSpace ℝ (Fin 3)) := rfl
    have h1 : HasFDerivAt (F ∘ fun y : EuclideanSpace ℝ (Fin 3) => (y, q.2))
        ((fderiv ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))
        (q.1 : EuclideanSpace ℝ (Fin 3)) :=
      HasFDerivAt.comp (q.1 : EuclideanSpace ℝ (Fin 3)) hFdiff.hasFDerivAt
        (hasFDerivAt_prodMk_left (q.1 : EuclideanSpace ℝ (Fin 3)) q.2)
    rw [e, mfderiv_comp q.1 h1.differentiableAt.mdifferentiableAt
      ((Surface.contMDiff_standard_val g).mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
      h1.fderiv]
    rfl
  -- the partial differential along the line
  have hB : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => standardThickening g δ (q.1, s)) q.2 :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) τ =
        fderiv ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2) (0, τ) := by
    have e : (fun s : ℝ => standardThickening g δ (q.1, s)) =
        F ∘ fun s : ℝ => ((q.1 : EuclideanSpace ℝ (Fin 3)), s) := rfl
    have h1 : HasFDerivAt (F ∘ fun s : ℝ => ((q.1 : EuclideanSpace ℝ (Fin 3)), s))
        ((fderiv ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) q.2 :=
      HasFDerivAt.comp q.2 hFdiff.hasFDerivAt
        (hasFDerivAt_prodMk_right (q.1 : EuclideanSpace ℝ (Fin 3)) q.2)
    rw [e, mfderiv_eq_fderiv, h1.fderiv]
    rfl
  have h0 := mfderiv_prod_eq_add_apply
    (v := ((v, τ) : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q))
    ((contMDiff_standardThickening g δ).mdifferentiableAt (by simp) (x := q))
  have h2 : fderiv ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2) (dι v, τ) =
      fderiv ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2) (dι v, 0) +
        fderiv ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2) (0, τ) := by
    rw [← map_add]
    simp
  exact h0.trans ((congrArg₂ (· + ·) hA hB).trans h2.symm)

/-- For some `δ > 0` the gradient push on the thickened standard surface is injective and has
bijective differentials. -/
theorem exists_pos_standardThickening (g : ℕ) :
    ∃ δ > 0, Injective (standardThickening g δ) ∧
      ∀ q, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (standardThickening g δ) q) := by
  have hreg := Surface.isRegularLevelSet_standard g
  obtain ⟨δ, hδ, hinj, hder⟩ := Manifold.exists_pos_injOn_gradientPush
    ((Surface.contDiff_defect g).of_le (by decide)) (Surface.isCompact_standard g)
    (fun x hx => (hreg.mem_iff x).1 hx) hreg.fderiv_ne_zero
  refine ⟨δ, hδ, ?_, fun q => ?_⟩
  · intro a b hab
    have h : (((a.1 : EuclideanSpace ℝ (Fin 3)), a.2) : EuclideanSpace ℝ (Fin 3) × ℝ) =
        ((b.1 : EuclideanSpace ℝ (Fin 3)), b.2) :=
      hinj ⟨a.1.2, mem_univ _⟩ ⟨b.1.2, mem_univ _⟩ hab
    exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
        finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
        finrank_euclideanSpace_fin]
    let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (standardThickening g δ) q
    set dι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : Surface.standard g → EuclideanSpace ℝ (Fin 3)) q.1 with hdι
    have hDinj : Injective D := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨v, τ⟩ hv
      have h1 : fderiv ℝ (Manifold.gradientPush (Surface.StandardModel.defect g) δ)
          ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2) (dι v, τ) = 0 :=
        (mfderiv_standardThickening_apply g δ q v τ).symm.trans hv
      have h2 : inner ℝ (∇ (Surface.StandardModel.defect g) (q.1 : EuclideanSpace ℝ (Fin 3)))
          (dι v) = 0 :=
        (Manifold.inner_gradient_left _ _ _).trans
          (Surface.fderiv_defect_mfderiv_standard_val g q.1 v)
      obtain ⟨h3, h4⟩ := hder _ q.1.2 q.2 _ τ h2 h1
      have h5 : v = 0 :=
        Surface.injective_mfderiv_standard_val g q.1 (h3.trans (map_zero dι).symm)
      rw [h5, h4]
      rfl
    exact ⟨hDinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) hdim).1 hDinj⟩

/-- **The thickened standard surface in three-space.**  For every orientation of the standard
closed surface of genus `g`, its thickening has a smooth injective orientation-preserving map
into `ℝ³`: the gradient push, or its composite with the point reflection of `ℝ³`. -/
theorem exists_embedding_thickened_standard (g : ℕ)
    (o : Manifold.Orientation (𝓡 2) (Surface.standard g)) :
    ∃ j : Surface.standard g × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j ∧ Injective j ∧
        (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j := by
  have : ConnectedSpace (Surface.standard g) :=
    isConnected_iff_connectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g).isConnected
  obtain ⟨δ, -, hinj, hbij⟩ := exists_pos_standardThickening g
  exact exists_preserves_euclidean (o.prod Manifold3.realLine)
    (contMDiff_standardThickening g δ) hinj hbij

/-- On the standard closed surface of genus `g` with any set of marked points of even colours,
the class of the empty link in the operator space is not zero when `A⁴ = -1`. -/
theorem OperatorSpace.mk_empty_ne_zero_standard_of_even (g : ℕ)
    (o : Manifold.Orientation (𝓡 2) (Surface.standard g)) (P : Set (Surface.standard g))
    {A : ℂˣ} (hA : (A : ℂ) ^ 4 = -1)
    (c : ConnectedComponents ((𝓡 2).boundary (Surface.standard g)) → ℕ)
    (d : Surface.standard g → ℕ) (hd : ∀ p ∈ P, Even (d p)) :
    OperatorSpace.mk o P A c d ∅ ≠ 0 := by
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_standard g o
  refine OperatorSpace.mk_empty_ne_zero_of_peripheralValue_eq_zero hA c d (fun b => ?_)
    (fun p hp => peripheralValue_eq_zero_of_pow_four hA (hd p hp)) hj hinj ho
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
  exact absurd ((congrArg (fun s : Set (Surface.standard g) => (y : Surface.standard g) ∈ s)
    (Surface.boundary_standard g)).mp y.2) (notMem_empty _)

end QuantumRep
