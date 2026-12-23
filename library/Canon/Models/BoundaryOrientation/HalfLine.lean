import Canon.Models.BoundaryOrientation.Uniqueness

namespace Manifold.BoundaryChartChange.HalfLine

open scoped Manifold ContDiff

open Manifold Manifold.BoundaryStatement Set

/-- The boundary of the closed half-line `H¹`. -/
abbrev B : Type := ↥((𝓡∂ 1).boundary (EuclideanHalfSpace 1))

/-- A point of `H¹` lies on its boundary exactly when it is `0`. -/
theorem mem_boundary_halfLine_iff (y : EuclideanHalfSpace 1) :
    y ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1) ↔ y.1 0 = 0 :=
  mem_boundary_iff_chart_eq_zero (x := y) (mem_chart_source _ y)

/-- The boundary point `0` of `H¹`. -/
def pt : B := ⟨0, (mem_boundary_halfLine_iff 0).2 rfl⟩

/-- The boundary of `H¹` has at most one point. -/
theorem subsingleton_B : Subsingleton B :=
  ⟨fun a b => Subtype.ext (EuclideanHalfSpace.ext _ _ (by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact ((mem_boundary_halfLine_iff _).1 a.2).trans ((mem_boundary_halfLine_iff _).1 b.2).symm))⟩

/-- The boundary of `H¹` is homeomorphic to `ℝ⁰`. -/
noncomputable def homeoB : B ≃ₜ EuclideanSpace ℝ (Fin (1 - 1)) where
  toFun _ := 0
  invFun _ := pt
  left_inv _ := subsingleton_B.elim _ _
  right_inv z := by ext i; exact i.elim0
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- The charted space structure on `∂H¹` over `ℝ⁰` with the single chart `homeoB`. -/
noncomputable abbrev csB : ChartedSpace (EuclideanSpace ℝ (Fin (1 - 1))) B :=
  homeoB.toOpenPartialHomeomorph.singletonChartedSpace (by simp)

/-- `∂H¹` with the chart `homeoB` is a smooth `0`-manifold. -/
theorem isManifoldB : letI := csB; IsManifold (𝓡 (1 - 1)) ∞ B :=
  homeoB.toOpenPartialHomeomorph.isManifold_singleton (by simp)

/-- The form `v ↦ v₁` on `ℝ¹`. -/
noncomputable def form₁ : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  AlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 1))

/-- The value of `form₁` on a frame is the first coordinate of its vector. -/
theorem form₁_apply (v : Fin 1 → EuclideanSpace ℝ (Fin 1)) : form₁ v = v 0 0 := rfl

/-- On the model `H¹` every chart change is the identity. -/
theorem tangentCoordChange_halfLine (x₀ x : EuclideanHalfSpace 1) (v : EuclideanSpace ℝ (Fin 1)) :
    tangentCoordChange (𝓡∂ 1) x₀ x x v = v := by
  have h : tangentCoordChange (𝓡∂ 1) x₀ x x = tangentCoordChange (𝓡∂ 1) x x x := rfl
  rw [h, tangentCoordChange_self (by rw [extChartAt_source]; trivial)]

/-- The constant volume form `v ↦ v₁` on `H¹`. -/
noncomputable def volH : VolumeForm (𝓡∂ 1) (EuclideanHalfSpace 1) 1 where
  toFun _ := form₁
  finrank_eq := finrank_euclideanSpace_fin
  ne_zero _ h := by
    have := DFunLike.congr_fun h fun _ => EuclideanSpace.single 0 1
    change form₁ _ = 0 at this
    simp [form₁_apply] at this
  contMDiffOn_coord x₀ v := by
    have : (fun x => form₁ fun i => tangentCoordChange (𝓡∂ 1) x₀ x x (v i)) =
        fun _ => form₁ v := by
      funext x; simp only [tangentCoordChange_halfLine]
    exact this ▸ contMDiffOn_const

/-- The constant `0`-form with value `c` on `∂H¹`, a volume form when `c ≠ 0`. -/
noncomputable def volB (c : ℝ) (hc : c ≠ 0) :
    letI := csB; haveI := isManifoldB; VolumeForm (𝓡 (1 - 1)) B (1 - 1) :=
  let := csB
  have := isManifoldB
  haveI : IsEmpty (Fin (1 - 1)) := ⟨fun i => i.elim0⟩
  { toFun := fun _ => AlternatingMap.constOfIsEmpty ℝ _ (Fin (1 - 1)) c
    finrank_eq := finrank_euclideanSpace_fin
    ne_zero := fun _ h => hc (by
      have := DFunLike.congr_fun h fun i => i.elim0
      simpa using this)
    contMDiffOn_coord := fun _ _ => contMDiffOn_const }

/-- The boundary restriction of `v ↦ v₁` is the `0`-form with value `ω(-e₁) = -1`. -/
theorem boundaryRestriction_form₁_apply (w : Fin (1 - 1) → boundaryHyperplane (1 - 1)) :
    boundaryRestriction (1 - 1) form₁ w = -1 := by
  simp [boundaryRestriction, form₁_apply]

/-- The boundary restriction of `v ↦ v₁` is not zero. -/
theorem boundaryRestriction_form₁_ne_zero : boundaryRestriction (1 - 1) form₁ ≠ 0 := fun h => by
  have := DFunLike.congr_fun h fun i => i.elim0
  rw [boundaryRestriction_form₁_apply] at this
  norm_num at this

/-- The boundary orientation of `[v ↦ v₁]` at the point `0` is the ray of `ω(-e₁, ·)`. -/
theorem boundary_volH :
    FormOrientation.boundary (Quotient.mk _ volH) pt =
      rayOfNeZero ℝ (boundaryRestriction (1 - 1) form₁) boundaryRestriction_form₁_ne_zero :=
  rfl

/-- Two forms on the same ray take values of the same sign on every frame. -/
theorem pos_iff_of_sameRay {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    {f g : V [⋀^ι]→ₗ[ℝ] ℝ} (h : SameRay ℝ f g) (hf : f ≠ 0) (hg : g ≠ 0) (w : ι → V) :
    0 < f w ↔ 0 < g w := by
  obtain ⟨r₁, r₂, h₁, h₂, he⟩ := h.exists_pos hf hg
  have := DFunLike.congr_fun he w
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at this
  rw [← mul_pos_iff_of_pos_left h₁, this, mul_pos_iff_of_pos_left h₂]

/-- `InducedBy` can fail at a nonempty boundary: the orientation `+1` of `∂H¹` is not induced
by `[v ↦ v₁]`, whose outward normal is negative. All premises of `InducedBy` are met here. -/
theorem not_inducedBy_volB_one :
    ¬ InducedBy (n := 1) (M := EuclideanHalfSpace 1) csB isManifoldB (Quotient.mk _ volH)
      (Quotient.mk _ (volB 1 one_ne_zero)) := by
  let := csB
  have := isManifoldB
  intro h
  have := h (volB 1 one_ne_zero) pt (boundaryRestriction (1 - 1) form₁)
    boundaryRestriction_form₁_ne_zero rfl boundary_volH.symm (fun i => i.elim0)
  rw [boundaryRestriction_form₁_apply] at this
  exact absurd (this.1 (by change (0 : ℝ) < 1; exact one_pos)) (by norm_num)

/-- `InducedBy` holds at `∂H¹` for the orientation `-1` of the point: Milnor–Stasheff's
outward-normal-first rule gives `-1` at the left end of a positively oriented half-line. -/
theorem inducedBy_volB_neg_one :
    InducedBy (n := 1) (M := EuclideanHalfSpace 1) csB isManifoldB (Quotient.mk _ volH)
      (Quotient.mk _ (volB (-1) (by norm_num))) := by
  let := csB
  have := isManifoldB
  intro α' y β hβ hα hβo w
  have hy : y = pt := subsingleton_B.elim _ _
  subst hy
  have hα' := pos_iff_of_sameRay (Quotient.exact hα pt) (α'.ne_zero pt)
    ((volB (-1) (by norm_num)).ne_zero pt) w
  rw [boundary_volH] at hβo
  have hβ' := pos_iff_of_sameRay ((ray_eq_iff _ _).1 hβo) hβ boundaryRestriction_form₁_ne_zero
    (fun i => toHyperplane (1 - 1) (w i))
  rw [hα', hβ', boundaryRestriction_form₁_apply]
  have h1 : (volB (-1) (by norm_num)).toFun pt w = -1 := rfl
  rw [h1]

end Manifold.BoundaryChartChange.HalfLine

namespace Manifold.InducedOrientation.HalfLine

open scoped Manifold ContDiff

open Manifold Manifold.BoundaryStatement Manifold.BoundaryChart
  Manifold.BoundaryChartChange.HalfLine

/-- `H¹` is Hausdorff, as a subspace of `ℝ¹` (Mathlib gives no instance for the model). -/
local instance t2SpaceH : T2Space (EuclideanHalfSpace 1) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})

/-- `H¹` is σ-compact, as a closed subspace of `ℝ¹` (Mathlib gives no instance for the model). -/
local instance sigmaCompactSpaceH : SigmaCompactSpace (EuclideanHalfSpace 1) :=
  Topology.IsClosedEmbedding.sigmaCompactSpace (e := fun x : EuclideanHalfSpace 1 =>
    (x.1 : EuclideanSpace ℝ (Fin 1)))
    (IsClosed.isClosedEmbedding_subtypeVal (isClosed_le continuous_const
      (EuclideanSpace.proj (0 : Fin 1)).continuous))

/-- The constant `0`-form with value `c` on `∂H¹`, for the restricted charts; a volume form when
`c ≠ 0`. -/
noncomputable def volR (c : ℝ) (hc : c ≠ 0) :
    letI := Manifold.BoundaryChart.boundaryChartedSpace 1 (EuclideanHalfSpace 1)
    haveI := isManifold_boundary 1 (EuclideanHalfSpace 1)
    VolumeForm (𝓡 (1 - 1)) B (1 - 1) :=
  letI := Manifold.BoundaryChart.boundaryChartedSpace 1 (EuclideanHalfSpace 1)
  haveI := isManifold_boundary 1 (EuclideanHalfSpace 1)
  haveI : IsEmpty (Fin (1 - 1)) := ⟨fun i => i.elim0⟩
  { toFun := fun _ => AlternatingMap.constOfIsEmpty ℝ _ (Fin (1 - 1)) c
    finrank_eq := finrank_euclideanSpace_fin
    ne_zero := fun _ h => hc (by
      have := DFunLike.congr_fun h fun i => i.elim0
      simpa using this)
    contMDiffOn_coord := fun _ _ => contMDiffOn_const }

/-- For the restricted charts, the orientation `-1` of `∂H¹` is induced by `[v ↦ v₁]`. -/
theorem inducedBy_volR_neg_one :
    InducedBy (n := 1) (M := EuclideanHalfSpace 1) (Manifold.BoundaryChart.boundaryChartedSpace 1 _)
      (isManifold_boundary 1 _) (Quotient.mk _ volH) (Quotient.mk _ (volR (-1) (by norm_num))) := by
  let := Manifold.BoundaryChart.boundaryChartedSpace 1 (EuclideanHalfSpace 1)
  have := isManifold_boundary 1 (EuclideanHalfSpace 1)
  intro α' y β hβ hα hβo w
  have hy : y = pt := subsingleton_B.elim _ _
  subst hy
  have hα' := pos_iff_of_sameRay (Quotient.exact hα pt) (α'.ne_zero pt)
    ((volR (-1) (by norm_num)).ne_zero pt) w
  rw [boundary_volH] at hβo
  have hβ' := pos_iff_of_sameRay ((ray_eq_iff _ _).1 hβo) hβ boundaryRestriction_form₁_ne_zero
    (fun i => toHyperplane (1 - 1) (w i))
  rw [hα', hβ', boundaryRestriction_form₁_apply]
  have h1 : (volR (-1) (by norm_num)).toFun pt w = -1 := rfl
  rw [h1]

/-- For the restricted charts, the orientation `+1` of `∂H¹` is not induced by `[v ↦ v₁]`. -/
theorem not_inducedBy_volR_one :
    ¬ InducedBy (n := 1) (M := EuclideanHalfSpace 1)
      (Manifold.BoundaryChart.boundaryChartedSpace 1 _)
      (isManifold_boundary 1 _) (Quotient.mk _ volH) (Quotient.mk _ (volR 1 one_ne_zero)) := by
  let := Manifold.BoundaryChart.boundaryChartedSpace 1 (EuclideanHalfSpace 1)
  have := isManifold_boundary 1 (EuclideanHalfSpace 1)
  intro h
  have := h (volR 1 one_ne_zero) pt (boundaryRestriction (1 - 1) form₁)
    boundaryRestriction_form₁_ne_zero rfl boundary_volH.symm (fun i => i.elim0)
  rw [boundaryRestriction_form₁_apply] at this
  exact absurd (this.1 (by change (0 : ℝ) < 1; exact one_pos)) (by norm_num)

/-- The new declaration at `H¹`: `boundaryOrientation [v ↦ v₁]` is the orientation `-1`. -/
theorem boundaryOrientation_volH :
    boundaryOrientation (n := 1) (Quotient.mk _ volH) =
      Quotient.mk _ (volR (-1) (by norm_num)) :=
  (eq_boundaryOrientation_of_inducedBy _ inducedBy_volR_neg_one).symm

/-- The new declaration at `H¹`: `boundaryOrientation [v ↦ v₁]` is not the orientation `+1`. -/
theorem boundaryOrientation_volH_ne :
    boundaryOrientation (n := 1) (Quotient.mk _ volH) ≠ Quotient.mk _ (volR 1 one_ne_zero) :=
  fun h => not_inducedBy_volR_one (h ▸ inducedBy_boundaryOrientation _)

end Manifold.InducedOrientation.HalfLine
