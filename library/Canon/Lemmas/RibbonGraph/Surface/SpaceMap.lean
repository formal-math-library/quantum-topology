/-
Images of ribbon diagrams over a surface under maps of space.
-/
import Canon.RibbonGraph.Skein
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.Lemmas.RibbonGraph.Surface.FigureEq

/-!
# Images of ribbon diagrams over a surface under maps of space

Let `Θ` be a smooth map of `M × ℝ` to `N × ℝ`, for oriented surfaces `M` and `N`. Its differential
at a point, read in the charts of the surfaces, is a linear map of triples; for `N = M` it is
`RibbonGraphB.spaceMapDeriv`. This file proves the chain rules for this differential and builds
the image under `Θ` of a ribbon diagram over `M`.

## Main definitions

* `RibbonGraphB.spaceMapCLM`: the differential as a linear map.
* `RibbonGraphB.SurfaceFigure.across`: the image of a figure.
* `RibbonGraphB.SurfaceDiagram.mapAcross`: the image of a diagram, between given boundaries.
* `RibbonGraphB.SurfaceDiagram.mapSpace`: the image under a map of `M × ℝ` fixed near the bottom
  and the top, with the same boundaries.

## Main statements

* `RibbonGraphB.spaceDeriv_comp_space`, `RibbonGraphB.spaceMapCLM_comp`: the chain rules.
* `RibbonGraphB.SurfaceDiagram.figure_mapAcross`, `RibbonGraphB.SurfaceDiagram.figure_mapSpace`:
  the figure of the image.
* `RibbonGraphB.SurfaceFigure.across_comp`: the image of a figure under a composite.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (ℝ × ℝ) P]

/-- The differential at a point of a map from `M × ℝ` to `N × ℝ`, as a continuous linear map of
the triples that stand for tangent vectors. -/
def spaceMapCLM (Θ : M × ℝ → N × ℝ) (q : M × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp
    (((mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (Θ y).1) q :
        (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ).prod
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (Θ y).2) q :
        (ℝ × ℝ) × ℝ →L[ℝ] ℝ)).comp
      ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm :
        (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ))

/-- For a map of `M × ℝ` into itself the linear map is `RibbonGraphB.spaceMapDeriv`. -/
theorem spaceMapCLM_apply (Θ : M × ℝ → M × ℝ) (q : M × ℝ) (v : ℝ × ℝ × ℝ) :
    spaceMapCLM Θ q v = spaceMapDeriv Θ q v :=
  rfl

/-- The differential of a map into `M × ℝ` is read from the differential into the product. -/
theorem spaceDeriv_eq_mfderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → M × ℝ} {x : F}
    (hg : MDifferentiableAt 𝓘(ℝ, F) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) g x) (w : F) :
    spaceDeriv g x w = ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ
      (mfderiv 𝓘(ℝ, F) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) g x w : (ℝ × ℝ) × ℝ) := by
  have h : mfderiv 𝓘(ℝ, F) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) g x =
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y).1) x).prod
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (fun y => (g y).2) x) :=
    mfderiv_prodMk hg.fst hg.snd
  rw [h, mfderiv_eq_fderiv]
  rfl

/-- A pair of linear maps into the plane and the line, read as a map into space, is linear. -/
theorem triple_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] ℝ × ℝ) (l : F →L[ℝ] ℝ) (u v : F) (a b : ℝ) :
    ((L (a • u + b • v)).1, (L (a • u + b • v)).2, l (a • u + b • v)) =
      a • ((L u).1, (L u).2, l u) + b • ((L v).1, (L v).2, l v) := by
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  rfl

/-- The differential of a map into `M × ℝ` is linear in the direction. -/
theorem spaceDeriv_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : F → M × ℝ) (x u v : F) (a b : ℝ) :
    spaceDeriv f x (a • u + b • v) = a • spaceDeriv f x u + b • spaceDeriv f x v :=
  triple_add_smul (F := F)
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y).1) x : F →L[ℝ] ℝ × ℝ)
    (fderiv ℝ (fun y => (f y).2) x) u v a b

/-- The differential of a map into `M × ℝ` commutes with multiples. -/
theorem spaceDeriv_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : F → M × ℝ) (x u : F) (a : ℝ) :
    spaceDeriv f x (a • u) = a • spaceDeriv f x u := by
  have h := spaceDeriv_add_smul f x u 0 a 0
  rwa [smul_zero, add_zero, zero_smul, add_zero] at h

/-- The differential of a map of the plane into `M × ℝ`, in terms of its two partial
derivatives. -/
theorem spaceDeriv_apply_eq_add (κ : ℝ × ℝ → M × ℝ) (q u : ℝ × ℝ) :
    spaceDeriv κ q u = u.1 • spaceDeriv κ q (1, 0) + u.2 • spaceDeriv κ q (0, 1) := by
  rw [← spaceDeriv_add_smul]
  congr 1
  ext <;> simp

/-- The chain rule for a map into `M × ℝ` after a map of vector spaces. -/
theorem spaceDeriv_comp {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {P : F → M × ℝ} {g : F' → F} {x : F'}
    {g' : F' →L[ℝ] F} (hP : MDifferentiableAt 𝓘(ℝ, F) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) P (g x))
    (hg : HasFDerivAt g g' x) (w : F') :
    spaceDeriv (fun y => P (g y)) x w = spaceDeriv P (g x) (g' w) := by
  have hd := hg.hasMFDerivAt.mdifferentiableAt
  rw [spaceDeriv_eq_mfderiv (g := fun y => P (g y)) (hP.comp x hd), spaceDeriv_eq_mfderiv hP]
  refine congrArg (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ) ?_
  refine (mfderiv_comp_apply x hP hd w).trans (congrArg _ ?_)
  exact congrArg (fun L => L w) hg.hasMFDerivAt.mfderiv

/-- The linear map is read from the differential into the product. -/
theorem spaceMapCLM_eq_mfderiv {Θ : M × ℝ → N × ℝ} {q : M × ℝ}
    (hΘ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ q)
    (v : ℝ × ℝ × ℝ) :
    spaceMapCLM Θ q v = ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ q
        ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm v) : (ℝ × ℝ) × ℝ) := by
  have h : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ q =
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (Θ y).1) q).prod
        (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (Θ y).2) q) :=
    mfderiv_prodMk hΘ.fst hΘ.snd
  rw [h]
  rfl

/-- The differential of a map of `M × ℝ` is read from the differential into the product. -/
theorem spaceMapDeriv_eq_mfderiv {Θ : M × ℝ → M × ℝ} {q : M × ℝ}
    (hΘ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ q)
    (v : ℝ × ℝ × ℝ) :
    spaceMapDeriv Θ q v = ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ q
        ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm v) : (ℝ × ℝ) × ℝ) :=
  spaceMapCLM_eq_mfderiv hΘ v

/-- The chain rule for the image of a map into `M × ℝ` under a map to `N × ℝ`. -/
theorem spaceDeriv_comp_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → M × ℝ} {Θ : M × ℝ → N × ℝ} {x : F}
    (hΘ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ (g x))
    (hg : MDifferentiableAt 𝓘(ℝ, F) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) g x) (w : F) :
    spaceDeriv (fun y => Θ (g y)) x w = spaceMapCLM Θ (g x) (spaceDeriv g x w) := by
  rw [spaceDeriv_eq_mfderiv (g := fun y => Θ (g y)) (hΘ.comp x hg), spaceMapCLM_eq_mfderiv hΘ,
    spaceDeriv_eq_mfderiv hg]
  erw [ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ) (mfderiv_comp_apply x hΘ hg w)

/-- The chain rule for composites. -/
theorem spaceMapCLM_comp {Θ : M × ℝ → N × ℝ} {Ψ : N × ℝ → P × ℝ} {q : M × ℝ}
    (hΨ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Ψ (Θ q))
    (hΘ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ q)
    (v : ℝ × ℝ × ℝ) :
    spaceMapCLM (fun y => Ψ (Θ y)) q v = spaceMapCLM Ψ (Θ q) (spaceMapCLM Θ q v) := by
  rw [spaceMapCLM_eq_mfderiv (Θ := fun y => Ψ (Θ y)) (hΨ.comp q hΘ),
    spaceMapCLM_eq_mfderiv hΨ, spaceMapCLM_eq_mfderiv hΘ]
  erw [ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)
    (mfderiv_comp_apply q hΨ hΘ ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm v))

/-- The chain rule for composites of maps of `M × ℝ`. -/
theorem spaceMapDeriv_comp {Θ Ψ : M × ℝ → M × ℝ} {q : M × ℝ}
    (hΨ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Ψ (Θ q))
    (hΘ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ q)
    (v : ℝ × ℝ × ℝ) :
    spaceMapDeriv (fun y => Ψ (Θ y)) q v = spaceMapDeriv Ψ (Θ q) (spaceMapDeriv Θ q v) :=
  spaceMapCLM_comp hΨ hΘ v

/-- Maps that agree near a point have the same differential there. -/
theorem spaceMapCLM_congr {Θ Θ' : M × ℝ → N × ℝ} {q : M × ℝ} (h : Θ =ᶠ[𝓝 q] Θ')
    (v : ℝ × ℝ × ℝ) : spaceMapCLM Θ q v = spaceMapCLM Θ' q v := by
  have h1 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (Θ y).1) q =
      mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (Θ' y).1) q :=
    Filter.EventuallyEq.mfderiv_eq (h.mono fun y hy => congrArg Prod.fst hy)
  have h2 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (Θ y).2) q =
      mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (Θ' y).2) q :=
    Filter.EventuallyEq.mfderiv_eq (h.mono fun y hy => congrArg Prod.snd hy)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (congrArg (fun L => (L ((v.1, v.2.1), v.2.2) : ℝ × ℝ).1) h1 :)
  · exact (congrArg (fun L => (L ((v.1, v.2.1), v.2.2) : ℝ × ℝ).2) h1 :)
  · exact (congrArg (fun L => (L ((v.1, v.2.1), v.2.2) : ℝ)) h2 :)

/-- Maps of `M × ℝ` that agree near a point have the same differential there. -/
theorem spaceMapDeriv_congr {Θ Θ' : M × ℝ → M × ℝ} {q : M × ℝ} (h : Θ =ᶠ[𝓝 q] Θ')
    (v : ℝ × ℝ × ℝ) : spaceMapDeriv Θ q v = spaceMapDeriv Θ' q v :=
  spaceMapCLM_congr h v

/-- A map that is the identity near a point has the identity as its differential there. -/
theorem spaceMapDeriv_of_eventually_eq_id {Θ : M × ℝ → M × ℝ} {q : M × ℝ}
    (h : ∀ᶠ y in 𝓝 q, Θ y = y) (v : ℝ × ℝ × ℝ) : spaceMapDeriv Θ q v = v :=
  (spaceMapDeriv_congr h v).trans (spaceMapDeriv_id q v)

/-- The image of a smooth field of vectors along a smooth curve of `M × ℝ` under the differential
of a smooth map to `N × ℝ` is smooth. -/
theorem contMDiff_spaceMapCLM_comp [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
    {Θ : M × ℝ → N × ℝ}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ Θ)
    {γ : ℝ → M × ℝ} {ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ fun s => (γ s).2)
    (hν : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun s =>
      (⟨(γ s).1, ((ν s).1, (ν s).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)))
    (hν₃ : ContDiff ℝ ∞ fun s => (ν s).2.2) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun s =>
        (⟨(Θ (γ s)).1, ((spaceMapCLM Θ (γ s) (ν s)).1,
          (spaceMapCLM Θ (γ s) (ν s)).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) N)) ∧
      ContDiff ℝ ∞ fun s => (spaceMapCLM Θ (γ s) (ν s)).2.2 := by
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun s => (⟨(γ s).2, (ν s).2.2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    intro s
    rw [contMDiffAt_totalSpace]
    refine ⟨hγ.contMDiff.contMDiffAt, ?_⟩
    simp only [TangentBundle.trivializationAt_apply, mfld_simps]
    simpa [chartAt_self_eq] using hν₃.contMDiff.contMDiffAt
  have hlift : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun s => (⟨γ s, (((ν s).1, (ν s).2.1), (ν s).2.2)⟩ :
        TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (M × ℝ))) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ × ℝ)) (M := M) (I' := 𝓘(ℝ, ℝ))
      (M' := ℝ)).comp (hν.prodMk hline)
  refine ⟨((contMDiff_fst.comp hΘ).contMDiff_tangentMap le_rfl).comp hlift, ?_⟩
  exact contMDiff_iff_contDiff.1 ((contMDiff_snd_tangentBundle_modelSpace (I := 𝓘(ℝ, ℝ))).comp
    (((contMDiff_snd.comp hΘ).contMDiff_tangentMap le_rfl).comp hlift))

/-- A curve attached to a base of a square stays attached when both are moved by a smooth map
that keeps the orientation of space at the point of attachment. -/
theorem IsSurfaceLegAt.mapSpace {γ : ℝ → M × ℝ} {ν : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → M × ℝ}
    {e top : Bool} {x : ℝ} {Θ : M × ℝ → N × ℝ}
    (hΘ : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ p)
    (hdet : 0 < det3 (spaceMapCLM Θ (κ (x, level top)) (1, 0, 0))
      (spaceMapCLM Θ (κ (x, level top)) (0, 1, 0))
      (spaceMapCLM Θ (κ (x, level top)) (0, 0, 1)))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) γ (level e))
    (hκ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) κ (x, level top))
    (h : IsSurfaceLegAt γ ν κ e top x) :
    IsSurfaceLegAt (fun s => Θ (γ s)) (fun s => spaceMapCLM Θ (γ s) (ν s))
      (fun q => Θ (κ q)) e top x := by
  obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := h
  refine ⟨by simp only [h1], ⟨a, b, hb, ?_⟩, ?_⟩
  · simp only [spaceDeriv_comp_space (hΘ _) hγ, spaceDeriv_comp_space (hΘ _) hκ, h1]
    rw [← map_smul, h2, map_add, map_smul, map_smul]
  · simp only [spaceDeriv_comp_space (hΘ _) hκ, h1]
    rw [det3_map]
    exact mul_pos hdet h3

/-- A curve that ends vertically over a point of the surface at one of the two heights ends
vertically over another point, with the image of the framing, when it is moved by a map that
carries the vertical line over the first point near that height to the vertical line over the
second, with a fixed image of the framing. -/
theorem IsSurfaceVerticalEnd.across {γ : ℝ → M × ℝ} {ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool}
    {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M} {η : TangentBundle 𝓘(ℝ, ℝ × ℝ) N} {Θ : M × ℝ → N × ℝ}
    (hγ : Continuous γ) (hend : Θ (ξ.proj, level top) = (η.proj, level top))
    (hline : ∀ᶠ h in 𝓝 (level top), (Θ (ξ.proj, h)).1 = η.proj ∧
      spaceMapCLM Θ (ξ.proj, h) ((ξ.snd : ℝ × ℝ).1, (ξ.snd : ℝ × ℝ).2, 0) =
        ((η.snd : ℝ × ℝ).1, (η.snd : ℝ × ℝ).2, 0))
    (h : IsSurfaceVerticalEnd γ ν e top ξ) :
    IsSurfaceVerticalEnd (fun s => Θ (γ s)) (fun s => spaceMapCLM Θ (γ s) (ν s)) e top η := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlim : Filter.Tendsto (fun s => (γ s).2) (𝓝[Icc 0 1] (level e)) (𝓝 (level top)) := by
    have h4 : (γ (level e)).2 = level top := by rw [h1]
    rw [← h4]
    exact (continuous_snd.comp hγ).continuousAt.mono_left nhdsWithin_le_nhds
  have h0 := hline.self_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · show Θ (γ (level e)) = _
    rw [h1, hend]
  · show spaceMapCLM Θ (γ (level e)) (ν (level e)) = _
    rw [h1, h2, h0.2]
  · filter_upwards [h3, hlim.eventually hline] with s hs hs'
    have e1 : γ s = (ξ.proj, (γ s).2) := Prod.ext hs.1 rfl
    refine ⟨?_, ?_⟩
    · show (Θ (γ s)).1 = η.proj
      rw [e1]
      exact hs'.1
    · show spaceMapCLM Θ (γ s) (ν s) = spaceMapCLM Θ (γ (level e)) (ν (level e))
      rw [e1, hs.2, h1, h2, h0.2]
      exact hs'.2

variable {C : Type u} [Category.{v} C]

/-- The image of a figure in `M × ℝ` under a map to `N × ℝ`: points are moved by the map,
tangent and framing vectors by its differential, squares by composition, and colours are kept. -/
def SurfaceFigure.across (Θ : M × ℝ → N × ℝ) (T : SurfaceFigure M C) : SurfaceFigure N C :=
  ((fun z => (Θ z.1, spaceMapCLM Θ z.1 z.2.1, spaceMapCLM Θ z.1 z.2.2.1, z.2.2.2)) '' T.1,
    (fun w => (Θ ∘ w.1, w.2)) '' T.2)

/-- For a map of `M × ℝ` into itself this is `RibbonGraphB.SurfaceFigure.mapSpace`. -/
theorem SurfaceFigure.across_eq_mapSpace (Θ : M × ℝ → M × ℝ) (T : SurfaceFigure M C) :
    T.across Θ = T.mapSpace Θ :=
  rfl

/-- Maps that agree near the points of a figure, and on the squares of the figure, give the same
image. -/
theorem SurfaceFigure.across_congr {Θ Θ' : M × ℝ → N × ℝ} (T : SurfaceFigure M C)
    (h₁ : ∀ z ∈ T.1, Θ =ᶠ[𝓝 z.1] Θ') (h₂ : ∀ w ∈ T.2, ∀ q, Θ (w.1 q) = Θ' (w.1 q)) :
    T.across Θ = T.across Θ' := by
  refine Prod.ext ?_ ?_
  · refine image_congr fun z hz => ?_
    rw [(h₁ z hz).self_of_nhds, spaceMapCLM_congr (h₁ z hz), spaceMapCLM_congr (h₁ z hz)]
  · exact image_congr fun w hw => Prod.ext (funext fun q => h₂ w hw q) rfl

/-- The image of a figure under a composite is the image of its image, when the maps are
differentiable at the points of the figure. -/
theorem SurfaceFigure.across_comp {Θ : M × ℝ → N × ℝ} {Ψ : N × ℝ → P × ℝ} (T : SurfaceFigure M C)
    (hΨ : ∀ z ∈ T.1, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Ψ (Θ z.1))
    (hΘ : ∀ z ∈ T.1, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ z.1) :
    (T.across Θ).across Ψ = T.across fun y => Ψ (Θ y) := by
  refine Prod.ext ?_ ?_
  · simp only [SurfaceFigure.across, image_image]
    refine image_congr fun z hz => ?_
    rw [spaceMapCLM_comp (hΨ z hz) (hΘ z hz), spaceMapCLM_comp (hΨ z hz) (hΘ z hz)]
  · simp only [SurfaceFigure.across, image_image]
    rfl

/-- The image of a figure under a composite of maps of `M × ℝ` is the image of its image. -/
theorem SurfaceFigure.mapSpace_comp {Θ Ψ : M × ℝ → M × ℝ} (T : SurfaceFigure M C)
    (hΨ : ∀ z ∈ T.1, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Ψ (Θ z.1))
    (hΘ : ∀ z ∈ T.1, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ z.1) :
    (T.mapSpace Θ).mapSpace Ψ = T.mapSpace fun y => Ψ (Θ y) :=
  T.across_comp hΨ hΘ

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N]

namespace SurfaceDiagram

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] in
/-- The ribbons of a diagram are smooth curves in `M × ℝ`. -/
theorem contMDiff_strand (S : SurfaceDiagram U A B) (r : Fin S.graph.ribbons) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (S.strand r) :=
  (S.strand_contMDiff r).1.prodMk (S.strand_contMDiff r).2.contMDiff

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] in
/-- The coupons of a diagram are smooth squares in `M × ℝ`. -/
theorem contMDiff_plaque (S : SurfaceDiagram U A B) (c : Fin S.graph.coupons) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (S.plaque c) :=
  (S.plaque_contMDiff c).1.prodMk (S.plaque_contMDiff c).2.contMDiff

variable {V : Opens N} {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}

/-- The image of a diagram under a smooth map `Θ` to `N × ℝ`: a diagram between the boundaries
`A'` and `B'`, with the same graph and colouring, whose ribbons and coupons are moved by `Θ` and
whose framing vectors are moved by its differential.

The map is injective on the points of the diagram and carries those of them that lie over `U` at
heights in `(0, 1)` over `V` at such heights; near each end it carries the vertical line over a
point of the boundary to the vertical line over a point of the new one of the same colour and
direction, with the image of its framing, and every point of the new boundaries arises so. Its
differential is injective at the points of the diagram, and at the points of the coupons it keeps
the orientation of space and keeps the coupons upward. -/
def mapAcross (S : SurfaceDiagram U A B) (A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C)
    {Θ : M × ℝ → N × ℝ}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ Θ)
    (hinj : InjOn Θ S.support)
    (hin : ∀ q ∈ S.support, q.1 ∈ U → q.2 ∈ Ioo (0 : ℝ) 1 →
      (Θ q).1 ∈ V ∧ (Θ q).2 ∈ Ioo (0 : ℝ) 1)
    (hend : ∀ top, ∀ a ∈ (if top then B else A).pts, ∃ a' ∈ (if top then B' else A').pts,
      a'.2 = a.2 ∧ Θ (a.1.proj, level top) = (a'.1.proj, level top) ∧
        ∀ᶠ h in 𝓝 (level top), (Θ (a.1.proj, h)).1 = a'.1.proj ∧
          spaceMapCLM Θ (a.1.proj, h) ((a.1.snd : ℝ × ℝ).1, (a.1.snd : ℝ × ℝ).2, 0) =
            ((a'.1.snd : ℝ × ℝ).1, (a'.1.snd : ℝ × ℝ).2, 0))
    (hcover : ∀ top, ∀ a' ∈ (if top then B' else A').pts, ∃ a ∈ (if top then B else A).pts,
      Θ (a.1.proj, level top) = (a'.1.proj, level top))
    (hder : ∀ q ∈ S.support, Function.Injective (spaceMapCLM Θ q))
    (hdet : ∀ c, ∀ q ∈ unitSquare, 0 < det3 (spaceMapCLM Θ (S.plaque c q) (1, 0, 0))
      (spaceMapCLM Θ (S.plaque c q) (0, 1, 0)) (spaceMapCLM Θ (S.plaque c q) (0, 0, 1)))
    (hup : ∀ c, ∀ q ∈ unitSquare,
      0 < (spaceMapCLM Θ (S.plaque c q) (spaceDeriv (S.plaque c) q (0, 1))).2.2) :
    SurfaceDiagram V A' B' where
  graph := S.graph
  colouring := S.colouring
  strand r s := Θ (S.strand r s)
  framing r s := spaceMapCLM Θ (S.strand r s) (S.framing r s)
  plaque c q := Θ (S.plaque c q)
  boundary_covered top a' ha' := by
    obtain ⟨a, ha, h⟩ := hcover top a' ha'
    obtain ⟨b, hb, hb'⟩ := S.boundary_covered top a ha
    exact ⟨b, hb, by rw [hb', h]⟩
  plaque_upward c q hq := by
    rw [spaceDeriv_comp_space (hΘ.mdifferentiableAt (by simp))
      ((S.contMDiff_plaque c).mdifferentiableAt (by simp))]
    exact hup c q hq
  strand_contMDiff r :=
    ⟨contMDiff_fst.comp (hΘ.comp (S.contMDiff_strand r)),
      contMDiff_iff_contDiff.1 (contMDiff_snd.comp (hΘ.comp (S.contMDiff_strand r)))⟩
  framing_contMDiff r :=
    contMDiff_spaceMapCLM_comp hΘ (S.strand_contMDiff r).2 (S.framing_contMDiff r).1
      (S.framing_contMDiff r).2
  plaque_contMDiff c :=
    ⟨contMDiff_fst.comp (hΘ.comp (S.contMDiff_plaque c)),
      contMDiff_iff_contDiff.1 (contMDiff_snd.comp (hΘ.comp (S.contMDiff_plaque c)))⟩
  framing_independent r s hs := by
    rw [spaceDeriv_comp_space (hΘ.mdifferentiableAt (by simp))
      ((S.contMDiff_strand r).mdifferentiableAt (by simp))]
    have h := (S.framing_independent r s hs).map' (spaceMapCLM Θ (S.strand r s)).toLinearMap
      (LinearMap.ker_eq_bot.2 (hder _ (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩))))
    have e : ![spaceMapCLM Θ (S.strand r s) (spaceDeriv (S.strand r) s 1),
        spaceMapCLM Θ (S.strand r s) (S.framing r s)] =
        ⇑(spaceMapCLM Θ (S.strand r s)) ∘ ![spaceDeriv (S.strand r) s 1, S.framing r s] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact h
  plaque_immersion c q hq := by
    have e : spaceDeriv (fun y => Θ (S.plaque c y)) q =
        fun w => spaceMapCLM Θ (S.plaque c q) (spaceDeriv (S.plaque c) q w) :=
      funext (spaceDeriv_comp_space (hΘ.mdifferentiableAt (by simp))
        ((S.contMDiff_plaque c).mdifferentiableAt (by simp)))
    rw [e]
    exact (hder _ (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩))).comp (S.plaque_immersion c q hq)
  annular_periodic r hr :=
    ⟨fun s => by simp only [(S.annular_periodic r hr).1 s],
      fun s => by simp only [(S.annular_periodic r hr).1 s, (S.annular_periodic r hr).2 s]⟩
  strand_injective r r' s s' hs hs' h :=
    S.strand_injective r r' s s' hs hs' (hinj (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩))
      (Or.inl (mem_iUnion.2 ⟨r', s', hs', rfl⟩)) h)
  plaque_injective c c' q q' hq hq' h :=
    S.plaque_injective c c' q q' hq hq' (hinj (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩))
      (Or.inr (mem_iUnion.2 ⟨c', q', hq', rfl⟩)) h)
  strand_plaque r c s q hs hq h :=
    S.strand_plaque r c s q hs hq (hinj (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩))
      (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)) h)
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := S.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    have hx := h2 x (List.of_mem_zip hbx).2
    exact (h3.2 hbx).mapSpace (fun p => hΘ.mdifferentiableAt (by simp))
      (hdet c _ ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩)
      ((S.contMDiff_strand b.1).mdifferentiableAt (by simp))
      ((S.contMDiff_plaque c).mdifferentiableAt (by simp))
  strand_mem r s hs h :=
    hin _ (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)) (S.strand_mem r s hs h).1
      (S.strand_mem r s hs h).2
  plaque_mem c q hq :=
    hin _ (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)) (S.plaque_mem c q hq).1
      (S.plaque_mem c q hq).2
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := S.free_end b hb
    obtain ⟨a', ha', hc, he, hl⟩ := hend top a ha
    exact ⟨top, a', ha', h1.trans (congrArg Prod.fst hc).symm,
      (congrArg Prod.snd hc).trans h2, h3.across (S.contMDiff_strand b.1).continuous he hl⟩

/-- The figure of the image of a diagram is the image of its figure. -/
theorem figure_mapAcross (S : SurfaceDiagram U A B) {Θ : M × ℝ → N × ℝ}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ Θ)
    {hinj hin hend hcover hder hdet hup} :
    (S.mapAcross A' B' hΘ hinj hin hend hcover hder hdet hup).figure = S.figure.across Θ := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, SurfaceFigure.across, mem_image, mem_ofPred_eq, mapAcross]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
      simp only [spaceDeriv_comp_space (hΘ.mdifferentiableAt (by simp))
        ((S.contMDiff_strand r).mdifferentiableAt (by simp)), map_add, map_smul]
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      simp only [spaceDeriv_comp_space (hΘ.mdifferentiableAt (by simp))
        ((S.contMDiff_strand r).mdifferentiableAt (by simp)), map_add, map_smul]
  · simp only [figure, SurfaceFigure.across, mapAcross]
    rw [← range_comp]
    rfl

variable {Θ : M × ℝ → M × ℝ}

omit [Category C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [MonoidalCategory C]
  [RightRigidCategory C] in
/-- A map that is the identity near the points of a boundary at a height carries it to itself
there, as `RibbonGraphB.SurfaceDiagram.mapAcross` asks. -/
theorem hend_of_eventually_eq_id
    (hface : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ q in 𝓝 ((a.1.proj, level top) : M × ℝ), Θ q = q) :
    (∀ top, ∀ a ∈ (if top then B else A).pts, ∃ a' ∈ (if top then B else A).pts,
      a'.2 = a.2 ∧ Θ (a.1.proj, level top) = (a'.1.proj, level top) ∧
        ∀ᶠ h in 𝓝 (level top), (Θ (a.1.proj, h)).1 = a'.1.proj ∧
          spaceMapCLM Θ (a.1.proj, h) ((a.1.snd : ℝ × ℝ).1, (a.1.snd : ℝ × ℝ).2, 0) =
            ((a'.1.snd : ℝ × ℝ).1, (a'.1.snd : ℝ × ℝ).2, 0)) ∧
    ∀ top, ∀ a' ∈ (if top then B else A).pts, ∃ a ∈ (if top then B else A).pts,
      Θ (a.1.proj, level top) = (a'.1.proj, level top) := by
  refine ⟨fun top a ha => ⟨a, ha, rfl, (hface top a ha).self_of_nhds, ?_⟩,
    fun top a ha => ⟨a, ha, (hface top a ha).self_of_nhds⟩⟩
  have hc : Continuous fun h : ℝ => ((a.1.proj, h) : M × ℝ) := by fun_prop
  filter_upwards [(hc.tendsto (level top)).eventually (hface top a ha).eventually_nhds] with h hh
  exact ⟨congrArg Prod.fst hh.self_of_nhds, spaceMapDeriv_of_eventually_eq_id hh _⟩

/-- The image of a diagram under a smooth map `Θ` of `M × ℝ` that is the identity near the points
of the bottom and of the top: a diagram with the same bottom and top. -/
def mapSpace (S : SurfaceDiagram U A B)
    (hΘ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ Θ)
    (hinj : InjOn Θ S.support)
    (hin : ∀ q ∈ S.support, q.1 ∈ U → q.2 ∈ Ioo (0 : ℝ) 1 →
      (Θ q).1 ∈ U ∧ (Θ q).2 ∈ Ioo (0 : ℝ) 1)
    (hface : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ q in 𝓝 ((a.1.proj, level top) : M × ℝ), Θ q = q)
    (hder : ∀ q ∈ S.support, Function.Injective (spaceMapDeriv Θ q))
    (hdet : ∀ c, ∀ q ∈ unitSquare, 0 < det3 (spaceMapDeriv Θ (S.plaque c q) (1, 0, 0))
      (spaceMapDeriv Θ (S.plaque c q) (0, 1, 0)) (spaceMapDeriv Θ (S.plaque c q) (0, 0, 1)))
    (hup : ∀ c, ∀ q ∈ unitSquare,
      0 < (spaceMapDeriv Θ (S.plaque c q) (spaceDeriv (S.plaque c) q (0, 1))).2.2) :
    SurfaceDiagram U A B :=
  S.mapAcross A B hΘ hinj hin (hend_of_eventually_eq_id hface).1
    (hend_of_eventually_eq_id hface).2 hder hdet hup

/-- The figure of the image of a diagram is the image of its figure. -/
theorem figure_mapSpace (S : SurfaceDiagram U A B)
    (hΘ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ Θ)
    (hinj : InjOn Θ S.support)
    (hin : ∀ q ∈ S.support, q.1 ∈ U → q.2 ∈ Ioo (0 : ℝ) 1 →
      (Θ q).1 ∈ U ∧ (Θ q).2 ∈ Ioo (0 : ℝ) 1)
    (hface : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ q in 𝓝 ((a.1.proj, level top) : M × ℝ), Θ q = q)
    (hder : ∀ q ∈ S.support, Function.Injective (spaceMapDeriv Θ q))
    (hdet : ∀ c, ∀ q ∈ unitSquare, 0 < det3 (spaceMapDeriv Θ (S.plaque c q) (1, 0, 0))
      (spaceMapDeriv Θ (S.plaque c q) (0, 1, 0)) (spaceMapDeriv Θ (S.plaque c q) (0, 0, 1)))
    (hup : ∀ c, ∀ q ∈ unitSquare,
      0 < (spaceMapDeriv Θ (S.plaque c q) (spaceDeriv (S.plaque c) q (0, 1))).2.2) :
    (S.mapSpace hΘ hinj hin hface hder hdet hup).figure = S.figure.mapSpace Θ :=
  S.figure_mapAcross hΘ

end SurfaceDiagram

end RibbonGraphB

end
