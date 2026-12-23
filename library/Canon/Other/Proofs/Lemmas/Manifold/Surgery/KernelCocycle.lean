import Canon.Other.Proofs.Lemmas.Manifold.Link.CoresLinkingCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryFirstHomology

/-!
# Cocycles of a surgery from the kernel of the linking matrix

An integral vector killed by the linking matrix of a framed link gives an integral one-cocycle on
the surgery that agrees off the new cores, up to a coboundary, with the combination of the linking
cocycles by that vector.

## Main results

* `Canon.exists_potential_of_additive_on_paths`
* `Canon.Link.IsSurgeryGluing.exists_kernelCocycle`
-/

noncomputable section

open Set
open scoped Manifold ContDiff Matrix

namespace Canon

/-- An integral one-cochain additive along paths and zero on the loops at one point of a path
connected space is the coboundary of a function. -/
theorem exists_potential_of_additive_on_paths {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] {D : SingularSimplex X 1 → ℤ} (x₀ : X)
    (htrans : ∀ {a b c : X} (p : Path a b) (q : Path b c),
      D (Hurewicz.pathSimplex (p.trans q)) =
        D (Hurewicz.pathSimplex p) + D (Hurewicz.pathSimplex q))
    (hloop : ∀ l : Path x₀ x₀, D (Hurewicz.pathSimplex l) = 0) :
    ∃ P : X → ℤ, ∀ s, D s = P (s (simplexVertex 1)) - P (s (simplexVertex 0)) := by
  let c : ∀ v, Path x₀ v := fun v ↦ PathConnectedSpace.somePath x₀ v
  refine ⟨fun v ↦ D (Hurewicz.pathSimplex (c v)), fun s ↦ ?_⟩
  let η : C(unitInterval, stdSimplex ℝ (Fin 2)) := stdSimplexHomeomorphUnitInterval.symm
  have hη : η 0 = simplexVertex 0 ∧ η 1 = simplexVertex 1 := by
    constructor
    · show stdSimplexHomeomorphUnitInterval.symm 0 = _
      rw [← stdSimplexHomeomorphUnitInterval_zero, Homeomorph.symm_apply_apply]
      rfl
    · show stdSimplexHomeomorphUnitInterval.symm 1 = _
      rw [← stdSimplexHomeomorphUnitInterval_one, Homeomorph.symm_apply_apply]
      rfl
  let p : Path (s (simplexVertex 0)) (s (simplexVertex 1)) :=
    ⟨s.comp η, congrArg s hη.1, congrArg s hη.2⟩
  have hp : Hurewicz.pathSimplex p = s :=
    ContinuousMap.ext fun t ↦ congrArg s (stdSimplexHomeomorphUnitInterval.symm_apply_apply t)
  have h1 := hloop (((c _).trans p).trans (c _).symm)
  have h2 := hloop ((c (s (simplexVertex 1))).trans (c _).symm)
  rw [htrans, htrans, hp] at h1
  rw [htrans] at h2
  linarith

namespace Link.IsSurgeryGluing

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [PathConnectedSpace M] {o : ManifoldOrientation (𝓡 3) M}
  {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M} {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- A kernel vector of the linking matrix gives a cocycle on the surgery that is, off the cores and
up to a coboundary, the combination of the linking cocycles by it. -/
theorem exists_kernelCocycle (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) {x : Fin F.numComponents → ℤ}
    (hx : F.linkingMatrix *ᵥ x = 0) :
    ∃ (f : SingularSimplex M 1 → ℤ) (P : ↥(tubeCores σ)ᶜ → ℤ),
      (∀ w, evalChain f (singularBoundary M 1 w) = 0) ∧
      ∀ s, f ((subtypeInclusion (tubeCores σ)ᶜ).comp s) =
        ∑ b, x b * g.coresLinkingCocycle b s +
          (P (s (simplexVertex 1)) - P (s (simplexVertex 0))) := by
  have := F.toLink.pathConnectedSpace_compl_sphereImage
  have : PathConnectedSpace ↥(tubeCores σ)ᶜ :=
    g.exteriorHomeomorph.surjective.pathConnectedSpace g.exteriorHomeomorph.continuous
  let w₀ := F.toLink.farPoint
  obtain ⟨φ, hφ, hker, hcls⟩ := F.exists_homologyPresentation hτ g w₀
  let h : (Fin F.numComponents → ℤ) →+ ℤ :=
    { toFun := fun v ↦ x ⬝ᵥ v
      map_zero' := dotProduct_zero x
      map_add' := dotProduct_add x }
  have hle : φ.ker ≤ h.ker := fun v hv ↦ by
    obtain ⟨u, rfl⟩ := (hker v).1 hv
    show x ⬝ᵥ F.linkingMatrix *ᵥ u = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, F.isSymm_linkingMatrix.eq, hx,
      zero_dotProduct]
  let χ : AbelianizedFundamentalGroup M (g.exteriorMap w₀) →+ ℤ :=
    φ.liftOfSurjective hφ ⟨h, hle⟩
  have hχ : ∀ v, χ (φ v) = x ⬝ᵥ v := fun v ↦
    AddMonoidHom.liftOfRightInverse_comp_apply φ _ _ ⟨h, hle⟩ v
  let y₀ := g.exteriorMap w₀
  let f : SingularSimplex M 1 → ℤ := fun s ↦ χ ((Hurewicz.fromChains y₀).hom (Hurewicz.chain s))
  have hf : ∀ z, evalChain f z = χ ((Hurewicz.fromChains y₀).hom z) :=
    DFunLike.congr_fun (singularChains_addHom_ext
      (g := χ.comp (Hurewicz.fromChains y₀).hom.toAddMonoidHom) fun s ↦ evalChain_toChain f s)
  have hpath : ∀ {a b : M} (p : Path a b),
      f (Hurewicz.pathSimplex p) = χ (Hurewicz.closeUp y₀ (Path.Homotopic.Quotient.mk p)) := by
    intro a b p
    have e : (Hurewicz.pathSimplex p).comp
        (stdSimplexHomeomorphUnitInterval.symm : C(unitInterval, stdSimplex ℝ (Fin 2))) =
          p.toContinuousMap := by
      ext t
      simp [Hurewicz.pathSimplex]
    show χ _ = _
    rw [Hurewicz.fromChains_chain, e, Hurewicz.closeUpMap_path]
  let D : SingularSimplex ↥(tubeCores σ)ᶜ 1 → ℤ := fun s ↦
    f ((subtypeInclusion (tubeCores σ)ᶜ).comp s) - ∑ b, x b * g.coresLinkingCocycle b s
  obtain ⟨P, hP⟩ := exists_potential_of_additive_on_paths (D := D) (g.exteriorHomeomorph w₀)
    (fun {a b c} p q ↦ by
      have e : ∀ {a b : ↥(tubeCores σ)ᶜ} (r : Path a b),
          (subtypeInclusion (tubeCores σ)ᶜ).comp (Hurewicz.pathSimplex r) =
            Hurewicz.pathSimplex (r.map continuous_subtype_val) := fun _ ↦ rfl
      simp only [D, e, Path.map_trans, hpath, Path.Homotopic.Quotient.mk_trans,
        Hurewicz.closeUp_trans, map_add, g.coresLinkingCocycle_trans, mul_add,
        Finset.sum_add_distrib]
      ring)
    (fun l ↦ by
      have e0 : w₀ = g.exteriorHomeomorph.symm (g.exteriorHomeomorph w₀) :=
        (Homeomorph.symm_apply_apply _ _).symm
      let l' : Path w₀ w₀ := (l.map g.exteriorHomeomorph.symm.continuous).cast e0 e0
      have hval : ∀ b, g.coresLinkingCocycle b (Hurewicz.pathSimplex l) =
          (F.toLink.angleHom w₀
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l'))).toAdd b := fun b ↦ by
        rw [← F.toLink.linkingCocycle_loop b l', coresLinkingCocycle_pathSimplex]
        rfl
      have hincl : (subtypeInclusion (tubeCores σ)ᶜ).comp (Hurewicz.pathSimplex l) =
          Hurewicz.pathSimplex (l'.map g.exteriorMap.continuous) := ContinuousMap.ext fun t ↦ by
        show (_ : M) = ψ ((g.exteriorHomeomorph.symm _ : ↥(F.toLink.sphereImage)ᶜ) : SphereThree)
        rw [← g.coe_exteriorHomeomorph, Homeomorph.apply_symm_apply]
        rfl
      show f _ - _ = 0
      rw [hincl, hpath, Hurewicz.closeUp_loop, sub_eq_zero]
      refine ((congrArg χ (hcls (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk l')))).symm.trans (hχ _)).trans ?_
      exact Finset.sum_congr rfl fun b _ ↦ by rw [hval])
  refine ⟨f, P, fun w ↦ ?_, fun s ↦ ?_⟩
  · rw [hf]
    exact (congrArg χ (congrArg (fun G ↦ G.hom w) (Hurewicz.d_fromChains y₀))).trans (map_zero χ)
  · rw [← hP]
    simp [D]

end Link.IsSurgeryGluing

end Canon

end
