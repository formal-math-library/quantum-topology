import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeFrame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.CoreLink

/-!
# The fields of a charge on carried solid tori

In the coordinates of another gluing the field of a charge runs along a carried solid torus and
its transverse field is radial. So at a carried core the transverse field has a derivative that is
the identity across the field.

## Main results

* `Canon.Link.IsSurgeryGluing.pullVector_coreMap`
* `Canon.Link.IsSurgeryGluing.exists_hasFDerivAt_core`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace Link.IsSurgeryGluing

variable {L L' C' : Link} {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {τ' : Fin L'.numComponents → ℝ × ℂ → E3}
  {ψ' : SphereThree → M} {σ' : Fin L'.numComponents → ℝ × ℂ → M}
  {v' : NonsingularVectorField 3 M} {w' : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The differential of a carried torus. -/
lemma fderiv_coreMap (g : L.IsSurgeryGluing o τ ψ σ) (g' : L'.IsSurgeryGluing o τ' ψ' σ')
    {i : Fin L'.numComponents} {p : ℝ × ℂ}
    (hp : σ' i (-tubeSign (τ' i) * p.1, p.2) ∈ exteriorDomain ψ σ) (u : ℝ × ℂ) :
    fderiv ℝ (g.coreMap g' i) p u =
      differential (𝓡 3) (𝓡 3) g.exteriorCoord (σ' i (-tubeSign (τ' i) * p.1, p.2))
        (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ' i) (-tubeSign (τ' i) * p.1, p.2)
          (-tubeSign (τ' i) * u.1, u.2)) := by
  set s := -tubeSign (τ' i)
  let A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (s • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hl : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ' i) (A p) :=
    (g'.solid_localDiffeomorph i _).mdifferentiableAt (by simp)
  have hE : MDifferentiableAt (𝓡 3) (𝓡 3) g.exteriorCoord (σ' i (A p)) :=
    (g.exteriorCoord_spec hp).2.2.1.mdifferentiableAt (by simp)
  have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) A p :=
    A.differentiableAt.mdifferentiableAt
  have hd : fderiv ℝ (g.coreMap g' i) p =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (g.exteriorCoord ∘ (σ' i ∘ A)) p := mfderiv_eq_fderiv.symm
  have hdA : differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) A p = A := by
    rw [differential, mfderiv_eq_fderiv]
    exact A.fderiv
  rw [hd, differential_comp (f := σ' i ∘ A) hE (hl.comp p hA), differential_comp hl hA, hdA]
  rfl

/-- On a carried torus the field of a charge is along it and the transverse field radial. -/
theorem pullVector_coreMap (g : L.IsSurgeryGluing o τ ψ σ) (g' : L'.IsSurgeryGluing o τ' ψ' σ')
    (hc : L'.IsChargeField τ' ψ' σ' v' w' C') {i : Fin L'.numComponents} {p : ℝ × ℂ}
    (hp : σ' i (-tubeSign (τ' i) * p.1, p.2) ∈ exteriorDomain ψ σ) (h1 : ‖p.2‖ < 1) :
    pullVector (ψ ∘ toSphereThree) (fun q => v' q) (g.coreMap g' i p) =
        fderiv ℝ (g.coreMap g' i) p (1, 0) ∧
      pullVector (ψ ∘ toSphereThree) w' (g.coreMap g' i p) =
        fderiv ℝ (g.coreMap g' i) p (0, p.2) := by
  obtain ⟨hx, he, -⟩ := g.exteriorCoord_spec hp
  set q : ℝ × ℂ := (-tubeSign (τ' i) * p.1, p.2)
  have hv := hc.2.1 i q h1
  have hw := hc.2.2.1 i q h1
  have hx' : g.coreMap g' i p ∉ L.image := hx
  rw [g.fderiv_coreMap g' hp, g.fderiv_coreMap g' hp, g.pullVector_eq_differential _ hx',
    g.pullVector_eq_differential _ hx',
    show ψ (toSphereThree (g.coreMap g' i p)) = σ' i q from he]
  constructor
  · refine congrArg (differential (𝓡 3) (𝓡 3) g.exteriorCoord (σ' i q)) (hv.trans ?_)
    rw [← map_smul]
    exact congrArg _ (by simp)
  · refine congrArg (differential (𝓡 3) (𝓡 3) g.exteriorCoord (σ' i q)) (hw.trans ?_)
    exact congrArg _ (by simp [q])

/-- At a carried core the transverse field vanishes with a derivative that keeps volumes with the
field. -/
theorem exists_hasFDerivAt_core (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o τ' ψ' σ') (hc : L'.IsChargeField τ' ψ' σ' v' w' C')
    {i : Fin L'.numComponents} (hp : σ' i (0, 0) ∈ exteriorDomain ψ σ) :
    pullVector (ψ ∘ toSphereThree) w' (g.coreMap g' i (0, 0)) = 0 ∧
      ∃ W : E3 →L[ℝ] E3,
        HasFDerivAt (pullVector (ψ ∘ toSphereThree) w') W (g.coreMap g' i (0, 0)) ∧
          ∀ a b, tripleProduct
              (pullVector (ψ ∘ toSphereThree) (fun q => v' q) (g.coreMap g' i (0, 0))) (W a) (W b) =
            tripleProduct
              (pullVector (ψ ∘ toSphereThree) (fun q => v' q) (g.coreMap g' i (0, 0))) a b := by
  set G := g.coreMap g' i
  have hp' : σ' i (-tubeSign (τ' i) * ((0, 0) : ℝ × ℂ).1, ((0, 0) : ℝ × ℂ).2) ∈
      exteriorDomain ψ σ := by simpa using hp
  obtain ⟨hv0, hw0⟩ := g.pullVector_coreMap g' hc (p := (0, 0)) hp' (by simp)
  refine ⟨hw0.trans (map_zero _), ?_⟩
  obtain ⟨hG, hbij⟩ := g.contDiffAt_coreMap g' (p := (0, 0)) hp'
  let e : (ℝ × ℂ) ≃L[ℝ] E3 := ContinuousLinearEquiv.ofBijective (fderiv ℝ G (0, 0))
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have hs : HasStrictFDerivAt G (e : ℝ × ℂ →L[ℝ] E3) (0, 0) :=
    hG.hasStrictFDerivAt (by simp)
  set P := hs.localInverse G e (0, 0)
  have hP : HasStrictFDerivAt P (e.symm : E3 →L[ℝ] ℝ × ℂ) (G (0, 0)) := hs.to_localInverse
  have hP0 : P (G (0, 0)) = (0, 0) := hs.localInverse_apply_image
  -- the transverse field is the composite
  have hev : ∀ᶠ y in 𝓝 (G (0, 0)), pullVector (ψ ∘ toSphereThree) w' y =
      fderiv ℝ G (P y) (0, (P y).2) := by
    have hopen : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℂ)),
        σ' i (-tubeSign (τ' i) * q.1, q.2) ∈ exteriorDomain ψ σ ∧ ‖q.2‖ < 1 := by
      refine (ContinuousAt.eventually_mem
        (f := fun q : ℝ × ℂ => σ' i (-tubeSign (τ' i) * q.1, q.2)) (x := ((0 : ℝ), (0 : ℂ))) ?_
        (g.isOpen_exteriorDomain.mem_nhds hp')).and
        ((continuous_snd.norm.tendsto' ((0 : ℝ), (0 : ℂ)) 0 (by simp)).eventually
          (Iio_mem_nhds one_pos))
      exact (g'.solid_localDiffeomorph i _).contMDiffAt.continuousAt.comp'
        (by fun_prop : ContinuousAt (fun q : ℝ × ℂ => (-tubeSign (τ' i) * q.1, q.2)) (0, 0))
    have hPc : Tendsto P (𝓝 (G (0, 0))) (𝓝 (0, 0)) := by
      have := hP.continuousAt.tendsto
      rwa [hP0] at this
    filter_upwards [hPc.eventually hopen, hs.eventually_right_inverse] with y hy hinv
    have := (g.pullVector_coreMap g' hc (p := P y) hy.1 hy.2).2
    rwa [show g.coreMap g' i (P y) = y from hinv] at this
  have hF : HasFDerivAt (fun q : ℝ × ℂ => fderiv ℝ G q (0, q.2))
      ((fderiv ℝ G (0, 0)).comp
        ((0 : ℝ × ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ))) (P (G (0, 0))) := by
    rw [hP0]
    have h2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (0, 0)) (0, 0) :=
      ((hG.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
        one_ne_zero).hasFDerivAt
    refine (h2.clm_apply (((0 : ℝ × ℂ →L[ℝ] ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt (x := (0, 0)))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun u => ?_
    simp [show ((0 : ℝ), (0 : ℂ)) = 0 from rfl]
  refine ⟨_, (hF.comp _ hP.hasFDerivAt).congr_of_eventuallyEq hev, fun a b => ?_⟩
  have he : ∀ u, fderiv ℝ G (0, 0) u = e u := fun u => rfl
  have key : ∀ a : E3, fderiv ℝ G (0, 0) (0, (e.symm a).2) =
      a - (e.symm a).1 • fderiv ℝ G (0, 0) (1, 0) := fun a => by
    conv_rhs => arg 1; rw [← e.apply_symm_apply a, ← he]
    rw [← map_smul, ← map_sub]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  have hv : pullVector (ψ ∘ toSphereThree) (fun q => v' q) (G (0, 0)) =
      fderiv ℝ G (0, 0) (1, 0) := hv0
  simp only [hv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe, zero_apply, key]
  simp [tripleProduct, Matrix.det_fin_three]
  ring

end Link.IsSurgeryGluing

end Canon

end
