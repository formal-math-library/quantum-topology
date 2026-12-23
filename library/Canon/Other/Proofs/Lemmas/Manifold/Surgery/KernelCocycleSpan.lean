import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreLoopValue
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KernelCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider

/-!
# The kernel cocycles span the cocycles of a surgery

On the cycles of a surgery every integral one-cocycle is a combination of the cocycles of an
integral basis of the kernel of the linking matrix.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_evalChain_eq_sum_kernelCocycle`
-/

noncomputable section

open Set
open scoped Manifold ContDiff Matrix

namespace Canon.Link.IsSurgeryGluing

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [PathConnectedSpace M] {o : ManifoldOrientation (𝓡 3) M}
  {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M} {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- With vectors that span the kernel of the linking matrix and have dual vectors, every cocycle
is on cycles a combination of their cocycles. -/
theorem exists_evalChain_eq_sum_kernelCocycle (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) {b : ℕ} {x y : Fin b → Fin F.numComponents → ℤ}
    (hxy : ∀ i j, y i ⬝ᵥ x j = if i = j then 1 else 0)
    (hker : ∀ v : Fin F.numComponents → ℝ, F.linkingMatrix.map Int.cast *ᵥ v = 0 →
      v ∈ Submodule.span ℝ (range fun i k => (x i k : ℝ)))
    {fK : Fin b → SingularSimplex M 1 → ℤ} {P : Fin b → ↥(tubeCores σ)ᶜ → ℤ}
    (hfK : ∀ i w, evalChain (fK i) (singularBoundary M 1 w) = 0)
    (hK : ∀ i s, fK i ((subtypeInclusion (tubeCores σ)ᶜ).comp s) =
      ∑ c, x i c * g.coresLinkingCocycle c s +
        (P i (s (simplexVertex 1)) - P i (s (simplexVertex 0))))
    {f : SingularSimplex M 1 → ℤ} (hf : ∀ w, evalChain f (singularBoundary M 1 w) = 0) :
    ∃ d : Fin b → ℤ, ∀ z, singularBoundary M 0 z = 0 →
      evalChain f z = ∑ i, d i * evalChain (fK i) z := by
  classical
  let w₀ := F.toLink.farPoint
  obtain ⟨φ, hφ, hker', hcls⟩ := F.exists_homologyPresentation hτ g w₀
  obtain ⟨G, hG⟩ := exists_opcyclesHom_of_cocycle hf
  let χ : AbelianizedFundamentalGroup M (g.exteriorMap w₀) →+ ℤ :=
    (G.comp EulerChain.homologyClassHom).comp (hurewiczHom (g.exteriorMap w₀))
  let a : Fin F.numComponents → ℤ := fun k => χ (φ (Pi.single k 1))
  have ha : ∀ v, χ (φ v) = a ⬝ᵥ v := fun v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (Pi.single k (v k) : Fin F.numComponents → ℤ) = v k • Pi.single k 1 by
      rw [← Pi.single_smul', smul_eq_mul, mul_one], map_zsmul, map_zsmul, smul_eq_mul, mul_comm]
  have hBa : F.linkingMatrix *ᵥ a = 0 := funext fun k => by
    have h0 := ha (F.linkingMatrix *ᵥ Pi.single k 1)
    rw [(hker' _).2 ⟨_, rfl⟩, map_zero, Matrix.mulVec_single_one] at h0
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [h0]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← F.isSymm_linkingMatrix.apply k l]
    rfl
  have hdec : ∀ k, a k = ∑ i, (y i ⬝ᵥ a) * x i k := fun k => by
    have hR : F.linkingMatrix.map Int.cast *ᵥ (fun l => (a l : ℝ)) = 0 := funext fun r => by
      have h1 : ((F.linkingMatrix *ᵥ a) r : ℝ) = 0 := by rw [hBa]; simp
      refine Eq.trans ?_ h1
      simp [Matrix.mulVec, dotProduct]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hker _ hR)
    have hcoef : ∀ j, ((y j ⬝ᵥ a : ℤ) : ℝ) = c j := fun j => by
      have hl : ∀ l, (a l : ℝ) = ∑ i, c i * (x i l : ℝ) := fun l => by
        rw [← congrFun hc l]; simp
      calc ((y j ⬝ᵥ a : ℤ) : ℝ) = ∑ l, ∑ i, c i * ((y j l : ℝ) * (x i l : ℝ)) := by
            simp only [dotProduct, Int.cast_sum, Int.cast_mul, hl, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i, c i * ((y j ⬝ᵥ x i : ℤ) : ℝ) := by
            rw [Finset.sum_comm]
            simp [dotProduct, Finset.mul_sum]
        _ = c j := by simp [hxy]
    refine Int.cast_injective (α := ℝ) ?_
    push_cast
    simp only [hcoef]
    rw [← congrFun hc k]
    simp
  refine ⟨fun i => y i ⬝ᵥ a, fun z hz => ?_⟩
  let D : SingularSimplex M 1 → ℤ := fun s => f s - ∑ i, (y i ⬝ᵥ a) * fK i s
  have hDz : ∀ z, evalChain D z = evalChain f z - ∑ i, (y i ⬝ᵥ a) * evalChain (fK i) z := fun z =>
      by
    have key : evalChain D = evalChain f -
        ∑ i, (AddMonoidHom.mulLeft (y i ⬝ᵥ a)).comp (evalChain (fK i)) :=
      singularChains_addHom_ext fun s => by simp [D, evalChain_toChain]
    rw [key]
    simp
  have hD : ∀ w, evalChain D (singularBoundary M 1 w) = 0 := fun w => by
    simp [hDz, hf, hfK]
  obtain ⟨H, hH⟩ := exists_opcyclesHom_of_cocycle hD
  have hpath : ∀ {p q : M} (r : Path p q), D (Hurewicz.pathSimplex r) = H (Hurewicz.pathClass r) :=
    fun r => ((hH _).trans (evalChain_toChain D _)).symm
  obtain ⟨Φ, hΦ⟩ := exists_potential_of_additive_on_paths (D := D) (g.exteriorMap w₀)
    (fun p q => by rw [hpath, hpath, hpath, Hurewicz.pathClass_trans, map_add]) (fun l => by
      have hclass : ∀ (r : Path (g.exteriorMap w₀) (g.exteriorMap w₀)),
          EulerChain.homologyClassHom (hurewiczHom (g.exteriorMap w₀)
            (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r)))) =
          Hurewicz.pathClass r := fun r =>
        (EulerSpider.homologyClassHom_hurewiczHom _).trans
            (Hurewicz.toOpcycles_abelianizedClass _ _)
      obtain ⟨v, hv⟩ := hφ (abelianizedClass (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk l)))
      obtain ⟨γ, hγ⟩ := F.exists_angleHom_toAdd_eq w₀ v
      obtain ⟨r, rfl⟩ := Quotient.exists_rep γ
      let R : Path (g.exteriorMap w₀) (g.exteriorMap w₀) := r.map g.exteriorMap.continuous
      have hsame : abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
          abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk R)) := by
        rw [← hv, ← hγ]
        exact hcls _
      rw [hpath, ← hclass, hsame, hclass, ← hpath]
      show f (Hurewicz.pathSimplex R) - ∑ i, (y i ⬝ᵥ a) * fK i (Hurewicz.pathSimplex R) = 0
      have hfR : f (Hurewicz.pathSimplex R) = a ⬝ᵥ (F.toLink.angleHom w₀
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r))).toAdd := by
        rw [← ha]
        show _ = G (EulerChain.homologyClassHom (hurewiczHom (g.exteriorMap w₀) _))
        rw [show φ _ = abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk R))
          from hcls _, hclass]
        exact ((hG _).trans (evalChain_toChain f _)).symm
      have e0 : g.exteriorHomeomorph w₀ = g.exteriorHomeomorph w₀ := rfl
      let r' : Path (g.exteriorHomeomorph w₀) (g.exteriorHomeomorph w₀) :=
        r.map g.exteriorHomeomorph.continuous
      have hincl : Hurewicz.pathSimplex R =
          (subtypeInclusion (tubeCores σ)ᶜ).comp (Hurewicz.pathSimplex r') :=
        ContinuousMap.ext fun t => (g.coe_exteriorHomeomorph _).symm
      have hval : ∀ c, g.coresLinkingCocycle c (Hurewicz.pathSimplex r') =
          (F.toLink.angleHom w₀
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r))).toAdd c := fun c => by
        rw [← F.toLink.linkingCocycle_loop c r]
        refine congrArg (F.toLink.linkingCocycle c) (ContinuousMap.ext fun t => ?_)
        exact g.exteriorHomeomorph.symm_apply_apply _
      have hend : Hurewicz.pathSimplex r' (simplexVertex 1) =
          Hurewicz.pathSimplex r' (simplexVertex 0) := by
        have h : ∀ k : Fin 2, Hurewicz.pathSimplex r' (simplexVertex k) =
            g.exteriorHomeomorph w₀ := fun k => by
          fin_cases k <;> simp [Hurewicz.pathSimplex, simplexVertex]
        rw [h, h]
      have hKR : ∀ i, fK i (Hurewicz.pathSimplex R) = x i ⬝ᵥ (F.toLink.angleHom w₀
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r))).toAdd := fun i => by
        rw [hincl, hK, hend, sub_self, add_zero]
        exact Finset.sum_congr rfl fun c _ => by rw [hval]
      simp only [hKR]
      rw [hfR, sub_eq_zero]
      set v' := (F.toLink.angleHom w₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r))).toAdd
      calc a ⬝ᵥ v' = ∑ k, ∑ i, (y i ⬝ᵥ a) * (x i k * v' k) :=
            Finset.sum_congr rfl fun k _ => by rw [hdec k, Finset.sum_mul]; simp [mul_assoc]
        _ = ∑ i, ∑ k, (y i ⬝ᵥ a) * (x i k * v' k) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm)
  have hcob : evalChain D = (evalChain fun s : SingularSimplex M 0 => Φ (s (simplexVertex 0))).comp
      (singularBoundary M 0) := singularChains_addHom_ext fun s => by
    have hface : ∀ (i : Fin 2), s.face i (simplexVertex 0) = s (simplexVertex (i.succAbove 0)) :=
      fun i => congrArg s (by simp [simplexVertex])
    simp [evalChain_toChain, singularBoundary_toChain, Fin.sum_univ_two, hΦ, hface, sub_eq_add_neg]
  have h0 : evalChain D z = 0 := by rw [hcob, AddMonoidHom.comp_apply, hz, map_zero]
  rw [hDz] at h0
  exact sub_eq_zero.1 h0

end Canon.Link.IsSurgeryGluing

end
