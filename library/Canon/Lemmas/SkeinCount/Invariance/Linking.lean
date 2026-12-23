/-
Isomorphic curves have the same boundary and the same linking numbers.
-/
import Canon.Lemmas.Manifold.IntersectionInterior
import Canon.Lemmas.SkeinCount.Admissible.Reparametrise
import Canon.Lemmas.SkeinCount.Stability.IsomorphismHits

/-!
# Isomorphic curves have the same boundary and the same linking numbers

The framed boundary of a curve on a brane and its linking numbers with the brane do not depend on
the parametrisation of the curve.

## Main results

* `SkeinsOnBranes.NodalMap.Isomorphic.linkingNumber_eq`: the linking numbers agree.
* `SkeinsOnBranes.NodalMap.Isomorphic.isBoundaryBand`: the framed boundaries agree.
-/

open Set Filter Topology SkeinCount
open BorderedRiemannSurface (IsBiholomorphism)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}

/-- The positive unit normal does not depend on the length of the first vector. -/
theorem BraneFamily.IsUnitNormal.smul {B : BraneFamily σ IM M} {s : P} {m : M}
    {a b ν : TangentSpace IM m} (h : B.IsUnitNormal s m a b ν) {c : ℝ} (hc : 0 < c) :
    B.IsUnitNormal s m (c • a) b ν := by
  obtain ⟨h1, h2, h3, h4, e, he, hab⟩ := h
  refine ⟨?_, h2, h3, h4, e.unitsSMul (Function.update 1 (Fin.cast h4 0) (Units.mk0 c hc.ne')),
    ?_, fun k => ?_⟩
  · exact ((congrArg (· ν) (((B.metric s).inner m).map_smul c a)).trans
      (congrArg (c • ·) h1)).trans (smul_zero c)
  · rw [Module.Basis.orientation_unitsSMul, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp only [Pi.one_apply, Finset.prod_const_one, mul_one]
    rw [Module.Ray.units_smul_of_pos _ (by simpa using hc), he]
  · rw [Module.Basis.unitsSMul_apply, hab]
    fin_cases k <;> simp

namespace NodalMap

variable {u v : NodalMap E X} {B : BraneFamily σ IM M} {s : P}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Along the boundary a biholomorphism multiplies the derivative by a positive number. -/
theorem exists_partialDeriv_one {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier}
    (he : IsBiholomorphism e) (huv : ∀ p, v.toFun (e p) = u.toFun p) {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).boundary u.carrier) :
    ∃ c : ℝ, 0 < c ∧ u.partialDeriv p 1 = c • v.partialDeriv (e p) 1 := by
  obtain ⟨c, hc, h⟩ := AdmissibleBrane.exists_curveDeriv_comp (E := E) (u := v.toFun) he hp
  refine ⟨c, hc, ?_⟩
  have h1 : v.toFun ∘ e = u.toFun := funext huv
  rw [h1] at h
  exact h 1

/-- A shift of a curve, in another parametrisation. -/
theorem IsShift.comp {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier} (he : IsBiholomorphism e)
    (huv : ∀ p, v.toFun (e p) = u.toFun p) {K : Set v.carrier} {Φ : ℝ × v.carrier → X}
    (h : v.IsShift B s K Φ) : u.IsShift B s (e ⁻¹' K) fun q => Φ (q.1, e q.2) := by
  refine ⟨h.1.comp (contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd)), fun p =>
    (h.2.1 _).trans (huv p), fun t p hp => (h.2.2.1 t _ hp).trans (huv p), fun p hp => ?_⟩
  obtain ⟨m, τ, ν, h1, h2, h3, h4⟩ := h.2.2.2 _
    ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp)
  obtain ⟨c, hc, h5⟩ := exists_partialDeriv_one he huv hp
  refine ⟨m, c • τ, ν, h1.trans (huv p), ?_, h3.smul hc, h4⟩
  rw [h5, ← h2]
  exact (mfderiv IM 𝓘(ℝ, E) (B.map s) m).map_smul c τ

variable (c : B.Chain → ConnectedComponents M)

/-- The points on the chain, in another parametrisation. -/
theorem chainCount_comp {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier} (he : IsBiholomorphism e)
    {f : v.carrier → X} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f) :
    u.chainCount B s c (f ∘ e) = v.chainCount B s c f := by
  classical
  refine Eq.trans (finsum_congr fun q => ?_)
    (finsum_comp_equiv (e.toEquiv.prodCongr (Equiv.refl B.Chain)))
  change _ = if e q.1 ∈ (𝓡∂ 2).interior v.carrier then _ else _
  by_cases hq : q.1 ∈ (𝓡∂ 2).interior u.carrier
  · rw [if_pos hq, if_pos ((BorderedRiemannSurface.apply_mem_interior_iff e q.1).2 hq),
      Manifold.intersectionSign_comp_of_preservesAt (e.mdifferentiable (by simp) _)
        (hf.mdifferentiable (by simp) _) (preservesAt_of_isBiholomorphism u v he hq)]
    rfl
  · rw [if_neg hq, if_neg fun h => hq ((BorderedRiemannSurface.apply_mem_interior_iff e q.1).1 h)]

/-- The numbers of the shifted curves, in another parametrisation. -/
theorem IsShiftNumber.of_isomorphic (h : u.Isomorphic v) {N : ConnectedComponents M →₀ ℤ}
    (hN : u.IsShiftNumber B s c N) : v.IsShiftNumber B s c N := by
  obtain ⟨e, he, huv, -⟩ := h
  obtain ⟨K, hK, h⟩ := hN
  refine ⟨e.symm ⁻¹' K, ?_, fun Φ hΦ => ?_⟩
  · rw [mem_nhdsSet_iff_forall] at hK ⊢
    exact fun y hy => e.symm.continuous.continuousAt (hK (e.symm y)
      ((BorderedRiemannSurface.apply_mem_boundary_iff e.symm y).2 hy))
  · have h1 := hΦ.comp he huv
    have h2 : e ⁻¹' (e.symm ⁻¹' K) = K := by
      ext p
      simp
    rw [h2] at h1
    filter_upwards [h _ h1] with t ht hΦt
    have h3 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ fun p => Φ (t, p) :=
      hΦ.1.comp (contMDiff_const.prodMk contMDiff_id)
    refine (chainCount_comp c he h3).symm.trans (ht ?_)
    exact hΦt.comp_comp (e.mdifferentiable (by simp)) mdifferentiable_id
      (h3.mdifferentiable (by simp)) ((B.contMDiff_chainMap.comp
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp))
      (fun p => (e.mfderivToContinuousLinearEquiv (by simp) p).surjective)
      fun w => (mfderiv_id (I := 𝓡∂ 4) (x := w)).symm ▸ Function.surjective_id

/-- Isomorphic curves have the same intersection numbers with the parts of the chain. -/
theorem Isomorphic.shiftNumber_eq (h : u.Isomorphic v) :
    u.shiftNumber B s c = v.shiftNumber B s c := by
  classical
  have h1 : u.IsShiftNumber B s c = v.IsShiftNumber B s c := funext fun N =>
    propext ⟨fun hN => hN.of_isomorphic c h, fun hN => hN.of_isomorphic c h.symm⟩
  obtain ⟨e, he, huv, -⟩ := h
  have h2 : u.chainCount B s c u.toFun = v.chainCount B s c v.toFun := by
    rw [← chainCount_comp c he v.contMDiff_toFun]
    exact congrArg _ (funext huv).symm
  unfold shiftNumber
  simp only [h1, h2]

end NodalMap

namespace NodalMap

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {u v : NodalMap E X}
  {s : ℝ}

/-- **Isomorphic curves have the same linking numbers** with a brane. -/
theorem Isomorphic.linkingNumber_eq (h : u.Isomorphic v) :
    u.linkingNumber B s = v.linkingNumber B s :=
  h.shiftNumber_eq _

/-- **Isomorphic curves have the same boundary**, framed by the vector field of a brane. -/
theorem Isomorphic.isBoundaryBand {B : BraneFamily σ IM M} (h : u.Isomorphic v) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : u.IsBoundaryBand B s b) : v.IsBoundaryBand B s b := by
  obtain ⟨e, he, huv, -⟩ := h
  obtain ⟨h1, γ, h2, h3, h4⟩ := hb
  refine ⟨h1, fun k => e ∘ γ k, fun k => ⟨e.contMDiff.comp (h2 k).1, fun θ =>
    ⟨congrArg e ((h2 k).2 θ).1, (BorderedRiemannSurface.apply_mem_boundary_iff e _).2
      ((h2 k).2 θ).2.1, SkeinCount.boundarySpeed_comp_pos he (h2 k).1 ((h2 k).2 θ).2.1
        ((h2 k).2 θ).2.2⟩⟩, fun y hy => ?_, fun k θ => ⟨(h4 k θ).1.trans (huv _).symm, (h4 k θ).2⟩⟩
  obtain ⟨q, hq, hu⟩ := h3 (e.symm y)
    ((BorderedRiemannSurface.apply_mem_boundary_iff e.symm y).2 hy)
  exact ⟨q, ⟨hq.1, (congrArg e hq.2).trans (e.apply_symm_apply y)⟩, fun q' hq' =>
    hu q' ⟨hq'.1, (e.symm_apply_apply _).symm.trans (congrArg e.symm hq'.2)⟩⟩

end NodalMap

end SkeinsOnBranes
