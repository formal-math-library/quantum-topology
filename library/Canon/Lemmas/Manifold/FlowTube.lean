/-
Product neighbourhoods of hypersurfaces with boundary along a flow.
-/
import Canon.Lemmas.Manifold.BicollarMap
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.HalfSpaceProdReal
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Product neighbourhoods along a flow

A compact hypersurface with boundary is embedded in a manifold with boundary, its boundary in the
boundary.  The flow of a field that is tangent to the boundary of the manifold and nowhere tangent
to the hypersurface gives a product neighbourhood.

## Main results

* `Manifold.isLocalDiffeomorphAt_prod_real_of_bijective_mfderiv`: the inverse function theorem on
  the product of a manifold with boundary and the line.
* `Manifold.exists_isOpenEmbedding_flow`: the product neighbourhood.
* `Manifold.mfderiv_flow_eq_normalExtension`: its differential at the points of the hypersurface.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {k : ℕ} [NeZero k] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace k) S] [IsManifold (𝓡∂ k) ∞ S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M]

/-- **The inverse function theorem on a product with the line.**  A smooth map of `S × ℝ` that maps
boundary points to boundary points and has bijective differential at a point is a local
diffeomorphism there. -/
theorem isLocalDiffeomorphAt_prod_real_of_bijective_mfderiv {c : S × ℝ → M}
    (hc : ContMDiff ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ (k + 1)) ∞ c) {p : S × ℝ}
    (hp : Bijective (mfderiv ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ (k + 1)) c p))
    (hb : ∀ q : S × ℝ, q.1 ∈ (𝓡∂ k).boundary S → c q ∈ (𝓡∂ (k + 1)).boundary M) :
    IsLocalDiffeomorphAt ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ (k + 1)) ∞ c p := by
  have he : (finSumFinEquiv : Fin k ⊕ Fin 1 ≃ Fin (k + 1)) (Sum.inl 0) = 0 := by
    ext
    simp
  let D := HalfSpaceProdRealOverHalfSpace.diffeomorph finSumFinEquiv he (S × ℝ) ∞
  have hcomp : (c ∘ D.symm) ∘ D = c := by
    funext p
    simp
  have hsm : ContMDiff (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) ∞ (c ∘ D.symm) := hc.comp D.symm.contMDiff
  have h1 : IsLocalDiffeomorphAt (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) ∞ (c ∘ D.symm) (D p) := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hsm ?_
      (Eventually.of_forall fun y hy => hb _ ?_)
    · refine bijective_mfderiv_of_comp_isLocalDiffeomorphAt (D.isLocalDiffeomorph _)
        (by simp : (∞ : WithTop ℕ∞) ≠ 0) ((hsm _).mdifferentiableAt (by simp)) ?_
      rw [hcomp]
      exact hp
    · have h3 : D.symm y ∈ ((𝓡∂ k).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
        rw [← D.symm.image_boundary (by simp)]
        exact mem_image_of_mem _ hy
      rw [ModelWithCorners.boundary_of_boundaryless_right] at h3
      exact h3.1
  have h2 := D.isLocalDiffeomorphAt_comp_diffeomorph_iff.2 h1
  rwa [hcomp] at h2

/-- The maps of a smooth flow are local diffeomorphisms. -/
theorem isLocalDiffeomorph_flow {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {Θ : ℝ → N → N} (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × N => Θ p.1 p.2)
    (hΘ0 : ∀ x, Θ 0 x = x) (hΘa : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) (t : ℝ) :
    IsLocalDiffeomorph I I ∞ (Θ t) :=
  Diffeomorph.isLocalDiffeomorph
    { toFun := Θ t
      invFun := Θ (-t)
      left_inv := fun x => by rw [← hΘa, neg_add_cancel, hΘ0]
      right_inv := fun x => by rw [← hΘa, add_neg_cancel, hΘ0]
      contMDiff_toFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id) }

/-- **A product neighbourhood along a flow.**  A compact hypersurface is embedded in a manifold with
boundary, its boundary in the boundary, and a flow crosses it.  Then short orbits of the flow
through its points are the fibres of a product neighbourhood. -/
theorem exists_isOpenEmbedding_flow [CompactSpace S] [T2Space M] {f : S → M}
    (hf : ContMDiff (𝓡∂ k) (𝓡∂ (k + 1)) ∞ f) (hfi : Injective f)
    (hfb : ∀ x ∈ (𝓡∂ k).boundary S, f x ∈ (𝓡∂ (k + 1)).boundary M) {Θ : ℝ → M → M}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (k + 1))) (𝓡∂ (k + 1)) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘ0 : ∀ x, Θ 0 x = x) (hΘa : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hbij : ∀ x, Bijective (mfderiv ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ (k + 1))
      (fun p : S × ℝ => Θ p.2 (f p.1)) (x, 0))) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = 0 ∧ (∀ t, 0 < deriv g t) ∧
      IsOpenEmbedding (fun p : S × ℝ => Θ (g p.2) (f p.1)) ∧
      ∀ p, Bijective (mfderiv ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ (k + 1))
        (fun p : S × ℝ => Θ (g p.2) (f p.1)) p) := by
  set c₀ : S × ℝ → M := fun p => Θ p.2 (f p.1) with hc₀
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hc : ContMDiff ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ (k + 1)) ∞ c₀ :=
    hΘ.comp (contMDiff_snd.prodMk (hf.comp contMDiff_fst))
  have hcb : ∀ q : S × ℝ, q.1 ∈ (𝓡∂ k).boundary S → c₀ q ∈ (𝓡∂ (k + 1)).boundary M := fun q hq =>
    ((isLocalDiffeomorph_flow hΘ hΘ0 hΘa _ _).isBoundaryPoint_iff hn).1 (hfb _ hq)
  have hl0 : ∀ x, IsLocalDiffeomorphAt ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ (k + 1)) ∞ c₀ (x, 0) := fun x =>
    isLocalDiffeomorphAt_prod_real_of_bijective_mfderiv hc (hbij x) hcb
  -- near all points the map is a translate of the map near the hypersurface
  have hl : IsLocalDiffeomorph ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ (k + 1)) ∞ c₀ := by
    rintro ⟨x, t⟩
    let τ : Diffeomorph ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (S × ℝ) (S × ℝ) ∞ :=
      { toFun := fun q => (q.1, q.2 - t)
        invFun := fun q => (q.1, q.2 + t)
        left_inv := fun q => by simp
        right_inv := fun q => by simp
        contMDiff_toFun := contMDiff_fst.prodMk
          ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd)
        contMDiff_invFun := contMDiff_fst.prodMk
          ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd) }
    have hτ : τ (x, t) = (x, 0) := Prod.ext rfl (sub_self t)
    have h : c₀ = Θ t ∘ c₀ ∘ τ := funext fun q => by
      show Θ q.2 (f q.1) = Θ t (Θ (q.2 - t) (f q.1))
      rw [← hΘa, add_sub_cancel]
    have h1 : IsLocalDiffeomorphAt ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ (k + 1)) ∞ (c₀ ∘ τ) (x, t) :=
      (τ.isLocalDiffeomorph (x, t)).comp _ _ (hτ.symm ▸ hl0 x)
    rw [h]
    exact h1.comp _ _ (isLocalDiffeomorph_flow hΘ hΘ0 hΘa t _)
  -- it is injective near the hypersurface
  have hinj : InjOn c₀ (univ ×ˢ {0}) := by
    rintro ⟨x, _⟩ ⟨-, rfl⟩ ⟨y, _⟩ ⟨-, rfl⟩ h
    simp only [hc₀, hΘ0] at h
    rw [hfi h]
  obtain ⟨T, hT, hinjT⟩ := hinj.exists_mem_nhdsSet (isCompact_univ.prod isCompact_singleton)
    (fun p _ => hc.continuous.continuousAt) fun p _ => (hl p).exists_injOn
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    isOpen_interior (subset_interior_iff_mem_nhdsSet.2 hT)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  let g : ℝ → ℝ := fun t => ε / 2 * Real.arctan t
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul Real.contDiff_arctan
  have hgd : ∀ t, 0 < deriv g t := fun t => by
    rw [deriv_const_mul _ (Real.differentiable_arctan t), Real.deriv_arctan]
    positivity
  have hgm : StrictMono g := strictMono_of_deriv_pos hgd
  have hgv : ∀ t, g t ∈ v := fun t => hεv (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    have h3 := Real.pi_le_four
    constructor <;> simp only [g] <;> nlinarith)
  have hgc : ContMDiff ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ (k + 1)) ∞ fun p : S × ℝ => c₀ (p.1, g p.2) :=
    hc.comp (contMDiff_fst.prodMk (hg.contMDiff.comp contMDiff_snd))
  have hgb : ∀ p, Bijective (mfderiv ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ (k + 1))
      (fun p : S × ℝ => c₀ (p.1, g p.2)) p) := fun p => by
    let D : EuclideanSpace ℝ (Fin k) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      mfderiv ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ (k + 1)) (fun p : S × ℝ => c₀ (p.1, g p.2)) p
    have h1 : Injective D := injective_mfderiv_bicollar_comp hl (hg.differentiable (by simp))
      (fun t => (hgd t).ne') p
    exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp)).1 h1⟩
  refine ⟨g, hg, by simp [g], hgd, ?_, hgb⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hgc.continuous (fun p q h => ?_)
    (IsLocalDiffeomorph.isOpenMap fun p =>
      isLocalDiffeomorphAt_prod_real_of_bijective_mfderiv hgc (hgb p) fun q hq => hcb _ hq)
  have hm : ∀ p : S × ℝ, (p.1, g p.2) ∈ T := fun p =>
    interior_subset (huv ⟨hu (mem_univ p.1), hgv p.2⟩)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hinjT (hm p) (hm q) h)
  exact Prod.ext h1 (hgm.injective h2)

omit [IsManifold (𝓡∂ k) ∞ S] [IsManifold (𝓡∂ (k + 1)) ∞ M] in
/-- The differential at the points of the hypersurface of the map that follows the orbits. -/
theorem mfderiv_flow_eq_normalExtension {f : S → M} (hf : ContMDiff (𝓡∂ k) (𝓡∂ (k + 1)) ∞ f)
    {Θ : ℝ → M → M}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (k + 1))) (𝓡∂ (k + 1)) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘ0 : ∀ x, Θ 0 x = x) {V : ∀ x : M, TangentSpace (𝓡∂ (k + 1)) x}
    (hV : ∀ x, IsMIntegralCurve (fun t => Θ t x) V) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : g 0 = 0) (x : S) :
    (mfderiv ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ (k + 1)) (fun p : S × ℝ => Θ (g p.2) (f p.1)) (x, 0) :
      EuclideanSpace ℝ (Fin k) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) =
      normalExtension (E := EuclideanSpace ℝ (Fin k)) (E' := EuclideanSpace ℝ (Fin (k + 1)))
        (mfderiv (𝓡∂ k) (𝓡∂ (k + 1)) f x) (deriv g 0 • V (f x)) := by
  have hc : ContMDiff ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (𝓡∂ (k + 1)) ∞ fun p : S × ℝ => Θ (g p.2) (f p.1) :=
    hΘ.comp ((hg.contMDiff.comp contMDiff_snd).prodMk (hf.comp contMDiff_fst))
  ext1 w
  have h1 := mfderiv_prod_eq_add_apply (v := (w : TangentSpace ((𝓡∂ k).prod 𝓘(ℝ, ℝ)) (x, (0 : ℝ))))
    (hc.mdifferentiableAt (by simp))
  refine h1.trans (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin (k + 1)) => a + b) ?_ ?_)
  · have h2 : (fun y => Θ (g 0) (f y)) = f := funext fun y => by rw [hg0, hΘ0]
    exact congrArg (fun h : S → M => (mfderiv (𝓡∂ k) (𝓡∂ (k + 1)) h x w.1 :
      EuclideanSpace ℝ (Fin (k + 1)))) h2
  · have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (k + 1)) (fun t => Θ t (f x)) (g 0)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (V (Θ (g 0) (f x)))) := hV (f x) (g 0)
    have h4 := h3.comp 0 (hg.differentiable (by simp) 0).hasDerivAt.hasFDerivAt.hasMFDerivAt
    have h5 : (V (Θ (g 0) (f x)) : EuclideanSpace ℝ (Fin (k + 1))) = V (f x) :=
      congrArg (fun y => (V y : EuclideanSpace ℝ (Fin (k + 1)))) (by rw [hg0, hΘ0])
    refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) => L w.2) h4.mfderiv).trans ?_
    show (w.2 * deriv g 0) • (V (Θ (g 0) (f x)) : EuclideanSpace ℝ (Fin (k + 1))) = _
    rw [h5]
    exact mul_smul _ _ _

end Manifold
