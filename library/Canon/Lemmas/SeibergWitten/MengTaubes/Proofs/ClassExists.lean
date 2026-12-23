/-
Every class is half the first Chern class of a spin-c structure.
-/
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Lemmas.Manifold.WindingHomUniverse
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.LoopTube.Embedded
import Canon.Lemmas.SingularHomology.LoopChain
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.SeibergWitten.MengTaubes.TubeClass
import Canon.Manifold.Orientation.ModelChange

/-!
# Every class is half the first Chern class of a spin-c structure

On a closed connected oriented three-manifold every class in first homology is carried by an
embedded loop, the loop has a tube, and a field twisted across the tube has the core as class.

## Main results

* `SeibergWitten.exists_isTuraevClass`: every class is the class of a field.
* `SeibergWitten.exists_isHalfChernClass`: every class modulo torsion is half the first Chern
  class of a spin-c structure.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Function Manifold Module AlgebraicTopology

noncomputable section

namespace SeibergWitten

/-- A tube precomposed with the reflection of the disc has negative frames where the tube has
positive ones. -/
theorem det_mfderiv_comp_reflect {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {τ : ℝ × ℂ → M} (p : ℝ × ℂ)
    (hτ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I τ (p.1, starRingEnd ℂ p.2))
    (b : Basis (Fin 3) ℝ (TangentSpace I (τ (p.1, starRingEnd ℂ p.2)))) :
    b.det (fun i => (mfderiv 𝓘(ℝ, ℝ × ℂ) I
      (τ ∘ ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE)) p
      (Manifold3.realComplexBasis i) : EuclideanSpace ℝ (Fin 3))) =
      -b.det (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) I τ (p.1, starRingEnd ℂ p.2)
        (Manifold3.realComplexBasis i)) := by
  set R : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE
  set L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) I τ (p.1, starRingEnd ℂ p.2) with hL
  have hm : ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℂ) I (τ ∘ R) p v : EuclideanSpace ℝ (Fin 3)) = L (R v) :=
    fun v => by
      have h : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) R p (R : ℝ × ℂ →L[ℝ] ℝ × ℂ) :=
        R.hasFDerivAt.hasMFDerivAt
      exact congrArg (fun F : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => F v)
        ((hτ.hasMFDerivAt : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) I τ (R p) L).comp p h).mfderiv
  set v : Fin 3 → TangentSpace I (τ (p.1, starRingEnd ℂ p.2)) := fun i =>
    L (Manifold3.realComplexBasis i) 
  have hu : ∀ i, (L (R (Manifold3.realComplexBasis i)) : EuclideanSpace ℝ (Fin 3)) =
      update v 2 (-v 2) i := fun i => by
    fin_cases i
    · have h0 : R (Manifold3.realComplexBasis 0) = Manifold3.realComplexBasis 0 := by
        simp [R, Manifold3.realComplexBasis_zero]
      exact (congrArg L h0).trans (update_of_ne (by decide : (0 : Fin 3) ≠ 2) (-v 2) v).symm
    · have h1 : R (Manifold3.realComplexBasis 1) = Manifold3.realComplexBasis 1 := by
        simp [R, Manifold3.realComplexBasis_one]
      exact (congrArg L h1).trans (update_of_ne (by decide : (1 : Fin 3) ≠ 2) (-v 2) v).symm
    · have h2 : R (Manifold3.realComplexBasis 2) = -Manifold3.realComplexBasis 2 := by
        simp [R, Manifold3.realComplexBasis_two]
      exact (congrArg L h2).trans ((map_neg L _).trans (update_self (2 : Fin 3) (-v 2) v).symm)
  refine (congrArg b.det (funext fun i =>
    ((hm (Manifold3.realComplexBasis i)).trans (hu i)))).trans ?_
  refine (b.det.map_update_neg v 2 (v 2)).trans ?_
  rw [update_eq_self]
  rfl

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]

/-- **Every class is the class of a field**, in some positive frame. -/
theorem exists_isTuraevClass (o : Manifold.Orientation (𝓡∂ 3) M)
    (g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :
    ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : M) → TangentSpace (𝓡∂ 3) x), IsTuraevClass o he u g := by
  -- a diffeomorphic manifold of the lowest universe, over `ℝ³`
  let d := Manifold.OverEuclidean.diffeomorph 3 M ∞
  let M' := Manifold.OverEuclidean 3 M
  have : T2Space M' := d.symm.toHomeomorph.isEmbedding.t2Space
  have : CompactSpace M' := d.toHomeomorph.compactSpace
  have : Small.{0} M' := Manifold.small_of_compactSpace (𝓡 3) (M := M')
  let φ : Shrink.{0} M' ≃ₜ M' := (Shrink.homeomorph M').symm
  let _ := φ.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 3))
  have := φ.isManifold_pullback (𝓡 3) (∞ : WithTop ℕ∞)
  let Φ : Shrink.{0} M' ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M := (φ.diffeomorphPullback (𝓡 3) ∞).trans d.symm
  have : T2Space (Shrink.{0} M') := φ.symm.t2Space
  have : CompactSpace (Shrink.{0} M') := φ.symm.compactSpace
  have : ConnectedSpace (Shrink.{0} M') :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  have : LocallyPathConnectedSpace (Shrink.{0} M') :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : PathConnectedSpace (Shrink.{0} M') :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let oN : Manifold.Orientation (𝓡 3) (Shrink.{0} M') :=
    o.comap Φ (Φ.contMDiff.of_le (by simp)) fun x =>
      (Φ.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have hΦ : oN.Preserves o Φ := Manifold.Orientation.preserves_comap o _ _ _
  -- the class is that of an embedded loop
  obtain ⟨gN, hgN⟩ := (singularHomologyCongr ℤ Φ.toHomeomorph 1).surjective g
  obtain ⟨x₀⟩ : Nonempty (Shrink.{0} M') := inferInstance
  obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective (coeffEquiv.{0} ℤ) x₀ gN
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_representsLoop_self (Additive.toMul a)
  obtain ⟨δ₀, hδ₀, hℓδ₀⟩ := FloerAnalysis.LoopSurgery.exists_contMDiff_homotopic (n := 3) ℓ
  obtain ⟨δ, hδ, hδe, hδ₀δ⟩ :=
    FloerAnalysis.LoopSurgery.exists_isEmbeddedLoop_homotopic (n := 3) (by norm_num) hδ₀
  let σ : C(stdSimplex ℝ (Fin 2), Shrink.{0} M') := δ.comp Circle.loopSimplex
  have hσ : σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) := by
    simp [σ, Circle.loopSimplex_vertex_zero, Circle.loopSimplex_vertex_one]
  have hclass : cycleClass ℤ (singularChainComplexB ℤ (Shrink.{0} M')) 1
      (singularChainComplexB.ofSimplex ℤ 1 σ) = Hurewicz.loopClass (coeffEquiv.{0} ℤ) x₀ a := by
    rw [← ofMul_toMul a, ← cycleClass_loopChain hℓ, symm_loopChain]
    exact (Circle.cycleClass_comp_loopSimplex_eq_of_homotopic ℤ (hℓδ₀.trans hδ₀δ)).symm
  rw [← hclass, singularHomologyCongr_cycleClass_ofSimplex _ hσ] at hgN
  -- its tube and a frame
  let L : Knot.Link (𝓡 3) (Shrink.{0} M') 1 :=
    { toFun := fun _ t => δ (Circle.exp t)
      contMDiff' := fun _ => hδ.comp contMDiff_circleExp
      periodic' := fun _ t => congrArg δ (Circle.exp_add_two_pi t)
      mfderiv_ne_zero' := fun _ t h => one_ne_zero (α := ℝ)
        (hδe.2 t ((DFunLike.congr_fun h (1 : ℝ)).trans (map_zero _).symm) : (1 : ℝ) = 0)
      injective' := fun i j s t h => ⟨Subsingleton.elim i j, by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hδe.1 h)
        exact ⟨m, by rw [hm]; ring⟩⟩ }
  obtain ⟨T, hT, -⟩ := L.exists_tube_subset_of_compactSpace oN isOpen_univ (subset_univ _)
  obtain ⟨E⟩ := InstantonFloer.Closed.nonempty_orientedFrame oN
  have he := Manifold.isLocalFrameOn_pushFrame Φ E.isFrame
  have ho := fun y => Manifold.orientation_pushFrame finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin Φ hΦ E.isFrame he E.positive y
  -- the reversed tube in `M`
  let R : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE
  let τ₀ : ℝ × ℂ → M := Φ ∘ T 0
  let τ : ℝ × ℂ → M := τ₀ ∘ R
  have hR : ∀ p, R p = (p.1, starRingEnd ℂ p.2) := fun p => rfl
  have hτ₀ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) ∞ τ₀ := Φ.contMDiff.comp (T.contMDiff_self 0)
  have hτ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) ∞ τ := hτ₀.comp R.contDiff.contMDiff
  have hd : ∀ p, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) τ p) := fun p => by
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) τ p = ((mfderiv (𝓡 3) (𝓡∂ 3) Φ (T 0 (R p))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (R p))).comp (R : ℝ × ℂ →L[ℝ] ℝ × ℂ) :=
      ((((Φ.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (R p)
        (((T.contMDiff_self 0) (R p)).mdifferentiableAt (by simp)).hasMFDerivAt).comp p
          R.hasFDerivAt.hasMFDerivAt).mfderiv
    rw [h1]
    exact (((Φ.isLocalDiffeomorph _).bijective_mfderiv (by simp)).comp
      (T.mfderiv_self_bijective 0 _)).comp R.bijective
  have hdet₀ : ∀ q, 0 < (he.toBasisAt (mem_univ (τ₀ q))).det
      (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) τ₀ q (Manifold3.realComplexBasis i)) := by
    intro q
    obtain ⟨A, hA, hAo⟩ := Manifold.Orientation.PreservesAt.comp (hΦ (T 0 q)) (hT 0 q)
      ((Φ.contMDiff _).mdifferentiableAt (by simp))
      (((T.contMDiff_self 0) q).mdifferentiableAt (by simp))
    have h := (reindex_map_orientation_eq_iff Manifold3.finrank_real_prod_complex
      finrank_euclideanSpace_fin _ Manifold3.realComplexBasis (he.toBasisAt (mem_univ (τ₀ q)))
      A).1 (by
        rw [← Manifold3.stdOrientationRealComplex_eq]
        exact hAo.trans (ho _).symm)
    exact lt_of_lt_of_eq h (congrArg (he.toBasisAt (mem_univ (τ₀ q))).det (funext fun i => hA _))
  have hper : ∀ t w, τ (t + 2 * Real.pi, w) = τ (t, w) := fun t w =>
    congrArg Φ (T.periodic 0 t (starRingEnd ℂ w))
  have hinj : ∀ p q, τ p = τ q → p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi) := by
    intro p q h
    obtain ⟨-, hw, hk⟩ := T.injective (Φ.injective h :
      T 0 (p.1, starRingEnd ℂ p.2) = T 0 (q.1, starRingEnd ℂ q.2))
    exact ⟨(starRingEnd ℂ).injective hw, hk⟩
  have hdet : ∀ p, (he.toBasisAt (mem_univ (τ p))).det
      (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) τ p (Manifold3.realComplexBasis i)) < 0 := fun p =>
    lt_of_eq_of_lt (det_mfderiv_comp_reflect p ((hτ₀ (R p)).mdifferentiableAt (by simp))
      (he.toBasisAt (mem_univ (τ₀ (R p))))) (neg_lt_zero.2 (hdet₀ (R p)))
  let γ : C(stdSimplex ℝ (Fin 2), M) := (Φ.toHomeomorph : C(Shrink.{0} M', M)).comp σ
  have hγ : ∀ s, γ s = τ (2 * Real.pi * s.1 1, 0) := fun s => by
    refine congrArg Φ (?_ : δ (Circle.loopSimplex s) = T 0 (R (2 * Real.pi * s.1 1, 0)))
    rw [hR, map_zero, T.core', Circle.loopSimplex_apply]
    rfl
  obtain ⟨u, hu⟩ := exists_isTuraevClass_of_tube o he ho hτ hper hd hinj hdet hγ
  exact ⟨_, he, u, hgN ▸ hu⟩

/-- **Every class modulo torsion is half the first Chern class of a spin-c structure.** -/
theorem exists_isHalfChernClass (o : Manifold.Orientation (𝓡∂ 3) M)
    (c : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) :
    ∃ S, IsHalfChernClass o S c := by
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨e, he, u, hu⟩ := exists_isTuraevClass o g
  have hrel : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u := by
    refine ⟨hu.2.2.2.1.continuous, hu.2.2.2.2.1, fun x hx => ?_⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  exact ⟨SmoothEulerStructure.mk u hrel, e, he, u, hrel, g, rfl, hu, rfl⟩

end SeibergWitten
