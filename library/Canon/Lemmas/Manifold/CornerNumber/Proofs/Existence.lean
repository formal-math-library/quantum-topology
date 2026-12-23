/-
Cobordisms with a tube exist.
-/
import Canon.Lemmas.Bordism.BallComplement
import Canon.Lemmas.Bordism.P1.SeamData
import Canon.Lemmas.FusionFieldTheory.Closed.SeamOrientation
import Canon.Lemmas.Links3.Proofs.Bordism.EndCobordism
import Canon.Lemmas.Manifold.CornerNumber.Proofs.Corners
import Canon.Lemmas.Manifold.CornerNumber.RayTube
import Canon.Lemmas.Manifold.Pontryagin.Proofs.FramingNumberUnique
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.LowFilling

/-!
# Cobordisms with a tube exist

A closed oriented three-manifold `M` bounds.  A ball in the collar, over a neighbourhood of the
point at infinity, is taken out of the bounding manifold, which leaves a cobordism from the
three-sphere to `M`.  In it a tube leads from the pole of the sphere down to the boundary.  So every
framing of the complement of a point, standard at infinity, has a Pontryagin number by a
four-manifold with corners, and this characterises its Pontryagin number.

## Main results

* `Manifold.exists_tubedCobordism`: existence.
* `Manifold.isAsymptoticFramingNumber_iff_isCornerFramingNumber`: the Pontryagin number of a framing
  standard at infinity is the relative number of a four-manifold with corners.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Orientation (𝓡 3) M}
  {e : EuclideanSpace ℝ (Fin 3) → M}

/-- **Cobordisms with a tube exist.** -/
theorem exists_tubedCobordism (he : IsEndParametrisation o e) {r : ℝ} (hr : 0 < r) :
    ∃ b, 0 < b ∧ b ≤ r ∧ Nonempty (TubedCobordism o e b) := by
  obtain ⟨φ, e₀, hφ, he₀, hφi, hei, hφr, hglue, ho⟩ := exists_translationChart
  have hend : IsEndParametrisation (sphereOrientation 3) e₀ :=
    let ⟨_, _, _, _, h, _⟩ := exists_filledTranslations hφ he₀ hφi hei hφr hglue ho
    h.1
  -- the rays of the sphere
  have hε : ContDiff ℝ ∞ fun w => (e₀ w : EuclideanSpace ℝ (Fin 4)) :=
    ((contMDiff_coe_sphere (n := 3)).comp he₀.contMDiff).contDiff
  have hF : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      (radial ∘ Prod.map id e₀) ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) :=
    IsLocalDiffeomorphAt.comp _ _
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0).prodMap (he₀ 0))
      (isLocalDiffeomorphAt_radial (show (-1 : ℝ) < 0 by norm_num))
  have hF' : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4) ∞
      (radial ∘ Prod.map id e₀) ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hF
  let G : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    hF'.mfderivToContinuousLinearEquiv (by simp)
  have hG : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (1 + q.1) • (e₀ q.2 : EuclideanSpace ℝ (Fin 4)))
      (G : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 4)) 0 := by
    have h1 := (hF'.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.hasFDerivAt
    exact h1
  obtain ⟨c, hc, hl1, b, hb, T, hTd, hTi, hT0, hT1, hTr⟩ :=
    exists_ray_tube hε (fun w => norm_eq_of_mem_sphere _) hG
  set l : EuclideanSpace ℝ (Fin 4) → ℝ × EuclideanSpace ℝ (Fin 3) := rayChart G c
  have hli : Injective l := injective_rayChart G hc
  have hlo := preservesAt_rayChart ((he₀ 0).contMDiffAt.mdifferentiableAt (by simp))
    (hend.2.2 0 (mem_ball_self one_pos)) hG hc
  -- a bordism bounded by the manifold
  let N : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  obtain ⟨W⟩ := FurtherTheorems.StableTheory.nonempty_bordism_empty (by norm_num) le_rfl N
  -- the chart of the collar around the point at infinity
  set ψ : ℝ × EuclideanSpace ℝ (Fin 3) → W.carrier :=
    fun q => W.outCollar (halfLineMk q.1, e q.2)
  have hψd : ∀ q : ℝ × EuclideanSpace ℝ (Fin 3), 0 < q.1 → ‖q.2‖ < 1 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ ψ q := fun q h0 h1 =>
    (BordismB.isLocalDiffeomorphAt_halfLineMk_prod (he.1 ⟨q.2, mem_ball_zero_iff.2 h1⟩) h0).comp _ _
      (W.isLocalDiffeomorph_outCollar _)
  have hψo : ∀ q : ℝ × EuclideanSpace ℝ (Fin 3), 0 < q.1 → ‖q.2‖ < 1 →
      (lineOrientation.prod (Orientation.euclidean 3)).PreservesAt W.orientation ψ q :=
    fun q h0 h1 => by
      have h2 : q.2 ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := mem_ball_zero_iff.2 h1
      have h3 := (hasMFDerivAt_halfLineMk h0).mdifferentiableAt
      have h4 : MDifferentiableAt (𝓡 3) (𝓡 3) e q.2 :=
        (he.1 ⟨q.2, h2⟩).contMDiffAt.mdifferentiableAt (by simp)
      exact Orientation.PreservesAt.comp (g := W.outCollar) (f := Prod.map halfLineMk e)
        (W.preserves_outCollar_neg _)
        (Orientation.PreservesAt.prodMap (FusionFieldTheory.preservesAt_halfLineMk h0)
          (he.2.2 q.2 h2) h3 h4) (W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable
            (by simp) _) (h3.prodMap h4)
  have hψi : InjOn ψ {q | 0 ≤ q.1 ∧ ‖q.2‖ < 1} := fun q hq q' hq' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (W.injective_outCollar h)
    refine Prod.ext ?_ (he.2.1 (mem_ball_zero_iff.2 hq.2) (mem_ball_zero_iff.2 hq'.2) h2)
    have := congrArg halfLineCoord h1
    rwa [halfLineCoord_mk_of_nonneg hq.1, halfLineCoord_mk_of_nonneg hq'.1] at this
  -- the ball in the collar
  have hls : ContMDiff (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ l :=
    (contDiff_rayChart G c).fst.contMDiff.prodMk (contDiff_rayChart G c).snd.contMDiff
  have hld : ∀ x, IsLocalDiffeomorphAt (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ l x := fun x => by
    obtain ⟨A, hA, -⟩ := hlo x
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (.of_forall fun y => hls y) ?_
    rw [← show ⇑A = _ from funext hA]
    exact A.bijective
  obtain ⟨V, j, -, hji, hjr, hjd, ⟨ε₁, hε₁, hj₁⟩, ε₂, hε₂, hj₂⟩ :=
    BordismB.exists_complement_ball (by norm_num) W (i := ψ ∘ l)
      (fun x hx => IsLocalDiffeomorphAt.comp _ _ (hld x) (hψd _ (hl1 x hx).1 (hl1 x hx).2))
      (fun x hx y hy h =>
        hli (hψi ⟨(hl1 x hx).1.le, (hl1 x hx).2⟩ ⟨(hl1 y hy).1.le, (hl1 y hy).2⟩ h))
      (fun x hx => Orientation.PreservesAt.comp (hψo _ (hl1 x hx).1 (hl1 x hx).2) (hlo x)
        ((hψd _ (hl1 x hx).1 (hl1 x hx).2).contMDiffAt.mdifferentiableAt (by simp))
        ((hld x).contMDiffAt.mdifferentiableAt (by simp)))
  obtain ⟨B, D, -, hBl, hBr⟩ := Published3.Links.exists_bounding_of_bordism V
  -- the tube runs from the sphere to the manifold in the complement of the ball
  have hreg : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) b,
      T q ∈ {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 ≤ q.1 ∧ ‖q.2‖ < 1} := fun q hq => by
    obtain ⟨h1, h2, -⟩ := hTr q.1 hq.1 q.2 hq.2
    refine ⟨(lt_or_ge q.1 1).elim (fun h => (h1 h).le) fun h => ?_, h2⟩
    rw [← Prod.mk.eta (p := q), hT1 q.1 (by linarith)]
    exact sub_nonneg.2 hq.1.2
  have hball : ∀ x : EuclideanSpace ℝ (Fin 4), ‖x‖ < 2 →
      l x ∈ {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 ≤ q.1 ∧ ‖q.2‖ < 1} := fun x hx =>
    ⟨(hl1 x (mem_ball_zero_iff.2 hx)).1.le, (hl1 x (mem_ball_zero_iff.2 hx)).2⟩
  have hmem : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) b,
      ψ (T q) ∈ range j := fun q hq => by
    rw [hjr]
    rintro ⟨x, hx, hxq⟩
    rw [mem_ball_zero_iff] at hx
    have h1 : l x = T q := hψi (hball x (by linarith)) (hreg q hq) hxq
    rcases hq.1.1.eq_or_lt with h | h
    · rw [← Prod.mk.eta (p := q), ← h, hT0 0 (by norm_num)] at h1
      rw [hli h1, add_zero, one_smul, norm_eq_of_mem_sphere] at hx
      exact lt_irrefl _ hx
    · exact absurd ((hTr q.1 hq.1 q.2 hq.2).2.2 h x h1) (by linarith)
  have : Nonempty V.carrier := ⟨V.inCollar (halfLineMk 0, e₀ 0)⟩
  have hinv : ∀ u, invFun j (j u) = u := leftInverse_invFun hji
  have hjinv : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) b,
      j (invFun j (ψ (T q))) = ψ (T q) := fun q hq => invFun_eq (hmem q hq)
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 3)) (min b r) ⊆ ball 0 b :=
    ball_subset_ball (min_le_left _ _)
  refine ⟨min b r, lt_min hb hr, min_le_right _ _, ⟨{
    space := φ
    infinity := e₀
    isEndParametrisation := hend
    isLocalDiffeomorph_space := hφ
    injective_space := hφi
    range_space := hφr
    space_inversion := fun w hw _ => hglue w hw
    cobordism := B
    tube := fun q => D (invFun j (ψ (T q)))
    isLocalDiffeomorphOn_tube := ?_
    injOn_tube := ?_
    tube_ends := ?_ }⟩⟩
  · rintro ⟨q, hq0, hqb⟩
    have hq : q ∈ Icc (0 : ℝ) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) b :=
      ⟨Ioo_subset_Icc_self hq0, hsub hqb⟩
    have h1 := hTr q.1 hq.1 q.2 hq.2
    have hv : invFun j (ψ (T q)) ∉ V.inCollar '' {p | p.1.1 0 = 0} := by
      rintro ⟨p, hp, hpq⟩
      have h2 := hj₁ p (hp.trans_lt hε₁)
      rw [hpq, hjinv q hq] at h2
      have h3 : ‖radial (p.1.1 0, p.2)‖ = 1 := by
        rw [norm_radial (by rw [show p.1.1 0 = 0 from hp]; norm_num), show p.1.1 0 = 0 from hp,
          add_zero]
      have h4 := hψi (hreg q hq) (hball _ (by rw [h3]; norm_num)) h2
      exact absurd (h1.2.2 hq0.1 _ h4.symm) (by rw [h3]; exact lt_irrefl _)
    have hd := hjd _ hv
    have h2 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (invFun j) (ψ (T q)) := by
      have h3 := hd.localInverse_isLocalDiffeomorphAt
      rw [hjinv q hq] at h3
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq h3 ?_
      have h4 := hd.localInverse_eventuallyEq_right
      rw [hjinv q hq] at h4
      filter_upwards [h4] with y hy
      have hy' : j (hd.localInverse y) = y := hy
      exact (hinv _).symm.trans (congrArg (invFun j) hy')
    have h3 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ T q := by
      have := hTd q hq
      rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
    exact ((h3.comp _ _ (hψd _ (h1.1 hq0.2) h1.2.1)).comp _ _ h2).comp _ _ (D.isLocalDiffeomorph _)
  · intro q hq q' hq' h
    have h1 : q ∈ Icc (0 : ℝ) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) b := ⟨hq.1, hsub hq.2⟩
    have h2 : q' ∈ Icc (0 : ℝ) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) b := ⟨hq'.1, hsub hq'.2⟩
    refine hTi h1 h2 (hψi (hreg q h1) (hreg q' h2) ?_)
    rw [← hjinv q h1, ← hjinv q' h2, D.injective h]
  · refine ⟨min (1 / 3) (min ε₁ ε₂), by positivity, fun t ht w hw => ?_⟩
    have ht3 : t < 1 / 3 := ht.2.trans_le (min_le_left _ _)
    have hco : (halfLineMk t).1 0 = t := halfLineCoord_mk_of_nonneg ht.1
    constructor
    · refine Eq.trans ?_ (hBl (halfLineMk t) (e₀ w)).symm
      have h1 := hj₁ (halfLineMk t, e₀ w) (by
        show (halfLineMk t).1 0 < ε₁
        rw [hco]
        exact ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      refine congrArg D ((congrArg (invFun j) (Eq.trans ?_ h1.symm)).trans (hinv _))
      rw [hT0 t ht3.le w]
      show ψ (l ((1 + t) • _)) = ψ (l ((1 + (halfLineMk t).1 0) • _))
      rw [hco]
    · refine Eq.trans ?_ (hBr (halfLineMk t) (e w)).symm
      have h1 := hj₂ (halfLineMk t, e w) (by
        show (halfLineMk t).1 0 < ε₂
        rw [hco]
        exact ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      refine congrArg D ((congrArg (invFun j) (Eq.trans ?_ h1.symm)).trans (hinv _))
      rw [hT1 (1 - t) (by linarith) w, sub_sub_cancel]

variable {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {r p : ℝ}

/-- **The Pontryagin number of a framing standard at infinity** is the relative Pontryagin number of
a four-manifold with corners, less three times the signature. -/
theorem isAsymptoticFramingNumber_iff_isCornerFramingNumber :
    IsAsymptoticFramingNumber o e r τ p ↔
      IsStandardAtInfinity o e r τ ∧ IsCornerFramingNumber o e r τ p := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => h.2.isAsymptoticFramingNumber h.1⟩
  have : Nonempty M := ⟨e 0⟩
  obtain ⟨b, hb, hbr, ⟨W⟩⟩ := exists_tubedCobordism h.1.1 h.1.2.1
  obtain ⟨q, hq⟩ := W.exists_isCornerFramingNumber hb hbr h.1
  rwa [h.unique (hq.isAsymptoticFramingNumber h.1)]

end Manifold

end
