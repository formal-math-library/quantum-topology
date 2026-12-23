/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.TangentBundleLift
import Canon.Lemmas.Skein.Cut.Heights
import Canon.Lemmas.Skein.SLnCut.Lifts

/-!
# Drawings cut along the arc and their lifts

A drawing of a web cut along a set `A` has its circles off `A` and its edges divided at `A`: at
each point over `A` two pieces end, one from each side, with upward vertical framing and
directions that continue one another.  A family of such drawings lifts through a cut map to a
family of webs of the cut surface, whose oriented framed points are the preimage.  So a web with
such a drawing has a lift, and two webs joined by such a family have equal sums over lifts.

## Main statements

* `Skein.IsCutMap.exists_lift_of_isCutDrawing`: the lift of a family.
* `Skein.IsCutMap.lifts_nonempty_of_isCutDrawing`: a cut drawing gives a lift.
* `Skein.IsCutMap.finsum_lifts_eq_of_isCutDrawing`: constancy of the sums along a family.
-/

open scoped Manifold ContDiff Topology
open Set Filter

universe u

noncomputable section

namespace Skein

section Def

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {nC nE : ℕ}

/-- The circles `c` and pieces `e` draw an `n`-web cut along `A`: they are as for a web, circles
and the inner times of pieces avoid `A`, an end over `A` has upward vertical framing and exactly
one partner at its point, on the other side of `A` and with the same direction, ends over one
component of `A` at one height are at one point, and the other interior ends are vertices. -/
structure IsCutDrawing (A : Set S) (n : ℕ)
    (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop where
  circle : ∀ i, IsFramedCurve (c i) univ ∧ (∀ t, c i (t + 1) = c i t) ∧
    ∀ t, (c i t).proj.1 ∈ I.interior S ∧ (c i t).proj.1 ∉ A
  edge : ∀ j, IsFramedCurve (e j) (Icc 0 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, (e j t).proj.1 ∈ I.interior S ∧ (e j t).proj.1 ∉ A
  circle_inj : ∀ i i' t t', (c i t).proj = (c i' t').proj → i = i' ∧ ∃ k : ℤ, t' = t + k
  circle_edge : ∀ i j t, ∀ t' ∈ Icc (0 : ℝ) 1, (c i t).proj ≠ (e j t').proj
  edge_inj : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    (e j t).proj = (e j' t').proj →
      (j = j' ∧ t = t') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) ∧
        (e j t).proj.1 ∈ I.interior S)
  vertical : ∀ x, (endFrame e x).proj.1 ∈ I.boundary S ∨ (endFrame e x).proj.1 ∈ A →
    ∃ r : ℝ, 0 < r ∧ endFraming e x = (0, r)
  heights_boundary : ∀ x y, (endFrame e x).proj.1 ∈ I.boundary S →
    (endFrame e y).proj.1 ∈ I.boundary S →
    connectedComponentIn (I.boundary S) (endFrame e x).proj.1 =
      connectedComponentIn (I.boundary S) (endFrame e y).proj.1 →
    (endFrame e x).proj.2 = (endFrame e y).proj.2 → x = y
  heights_cut : ∀ x y, (endFrame e x).proj.1 ∈ A → (endFrame e y).proj.1 ∈ A →
    connectedComponentIn A (endFrame e x).proj.1 = connectedComponentIn A (endFrame e y).proj.1 →
    (endFrame e x).proj.2 = (endFrame e y).proj.2 → (endFrame e x).proj = (endFrame e y).proj
  vertex : ∀ x, (endFrame e x).proj.1 ∈ I.interior S → (endFrame e x).proj.1 ∉ A →
    {y | (endFrame e y).proj = (endFrame e x).proj}.ncard = n ∧
    ∀ y, (endFrame e y).proj = (endFrame e x).proj →
      y.2 = x.2 ∧ endFrame e y = endFrame e x ∧
        (y = x ∨ ∀ a r : ℝ, 0 < a →
          endVelocity e y ≠ a • endVelocity e x + r • endFraming e x)
  partner : ∀ x, (endFrame e x).proj.1 ∈ A → ∃ y, y ≠ x ∧
    (∀ z, (endFrame e z).proj = (endFrame e x).proj ↔ z = x ∨ z = y) ∧
    (∃ a : ℝ, 0 < a ∧ endVelocity e y = a • endVelocity e x) ∧
    ∃ U ∈ 𝓝 (endFrame e x).proj.1, ∃ φ : S → ℝ, ContinuousOn φ U ∧
      A ∩ U = {z ∈ U | φ z = 0} ∧
      ((∀ᶠ t in 𝓝[Ioo 0 1] endTime x.2, 0 < φ (e x.1 t).proj.1) ∧
          (∀ᶠ t in 𝓝[Ioo 0 1] endTime y.2, φ (e y.1 t).proj.1 < 0) ∨
        (∀ᶠ t in 𝓝[Ioo 0 1] endTime x.2, φ (e x.1 t).proj.1 < 0) ∧
          ∀ᶠ t in 𝓝[Ioo 0 1] endTime y.2, 0 < φ (e y.1 t).proj.1)

end Def

/-- An end time lies in `[0, 1]`. -/
theorem endTime_mem_Icc (b : Bool) : endTime b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endTime]

namespace IsCutMap

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {pr : S₀ → S} {A : Set S} {n nC nE : ℕ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Continuous lifts of two curves that reach one point over `A` from its two sides end at
different points. -/
theorem lift_ne_of_sides (hj : IsCutMap pr A) {g g' : ℝ → S₀} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (hg : ContinuousOn g (Icc 0 1)) (hg' : ContinuousOn g' (Icc 0 1))
    (hgi : ∀ r ∈ Ioo (0 : ℝ) 1, g r ∉ (𝓡∂ 2).boundary S₀)
    (hgi' : ∀ r ∈ Ioo (0 : ℝ) 1, g' r ∉ (𝓡∂ 2).boundary S₀)
    {U : Set S} (hU : U ∈ 𝓝 (pr (g t))) {φ : S → ℝ} (hφ : ContinuousOn φ U)
    (hAU : A ∩ U = {z ∈ U | φ z = 0})
    (hs : (∀ᶠ r in 𝓝[Ioo 0 1] t, 0 < φ (pr (g r))) ∧
        (∀ᶠ r in 𝓝[Ioo 0 1] t', φ (pr (g' r)) < 0) ∨
      (∀ᶠ r in 𝓝[Ioo 0 1] t, φ (pr (g r)) < 0) ∧
        ∀ᶠ r in 𝓝[Ioo 0 1] t', 0 < φ (pr (g' r))) :
    g t ≠ g' t' := by
  intro he
  obtain ⟨V, hV, hVs⟩ := hj.exists_nhds_forall_not_pos_neg (g t) hU hφ hAU
  have hnb : ∀ r ∈ Icc (0 : ℝ) 1, (𝓝[Ioo (0 : ℝ) 1] r).NeBot := fun r hr =>
    mem_closure_iff_nhdsWithin_neBot.1 (by rwa [closure_Ioo zero_ne_one])
  have := hnb t ht
  have := hnb t' ht'
  have h1 : ∀ᶠ r in 𝓝[Ioo 0 1] t, g r ∈ V ∧ g r ∉ (𝓡∂ 2).boundary S₀ := by
    filter_upwards [((hg t ht).mono Ioo_subset_Icc_self).eventually_mem hV, self_mem_nhdsWithin]
      with r hr hr'
    exact ⟨hr, hgi r hr'⟩
  have h2 : ∀ᶠ r in 𝓝[Ioo 0 1] t', g' r ∈ V ∧ g' r ∉ (𝓡∂ 2).boundary S₀ := by
    filter_upwards [((hg' t' ht').mono Ioo_subset_Icc_self).eventually_mem (he ▸ hV),
      self_mem_nhdsWithin] with r hr hr'
    exact ⟨hr, hgi' r hr'⟩
  rcases hs with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · obtain ⟨r, hrp, hrV, hrb⟩ := (hp.and h1).exists
    obtain ⟨r', hrn, hrV', hrb'⟩ := (hn.and h2).exists
    exact hVs _ hrV _ hrV' hrb hrb' hrp hrn
  · obtain ⟨r, hrn, hrV, hrb⟩ := (hn.and h1).exists
    obtain ⟨r', hrp, hrV', hrb'⟩ := (hp.and h2).exists
    exact hVs _ hrV' _ hrV hrb' hrb hrp hrn

omit [IsManifold (𝓡∂ 2) ∞ S₀] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The differential of the thickened cut map keeps vertical vectors. -/
theorem mfderiv_prodMap_vertical (hj : IsCutMap pr A) (p : S₀ × ℝ) (r : ℝ) :
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ)) p
        ((0, r) : EuclideanSpace ℝ (Fin 2) × ℝ)) (0, r) := by
  rw [mfderiv_prodMap (hj.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
  exact Prod.ext (map_zero (mfderiv (𝓡∂ 2) (𝓡∂ 2) pr p.1)) rfl

/-- A family of framed curves over continuous lifts of its base curves lifts to a smooth family of
framed curves. -/
theorem exists_framedLift (hj : IsCutMap pr A)
    {F : ℝ × ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {K : Set (ℝ × ℝ)}
    (hFs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p => (F p).proj) K)
    (hFc : ContinuousOn F K) {g : ℝ × ℝ → S₀} (hg : ContinuousOn g K)
    (hgF : ∀ p ∈ K, pr (g p) = (F p).proj.1) :
    ∃ G : ℝ × ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ),
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p => (G p).proj) K ∧
      ContinuousOn G K ∧ (∀ p, (G p).proj = (g p, (F p).proj.2)) ∧
      ∀ p ∈ K, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map pr (id : ℝ → ℝ)) (G p) = F p := by
  have hv : ∀ p, ∃ v : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (g p, (F p).proj.2),
      @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
          (g p, (F p).proj.2) v) (F p).2 := fun p =>
    (hj.bijective_mfderiv_prodMap _).2 _
  choose v hv using hv
  set G : ℝ × ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ) :=
    fun p => ⟨(g p, (F p).proj.2), v p⟩ with hG
  have hGs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p => (G p).proj) K :=
    (contMDiffOn_of_comp hj.contMDiff hj.injective_mfderiv hg
      (((contMDiffOn_prod_iff _).1 hFs).1.congr hgF)).prodMk ((contMDiffOn_prod_iff _).1 hFs).2
  have hGF : ∀ p ∈ K, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) (G p) = F p := fun p hp =>
    tangentBundle_ext (Prod.ext (hgF p hp) rfl) (hv p)
  refine ⟨G, hGs, fun p hp => ?_, fun p => rfl, hGF⟩
  refine Manifold.continuousWithinAt_of_tangentMap hj.contMDiff_prodMap
    hj.bijective_mfderiv_prodMap (fun q hq => hGF q ?_) (hGs.continuousOn p hp) (hFc p hp)
  exact (insert_eq_of_mem hp) ▸ hq

/-- The lifted framed curve at one time of a family: its regularity, its velocity, and the
oriented framed points at each time. -/
theorem isFramedCurve_of_tangentMap (hj : IsCutMap pr A)
    {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {G : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s)
    (hGs : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun t => (G t).proj) s)
    (hGc : ContinuousOn G s)
    (hGF : ∀ t ∈ s, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map pr (id : ℝ → ℝ)) (G t) = F t)
    (hF : IsFramedCurve F s) :
    IsFramedCurve G s ∧ ∀ t ∈ s, @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity F s t)
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
        (G t).proj (curveVelocity G s t)) := by
  have hv : ∀ t ∈ s, @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity F s t)
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
        (G t).proj (curveVelocity G s t)) := fun t ht =>
    curveVelocity_comp_map (fun p => hj.contMDiff_prodMap.mdifferentiableAt (by simp)) (hs t ht)
      ht ((hGs t ht).mdifferentiableWithinAt (by simp))
      fun r hr => by rw [← hGF r hr]; rfl
  refine ⟨⟨hGs, hGc, fun t ht => ?_⟩, hv⟩
  set L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ)) (G t).proj
    with hL
  set v : EuclideanSpace ℝ (Fin 2) × ℝ := curveVelocity G s t
  set w : EuclideanSpace ℝ (Fin 2) × ℝ := (G t).2
  have h1 : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (L w) (F t).2 := by rw [← hGF t ht]; rfl
  have h2 : LinearIndependent ℝ ![L v, L w] := by
    have h := hF.2.2 t ht
    rwa [h1,
      show @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (L v) (curveVelocity F s t) from (hv t ht).symm]
  refine LinearIndependent.of_comp L.toLinearMap ?_
  convert h2 using 1
  funext i
  fin_cases i <;> rfl

/-- **The lift of a family of cut drawings.**  A smooth family of cut drawings lifts to a smooth
family of parametrised webs of the cut surface, carried to the drawings by the differential of
the cut map, with the preimages as oriented framed points and vertices, and with ends over the
ends. -/
theorem exists_lift_of_isCutDrawing [T2Space S₀] (hj : IsCutMap pr A)
    {c : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (c p.1 i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => c p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1))
    (hD : ∀ u, IsCutDrawing A n (c u) (e u)) :
    ∃ (c₀ : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ))
      (e₀ : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (c₀ p.1 i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => c₀ p.1 i p.2) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × ℝ => (e₀ p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
        ContinuousOn (fun p : ℝ × ℝ => e₀ p.1 j p.2) (univ ×ˢ Icc 0 1)) ∧
      (∀ u, (∀ i t, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (Prod.map pr (id : ℝ → ℝ)) (c₀ u i t) = c u i t) ∧
        ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (Prod.map pr (id : ℝ → ℝ)) (e₀ u j t) = e u j t) ∧
      ∀ u, IsWebParam n (c₀ u) (e₀ u) ∧
        webFrames (c₀ u) (e₀ u) =
          tangentPairMap (Prod.map pr (id : ℝ → ℝ)) ⁻¹' webFrames (c u) (e u) ∧
        webVertices (e₀ u) =
          Prod.map pr id ⁻¹' {p ∈ webVertices (e u) | p.1 ∉ A} ∧
        ∀ x, Prod.map pr id (endFrame (e₀ u) x).proj = (endFrame (e u) x).proj := by
  classical
  obtain ⟨γ, hγ, hγj⟩ := hj.exists_leftInverse
  have hprγ : ∀ y, y ∉ A → pr (γ y) = y := fun y hy => by
    obtain ⟨x, rfl⟩ := hj.surjective y
    rw [hγj x hy]
  -- the circles
  have hcir : ∀ i, ∃ G : ℝ × ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ),
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p => (G p).proj) univ ∧
      ContinuousOn G univ ∧
      ∀ p, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map pr (id : ℝ → ℝ)) (G p) = c p.1 i p.2 := by
    intro i
    have hg : ContinuousOn (fun p : ℝ × ℝ => γ (c p.1 i p.2).proj.1) univ :=
      hγ.continuousOn.comp (continuous_fst.comp (hc i).1.continuous).continuousOn
        fun p _ => (((hD p.1).circle i).2.2 p.2).2
    obtain ⟨G, h1, h2, -, h4⟩ := hj.exists_framedLift (F := fun p : ℝ × ℝ => c p.1 i p.2)
      (hc i).1.contMDiffOn (hc i).2.continuousOn hg
      fun p _ => hprγ _ (((hD p.1).circle i).2.2 p.2).2
    exact ⟨G, h1, h2, fun p => h4 p (mem_univ p)⟩
  choose Gc hGcs hGcc hGcF using hcir
  -- the pieces
  have hpie : ∀ j, ∃ G : ℝ × ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ),
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p => (G p).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn G (univ ×ˢ Icc 0 1) ∧
      ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
        tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (Prod.map pr (id : ℝ → ℝ)) (G p) = e p.1 j p.2 := by
    intro j
    obtain ⟨g, hg, hgF⟩ := exists_continuousOn_lift_of_convex hj.isClosedMap hj.surjective
      hj.finite_preimage (R₀ := (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1)
      (convex_univ.prod (convex_Ioo (0 : ℝ) 1)) (prod_mono subset_rfl Ioo_subset_Icc_self)
      (by rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)])
      (β := fun p : ℝ × ℝ => (e p.1 j p.2).proj.1) (he j).1.continuousOn.fst
      (fun p hp x x' hx hx' => hj.eq_of_notMem_wall (hx.trans hx'.symm)
        (by rw [hx]; exact (((hD p.1).edge j).2 p.2 hp.2).2))
    obtain ⟨G, h1, h2, -, h4⟩ :=
      hj.exists_framedLift (F := fun p : ℝ × ℝ => e p.1 j p.2) (he j).1 (he j).2 hg hgF
    exact ⟨G, h1, h2, h4⟩
  choose Ge hGes hGec hGeF using hpie
  refine ⟨fun u i t => Gc i (u, t), fun u j t => Ge j (u, t),
    fun i => ⟨contMDiffOn_univ.1 (hGcs i), continuousOn_univ.1 (hGcc i)⟩,
    fun j => ⟨hGes j, hGec j⟩, fun u => ⟨fun i t => hGcF i (u, t),
      fun j t ht => hGeF j (u, t) ⟨mem_univ _, ht⟩⟩, fun u => ?_⟩
  have hD := hD u
  set c₀ : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ) := fun i t => Gc i (u, t)
  set e₀ : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ) := fun j t => Ge j (u, t)
  have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, ((u, t) : ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    fun t ht => ⟨mem_univ _, ht⟩
  have hin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => ((u, t) : ℝ × ℝ) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hcF : ∀ i, ∀ t ∈ (univ : Set ℝ), tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) (c₀ i t) = c u i t := fun i t _ => hGcF i (u, t)
  have heF : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) (e₀ j t) = e u j t := fun j t ht => hGeF j (u, t) (hmaps t ht)
  have hCp : ∀ i t, Prod.map pr id (c₀ i t).proj = (c u i t).proj := fun i t => by
    rw [← hcF i t (mem_univ t)]; rfl
  have hEp : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Prod.map pr id (e₀ j t).proj = (e u j t).proj :=
    fun j t ht => by rw [← heF j t ht]; rfl
  have hC1 : ∀ i t, pr (c₀ i t).proj.1 = (c u i t).proj.1 := fun i t =>
    congrArg Prod.fst (hCp i t)
  have hE1 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, pr (e₀ j t).proj.1 = (e u j t).proj.1 := fun j t ht =>
    congrArg Prod.fst (hEp j t ht)
  have hE2 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e₀ j t).proj.2 = (e u j t).proj.2 := fun j t ht =>
    congrArg (fun z : S × ℝ => z.2) (hEp j t ht)
  have hend : ∀ x, Prod.map pr id (endFrame e₀ x).proj = (endFrame (e u) x).proj := fun x =>
    hEp x.1 _ (endTime_mem_Icc x.2)
  have hend1 : ∀ x, pr (endFrame e₀ x).proj.1 = (endFrame (e u) x).proj.1 := fun x =>
    congrArg Prod.fst (hend x)
  have hfc := fun i => hj.isFramedCurve_of_tangentMap (F := c u i) (G := c₀ i) uniqueDiffOn_univ
    ((hGcs i).comp hin.contMDiffOn fun t _ => mem_univ _)
    ((hGcc i).comp (by fun_prop) fun t _ => mem_univ _) (hcF i) (hD.circle i).1
  have hfe := fun j => hj.isFramedCurve_of_tangentMap (F := e u j) (G := e₀ j)
    uniqueDiffOn_Icc_zero_one ((hGes j).comp hin.contMDiffOn hmaps)
    ((hGec j).comp (by fun_prop) hmaps) (heF j) (hD.edge j).1
  have hint : ∀ z : S₀, pr z ∈ (𝓡∂ 2).interior S → pr z ∉ A → z ∈ (𝓡∂ 2).interior S₀ := by
    intro z hz hzA
    refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint z).resolve_right fun hb => ?_
    rcases (hj.mem_boundary_iff z).1 hb with h | h
    · exact Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) hz h
    · exact hzA h
  have hint' : ∀ z : S₀, z ∈ (𝓡∂ 2).interior S₀ → pr z ∈ (𝓡∂ 2).interior S ∧ pr z ∉ A := by
    intro z hz
    have hnb : z ∉ (𝓡∂ 2).boundary S₀ :=
      Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S₀)) hz
    rw [hj.mem_boundary_iff, not_or] at hnb
    exact ⟨((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right hnb.1, hnb.2⟩
  -- two lifted ends at one point are one end, over `A`
  have hne : ∀ x y, (endFrame (e u) x).proj.1 ∈ A →
      (endFrame e₀ x).proj = (endFrame e₀ y).proj → x = y := by
    intro x y hxA hxy
    have hxy' : (endFrame (e u) y).proj = (endFrame (e u) x).proj := by
      rw [← hend, ← hend, hxy]
    obtain ⟨z, hzx, hz, -, U, hU, φ, hφ, hAU, hs⟩ := hD.partner x hxA
    rcases (hz y).1 hxy' with rfl | rfl
    · rfl
    · exfalso
      have hgi : ∀ j, ∀ r ∈ Ioo (0 : ℝ) 1, (e₀ j r).proj.1 ∉ (𝓡∂ 2).boundary S₀ := by
        intro j r hr hb
        obtain ⟨hi, hA'⟩ := (hD.edge j).2 r hr
        rw [← hE1 j r (Ioo_subset_Icc_self hr)] at hi hA'
        exact Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S₀)) (hint _ hi hA') hb
      have hcont : ∀ j, ContinuousOn (fun r => (e₀ j r).proj.1) (Icc 0 1) := fun j =>
        (hfe j).1.1.continuousOn.fst
      refine hj.lift_ne_of_sides (endTime_mem_Icc x.2) (endTime_mem_Icc y.2) (hcont x.1)
        (hcont y.1) (hgi x.1) (hgi y.1) (U := U) ?_ hφ hAU ?_ (congrArg Prod.fst hxy)
      · rw [hE1 x.1 _ (endTime_mem_Icc x.2)]
        exact hU
      · have key : ∀ (j : Fin nE) (b : Bool) (P : ℝ → Prop),
            (∀ᶠ r in 𝓝[Ioo 0 1] endTime b, P (φ (e u j r).proj.1)) →
              ∀ᶠ r in 𝓝[Ioo 0 1] endTime b, P (φ (pr (e₀ j r).proj.1)) := by
          intro j b P hP
          filter_upwards [hP, self_mem_nhdsWithin] with r h1 h2
          rwa [hE1 j r (Ioo_subset_Icc_self h2)]
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨key _ _ (fun s => 0 < s) h1, key _ _ (fun s => s < 0) h2⟩
        · exact Or.inr ⟨key _ _ (fun s => s < 0) h1, key _ _ (fun s => 0 < s) h2⟩
  have hvel : ∀ x, @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (endVelocity (e u) x)
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
        (endFrame e₀ x).proj (endVelocity e₀ x)) := fun x =>
    (hfe x.1).2 _ (endTime_mem_Icc x.2)
  have hfr : ∀ x, @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (endFraming (e u) x)
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
        (endFrame e₀ x).proj (endFraming e₀ x)) := fun x => by
    show @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (endFrame (e u) x).2 _
    rw [show endFrame (e u) x = tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) (endFrame e₀ x) from (heF x.1 _ (endTime_mem_Icc x.2)).symm]
    rfl
  have hparam : IsWebParam n c₀ e₀ := by
    refine ⟨fun i => ⟨(hfc i).1, fun t => ?_, fun t => ?_⟩, fun j => ⟨(hfe j).1, fun t ht => ?_⟩,
      fun i i' t t' h => ?_, fun i j t t' ht' h => ?_, fun j j' t ht t' ht' h => ?_,
      fun x hx => ?_, fun x y hx hy hxy ht => ?_, fun x hx => ?_⟩
    · have hA' := ((hD.circle i).2.2 (t + 1)).2
      rw [← hC1] at hA'
      have hp : (c₀ i (t + 1)).proj = (c₀ i t).proj := by
        have h := (hCp i (t + 1)).trans
          ((congrArg Bundle.TotalSpace.proj ((hD.circle i).2.1 t)).trans
          (hCp i t).symm)
        exact Prod.ext (hj.eq_of_notMem_wall (congrArg Prod.fst h) hA')
          (congrArg (fun z : S × ℝ => z.2) h)
      have h2 := (hcF i (t + 1) (mem_univ _)).trans (((hD.circle i).2.1 t).trans
        (hcF i t (mem_univ _)).symm)
      generalize c₀ i (t + 1) = P, c₀ i t = Q at hp h2
      obtain ⟨p, v⟩ := P
      obtain ⟨q, w⟩ := Q
      obtain rfl : p = q := hp
      exact congrArg (Bundle.TotalSpace.mk p)
        ((hj.bijective_mfderiv_prodMap p).1 (eq_of_heq (Bundle.TotalSpace.mk.inj h2).2))
    · obtain ⟨h1, h2⟩ := (hD.circle i).2.2 t
      rw [← hC1] at h1 h2
      exact hint _ h1 h2
    · obtain ⟨h1, h2⟩ := (hD.edge j).2 t ht
      rw [← hE1 j t (Ioo_subset_Icc_self ht)] at h1 h2
      exact hint _ h1 h2
    · exact hD.circle_inj i i' t t' (by rw [← hCp, ← hCp, h])
    · exact hD.circle_edge i j t t' ht' (by rw [← hCp, ← hEp j t' ht', h])
    · rcases hD.edge_inj j j' t ht t' ht' (by rw [← hEp j t ht, ← hEp j' t' ht', h]) with
        h' | ⟨h0, h0', hi⟩
      · exact Or.inl h'
      · by_cases hA' : (e u j t).proj.1 ∈ A
        · obtain ⟨b, rfl⟩ : ∃ b, endTime b = t :=
            h0.elim (fun h => ⟨false, h.symm⟩) fun h => ⟨true, h.symm⟩
          obtain ⟨b', rfl⟩ : ∃ b, endTime b = t' :=
            h0'.elim (fun h => ⟨false, h.symm⟩) fun h => ⟨true, h.symm⟩
          have := hne (j, b) (j', b') hA' h
          exact Or.inl ⟨congrArg Prod.fst this, congrArg (fun z => endTime z.2) this⟩
        · refine Or.inr ⟨h0, h0', ?_⟩
          rw [← hE1 j t ht] at hi hA'
          exact hint _ hi hA'
    · obtain ⟨r, hr, hrx⟩ := hD.vertical x (by rw [← hend1]; exact (hj.mem_boundary_iff _).1 hx)
      exact ⟨r, hr, (hj.bijective_mfderiv_prodMap _).1
        (((hfr x).symm.trans hrx).trans (hj.mfderiv_prodMap_vertical _ r).symm)⟩
    · have hx' := (hj.mem_boundary_iff _).1 hx
      have hyc : (endFrame e₀ y).proj.1 ∈
          connectedComponentIn ((𝓡∂ 2).boundary S₀) (endFrame e₀ x).proj.1 := by
        rw [hxy]; exact mem_connectedComponentIn hy
      have hxc : (endFrame e₀ x).proj.1 ∈
          connectedComponentIn ((𝓡∂ 2).boundary S₀) (endFrame e₀ x).proj.1 :=
        mem_connectedComponentIn hx
      have hpre : IsPreconnected
          (pr '' connectedComponentIn ((𝓡∂ 2).boundary S₀) (endFrame e₀ x).proj.1) :=
        isPreconnected_connectedComponentIn.image pr hj.continuous.continuousOn
      have hh : (endFrame (e u) x).proj.2 = (endFrame (e u) y).proj.2 := by
        rw [← hend, ← hend]; exact ht
      rcases hj.image_connectedComponentIn_boundary hx with hsub | hsub
      · have hxA : (endFrame (e u) x).proj.1 ∈ A := by
          rw [← hend1]; exact hsub (mem_image_of_mem pr hxc)
        have hyA : (endFrame (e u) y).proj.1 ∈ A := by
          rw [← hend1]; exact hsub (mem_image_of_mem pr hyc)
        have hcomp : connectedComponentIn A (endFrame (e u) x).proj.1 =
            connectedComponentIn A (endFrame (e u) y).proj.1 := by
          rw [← hend1, ← hend1]
          exact connectedComponentIn_eq (hpre.subset_connectedComponentIn (mem_image_of_mem pr hxc)
            hsub (mem_image_of_mem pr hyc))
        have hpeq := hD.heights_cut x y hxA hyA hcomp hh
        refine hne x y hxA (Prod.ext ?_ ?_)
        · exact hj.eq_of_mem_component _ _ (by rw [hend1, hend1, hpeq]) hyc
        · exact ht
      · have hxB : (endFrame (e u) x).proj.1 ∈ (𝓡∂ 2).boundary S := by
          rw [← hend1]; exact connectedComponentIn_subset _ _ (hsub (mem_image_of_mem pr hxc))
        have hyB : (endFrame (e u) y).proj.1 ∈ (𝓡∂ 2).boundary S := by
          rw [← hend1]; exact connectedComponentIn_subset _ _ (hsub (mem_image_of_mem pr hyc))
        refine hD.heights_boundary x y hxB hyB ?_ hh
        rw [← hend1, ← hend1]
        exact connectedComponentIn_eq (hsub (mem_image_of_mem pr hyc))
    · obtain ⟨hi, hA'⟩ := hint' _ hx
      rw [hend1] at hi hA'
      obtain ⟨hcard, hv⟩ := hD.vertex x hi hA'
      have heq : ∀ y, (endFrame e₀ y).proj = (endFrame e₀ x).proj ↔
          (endFrame (e u) y).proj = (endFrame (e u) x).proj := by
        refine fun y => ⟨fun h => by rw [← hend, ← hend, h], fun h => ?_⟩
        rw [← hend, ← hend] at h
        refine Prod.ext (hj.eq_of_notMem_wall (congrArg Prod.fst h) ?_)
          (congrArg (fun z : S × ℝ => z.2) h)
        rw [show pr (endFrame e₀ y).proj.1 = (Prod.map pr id (endFrame e₀ y).proj).1 from rfl, h,
          hend]
        exact hA'
      refine ⟨by simp only [heq]; exact hcard, fun y hy => ?_⟩
      obtain ⟨hb, hfy, hvel'⟩ := hv y ((heq y).1 hy)
      have hvel₀ := hvel x
      have hvel₁ := hvel y
      have hfr₀ := hfr x
      have hfr₁ := hfr y
      rw [hy] at hvel₁ hfr₁
      set L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
          (endFrame e₀ x).proj
      have hLi : Function.Injective L := (hj.bijective_mfderiv_prodMap _).1
      have v₀ : endVelocity (e u) x = L (endVelocity e₀ x) := hvel₀
      have v₁ : endVelocity (e u) y = L (endVelocity e₀ y) := hvel₁
      have f₀ : endFraming (e u) x = L (endFraming e₀ x) := hfr₀
      have f₁ : endFraming (e u) y = L (endFraming e₀ y) := hfr₁
      have hfy' : endFrame e₀ y = endFrame e₀ x := by
        refine tangentBundle_ext hy ?_
        have h2 : endFraming (e u) y = endFraming (e u) x :=
          congrArg (fun z => (z.2 : EuclideanSpace ℝ (Fin 2) × ℝ)) hfy
        rw [f₁, f₀] at h2
        exact hLi h2
      refine ⟨hb, hfy', hvel'.imp_right fun h a r ha hcon => h a r ha ?_⟩
      rw [v₁, v₀, f₀, hcon, map_add, map_smul, map_smul]
  refine ⟨hparam, Set.ext fun z => ?_, Set.ext fun p => ?_, hend⟩
  · constructor
    · rintro (hz | hz)
      · obtain ⟨i, t, ht, a, b, d, ha, hb, rfl⟩ := mem_iUnion.1 hz
        refine Or.inl (mem_iUnion.2 ⟨i, t, ht, a, b, d, ha, hb, ?_⟩)
        exact tangentPairMap_framed (hcF i t ht).symm ((hfc i).2 t ht) a b d
      · obtain ⟨j, t, ht, a, b, d, ha, hb, rfl⟩ := mem_iUnion.1 hz
        refine Or.inr (mem_iUnion.2 ⟨j, t, ht, a, b, d, ha, hb, ?_⟩)
        exact tangentPairMap_framed (heF j t ht).symm ((hfe j).2 t ht) a b d
    · obtain ⟨q, v, w⟩ := z
      rintro (hz | hz)
      · obtain ⟨i, t, ht, a, b, d, ha, hb, hz'⟩ := mem_iUnion.1 hz
        refine Or.inl (mem_iUnion.2 ⟨i, t, ht, a, b, d, ha, hb, ?_⟩)
        have hq : q = (c₀ i t).proj := by
          have h1 : Prod.map pr id q = Prod.map pr id (c₀ i t).proj :=
            (congrArg Sigma.fst hz').trans (hCp i t).symm
          refine Prod.ext (hj.eq_of_notMem_wall (congrArg Prod.fst h1) ?_)
            (congrArg (fun z : S × ℝ => z.2) h1)
          rw [show pr q.1 = (Prod.map pr id q).1 from rfl, h1, hCp]
          exact ((hD.circle i).2.2 t).2
        subst hq
        exact tangentPairMap_injective (hj.bijective_mfderiv_prodMap _).1
          (hz'.trans (tangentPairMap_framed (hcF i t ht).symm ((hfc i).2 t ht) a b d).symm)
      · obtain ⟨j, t, ht, a, b, d, ha, hb, hz'⟩ := mem_iUnion.1 hz
        have h1 : Prod.map pr id q = Prod.map pr id (e₀ j t).proj :=
          (congrArg Sigma.fst hz').trans (hEp j t ht).symm
        by_cases hq : q = (e₀ j t).proj
        · refine Or.inr (mem_iUnion.2 ⟨j, t, ht, a, b, d, ha, hb, ?_⟩)
          subst hq
          exact tangentPairMap_injective (hj.bijective_mfderiv_prodMap _).1
            (hz'.trans (tangentPairMap_framed (heF j t ht).symm ((hfe j).2 t ht) a b d).symm)
        · -- the other point over a crossing: the partner
          have hA' : (e u j t).proj.1 ∈ A := by
            by_contra hA'
            refine hq (Prod.ext (hj.eq_of_notMem_wall (congrArg Prod.fst h1) ?_)
              (congrArg (fun z : S × ℝ => z.2) h1))
            rw [show pr q.1 = (Prod.map pr id q).1 from rfl, h1, hEp j t ht]
            exact hA'
          obtain ⟨b₀, rfl⟩ : ∃ b₀, endTime b₀ = t := by
            rcases eq_or_lt_of_le ht.1 with h0 | h0
            · exact ⟨false, h0⟩
            · rcases eq_or_lt_of_le ht.2 with h2 | h2
              · exact ⟨true, h2.symm⟩
              · exact absurd hA' ((hD.edge j).2 t ⟨h0, h2⟩).2
          obtain ⟨y, hyx, hy, ⟨α, hα, hαy⟩, -⟩ := hD.partner (j, b₀) hA'
          have hyp : (endFrame (e u) y).proj = (endFrame (e u) (j, b₀)).proj :=
            (hy y).2 (Or.inr rfl)
          have hne' : (endFrame e₀ (j, b₀)).proj ≠ (endFrame e₀ y).proj := fun h =>
            hyx (hne (j, b₀) y hA' h).symm
          have hqy : q = (endFrame e₀ y).proj := by
            have h3 : Prod.map pr id (e₀ j (endTime b₀)).proj =
                Prod.map pr id (endFrame e₀ y).proj :=
              ((hend (j, b₀)).trans hyp.symm).trans (hend y).symm
            rcases hj.fibre_le_two q.1 (e₀ j (endTime b₀)).proj.1 (endFrame e₀ y).proj.1
              (congrArg Prod.fst h1) (congrArg Prod.fst h3) with h | h | h
            · exact absurd (Prod.ext h (congrArg (fun z : S × ℝ => z.2) h1)) hq
            · exact absurd (Prod.ext h (congrArg (fun z : S × ℝ => z.2) h3)) hne'
            · exact Prod.ext h (congrArg (fun z : S × ℝ => z.2) (h1.trans h3))
          obtain ⟨r, hr, hrx⟩ := hD.vertical (j, b₀) (Or.inr hA')
          obtain ⟨r', hr', hry⟩ := hD.vertical y (Or.inr (by rw [hyp]; exact hA'))
          refine Or.inr (mem_iUnion.2 ⟨y.1, endTime y.2, endTime_mem_Icc y.2, a / α, b * r / r',
            d / α, div_pos ha hα, div_pos (mul_pos hb hr) hr', ?_⟩)
          subst hqy
          refine tangentPairMap_injective (hj.bijective_mfderiv_prodMap _).1 ?_
          refine hz'.trans ?_
          have h4 := tangentPairMap_framed (φ := Prod.map pr (id : ℝ → ℝ))
            (heF y.1 _ (endTime_mem_Icc y.2)).symm ((hfe y.1).2 _ (endTime_mem_Icc y.2))
            (a / α) (b * r / r') (d / α)
          refine Eq.trans ?_ h4.symm
          have hp2 : (e u j (endTime b₀)).proj = (e u y.1 (endTime y.2)).proj := hyp.symm
          refine tangentPair_ext hp2 ?_ ?_
          · show a • endVelocity (e u) (j, b₀) = (a / α) • endVelocity (e u) y
            rw [hαy, smul_smul, div_mul_cancel₀ a hα.ne']
          · show b • endFraming (e u) (j, b₀) + d • endVelocity (e u) (j, b₀) =
              (b * r / r') • endFraming (e u) y + (d / α) • endVelocity (e u) y
            rw [hrx, hry, hαy, smul_smul, div_mul_cancel₀ d hα.ne']
            congr 1
            simp only [Prod.smul_mk, smul_zero, smul_eq_mul]
            rw [div_mul_cancel₀ (b * r) hr'.ne']
  · constructor
    · rintro ⟨hp, x, rfl⟩
      obtain ⟨h1, h2⟩ := hint' _ hp
      rw [hend1] at h1 h2
      exact ⟨⟨by rw [hend]; exact h1, x, (hend x).symm⟩, by rw [hend]; exact h2⟩
    · rintro ⟨⟨hp, x, hx⟩, hA'⟩
      rw [← hend] at hx
      refine ⟨hint _ hp hA', x, Prod.ext (hj.eq_of_notMem_wall (congrArg Prod.fst hx) ?_)
        (congrArg (fun z : S × ℝ => z.2) hx)⟩
      rw [show pr (endFrame e₀ x).proj.1 = (Prod.map pr id (endFrame e₀ x).proj).1 from rfl, hx]
      exact hA'

variable {W W' : FramedWeb (𝓡∂ 2) S n}

/-- **A cut drawing gives a lift.**  A web drawn as a web cut along `A` has a lift, every crossing
being given any one state. -/
theorem lifts_nonempty_of_isCutDrawing [T2Space S₀] (hj : IsCutMap pr A) (hn : 0 < n)
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun t => (c i t).proj) ∧
      Continuous (c i))
    (hD : IsCutDrawing A n c e) (hf : W.frames = webFrames c e)
    (hv : W.vertices = {p ∈ webVertices e | p.1 ∉ A}) : (W.lifts pr).Nonempty := by
  classical
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ => p.2) := contDiff_snd.contMDiff
  obtain ⟨c₀, e₀, -, -, -, h⟩ := hj.exists_lift_of_isCutDrawing (n := n) (c := fun _ => c)
    (e := fun _ => e)
    (fun i => ⟨(hc i).1.comp hsnd, (hc i).2.comp continuous_snd⟩)
    (fun j => ⟨(hD.edge j).1.1.comp hsnd.contMDiffOn (fun p hp => hp.2),
      (hD.edge j).1.2.1.comp continuous_snd.continuousOn (fun p hp => hp.2)⟩) (fun _ => hD)
  obtain ⟨hp, hf₀, hv₀, hend⟩ := h 0
  set s : Fin nE → Bool → Fin n := fun j b =>
    if hk : ∃ k, (endFrame e (j, b)).proj ∈ W.states k then hk.choose else ⟨0, hn⟩ with hs
  set W₀ : FramedWeb (𝓡∂ 2) S₀ n := ⟨webFrames (c₀ 0) (e₀ 0), webVertices (e₀ 0),
    webStates (e₀ 0) s, nC, nE, c₀ 0, e₀ 0, s, hp, rfl, rfl, rfl⟩
  have hW₀f : W₀.frames = tangentPairMap (Prod.map pr (id : ℝ → ℝ)) ⁻¹' W.frames := by
    rw [hf]; exact hf₀
  have hends : ∀ p : S₀ × ℝ, Prod.map pr id p ∈ W.carrier → p.1 ∈ (𝓡∂ 2).boundary S₀ →
      ∃ x, (endFrame (e₀ 0) x).proj = p := fun p hpW hb =>
    FramedWeb.exists_endFrame_eq hp (W := W₀) rfl
      ((hj.mem_carrier_iff_of_frames_eq_preimage hW₀f).2 hpW) hb
  have hsA : ∀ x, (endFrame e x).proj.1 ∈ A → s x.1 x.2 = ⟨0, hn⟩ := fun x hx => by
    refine dif_neg fun ⟨k, hk⟩ => ?_
    exact Set.disjoint_left.1 hj.disjoint_wall_boundary hx (W.states_subset hk).2
  refine ⟨W₀, hW₀f, ?_, fun k p hb => ?_, fun k y z t hyz => ?_⟩
  · show webVertices (e₀ 0) = _
    rw [hv₀, hv]
  · have hpb : p.1 ∈ (𝓡∂ 2).boundary S₀ := hj.mem_boundary _ hb
    constructor
    · rintro ⟨-, x, hx, rfl⟩
      have hxp : (endFrame e x).proj = Prod.map pr id p := by rw [← hend, hx]
      have hpW : (endFrame e x).proj ∈ W.carrier := FramedWeb.endFrame_mem_carrier hf x
      obtain ⟨k, hk, -⟩ := W.existsUnique_states hpW (by rw [hxp]; exact hb)
      have hex : ∃ k, (endFrame e x).proj ∈ W.states k := ⟨k, hk⟩
      simp only [hs, dif_pos hex]
      rw [← hxp]
      exact hex.choose_spec
    · intro hk
      obtain ⟨x, hx⟩ := hends p (W.states_subset hk).1 hpb
      have hxp : (endFrame e x).proj = Prod.map pr id p := by rw [← hend, hx]
      have hex : ∃ k, (endFrame e x).proj ∈ W.states k := ⟨k, by rw [hxp]; exact hk⟩
      refine ⟨hpb, x, hx, ?_⟩
      simp only [hs, dif_pos hex]
      exact (W.existsUnique_states (W.states_subset hk).1 hb).unique
        (hxp ▸ hex.choose_spec) hk
  · have key : ∀ y z : S₀, pr y = pr z → (y, t) ∈ W₀.states k → (z, t) ∈ W₀.states k := by
      intro y z hyz hy
      by_cases hA' : pr y ∈ A
      · obtain ⟨-, x, hx, hxk⟩ := hy
        have hxp : (endFrame e x).proj = (pr y, t) := by rw [← hend, hx]; rfl
        have hzb : z ∈ (𝓡∂ 2).boundary S₀ := (hj.mem_boundary_iff z).2 (Or.inr (hyz ▸ hA'))
        obtain ⟨x', hx'⟩ := hends (z, t)
          (by rw [show Prod.map pr id (z, t) = (endFrame e x).proj by rw [hxp, hyz]; rfl]
              exact FramedWeb.endFrame_mem_carrier hf x) hzb
        refine ⟨hzb, x', hx', ?_⟩
        rw [← hxk, hsA x (by rw [hxp]; exact hA'), hsA x' (by
          rw [← hend, hx']
          show pr z ∈ A
          rw [← hyz]
          exact hA')]
      · rwa [← hj.eq_of_notMem_wall hyz hA']
    exact ⟨key y z hyz, key z y hyz.symm⟩

/-- In a continuous family of cut drawings two ends over `A` are partners at all times or at
none. -/
theorem endFrame_eq_of_isCutDrawing [T2Space S]
    {c : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (he : ∀ j, ContinuousOn (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1))
    (hD : ∀ u, IsCutDrawing A n (c u) (e u)) {x y : Fin nE × Bool}
    (hx : ∀ u, (endFrame (e u) x).proj.1 ∈ A) {u₀ : ℝ}
    (h : (endFrame (e u₀) x).proj = (endFrame (e u₀) y).proj) (u : ℝ) :
    (endFrame (e u) x).proj = (endFrame (e u) y).proj := by
  have hcont : ∀ z, Continuous fun u => (endFrame (e u) z).proj := fun z =>
    (he z.1).comp_continuous (continuous_id.prodMk continuous_const)
      fun u => ⟨mem_univ u, endTime_mem_Icc z.2⟩
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  by_contra hne
  set C := {u | (endFrame (e u) x).proj = (endFrame (e u) y).proj}
  set D := ⋃ z ∈ {z | z ≠ x ∧ z ≠ y}, {u | (endFrame (e u) x).proj = (endFrame (e u) z).proj}
  have hC : IsClosed C := isClosed_eq (hcont x) (hcont y)
  have hD' : IsClosed D :=
    (Set.toFinite _).isClosed_biUnion fun z _ => isClosed_eq (hcont x) (hcont z)
  have hCD : ∀ u, u ∈ C ∨ u ∈ D := fun u => by
    obtain ⟨z, hzx, hz, -⟩ := (hD u).partner x (hx u)
    rcases eq_or_ne z y with rfl | hzy
    · exact Or.inl ((hz z).2 (Or.inr rfl)).symm
    · exact Or.inr (mem_biUnion ⟨hzx, hzy⟩ ((hz z).2 (Or.inr rfl)).symm)
  obtain ⟨u₁, -, h1, h2⟩ := isPreconnected_closed_iff.1 isPreconnected_univ C D hC hD'
    (fun u _ => hCD u) ⟨u₀, trivial, h⟩ ⟨u, trivial, (hCD u).resolve_left hne⟩
  obtain ⟨z, ⟨hzx, hzy⟩, h3⟩ := mem_iUnion₂.1 h2
  obtain ⟨w, -, hw, -⟩ := (hD u₁).partner x (hx u₁)
  rcases (hw y).1 (Eq.symm h1) with rfl | rfl
  · exact hxy rfl
  · rcases (hw z).1 (Eq.symm h3) with rfl | rfl
    · exact hzx rfl
    · exact hzy rfl

/-- **Constancy along a family of cut drawings.**  Let a smooth family of cut drawings begin with
`W` and end with `W'`, let an end stay over `A`, or off it, and over the boundary, or off it,
with the same state there.  Then every function constant on deformations has equal sums over the
lifts of `W` and of `W'`. -/
theorem finsum_lifts_eq_of_isCutDrawing [T2Space S₀] [T2Space S] (hj : IsCutMap pr A)
    (hn : 0 < n)
    {c : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (c p.1 i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => c p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1))
    (hD : ∀ u, IsCutDrawing A n (c u) (e u))
    (hf : W.frames = webFrames (c 0) (e 0)) (hf' : W'.frames = webFrames (c 1) (e 1))
    (hv : W.vertices = {p ∈ webVertices (e 0) | p.1 ∉ A})
    (hv' : W'.vertices = {p ∈ webVertices (e 1) | p.1 ∉ A})
    (hA : ∀ x u, (endFrame (e u) x).proj.1 ∈ A ↔ (endFrame (e 0) x).proj.1 ∈ A)
    (hb : ∀ x, (endFrame (e 1) x).proj.1 ∈ (𝓡∂ 2).boundary S ↔
      (endFrame (e 0) x).proj.1 ∈ (𝓡∂ 2).boundary S)
    (hst : ∀ x k, (endFrame (e 0) x).proj.1 ∈ (𝓡∂ 2).boundary S →
      ((endFrame (e 0) x).proj ∈ W.states k ↔ (endFrame (e 1) x).proj ∈ W'.states k))
    {M : Type*} [AddCommMonoid M] (f : FramedWeb (𝓡∂ 2) S₀ n → M)
    (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V') :
    ∑ᶠ V ∈ W.lifts pr, f V = ∑ᶠ V ∈ W'.lifts pr, f V := by
  obtain ⟨c₀, e₀, hc₀, he₀, -, h⟩ := hj.exists_lift_of_isCutDrawing hc he hD
  have hfix : ∀ u : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => ((u, t) : ℝ × ℝ) := fun u =>
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hne : ∀ u (V : FramedWeb (𝓡∂ 2) S n), V.frames = webFrames (c u) (e u) →
      V.vertices = {p ∈ webVertices (e u) | p.1 ∉ A} → (V.lifts pr).Nonempty := fun u V h1 h2 =>
    hj.lifts_nonempty_of_isCutDrawing hn
      (fun i => ⟨(hc i).1.comp (hfix u), (hc i).2.comp (hfix u).continuous⟩) (hD u) h1 h2
  have h0 := h 0
  have h1 := h 1
  have hend : ∀ u x, Prod.map pr id (endFrame (e₀ u) x).proj = (endFrame (e u) x).proj :=
    fun u => (h u).2.2.2
  have hend1 : ∀ u x, pr (endFrame (e₀ u) x).proj.1 = (endFrame (e u) x).proj.1 := fun u x =>
    congrArg Prod.fst (hend u x)
  refine hj.finsum_lifts_eq_of_family hc₀ he₀ (fun u _ => (h u).1) (by rw [hf]; exact h0.2.1)
    (by rw [hf']; exact h1.2.1) (by rw [hv]; exact h0.2.2.1) (by rw [hv']; exact h1.2.2.1)
    (fun x => ?_) (fun x => ?_) (fun x k => ?_) (fun x y => ?_) (hne 0 W hf hv) (hne 1 W' hf' hv')
    f hfun
  · rw [hend1, hend1]; exact hA x 1
  · rw [hend1, hend1]; exact hb x
  · rw [hend1, hend, hend]; exact hst x k
  · rw [hend1, hend1, hend, hend, hend, hend]
    intro hx _
    have hx' : ∀ u, (endFrame (e u) x).proj.1 ∈ A := fun u => (hA x u).2 hx
    exact ⟨fun h => endFrame_eq_of_isCutDrawing (fun j => (he j).1.continuousOn) hD hx' h 1,
      fun h => endFrame_eq_of_isCutDrawing (fun j => (he j).1.continuousOn) hD hx' h 0⟩

end IsCutMap

end Skein
