/-
Positive normals of decomposing surfaces.
-/
import Canon.Lemmas.Manifold.PointsInto
import Canon.Lemmas.Manifold.TangentBundleLift
import Canon.Lemmas.Sutured.BoundaryCoordinate
import Canon.Lemmas.Sutured.Decomposition.Outer.NormalPart
import Canon.Sutured.DecomposingSurface

/-!
# Positive normals

The velocity of the fibres of the product neighbourhood is a positive normal of every decomposing
surface, and the positive normals form a convex family.  For a surface whose boundary misses the
annuli any two of them are carried to one another by shearing the neighbourhood, so being outer
does not depend on which one is used.

## Main results

* `Sutured.DecomposingSurface.IsPositiveNormal.segment`
* `Sutured.DecomposingSurface.isOuter_iff_forall_normal`
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle Module

noncomputable section

namespace Sutured.DecomposingSurface

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ)

/-- The differential of the product neighbourhood in coordinates. -/
def tubeDeriv (q : S.Surface × ℝ) : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube q

theorem bijective_tubeDeriv (q : S.Surface × ℝ) : Function.Bijective (S.tubeDeriv q) :=
  S.isDecomposingTube.2.2.1 q

/-- The differential of the product neighbourhood as an isomorphism. -/
def tubeEquiv (q : S.Surface × ℝ) : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearEquiv.ofBijective (S.tubeDeriv q).toLinearMap
    (S.bijective_tubeDeriv q)).toContinuousLinearEquiv

theorem tubeEquiv_apply (q : S.Surface × ℝ) (a : EuclideanSpace ℝ (Fin 2) × ℝ) :
    S.tubeEquiv q a = S.tubeDeriv q a := rfl

theorem tubeDeriv_symm_apply (q : S.Surface × ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    S.tubeDeriv q ((S.tubeEquiv q).symm w) = w :=
  (S.tubeEquiv q).apply_symm_apply w

theorem isBoundaryPoint_tube {x : S.Surface} (hx : x ∈ (𝓡∂ 2).boundary S.Surface) (t : ℝ) :
    (𝓡∂ 3).IsBoundaryPoint (S.tube (x, t)) :=
  (S.isDecomposingTube.2.2.2.1 (x, t)).2 hx

theorem mdifferentiableAt_tube (q : S.Surface × ℝ) :
    MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube q :=
  (S.isDecomposingTube.1 q).mdifferentiableAt (by simp)

theorem tubeDeriv_fibre_eq (x : S.Surface) (t : ℝ) :
    S.tubeDeriv (x, t) (0, 1) =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun u : ℝ => S.tube (x, u)) t (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) := by
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun u : ℝ => (x, u)) t :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h := mfderiv_comp t (S.mdifferentiableAt_tube (x, t)) hc
  rw [mfderiv_prod_right] at h
  exact (congrArg (fun L => L (1 : ℝ)) h).symm

/-- A vector on the boundary of the neighbourhood is tangent to the boundary of `M` exactly when
its part along the surface is tangent to the boundary of the surface. -/
theorem tubeDeriv_apply_zero_eq_zero_iff {x : S.Surface} (hx : x ∈ (𝓡∂ 2).boundary S.Surface)
    (t : ℝ) (a : EuclideanSpace ℝ (Fin 2) × ℝ) : S.tubeDeriv (x, t) a 0 = 0 ↔ a.1 0 = 0 := by
  let φ : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap ∘ₗ
      (S.tubeDeriv (x, t)).toLinearMap
  have h1 : φ (0, 1) = 0 := by
    show S.tubeDeriv (x, t) (0, 1) 0 = 0
    rw [tubeDeriv_fibre_eq]
    exact Manifold.mfderiv_apply_zero_eq_zero
      ((S.mdifferentiableAt_tube (x, t)).comp t
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
      BoundarylessManifold.isInteriorPoint (S.isBoundaryPoint_tube hx t) (1 : ℝ)
  have h2 : ∀ u : EuclideanSpace ℝ (Fin 2), u 0 = 0 → φ (u, 0) = 0 := by
    intro u hu
    obtain ⟨ε, hε, p, hp, -, hp0, hpu⟩ :=
      Manifold.exists_boundary_path (W := S.Surface) (show (𝓡∂ 2).IsBoundaryPoint x from hx) hu
    have hp' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) p 0 :=
      ((hp 0 ⟨by linarith, hε⟩).contMDiffAt (Ioo_mem_nhds (by linarith) hε)).mdifferentiableAt
        (by simp)
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun s : ℝ => (p s, t)) 0 :=
      hp'.prodMk mdifferentiableAt_const
    have h := mfderiv_comp (0 : ℝ) (S.mdifferentiableAt_tube (p 0, t)) hc
    rw [hp'.mfderiv_prod mdifferentiableAt_const, mfderiv_const] at h
    have h0 := Manifold.mfderiv_apply_zero_eq_zero ((S.mdifferentiableAt_tube (p 0, t)).comp 0 hc)
      BoundarylessManifold.isInteriorPoint (S.isBoundaryPoint_tube (hp0.symm ▸ hx) t) (1 : ℝ)
    rw [h] at h0
    show S.tubeDeriv (x, t) (u, 0) 0 = 0
    rw [← hp0, ← hpu]
    exact h0
  have hker : ∀ b : EuclideanSpace ℝ (Fin 2) × ℝ, b.1 0 = 0 → φ b = 0 := fun b hb => by
    rw [show b = (b.1, 0) + b.2 • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, h1,
      h2 _ hb, smul_zero, add_zero]
  refine ⟨fun h => ?_, hker a⟩
  by_contra ha
  obtain ⟨b, hb⟩ := (S.bijective_tubeDeriv (x, t)).2 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hb' : φ b = 1 := by
    show S.tubeDeriv (x, t) b 0 = 1
    rw [hb]; simp
  have hz := hker (b - (b.1 0 / a.1 0) • a) (by simp [ha])
  rw [map_sub, map_smul, show φ a = 0 from h, smul_zero, sub_zero, hb'] at hz
  exact one_ne_zero hz

/-- The fibres over the boundary stay, for small times, on an edge of an annulus that they
meet. -/
theorem eventually_edge {x : S.Surface} (hx : x ∈ (𝓡∂ 2).boundary S.Surface)
    (i : Fin γ.numAnnuli) {z : Circle} {t : ℝ} (ht : t = 1 ∨ t = -1)
    (he : γ.collar i (z, t) = S.tube (x, 0)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ w : Circle, γ.collar i (w, t) = S.tube (x, s) := by
  have htI : t ∈ Icc (-1 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
  let K : Set M :=
    ⋃ (j : Fin γ.numAnnuli) (_ : j ≠ i), γ.collar j '' (univ ×ˢ Icc (-1 : ℝ) 1)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
    ((isCompact_univ.prod isCompact_Icc).image (γ.collar j).contMDiff.continuous).isClosed
  have hnot : S.tube (x, 0) ∉ K := by
    simp only [K, mem_iUnion, not_exists]
    rintro j hj ⟨p, -, hp⟩
    exact (γ.collar_disjoint hj).ne_of_mem (mem_range_self p) (mem_range_self (z, t))
      (hp.trans he.symm)
  have hc : Continuous fun s : ℝ => S.tube (x, s) :=
    S.isDecomposingTube.1.continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [hc.continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds hnot),
    Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with s hsK hs
  obtain ⟨hP, hN, hA⟩ := S.isDecomposingTube.2.2.2.2.2.1 x hx s hs
  obtain ⟨j, ⟨w, u⟩, hu, hju⟩ := mem_iUnion.1 (hA.2 (mem_iUnion.2 ⟨i, (z, t), htI, he⟩))
  obtain rfl : j = i := by
    by_contra hne
    exact hsK (mem_iUnion₂.2 ⟨j, hne, (w, u), ⟨trivial, hu⟩, hju⟩)
  refine ⟨w, ?_⟩
  suffices h : u = t by rw [← hju, h]
  rcases ht with rfl | rfl
  · exact le_antisymm hu.2 ((γ.mem_rPlus_iff j (w, u)).1
      (hju ▸ hP.2 (he ▸ (γ.mem_rPlus_iff j (z, 1)).2 le_rfl)))
  · exact le_antisymm ((γ.mem_rMinus_iff j (w, u)).1
      (hju ▸ hN.2 (he ▸ (γ.mem_rMinus_iff j (z, -1)).2 le_rfl))) hu.1

/-- Where a fibre over the boundary starts on an edge, its velocity is tangent to the edge. -/
theorem exists_tubeDeriv_fibre_eq_edge {x : S.Surface} (hx : x ∈ (𝓡∂ 2).boundary S.Surface)
    (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) (ht : t = 1 ∨ t = -1)
    (he : γ.collar i (z, t) = S.tube (x, 0)) :
    ∃ c : ℝ, S.tubeDeriv (x, 0) (0, 1) = c • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
  let f := γ.collarToBoundary i
  have hd := γ.isLocalDiffeomorph_collarToBoundary i (z, t)
  let c : ℝ → (𝓡∂ 3).boundary M := fun s => ⟨S.tube (x, s), S.isBoundaryPoint_tube hx s⟩
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c := fun s =>
    (Manifold.contMDiffWithinAt_boundary_iff (m := 2) (cs := boundaryCharts M)
      (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M)).2
      ((S.isDecomposingTube.1.comp (contMDiff_const.prodMk contMDiff_id)) s)
  have hc0 : c 0 = f (z, t) := Subtype.ext he.symm
  let q : ℝ → Circle × ℝ := fun s => hd.localInverse (c s)
  have hsrc : ∀ᶠ s in 𝓝 (0 : ℝ), c s ∈ hd.localInverse.source :=
    hc.continuous.continuousAt.eventually_mem (hd.localInverse.open_source.mem_nhds
      (hc0 ▸ hd.localInverse_mem_source))
  have hq : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) q 0 :=
    ((show ContMDiffAt (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ hd.localInverse (c 0) by
      rw [hc0]; exact hd.localInverse_contMDiffAt).comp (0 : ℝ) (hc 0)).mdifferentiableAt (by simp)
  have hfq : (fun s => S.tube (x, s)) =ᶠ[𝓝 0] γ.collar i ∘ q := hsrc.mono fun s hs =>
    (congrArg Subtype.val (hd.localInverse_right_inv hs)).symm
  have hq2 : (fun s => (q s).2) =ᶠ[𝓝 0] fun _ => t := by
    filter_upwards [hsrc, S.eventually_edge hx i ht he] with s hs ⟨w, hw⟩
    exact congrArg Prod.snd (γ.injective_collarToBoundary i
      ((hd.localInverse_right_inv hs).trans
        (Subtype.ext hw.symm : c s = f (w, t))))
  have hq0 : q 0 = (z, t) := γ.injective_collarToBoundary i
    ((hd.localInverse_right_inv hsrc.self_of_nhds).trans hc0)
  let a : EuclideanSpace ℝ (Fin 1) × ℝ :=
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) q 0 (1 : ℝ)
  have ha : a.2 = 0 := by
    have h := mfderiv_comp (0 : ℝ) (mdifferentiableAt_snd (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ))) hq
    rw [show Prod.snd ∘ q = fun s => (q s).2 from rfl, hq2.mfderiv_eq, mfderiv_const,
      mfderiv_snd] at h
    exact (congrArg (fun L => L (1 : ℝ)) h).symm
  let e : ℝ → Circle × ℝ := fun s => (z * Circle.exp s, t)
  have hes : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ e :=
    (contMDiff_const.mul contMDiff_circleExp).prodMk contMDiff_const
  have he0 : e 0 = (z, t) := by simp [e]
  let b : EuclideanSpace ℝ (Fin 1) × ℝ :=
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) e 0 (1 : ℝ)
  have hb : b.2 = 0 := by
    have h := mfderiv_comp (0 : ℝ) (mdifferentiableAt_snd (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ)))
      ((hes 0).mdifferentiableAt (by simp))
    rw [show Prod.snd ∘ e = fun _ => t from rfl, mfderiv_const, mfderiv_snd] at h
    exact (congrArg (fun L => L (1 : ℝ)) h).symm
  let D : (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (z, t)
  have hDb : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) = D b := by
    have h := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp (0 : ℝ)
      (((γ.collar i).contMDiff (e 0)).mdifferentiableAt (by simp))
      ((hes 0).mdifferentiableAt (by simp)))
    exact h.trans (congrArg (fun p => (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) p :
      (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) b) he0)
  have hDa : S.tubeDeriv (x, 0) (0, 1) = D a := by
    rw [tubeDeriv_fibre_eq, hfq.mfderiv_eq,
      mfderiv_comp (0 : ℝ) (((γ.collar i).contMDiff (q 0)).mdifferentiableAt (by simp)) hq]
    exact congrArg (fun p => (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) p :
      (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) a) hq0
  have hb1 : b.1 ≠ 0 := by
    intro h0
    obtain ⟨ν, hν⟩ :=
      Manifold.exists_isOutwardPointing (γ.collar_subset i (mem_range_self (z, t)))
    obtain ⟨B, hB, -⟩ := γ.positive i z t ν hν
    have hne := B.ne_zero (Fin.cast finrank_euclideanSpace_fin.symm 1)
    rw [hB] at hne
    refine hne ?_
    show (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) = 0
    rw [hDb, show b = 0 from Prod.ext h0 hb]
    exact map_zero D
  obtain ⟨k, hk⟩ := exists_smul_eq_of_finrank_eq_one
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) hb1 a.1
  refine ⟨k, ?_⟩
  rw [hDa, hDb, show a = k • b from Prod.ext hk.symm (by simp [ha, hb])]
  exact map_smul D k b

variable {S} in
/-- Positive normals form a convex family. -/
theorem IsPositiveNormal.segment {ν ν' : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))}
    (h : S.IsPositiveNormal ν) (h' : S.IsPositiveNormal ν') {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    S.IsPositiveNormal fun x => (1 - r) • ν x + r • ν' x := by
  obtain ⟨hc, hside, hb⟩ := h
  obtain ⟨hc', hside', hb'⟩ := h'
  refine ⟨continuousOn_univ.1 fun x hx => Manifold.continuousWithinAt_smul_add_smul
    hc.continuousWithinAt hc'.continuousWithinAt continuousWithinAt_const continuousWithinAt_const,
    fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, e⟩ := hside x
    obtain ⟨a', ha', e'⟩ := hside' x
    refine ⟨(1 - r) • a + r • a', ?_, ?_⟩
    · change 0 < (1 - r) * (show EuclideanSpace ℝ (Fin 2) × ℝ from a).2 +
        r * (show EuclideanSpace ℝ (Fin 2) × ℝ from a').2
      change 0 < (show EuclideanSpace ℝ (Fin 2) × ℝ from a).2 at ha
      change 0 < (show EuclideanSpace ℝ (Fin 2) × ℝ from a').2 at ha'
      rcases hr.1.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [hr.2, mul_pos h ha', mul_nonneg (sub_nonneg.2 hr.2) ha.le]
    · show _ = (1 - r) • ν x + r • ν' x
      rw [← e, ← e']
      exact (map_add (S.tubeDeriv (x, 0)) _ _).trans
        (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
  · obtain ⟨h1, h2, h3⟩ := hb x hx
    obtain ⟨h1', h2', h3'⟩ := hb' x hx
    have hbp := S.isBoundaryPoint_tube hx 0
    let N : EuclideanSpace ℝ (Fin 3) := ν x
    let N' : EuclideanSpace ℝ (Fin 3) := ν' x
    have k1 : ∀ {w : EuclideanSpace ℝ (Fin 3)},
        ¬ Manifold.IsOutwardPointing (𝓡∂ 3) (S.tube (x, 0)) w → 0 ≤ w 0 :=
      fun {w} h => not_lt.1 fun h0 =>
        h ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hbp, h0⟩)
    have n1 : 0 ≤ N 0 := k1 h1
    have n1' : 0 ≤ N' 0 := k1 h1'
    refine ⟨fun h => ?_, fun hR h => ?_, fun i z t ht he => ?_⟩
    · have := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 h).2
      change ((1 - r) • N + r • N') 0 < 0 at this
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
      nlinarith [hr.1, hr.2, mul_nonneg (sub_nonneg.2 hr.2) n1, mul_nonneg hr.1 n1']
    · have := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 h).2
      change (-((1 - r) • N + r • N')) 0 < 0 at this
      have m1 : 0 ≤ (-N) 0 := k1 (h2 hR)
      have m1' : 0 ≤ (-N') 0 := k1 (h2' hR)
      simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this m1 m1'
      nlinarith [hr.1, hr.2, mul_nonneg (sub_nonneg.2 hr.2) m1, mul_nonneg hr.1 m1']
    · obtain ⟨c, hc⟩ := h3 i z t ht he
      obtain ⟨c', hc'⟩ := h3' i z t ht he
      refine ⟨(1 - r) * c + r * c', ?_⟩
      show (1 - r) • N + r • N' = _
      rw [show N = _ from hc, show N' = _ from hc', add_smul, mul_smul, mul_smul]

/-- The weight of the shear across the surface. -/
def shearWeight (t : ℝ) : ℝ := max 0 (1 - 2 * |t|)

theorem shearWeight_mem (t : ℝ) : shearWeight t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg t])⟩

theorem shearWeight_eq_zero {t : ℝ} (h : 1 / 2 ≤ |t|) : shearWeight t = 0 :=
  max_eq_left (by linarith)

section Shear

variable (ν ν' : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0)))

/-- The coordinates of a normal along the neighbourhood. -/
def normalCoord (x : S.Surface) : EuclideanSpace ℝ (Fin 2) × ℝ := (S.tubeEquiv (x, 0)).symm (ν x)

/-- The shear that carries `ν` to `ν'` moves the unit transverse vector by this. -/
def shearVector (x : S.Surface) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (S.normalCoord ν x).2⁻¹ • (S.normalCoord ν' x - S.normalCoord ν x)

/-- What the shear, at the stage `r`, adds to the vector `w` at a point of the neighbourhood. -/
def shearTerm (r : ℝ) (q : S.Surface × ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (r * shearWeight q.2 * ((S.tubeEquiv q).symm w).2) • S.tubeDeriv q (S.shearVector ν ν' q.1)

open Classical in
/-- The field `v` sheared, at the stage `r`, inside the neighbourhood. -/
def shearField (v : ∀ p : M, TangentSpace (𝓡∂ 3) p) (r : ℝ) (p : M) :
    TangentSpace (𝓡∂ 3) p :=
  (show EuclideanSpace ℝ (Fin 3) from v p) +
    if h : ∃ q, S.tube q = p then S.shearTerm ν ν' r h.choose (v p) else 0

variable {v : ∀ p : M, TangentSpace (𝓡∂ 3) p}

theorem shearField_tube (r : ℝ) (q : S.Surface × ℝ) :
    (S.shearField ν ν' v r (S.tube q) : EuclideanSpace ℝ (Fin 3)) =
      (show EuclideanSpace ℝ (Fin 3) from v (S.tube q)) + S.shearTerm ν ν' r q (v (S.tube q)) := by
  have h : ∃ q', S.tube q' = S.tube q := ⟨q, rfl⟩
  rw [shearField, dif_pos h, S.isDecomposingTube.2.1.injective h.choose_spec]

theorem shearField_of_forall_ne {r : ℝ} {p : M}
    (h : ∀ q, S.tube q = p → shearWeight q.2 = 0) : S.shearField ν ν' v r p = v p := by
  show (show EuclideanSpace ℝ (Fin 3) from v p) + _ = (show EuclideanSpace ℝ (Fin 3) from v p)
  split_ifs with hq
  · simp [shearTerm, h _ hq.choose_spec]
    exact add_zero (show EuclideanSpace ℝ (Fin 3) from v p)
  · exact add_zero _

theorem shearField_zero (p : M) : S.shearField ν ν' v 0 p = v p := by
  show (show EuclideanSpace ℝ (Fin 3) from v p) + _ = (show EuclideanSpace ℝ (Fin 3) from v p)
  split_ifs <;> simp [shearTerm]
  all_goals exact add_zero (show EuclideanSpace ℝ (Fin 3) from v p)

variable {ν ν'}

theorem normalCoord_snd_pos (h : S.IsPositiveNormal ν) (x : S.Surface) :
    0 < (S.normalCoord ν x).2 := by
  obtain ⟨a, ha, e⟩ := h.2.1 x
  have hab : S.normalCoord ν x = a :=
    (congrArg (S.tubeEquiv (x, 0)).symm
      (show (show EuclideanSpace ℝ (Fin 3) from ν x) = S.tubeEquiv (x, 0) a
      from e.symm)).trans ((S.tubeEquiv (x, 0)).symm_apply_apply a)
  rw [hab]
  exact ha

theorem continuous_normalCoord (h : S.IsPositiveNormal ν) :
    Continuous fun x : S.Surface => (⟨(x, (0 : ℝ)), S.normalCoord ν x⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.Surface × ℝ)) :=
  continuousOn_univ.1 fun _ _ => Manifold.continuousWithinAt_of_tangentMap
    S.isDecomposingTube.1 S.isDecomposingTube.2.2.1
    (fun y _ => congrArg (TotalSpace.mk (S.tube (y, 0))) (S.tubeDeriv_symm_apply (y, 0) (ν y)))
    (continuous_id.prodMk continuous_const).continuousWithinAt h.1.continuousWithinAt

theorem continuous_normalCoord_snd (h : S.IsPositiveNormal ν) :
    Continuous fun x : S.Surface => (S.normalCoord ν x).2 := by
  have h2 := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
    (continuous_snd.comp ((contMDiff_equivTangentBundleProd (I := 𝓡∂ 2) (M := S.Surface)
      (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞)).continuous.comp (S.continuous_normalCoord h)))
  have h3 := continuous_snd.comp h2
  exact h3

theorem continuous_shearVector (h : S.IsPositiveNormal ν) (h' : S.IsPositiveNormal ν') :
    Continuous fun q : S.Surface × ℝ => (⟨q, S.shearVector ν ν' q.1⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.Surface × ℝ)) := by
  have hc : Continuous fun x : S.Surface => (⟨(x, (0 : ℝ)), S.shearVector ν ν' x⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.Surface × ℝ)) := by
    have hi : Continuous fun x : S.Surface => (S.normalCoord ν x).2⁻¹ :=
      (S.continuous_normalCoord_snd h).inv₀ fun x => (S.normalCoord_snd_pos h x).ne'
    refine continuousOn_univ.1 fun x _ => (Manifold.continuousWithinAt_smul_add_smul
      (S.continuous_normalCoord h').continuousWithinAt
      (S.continuous_normalCoord h).continuousWithinAt hi.continuousWithinAt
      hi.neg.continuousWithinAt).congr (fun y _ => congrArg (TotalSpace.mk (y, (0 : ℝ))) ?_)
      (congrArg (TotalSpace.mk (x, (0 : ℝ))) ?_)
    all_goals exact (show ∀ z, S.shearVector ν ν' z = (S.normalCoord ν z).2⁻¹ • S.normalCoord ν' z +
        (-(S.normalCoord ν z).2⁻¹) • S.normalCoord ν z from fun z => by
      rw [shearVector, smul_sub, sub_eq_add_neg, neg_smul]) _
  have h0 : Continuous fun q : S.Surface × ℝ => (⟨(q.1, (0 : ℝ)), S.shearVector ν ν' q.1⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.Surface × ℝ)) := hc.comp continuous_fst
  have h1 := (contMDiff_equivTangentBundleProd (I := 𝓡∂ 2) (M := S.Surface) (I' := 𝓘(ℝ, ℝ))
    (M' := ℝ) (n := ∞)).continuous.comp h0
  have h2 : Continuous fun q : S.Surface × ℝ =>
      (⟨q.2, (S.shearVector ν ν' q.1).2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp (continuous_snd.prodMk
      (continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
        (continuous_snd.comp h1))))
  exact (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
    ((continuous_fst.comp h1).prodMk h2)

theorem continuous_shearField (h : S.IsPositiveNormal ν) (h' : S.IsPositiveNormal ν')
    (hv : Continuous fun p => (⟨p, v p⟩ : TangentBundle (𝓡∂ 3) M)) :
    Continuous fun a : ℝ × M =>
      (⟨a.2, S.shearField ν ν' v a.1 a.2⟩ : TangentBundle (𝓡∂ 3) M) := by
  have hvt : Continuous fun q : S.Surface × ℝ => (⟨S.tube q, v (S.tube q)⟩ :
      TangentBundle (𝓡∂ 3) M) := hv.comp S.isDecomposingTube.1.continuous
  have hl : Continuous fun q : S.Surface × ℝ => ((S.tubeEquiv q).symm (v (S.tube q))).2 := by
    have h2 := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
      (continuous_snd.comp ((contMDiff_equivTangentBundleProd (I := 𝓡∂ 2) (M := S.Surface)
        (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞)).continuous.comp
          (continuousOn_univ.1 fun q _ => Manifold.continuousWithinAt_of_tangentMap
          (G := fun q => (⟨q, (S.tubeEquiv q).symm (v (S.tube q))⟩ :
            TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.Surface × ℝ)))
          S.isDecomposingTube.1 S.isDecomposingTube.2.2.1
          (fun q' _ => congrArg (TotalSpace.mk (S.tube q')) (S.tubeDeriv_symm_apply q' _))
          continuous_id.continuousWithinAt hvt.continuousWithinAt)))
    have h3 := continuous_snd.comp h2
    exact h3
  have hD : Continuous fun q : S.Surface × ℝ => (⟨S.tube q,
      S.tubeDeriv q (S.shearVector ν ν' q.1)⟩ : TangentBundle (𝓡∂ 3) M) :=
    (S.isDecomposingTube.1.continuous_tangentMap (by simp)).comp (S.continuous_shearVector h h')
  have hw : Continuous shearWeight := by
    unfold shearWeight; fun_prop
  refine continuous_iff_continuousAt.2 fun ⟨r, p⟩ => ?_
  let K : Set M := S.tube '' (univ ×ˢ Icc (-1 : ℝ) 1)
  by_cases hp : p ∈ K
  · obtain ⟨q, -, rfl⟩ := hp
    refine ((Topology.IsOpenEmbedding.id (X := ℝ)).prodMap
      S.isDecomposingTube.2.1).continuousAt_iff (x := (r, q)) |>.1 ?_
    refine ((continuousOn_univ.1 fun a _ => (Manifold.continuousWithinAt_smul_add_smul
      (p := fun a : ℝ × (S.Surface × ℝ) => S.tube a.2)
      (hvt.comp continuous_snd).continuousWithinAt (hD.comp continuous_snd).continuousWithinAt
      (continuousWithinAt_const (b := (1 : ℝ)))
      ((continuous_fst.mul (hw.comp (continuous_snd.comp continuous_snd))
        ).mul (hl.comp continuous_snd)).continuousWithinAt)).congr fun a => ?_).continuousAt
    refine congrArg (TotalSpace.mk (S.tube a.2)) ?_
    show (1 : ℝ) • (show EuclideanSpace ℝ (Fin 3) from v (S.tube a.2)) + _ = _
    rw [one_smul]
    exact (S.shearField_tube ν ν' a.1 a.2).symm
  · have hK : IsClosed K :=
      ((isCompact_univ.prod isCompact_Icc).image S.isDecomposingTube.1.continuous).isClosed
    refine (hv.comp continuous_snd).continuousAt.congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually_mem (x := (r, p))
      (hK.isOpen_compl.mem_nhds hp)] with a ha
    refine congrArg (TotalSpace.mk a.2) (S.shearField_of_forall_ne ν ν' fun q hq => ?_).symm
    refine shearWeight_eq_zero (le_of_not_gt fun hlt => ha ⟨q, ⟨trivial, ?_⟩, hq⟩)
    exact abs_le.1 (by linarith)

theorem shearField_tube_eq (r : ℝ) (q : S.Surface × ℝ) :
    (S.shearField ν ν' v r (S.tube q) : EuclideanSpace ℝ (Fin 3)) = S.tubeDeriv q
      ((S.tubeEquiv q).symm (v (S.tube q)) +
        (r * shearWeight q.2 * ((S.tubeEquiv q).symm (v (S.tube q))).2) •
          S.shearVector ν ν' q.1) := by
  rw [shearField_tube, map_add, map_smul]
  exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w + (r * shearWeight q.2 *
    ((S.tubeEquiv q).symm (v (S.tube q))).2) • S.tubeDeriv q (S.shearVector ν ν' q.1))
      (S.tubeDeriv_symm_apply q (v (S.tube q))).symm

theorem shearField_ne_zero (h : S.IsPositiveNormal ν) (h' : S.IsPositiveNormal ν')
    (hv : ∀ p, v p ≠ 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (p : M) :
    S.shearField ν ν' v r p ≠ 0 := by
  by_cases hq : ∃ q, S.tube q = p
  · obtain ⟨q, rfl⟩ := hq
    intro h0
    have e := (S.shearField_tube_eq r q).symm.trans h0
    set l : EuclideanSpace ℝ (Fin 2) × ℝ := (S.tubeEquiv q).symm (v (S.tube q))
    set k := r * shearWeight q.2
    have hl := (S.bijective_tubeDeriv q).1 (e.trans (map_zero (S.tubeDeriv q)).symm)
    have hb := S.normalCoord_snd_pos h q.1
    have hb' := S.normalCoord_snd_pos h' q.1
    have hk0 : 0 ≤ k := mul_nonneg hr.1 (shearWeight_mem _).1
    have hk1 : k ≤ 1 := mul_le_one₀ hr.2 (shearWeight_mem _).1 (shearWeight_mem _).2
    have h2 : l.2 * (1 + k * (S.shearVector ν ν' q.1).2) = 0 := by
      have h2 : l.2 + k * l.2 * (S.shearVector ν ν' q.1).2 = 0 := congrArg Prod.snd hl
      linarith
    have h3 : l.2 = 0 := (mul_eq_zero.1 h2).resolve_right (ne_of_gt (by
      have e3 : (1 + k * (S.shearVector ν ν' q.1).2) * (S.normalCoord ν q.1).2 =
          (1 - k) * (S.normalCoord ν q.1).2 + k * (S.normalCoord ν' q.1).2 := by
        simp only [shearVector, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        field_simp
        ring
      refine pos_of_mul_pos_left ?_ hb.le
      rw [e3]
      rcases hk1.eq_or_lt with h1 | h1
      · rw [h1]; linarith
      · nlinarith [mul_pos (sub_pos.2 h1) hb, mul_nonneg hk0 hb'.le]))
    rw [h3, mul_zero, zero_smul, add_zero] at hl
    exact hv _ ((S.tubeDeriv_symm_apply q _).symm.trans
      ((congrArg (S.tubeDeriv q) (show l = 0 from hl)).trans (map_zero _)))
  · rw [S.shearField_of_forall_ne ν ν' fun q h => absurd ⟨q, h⟩ hq]
    exact hv p

theorem normalCoord_fst_zero (h : S.IsPositiveNormal ν) {x : S.Surface}
    (hx : x ∈ (𝓡∂ 2).boundary S.Surface) (hR : S.tube (x, 0) ∈ γ.surfaceR \ γ.annuli) :
    (S.normalCoord ν x).1 0 = 0 := by
  refine (S.tubeDeriv_apply_zero_eq_zero_iff hx 0 _).1 ?_
  refine (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0)
    (S.tubeDeriv_symm_apply (x, 0) (ν x))).trans ?_
  obtain ⟨h1, h2, -⟩ := h.2.2 x hx
  let N : EuclideanSpace ℝ (Fin 3) := ν x
  show N 0 = 0
  rcases lt_trichotomy (N 0) 0 with hlt | heq | hgt
  · exact absurd ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
      ⟨S.isBoundaryPoint_tube hx 0, hlt⟩) h1
  · exact heq
  · refine absurd ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
      ⟨S.isBoundaryPoint_tube hx 0, ?_⟩) (h2 hR)
    show (-N) 0 < 0
    simp [hgt]

theorem isBoundaryVector_shearField (h : S.IsPositiveNormal ν) (h' : S.IsPositiveNormal ν')
    (hv : γ.IsBoundaryCompatible v)
    (hS : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, S.tube (x, 0) ∉ γ.annuli) (r : ℝ) (p : M) :
    γ.IsBoundaryVector p (S.shearField ν ν' v r p) := by
  by_cases hq : ∀ q, S.tube q = p → shearWeight q.2 = 0
  · rw [S.shearField_of_forall_ne ν ν' hq]
    exact hv.2.2.1 p
  push Not at hq
  obtain ⟨⟨x, t⟩, rfl, hw⟩ := hq
  have ht : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by
    by_contra hlt
    exact hw (shearWeight_eq_zero (by linarith [not_le.1 hlt])))
  by_cases hb : (𝓡∂ 3).IsBoundaryPoint (S.tube (x, t))
  · have hx : x ∈ (𝓡∂ 2).boundary S.Surface := (S.isDecomposingTube.2.2.2.1 (x, t)).1 hb
    have hnA : S.tube (x, t) ∉ γ.annuli := fun hA =>
      hS x hx ((S.isDecomposingTube.2.2.2.2.2.1 x hx t ht).2.2.1 hA)
    have hR : S.tube (x, 0) ∈ γ.surfaceR \ γ.annuli := by
      refine ⟨?_, hS x hx⟩
      rcases γ.boundary_eq.subset (S.isBoundaryPoint_tube hx 0) with (h | h) | h
      · exact h
      · exact absurd h (hv.2.2.2 ▸ notMem_empty _)
      · obtain ⟨i, a, ha, he⟩ := mem_iUnion.1 h
        exact (hS x hx (mem_iUnion.2 ⟨i, a, Ioo_subset_Icc_self ha, he⟩)).elim
    have h0 : (S.shearTerm ν ν' r (x, t) (v (S.tube (x, t)))) 0 = 0 := by
      have hδ : S.tubeDeriv (x, t) (S.shearVector ν ν' x) 0 = 0 := by
        refine (S.tubeDeriv_apply_zero_eq_zero_iff hx t _).2 ?_
        simp [shearVector, S.normalCoord_fst_zero h hx hR, S.normalCoord_fst_zero h' hx hR]
      simp [shearTerm, hδ]
    have e := S.shearField_tube ν ν' (v := v) r (x, t)
    refine ⟨fun hP => ?_, fun hN => ?_, fun i z u hu he => (hnA (mem_iUnion.2
      ⟨i, (z, u), hu, he⟩)).elim⟩
    · refine (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hb, ?_⟩
      have := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 ((hv.2.2.1 _).1 hP)).2
      let V : EuclideanSpace ℝ (Fin 3) := v (S.tube (x, t))
      exact ((congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) e).trans
        ((congrArg (V 0 + ·) h0).trans (add_zero (V 0)))).trans_lt this
    · refine (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hb, ?_⟩
      have := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 ((hv.2.2.1 _).2.1 hN)).2
      let V : EuclideanSpace ℝ (Fin 3) := v (S.tube (x, t))
      exact ((congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (-w) 0) e).trans
        ((congrArg (fun a : ℝ => -(V 0 + a)) h0).trans
          (congrArg (fun a : ℝ => -a) (add_zero (V 0))))).trans_lt this
  · have hsub : γ.rPlus ∪ γ.rMinus ⊆ (𝓡∂ 3).boundary M := fun q hq =>
      γ.boundary_eq.ge (Or.inl (Or.inl hq))
    exact ⟨fun hP => absurd (hsub (Or.inl hP.1)) hb, fun hN => absurd (hsub (Or.inr hN.1)) hb,
      fun i z u _ he => absurd (he ▸ γ.collar_subset i (mem_range_self (z, u))) hb⟩

/-- For a surface whose boundary misses the annuli, a class is outer exactly if with every
positive normal it has a representative nowhere opposite to that normal. -/
theorem isOuter_iff_forall_normal
    (hS : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, S.tube (x, 0) ∉ γ.annuli) (s : γ.Spinc) :
    S.IsOuter s ↔ ∀ ν', S.IsPositiveNormal ν' →
      ∃ (v : ∀ p : M, TangentSpace (𝓡∂ 3) p) (hv : γ.IsBoundaryCompatible v),
        SuturedManifold.Spinc.mk γ v hv = s ∧
          ∀ x : S.Surface, ¬ SuturedManifold.IsPositiveMultiple (v (S.tube (x, 0))) (-ν' x) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨v, hv, rfl, ν, hν, hne⟩ ν' hν'
    have hF := S.continuous_shearField hν hν' hv.1
    have h1 : γ.IsBoundaryCompatible (S.shearField ν ν' v 1) :=
      ⟨hF.comp (continuous_const.prodMk continuous_id),
        S.shearField_ne_zero hν hν' hv.2.1 ⟨zero_le_one, le_rfl⟩,
        S.isBoundaryVector_shearField hν hν' hv hS 1, hv.2.2.2⟩
    refine ⟨_, h1, (Quot.sound fun y _ => ⟨S.shearField ν ν' v, hF.continuousOn, fun r hr p _ =>
      ⟨S.shearField_ne_zero hν hν' hv.2.1 hr p, S.isBoundaryVector_shearField hν hν' hv hS r p⟩,
      fun p _ => ⟨S.shearField_zero ν ν' p, rfl⟩⟩).symm, fun x => ?_⟩
    rintro ⟨c, hc, he⟩
    refine hne x ⟨c, hc, ?_⟩
    set l : EuclideanSpace ℝ (Fin 2) × ℝ := (S.tubeEquiv (x, 0)).symm (v (S.tube (x, 0)))
    set b := S.normalCoord ν x
    set b' := S.normalCoord ν' x
    have hb2 : 0 < b.2 := S.normalCoord_snd_pos hν x
    have hb'2 : 0 < b'.2 := S.normalCoord_snd_pos hν' x
    have hA : l + l.2 • S.shearVector ν ν' x = -(c • b') := by
      refine (S.bijective_tubeDeriv (x, 0)).1 ?_
      rw [map_neg, map_smul,
        show S.tubeDeriv (x, 0) b' = (show EuclideanSpace ℝ (Fin 3) from ν' x) from
        S.tubeDeriv_symm_apply _ _]
      have e := S.shearField_tube_eq (ν := ν) (ν' := ν') (v := v) 1 (x, 0)
      rw [show shearWeight 0 = 1 by simp [shearWeight], mul_one, one_mul] at e
      refine e.symm.trans (he.trans ?_)
      exact smul_neg c (show EuclideanSpace ℝ (Fin 3) from ν' x)
    have hδ : b.2 • S.shearVector ν ν' x = b' - b := by
      show b.2 • b.2⁻¹ • (b' - b) = _
      rw [smul_smul, mul_inv_cancel₀ hb2.ne', one_smul]
    have h2 := congrArg Prod.snd hA
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_neg, smul_eq_mul] at h2
    have hd2 : b.2 * (S.shearVector ν ν' x).2 = b'.2 - b.2 := congrArg Prod.snd hδ
    have hl2 : l.2 = -(c * b.2) := by
      have : l.2 * b'.2 = -(c * b.2) * b'.2 := by linear_combination b.2 * h2 - l.2 * hd2
      exact mul_right_cancel₀ hb'2.ne' this
    have hl : l = -(c • b) := by
      rw [hl2, neg_smul, mul_smul, hδ, smul_sub] at hA
      linear_combination (norm := module) hA
    have := (S.tubeDeriv_symm_apply (x, 0) (v (S.tube (x, 0)))).symm.trans
      (congrArg (S.tubeDeriv (x, 0)) hl)
    rw [map_neg, map_smul, show S.tubeDeriv (x, 0) b = (show EuclideanSpace ℝ (Fin 3) from ν x)
      from S.tubeDeriv_symm_apply _ _] at this
    exact this.trans (smul_neg c (show EuclideanSpace ℝ (Fin 3) from ν x)).symm
  · obtain ⟨v, hv, e, hne⟩ := h _ S.isPositiveNormal_fibreVelocity
    exact ⟨v, hv, e, _, S.isPositiveNormal_fibreVelocity, hne⟩

end Shear

end Sutured.DecomposingSurface
