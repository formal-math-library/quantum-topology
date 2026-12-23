/-
Bare skeins are lasagna fillings.
-/
import Canon.Lemmas.Manifold.ChartPath
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SpaceEmbedding
import Canon.Lemmas.FurtherNotions.CrossingLink
import Canon.Lemmas.FurtherNotions.Lasagna.Reparametrisation
import Canon.Lemmas.FurtherNotions.SurfaceBoundaryLoops

/-!
# Bare skeins

A skein is given by balls and a framed oriented surface properly embedded outside them, with no word
of links in the boundary spheres.  The boundary of a surface consists of circles, so the surface
crosses the sphere of each ball in a link, and the balls with the surface are those of a lasagna
filling for exactly one family of input links.

## Main definition

* `FurtherNotions.LasagnaBalls.IsBareSkein`: balls and a surface form a bare skein.

## Main results

* `FurtherNotions.LasagnaBalls.inner_mfderiv_nonneg`: a map that stays outside the unit ball turns no
  inward vector into a vector of the open half-space of the ball.
* `FurtherNotions.LasagnaBalls.exists_crosses`: a surface properly embedded outside a ball crosses its
  sphere along a link.
* `FurtherNotions.LasagnaBalls.transverse_of_crosses`: conversely, along a link in which it crosses the
  sphere the surface is transverse to the sphere and its framing tangent to it.
* `FurtherNotions.LasagnaBalls.isBareSkein_iff`: a bare skein is a filling, for unique input links.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Metric Filter

noncomputable section

namespace FurtherNotions.LasagnaBalls

universe u

open Lasagna FurtherTheorems.LinksInSpheres

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **Staying outside the ball.**  A map into `ℝ⁴` from a manifold with boundary, outside the open
unit ball and at a boundary point on the sphere, turns no inward vector there into an inward vector
of the ball. -/
theorem inner_mfderiv_nonneg {m : ℕ} [NeZero m] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace m) X] [IsManifold (𝓡∂ m) ∞ X] {g : X → E4} {x : X}
    (hg : MDifferentiableAt (𝓡∂ m) (𝓡 4) g x) (hx : ‖g x‖ = 1) (hout : ∀ᶠ y in 𝓝 x, 1 ≤ ‖g y‖)
    {v : EuclideanSpace ℝ (Fin m)} (hv : 0 ≤ v 0) :
    0 ≤ inner ℝ (show E4 from mfderiv (𝓡∂ m) (𝓡 4) g x v) (g x) := by
  obtain ⟨ε, hε, p, hp, rfl, hpv⟩ := Manifold.exists_path_Ico x hv
  have h0 : (0 : ℝ) ∈ Ico 0 ε := ⟨le_rfl, hε⟩
  have h1 : HasFDerivWithinAt (g ∘ p) ((mfderiv (𝓡∂ m) (𝓡 4) g (p 0)).comp
      (mfderivWithin 𝓘(ℝ) (𝓡∂ m) p (Ico 0 ε) 0)) (Ico 0 ε) 0 :=
    (hg.hasMFDerivAt.comp_hasMFDerivWithinAt 0
      ((hp 0 h0).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).hasFDerivWithinAt
  have hmin : IsLocalMinOn (fun t => ‖(g ∘ p) t‖ ^ 2) (Ico 0 ε) 0 := by
    have hc : Tendsto p (𝓝[Ico 0 ε] 0) (𝓝 (p 0)) := (hp 0 h0).continuousWithinAt
    filter_upwards [hc.eventually hout] with t ht
    show ‖g (p 0)‖ ^ 2 ≤ ‖g (p t)‖ ^ 2
    rw [hx]
    exact pow_le_pow_left₀ zero_le_one ht 2
  have h2 := hmin.hasFDerivWithinAt_nonneg h1.norm_sq (y := ε / 2)
    (mem_posTangentConeAt_of_segment_subset (by
      rw [zero_add, segment_eq_Icc (by positivity)]
      exact fun t ht => ⟨ht.1, ht.2.trans_lt (half_lt_self hε)⟩))
  let D : EuclideanSpace ℝ (Fin m) →L[ℝ] E4 := mfderiv (𝓡∂ m) (𝓡 4) g (p 0)
  let P : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) := mfderivWithin 𝓘(ℝ) (𝓡∂ m) p (Ico 0 ε) 0
  have h3 : P (ε / 2) = (ε / 2) • v := by
    rw [← show P 1 = v from hpv, ← map_smul, smul_eq_mul, mul_one]
  have h4 : 0 ≤ 2 • inner ℝ (g (p 0)) (D (P (ε / 2))) := h2
  rw [h3, map_smul, real_inner_smul_right, real_inner_comm, nsmul_eq_mul, Nat.cast_ofNat,
    ← mul_assoc, mul_div_cancel₀ _ two_ne_zero] at h4
  exact (mul_nonneg_iff_of_pos_left hε).1 h4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

omit [T2Space W] in
/-- **The sphere of a ball is a retract.**  A neighbourhood of it has a smooth projection onto the
sphere. -/
theorem exists_retraction (b : Ball o) : ∃ (V : Set W) (ρ : W → S3), IsOpen V ∧
    range b.sphereMap ⊆ V ∧ ContMDiffOn I (𝓡 3) ∞ ρ V ∧ ∀ p, ρ (b.sphereMap p) = p := by
  have := finiteDimensional b
  obtain ⟨U, V, f, -, hcU, hV, hVU, hf, -, hfb, -⟩ := b.exists_inverse
  have hfs : ∀ p : S3, f (b.sphereMap p) = p := fun p => hfb p (hcU (sphere_subset_closedBall p.2))
  have hdir : ∀ p : S3, direction (p : E4) = p := fun p => by
    simpa using direction_smul one_pos p
  refine ⟨V ∩ f ⁻¹' {0}ᶜ, direction ∘ f,
    hf.continuousOn.isOpen_inter_preimage hV isOpen_compl_singleton, ?_, fun x hx => ?_,
    fun p => by rw [comp_apply, hfs, hdir]⟩
  · rintro _ ⟨p, rfl⟩
    refine ⟨hVU ▸ mem_image_of_mem _ (hcU (sphere_subset_closedBall p.2)), ?_⟩
    rw [mem_preimage, hfs]
    exact ne_zero_of_mem_unit_sphere p
  · exact (contMDiffAt_direction hx.2).comp_contMDiffWithinAt x
      ((hf x hx.1).mono inter_subset_left)

omit [T2Space W] in
/-- A vector orthogonal to a point of the unit sphere is carried to a tangent vector of the sphere
of the ball. -/
theorem mem_range_mfderiv_sphereMap (b : Ball o) (p : S3) {a : E4} (ha : inner ℝ a (p : E4) = 0) :
    mfderiv (𝓡 4) I b.toFun p a ∈ LinearMap.range (mfderiv (𝓡 3) I b.sphereMap p).toLinearMap := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : a ∈ (ℝ ∙ (p : E4))ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.2 ha
  rw [← range_mvfderiv_subtypeVal (n := 3) p] at h
  obtain ⟨u, rfl⟩ := h
  exact ⟨u, CrossingLink.mfderiv_sphereMap b p u⟩

omit [T2Space W] in
/-- **Inward vectors of the surface point out of the ball.** -/
theorem exists_outward (b : Ball o) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X] {j : X → W}
    (hj : ContMDiff (𝓡∂ 2) I ∞ j) (hout : range j ∩ b.image ⊆ range b.sphereMap) {x : X} {p : S3}
    (hx : b.sphereMap p = j x) {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) :
    ∃ a : E4, 0 ≤ inner ℝ a (p : E4) ∧
      (⟨b.toFun p, mfderiv (𝓡 4) I b.toFun p a⟩ : TangentBundle I W) =
        ⟨j x, mfderiv (𝓡∂ 2) I j x v⟩ := by
  have := finiteDimensional b
  obtain ⟨U, V, f, hU, hcU, hV, hVU, hf, -, hfb, -, -, -, -, hTb⟩ := b.exists_inverse
  have hpU : (p : E4) ∈ U := hcU (sphere_subset_closedBall p.2)
  have hxV : j x ∈ V := by rw [← hx, hVU]; exact mem_image_of_mem _ hpU
  have hfx : f (j x) = p := by rw [← hx]; exact hfb p hpU
  have hfd : MDifferentiableAt I (𝓡 4) f (j x) :=
    (hf.contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
  have hjd : MDifferentiableAt (𝓡∂ 2) I j x := hj.mdifferentiableAt (by simp)
  refine ⟨mfderiv (𝓡∂ 2) (𝓡 4) (f ∘ j) x v, ?_, ?_⟩
  · have hnorm : ‖(f ∘ j) x‖ = 1 := by rw [comp_apply, hfx, norm_eq_of_mem_sphere]
    have hout' : ∀ᶠ y in 𝓝 x, 1 ≤ ‖(f ∘ j) y‖ := by
      filter_upwards [hj.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)] with y hy
      by_contra hlt
      rw [mem_preimage, hVU] at hy
      obtain ⟨q, hq, hqy⟩ := hy
      rw [not_le, comp_apply, ← hqy, hfb q hq, ← mem_ball_zero_iff] at hlt
      obtain ⟨q', hq'⟩ := hout ⟨mem_range_self y, q, ball_subset_closedBall hlt, hqy⟩
      exact b.sphereMap_notMem_image_ball q' ⟨q, hlt, hqy.trans hq'.symm⟩
    have h := inner_mfderiv_nonneg (hfd.comp x hjd) hnorm hout' hv
    rwa [comp_apply, hfx] at h
  · rw [mfderiv_comp x hfd hjd]
    have h : ∀ q : E4, q = p → (⟨b.toFun p, mfderiv (𝓡 4) I b.toFun p
        (mfderiv I (𝓡 4) f (j x) (mfderiv (𝓡∂ 2) I j x v))⟩ : TangentBundle I W) =
        ⟨b.toFun q, mfderiv (𝓡 4) I b.toFun q
          (mfderiv I (𝓡 4) f (j x) (mfderiv (𝓡∂ 2) I j x v))⟩ := by
      rintro _ rfl
      rfl
    exact (h _ hfx).trans (hTb ⟨j x, mfderiv (𝓡∂ 2) I j x v⟩ hxV)

/-- **A properly embedded surface crosses a sphere in a link.**  Let the part of a framed oriented
surface in a ball lie on its sphere and belong to the boundary, let the surface be transverse to the
sphere there and its framing tangent to it.  Then the surface crosses the sphere along a link. -/
theorem exists_crosses (b : Ball o) (S : Surface I W) {C : Set W} (hC : IsClosed C)
    (hCb : Disjoint C b.image) (hbd : S.boundary ⊆ C ∪ b.image)
    (hb : S.carrier ∩ b.image ⊆ S.boundary) (hout : S.carrier ∩ b.image ⊆ range b.sphereMap)
    (ht : ∀ x ∈ S.carrier ∩ b.image, ∃ f ∈ S.frames, f.1.proj = x ∧
      f.1 ∉ range (tangentMap (𝓡 3) I b.sphereMap))
    (hn : ∀ v ∈ S.normal, v.proj ∈ b.image → v ∈ range (tangentMap (𝓡 3) I b.sphereMap)) :
    ∃ K : SphereLink, S.Crosses b K := by
  classical
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨X, _, _, _, _, _, oX, j, ν, hj, hinj, hd, hν, hνj, hνn, hcar, hbdy, hfr, hnor⟩ :=
    S.exists_parametrization'
  obtain ⟨n, γ, hγ, hγp, hγb, hγi, hγo⟩ := exists_boundary_loops oX
  obtain ⟨V, ρ, hV, hbV, hρ, hρb⟩ := exists_retraction b
  have hcl : IsClosed b.image := b.isCompact_image.isClosed
  have hjγ : ∀ i, Continuous fun t => j (γ i t) := fun i => hj.continuous.comp (hγ i).continuous
  have hbi : ∀ i t, j (γ i t) ∈ C ∪ b.image := fun i t =>
    hbd (hbdy ▸ mem_image_of_mem j (hγb ▸ mem_iUnion.2 ⟨i, t, rfl⟩))
  -- a loop with a point in the ball stays on its sphere
  have hall : ∀ i s t, j (γ i s) ∈ b.image → j (γ i t) ∈ b.image := fun i s t hs => by
    have h1 : {t | j (γ i t) ∈ b.image} = {t | j (γ i t) ∈ C}ᶜ := by
      ext r
      exact ⟨fun h h' => disjoint_left.1 hCb h' h, fun h => (hbi i r).resolve_left h⟩
    have h2 : IsClopen {t | j (γ i t) ∈ b.image} :=
      ⟨hcl.preimage (hjγ i), h1 ▸ (hC.preimage (hjγ i)).isOpen_compl⟩
    exact (h2.eq_univ ⟨s, hs⟩).symm.subset (mem_univ t)
  let J := {i : Fin n // j (γ i 0) ∈ b.image}
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hmem : ∀ (i : J) t, j (γ i t) ∈ S.carrier ∩ b.image := fun i t =>
    ⟨hcar ▸ mem_range_self _, hall i 0 t i.2⟩
  let κ : J → ℝ → S3 := fun i t => ρ (j (γ i t))
  have hsph : ∀ (i : J) t, b.sphereMap (κ i t) = j (γ i t) := fun i t => by
    obtain ⟨p, hp⟩ := hout (hmem i t)
    show b.sphereMap (ρ (j (γ i t))) = _
    rw [← hp, hρb]
  have hVm : ∀ (i : J) t, j (γ i t) ∈ V := fun i t => hbV (hout (hmem i t))
  have hκ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (κ i) := fun i t =>
    (hρ.contMDiffAt (hV.mem_nhds (hVm i t))).comp t ((hj.comp (hγ i)) t)
  have hbs : ∀ p : S3, MDifferentiableAt (𝓡 3) I b.sphereMap p := fun p =>
    (b.mdifferentiableAt_toFun (sphere_subset_closedBall p.2)).comp p
      ((contMDiff_coe_sphere (m := ∞) p).mdifferentiableAt (by simp))
  -- velocities and framing vectors on the sphere
  have hT : ∀ (i : J) t (c : ℝ), tangentMap (𝓡 3) I b.sphereMap
      ⟨κ i t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (κ i) t (1 : ℝ)⟩ =
      ⟨j (γ i t), mfderiv (𝓡∂ 2) I j (γ i t) (c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t (1 : ℝ))⟩ := by
    intro i t c
    have h1 := tangentMap_comp_at (⟨t, c • (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) (hbs (κ i t))
      ((hκ i).mdifferentiableAt (by simp))
    have h2 := tangentMap_comp_at (⟨t, c • (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)
      (hj.mdifferentiableAt (x := γ i t) (by simp)) ((hγ i).mdifferentiableAt (by simp))
    rw [show b.sphereMap ∘ κ i = j ∘ γ i from funext (hsph i), h2] at h1
    exact (congrArg (fun w => tangentMap (𝓡 3) I b.sphereMap ⟨κ i t, w⟩)
      (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (κ i) t) c (1 : ℝ)).symm).trans (h1.symm.trans
        (congrArg (fun w => (⟨j (γ i t), mfderiv (𝓡∂ 2) I j (γ i t) w⟩ : TangentBundle I W))
          (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t) c (1 : ℝ))))
  let μ : J → ℝ → TangentBundle (𝓡 3) S3 := fun i t => tangentMap I (𝓡 3) ρ (ν (γ i t))
  have hμ : ∀ i t, tangentMap (𝓡 3) I b.sphereMap (μ i t) = ν (γ i t) := fun i t => by
    obtain ⟨w, hw⟩ := hn (ν (γ i t)) (hnor ▸ mem_range_self _) ((hνj _).symm ▸ (hmem i t).2)
    have h1 := tangentMap_comp_at w
      ((hρ.contMDiffAt (hV.mem_nhds (hbV (mem_range_self w.proj)))).mdifferentiableAt (by simp))
      (hbs w.proj)
    rw [show ρ ∘ b.sphereMap = id from funext hρb, tangentMap_id, id, hw] at h1
    rw [← hw]
    exact congrArg _ h1.symm
  have hμs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ (μ i) := fun i t => by
    have h1 := (hρ.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hV.uniqueMDiffOn).contMDiffAt
      ((hV.preimage (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds
        (x := ν (γ i t)) (show (ν (γ i t)).proj ∈ V by rw [hνj]; exact hVm i t))
    refine (h1.comp t ((hν.comp (hγ i)) t)).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    have hr : (ν (γ i r)).proj ∈ V := by rw [hνj]; exact hVm i r
    exact (tangentMapWithin_eq_tangentMap (hV.uniqueMDiffOn _ hr)
      ((hρ.contMDiffAt (hV.mem_nhds hr)).mdifferentiableAt (by simp))).symm
  have hvel : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t (1 : ℝ) ≠ 0 := fun i t h => by
    obtain ⟨B, -, hB, -⟩ := hγo i t
    exact B.ne_zero 1 (hB.trans h)
  let K : Knot.Link (𝓡 3) S3 (Fintype.card J) :=
    { toFun := fun k => κ (e k)
      contMDiff' := fun k => hκ (e k)
      periodic' := fun k t => by
        show ρ (j (γ (e k) _)) = ρ (j (γ (e k) t))
        rw [hγp]
      mfderiv_ne_zero' := fun k t h => by
        refine hvel (e k) t (hd _ ?_)
        have h1 := eq_of_heq (Bundle.TotalSpace.ext_iff.1 (hT (e k) t 1)).2
        rw [one_smul, one_smul, h] at h1
        exact h1.symm.trans ((map_zero (mfderiv (𝓡 3) I b.sphereMap (κ (e k) t))).trans
          (map_zero (mfderiv (𝓡∂ 2) I j (γ (e k) t))).symm)
      injective' := fun k l s t h => by
        have h1 := hinj ((hsph (e k) s).symm.trans ((congrArg b.sphereMap h).trans (hsph (e l) t)))
        obtain ⟨h2, h3⟩ := hγi _ _ _ _ h1
        exact ⟨e.injective (Subtype.ext h2), h3⟩ }
  let L : SphereLink := ⟨_, _, _, K, fun k => μ (e k), fun k => hμs (e k), fun k t => by
      show tangentMap I (𝓡 3) ρ (ν (γ (e k) _)) = tangentMap I (𝓡 3) ρ (ν (γ (e k) t))
      rw [hγp], fun k t => congrArg ρ (hνj _), fun k t c h => by
      refine hνn (γ (e k) t) (c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ (e k)) t (1 : ℝ)) ?_
      exact (hμ (e k) t).symm.trans ((congrArg _ h).trans (hT (e k) t c)), rfl, rfl⟩
  refine ⟨L, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, p, rfl⟩
      have hp : b.sphereMap p ∈ b.image := ⟨p, sphere_subset_closedBall p.2, rfl⟩
      obtain ⟨s, hs, hsp⟩ := hbdy ▸ hb ⟨hx, hp⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hγb ▸ hs)
      have hi : j (γ i 0) ∈ b.image := hall i t 0 (hsp ▸ hp)
      refine ⟨κ (e (e.symm ⟨i, hi⟩)) t, ⟨_, ⟨e.symm ⟨i, hi⟩, t, 1, one_pos, rfl⟩, rfl⟩, ?_⟩
      rw [e.apply_symm_apply, hsph, hsp]
    · rintro _ ⟨_, ⟨_, ⟨k, t, c, -, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(hsph (e k) t).symm ▸ (hmem (e k) t).1, mem_range_self _⟩
  · rintro _ ⟨k, t, c, hc, rfl⟩
    obtain ⟨B, hB0, hB1, hBo⟩ := hγo (e k) t
    obtain ⟨a, ha, hae⟩ := exists_outward b hj (hcar ▸ hout) (hsph (e k) t) hB0.le
    refine ⟨a, lt_of_le_of_ne ha fun h0 => ?_, ?_⟩
    · obtain ⟨f, hf, hfx, hfn⟩ := ht _ (hmem (e k) t)
      rw [hfr] at hf
      obtain ⟨s, B', -, rfl⟩ := hf
      obtain rfl : s = γ (e k) t := hinj hfx
      let D : TangentSpace (𝓡∂ 2) (γ (e k) t) →L[ℝ] E := mfderiv (𝓡∂ 2) I j (γ (e k) t)
      let R : Submodule ℝ E :=
        LinearMap.range (mfderiv (𝓡 3) I b.sphereMap (κ (e k) t)).toLinearMap
      have h1 : ∀ i, D (B i) ∈ R := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · rw [← show _ = D (B 0) from eq_of_heq (Bundle.TotalSpace.ext_iff.1 hae).2]
          exact mem_range_mfderiv_sphereMap b _ h0.symm
        · have h2 := eq_of_heq (Bundle.TotalSpace.ext_iff.1 (hT (e k) t 1)).2
          rw [one_smul, one_smul, ← hB1] at h2
          exact ⟨_, h2⟩
      obtain ⟨w, hw⟩ : D (B' 0) ∈ R := by
        rw [← B.sum_repr (B' 0), map_sum]
        exact Submodule.sum_mem _ fun i _ => by
          rw [map_smul]
          exact R.smul_mem _ (h1 i)
      exact hfn ⟨⟨κ (e k) t, w⟩, Bundle.TotalSpace.ext (hsph (e k) t) (heq_of_eq hw)⟩
    · rw [hae, hT, hfr]
      refine ⟨γ (e k) t, B.unitsSMul ![1, Units.mk0 c hc.ne'], ?_, ?_⟩
      · rw [Basis.orientation_unitsSMul, ← hBo]
        exact Module.Ray.units_smul_of_pos _ (by simpa using hc) _
      · simp [Basis.unitsSMul_apply, hB1]
  · rintro _ ⟨_, ⟨k, t, rfl⟩, rfl⟩
    rw [hμ, hnor]
    exact mem_range_self _

/-- **Conversely**, a surface that crosses the sphere of a ball along a link is transverse to the
sphere there, and its framing is tangent to the sphere. -/
theorem transverse_of_crosses {b : Ball o} {S : Surface I W} {K : SphereLink} (h : S.Crosses b K)
    {p : S3} (hp : b.sphereMap p ∈ S.carrier) :
    (∃ f ∈ S.frames, f.1.proj = b.sphereMap p ∧ f.1 ∉ range (tangentMap (𝓡 3) I b.sphereMap)) ∧
      ∀ v ∈ S.normal, v.proj = b.sphereMap p → v ∈ range (tangentMap (𝓡 3) I b.sphereMap) := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨q, hq, hqp⟩ := h.1.subset ⟨hp, mem_range_self p⟩
  rw [← hqp]
  constructor
  · obtain ⟨⟨q, x⟩, hv, rfl⟩ := hq
    obtain ⟨a, ha, hf⟩ := h.2.1 _ hv
    refine ⟨_, hf, rfl, ?_⟩
    rintro ⟨⟨q', w⟩, hw⟩
    obtain rfl : q' = q := Subtype.ext ((CrossingLink.injective_ball b).1
      (sphere_subset_closedBall q'.2) (sphere_subset_closedBall q.2)
      (congrArg Bundle.TotalSpace.proj hw))
    have hwa := (CrossingLink.injective_ball b).2 q' (sphere_subset_closedBall q'.2)
      ((CrossingLink.mfderiv_sphereMap b q' w).symm.trans
        (eq_of_heq (Bundle.TotalSpace.ext_iff.1 hw).2))
    exact ha.ne' (CrossingLink.inner_eq_zero q' w hwa)
  · obtain ⟨w, hw, rfl⟩ := K.exists_mem_framing hq
    have hwn := h.2.2 (mem_image_of_mem _ hw)
    obtain ⟨X, _, _, _, _, _, -, j, ν, -, hinj, -, -, hνj, -, -, -, -, hn⟩ :=
      S.exists_parametrization'
    rw [hn] at hwn ⊢
    obtain ⟨s, hs⟩ := hwn
    rintro _ ⟨s', rfl⟩ hv
    have hss : s = s' := hinj (by
      rw [← hνj s, ← hνj s', hs, hv]
      rfl)
    exact ⟨w, by rw [← hs, hss]⟩

variable {ι : Type} {b : ι → Ball o} {S : Surface I W} {bd : OrientedFramedLink I W}

/-- A **bare skein**: balls `b` and a framed oriented surface `S` properly embedded outside their
interiors, with the link `bd` on the boundary of `W`.  Only the balls and the surface are named: no
links in the boundary spheres, and nothing that depends on the parametrisations of the balls. -/
structure IsBareSkein (b : ι → Ball o) (S : Surface I W) (bd : OrientedFramedLink I W) : Prop where
  /-- The balls are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (b i).image (b j).image
  /-- The surface lies outside the interiors of the balls. -/
  disjoint_interior : ∀ i, Disjoint S.carrier (interior (b i).image)
  /-- It meets the boundary of what remains of `W` exactly in its own boundary. -/
  inter_eq_boundary : S.carrier ∩ (I.boundary W ∪ ⋃ i, (b i).image) = S.boundary
  /-- On the boundary of `W` its boundary is `bd`. -/
  inter_boundary : S.carrier ∩ I.boundary W = bd.carrier
  /-- At `bd`, (some vector pointing out of `W`, the direction of `bd`) is positive. -/
  crosses_boundary : ∀ v ∈ bd.tangents, ∃ a : E,
    -a ∈ interior (posTangentConeAt (range I) (extChartAt I v.proj v.proj)) ∧
    ((⟨v.proj, a⟩ : TangentBundle I W), v) ∈ S.frames
  /-- The framing of `bd` is that of the surface, and is tangent to the boundary of `W`. -/
  framing_boundary : bd.framing ⊆ {v ∈ S.normal | v.2 ∈ Manifold.boundaryTangentSpace I v.1}
  /-- The surface is transverse to the spheres of the balls. -/
  transverse : ∀ i, ∀ x ∈ S.carrier ∩ (b i).image, ∃ f ∈ S.frames, f.1.proj = x ∧
    f.1 ∉ range (tangentMap (𝓡 3) I (b i).sphereMap)
  /-- Its framing is tangent to the spheres there. -/
  framing_tangent : ∀ i, ∀ v ∈ S.normal, v.proj ∈ (b i).image →
    v ∈ range (tangentMap (𝓡 3) I (b i).sphereMap)

/-- The surface of a bare skein crosses the sphere of each ball along a link. -/
theorem IsBareSkein.exists_crosses [Finite ι] (h : IsBareSkein b S bd) (i : ι) :
    ∃ K : SphereLink, S.Crosses (b i) K := by
  have hint : Disjoint (I.boundary W) (b i).image := by
    refine disjoint_left.2 fun x hx hxb => ?_
    obtain ⟨U, -, hcU, -, -, -, hU⟩ := (b i).exists_open'
    obtain ⟨p, hp, rfl⟩ := hxb
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hU p (hcU hp)) hx
  have hsub : S.carrier ∩ (b i).image ⊆ S.boundary := h.inter_eq_boundary ▸
    inter_subset_inter_right _ ((subset_iUnion (fun k => (b k).image) i).trans subset_union_right)
  refine LasagnaBalls.exists_crosses (b i) S
    (C := I.boundary W ∪ ⋃ k : {k // k ≠ i}, (b k).image)
    ((I.isClosed_boundary (n := ∞) (by simp)).union
      (isClosed_iUnion_of_finite fun k => (b k).isCompact_image.isClosed))
    (hint.union_left (disjoint_iUnion_left.2 fun k => h.disjoint k.2)) ?_ hsub (fun x hx => ?_)
    (h.transverse i) (h.framing_tangent i)
  · rintro x hx
    obtain hx | hx := (h.inter_eq_boundary.symm.subset hx).2
    · exact Or.inl (Or.inl hx)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      by_cases hki : k = i
      · exact Or.inr (hki ▸ hk)
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩))
  · rw [range_sphereMap]
    exact ⟨hx.2, disjoint_left.1 (h.disjoint_interior i) hx.1⟩

/-- **Bare skeins are fillings.**  Balls and a surface form a bare skein exactly when they are those
of a filling, and then the input links are unique. -/
theorem isBareSkein_iff [Finite ι] : IsBareSkein b S bd ↔
    ∃! L : ι → SphereLink, ∃ F : Filling o bd L, F.ball = b ∧ F.surface = S := by
  constructor
  · intro h
    have himage : ∀ i, S.carrier ∩ (b i).image = S.carrier ∩ range (b i).sphereMap := fun i => by
      refine Subset.antisymm (fun x hx => ⟨hx.1, ?_⟩) fun x hx => ⟨hx.1, ?_⟩
      · rw [range_sphereMap]
        exact ⟨hx.2, disjoint_left.1 (h.disjoint_interior i) hx.1⟩
      · obtain ⟨p, hp⟩ := hx.2
        exact ⟨p, sphere_subset_closedBall p.2, hp⟩
    choose L hL using h.exists_crosses
    refine ⟨L, ⟨⟨b, S, h.disjoint, fun i => (himage i).trans (hL i).1, hL, h.inter_boundary,
      h.crosses_boundary, h.framing_boundary, ?_, ()⟩, rfl, rfl⟩, ?_⟩
    · rw [← h.inter_eq_boundary, inter_union_distrib_left, h.inter_boundary, inter_iUnion]
      exact congrArg _ (iUnion_congr fun i => (himage i).trans (hL i).1)
    · rintro L' ⟨F, rfl, rfl⟩
      exact funext fun i => CrossingLink.eq_of_crosses (F.crosses' i) (hL i)
  · rintro ⟨L, ⟨F, rfl, rfl⟩, -⟩
    have hsph : ∀ i, ∀ x ∈ F.surface.carrier ∩ (F.ball i).image,
        ∃ p, (F.ball i).sphereMap p = x := fun i => by
      rw [F.inter_image']
      exact fun _ ⟨p, _, hp⟩ => ⟨p, hp⟩
    refine ⟨F.disjoint', fun i => disjoint_left.2 fun x hx hxi => ?_, ?_, F.inter_boundary',
      F.crosses_boundary', F.framing_boundary', fun i x hx => ?_, fun i v hv hvi => ?_⟩
    · have hxr := hsph i x ⟨hx, interior_subset hxi⟩
      exact (range_sphereMap (F.ball i) ▸ hxr : x ∈ (F.ball i).image \ _).2 hxi
    · rw [inter_union_distrib_left, inter_iUnion, F.inter_boundary', F.boundary_eq',
        iUnion_congr F.inter_image']
    · obtain ⟨p, rfl⟩ := hsph i x hx
      exact (transverse_of_crosses (F.crosses' i) hx.1).1
    · have hvc := F.surface.proj_mem_carrier_of_mem_normal hv
      obtain ⟨p, hp⟩ := hsph i _ ⟨hvc, hvi⟩
      exact (transverse_of_crosses (F.crosses' i) (hp ▸ hvc)).2 v hv hp.symm

end FurtherNotions.LasagnaBalls

end
