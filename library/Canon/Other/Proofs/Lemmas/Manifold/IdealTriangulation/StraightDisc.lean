import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BandCoord
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.StraightFace
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Push
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The closed disc as a straightened face

The closed disc parametrises a face so that near each point over an interior edge it is read
smoothly, up to the circle, in a band along the edge. Its open part is a plane in the open face.

## Main declarations

* `Canon.IdealTriangulation.StraightDisc`
* `Canon.IdealTriangulation.exists_straightDisc`
* `Canon.IdealTriangulation.StraightDisc.snd_fderiv_eq_zero`: the band coordinate carries the
  tangent of the circle along the edge.
-/

noncomputable section

open Set Filter Metric Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A parametrisation of a face by the closed disc that is smooth inside and, read in bands along
the interior edges, up to these edges. -/
structure StraightDisc (f : Fin T.numFaces) where
  /-- The parametrisation of the triangle. -/
  toFun : ℂ → EuclideanSpace ℝ (Fin 2)
  continuousOn : ContinuousOn toFun (closedBall 0 1)
  injOn : InjOn toFun (closedBall 0 1)
  image_ball : toFun '' ball 0 1 = stdTriangleInterior
  image_closedBall : toFun '' closedBall 0 1 = stdTriangle
  contDiffOn : ContDiffOn ℝ ∞ toFun (ball 0 1)
  bijective_fderiv : ∀ z ∈ ball (0 : ℂ) 1, Bijective (fderiv ℝ toFun z)
  exists_band : ∀ m, (T.edge (T.side f m)).IsInterior → ∃ B : T.SideBand (f, m),
    ∀ s ζ, ‖ζ‖ = 1 → toFun ζ = B.toHalfBand.lift (s, 0) →
      ∃ G : ℂ → ℝ × ℝ, (∀ᶠ w in 𝓝 ζ, ContDiffAt ℝ ∞ G w) ∧ G ζ = (s, 0) ∧
        Bijective (fderiv ℝ G ζ) ∧
        ∀ᶠ w in 𝓝[closedBall 0 1] ζ, 0 ≤ (G w).2 ∧ B.toHalfBand.lift (G w) = toFun w

/-- Every face has a straightened disc. -/
theorem exists_straightDisc (f : Fin T.numFaces) : Nonempty (T.StraightDisc f) := by
  classical
  choose B _ using fun m : {m // (T.edge (T.side f m)).IsInterior} =>
    T.exists_sideBand (p := (f, m.1)) m.2 isOpen_univ (subset_univ _)
  obtain ⟨F, hc, hi, him, hcl, hd, hdF, hG⟩ :=
    T.exists_straightFace_sides f (side := Subtype.val) Subtype.val_injective
      fun m : {m // (T.edge (T.side f m)).IsInterior} => (B m).toHalfBand
  exact ⟨⟨F, hc, hi, him, hcl, hd, fun z hz => (hdF z hz).1,
    fun m hm => ⟨B ⟨m, hm⟩, fun s ζ => hG ⟨m, hm⟩ s ζ⟩⟩⟩

namespace StraightDisc

variable {T} {f : Fin T.numFaces} (D : T.StraightDisc f)

/-- The disc on the surface. -/
def disc (z : ℂ) : S.carrier := T.face f (D.toFun z)

/-- The open disc goes into the open face. -/
lemma disc_mem_openFace {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : D.disc z ∈ T.openFace f :=
  mem_image_of_mem _ (D.image_ball ▸ mem_image_of_mem _ hz)

/-- A point of the circle goes to the boundary of the triangle. -/
lemma toFun_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    D.toFun z ∈ stdTriangle \ stdTriangleInterior := by
  refine ⟨D.image_closedBall.subset (mem_image_of_mem _ (sphere_subset_closedBall hz)), fun h => ?_⟩
  obtain ⟨w, hw, e⟩ := D.image_ball.superset h
  rw [D.injOn (ball_subset_closedBall hw) (sphere_subset_closedBall hz) e] at hw
  simp [mem_sphere.1 hz] at hw

/-- A point over a side is on the circle. -/
lemma norm_eq_one {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {m : Fin 3}
    (h : D.toFun z ∈ stdTriangleSide m) : ‖z‖ = 1 := by
  refine (mem_closedBall_zero_iff.1 hz).eq_of_not_lt fun hlt => ?_
  exact (stdTriangleSide_subset_boundary m h).2
    (D.image_ball.subset (mem_image_of_mem _ (mem_ball_zero_iff.2 hlt)))

/-- The circle goes to the skeleton. -/
lemma disc_mem_skeleton {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : D.disc z ∈ T.skeleton := by
  by_cases hv : ∃ j, D.toFun z = stdTriangleVertex j
  · obtain ⟨j, hj⟩ := hv
    exact .inl (show T.face f (D.toFun z) ∈ S.marked by
      rw [hj]; exact T.face_vertex_mem_marked f j)
  · obtain ⟨m, hm⟩ := exists_mem_stdTriangleSide (D.toFun_sphere hz) fun j h => hv ⟨j, h⟩
    exact .inr (mem_iUnion.2 ⟨_, (T.face_side f m).mapsTo hm⟩)

/-- The disc is continuous. -/
lemma continuousOn_disc : ContinuousOn D.disc (closedBall 0 1) :=
  (T.face_continuousOn f).comp D.continuousOn fun _ hz =>
    D.image_closedBall ▸ mem_image_of_mem _ hz

/-- The open disc is embedded. -/
lemma injOn_disc : InjOn D.disc (ball 0 1) := fun _ hz _ hw h =>
  D.injOn (ball_subset_closedBall hz) (ball_subset_closedBall hw)
    (T.face_injOn f (D.image_ball ▸ mem_image_of_mem _ hz) (D.image_ball ▸ mem_image_of_mem _ hw) h)

/-- The open disc read as a plane. -/
def planeDisc (q : ℝ × ℝ) : ℂ :=
  OpenPartialHomeomorph.univUnitBall (Complex.equivRealProdCLM.symm q)

/-- The plane chart of the open disc is smooth. -/
lemma contDiff_planeDisc : ContDiff ℝ ∞ planeDisc :=
  OpenPartialHomeomorph.contDiff_univUnitBall.comp Complex.equivRealProdCLM.symm.contDiff

/-- The inverse of the plane chart of the open disc. -/
def planeDiscInv (z : ℂ) : ℝ × ℝ :=
  Complex.equivRealProdCLM ((OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm z)

/-- The inverse of the plane chart is smooth. -/
lemma contDiffOn_planeDiscInv : ContDiffOn ℝ ∞ planeDiscInv (ball 0 1) :=
  Complex.equivRealProdCLM.contDiff.comp_contDiffOn
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm

/-- The plane goes onto the open disc. -/
lemma planeDisc_mem (q : ℝ × ℝ) : planeDisc q ∈ ball (0 : ℂ) 1 :=
  OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)

/-- The inverse undoes the plane chart. -/
lemma planeDiscInv_planeDisc (q : ℝ × ℝ) : planeDiscInv (planeDisc q) = q := by
  rw [planeDiscInv, planeDisc, OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ _)]
  exact Complex.equivRealProdCLM.apply_symm_apply q

/-- The plane chart undoes the inverse. -/
lemma planeDisc_planeDiscInv {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    planeDisc (planeDiscInv z) = z := by
  rw [planeDiscInv, planeDisc, ContinuousLinearEquiv.symm_apply_apply]
  exact OpenPartialHomeomorph.univUnitBall.right_inv hz

/-- The open face is a smooth plane through the disc. -/
lemma exists_plane : ∃ Ψ : ℝ × ℝ → S.punctured, IsOpenEmbedding Ψ ∧
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Ψ ∧
    (∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ q)) ∧
    ∀ q, (Ψ q : S.carrier) = D.disc (planeDisc q) := by
  set ψ : ℝ × ℝ → ℂ := fun q => planeToComplex (D.toFun (planeDisc q))
  have hψ : ContDiff ℝ ∞ ψ := planeToComplex.contDiff.comp
    (D.contDiffOn.comp_contDiff contDiff_planeDisc planeDisc_mem)
  have hbij : ∀ q, Bijective (fderiv ℝ ψ q) := fun q => by
    have hF := ((D.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (planeDisc_mem q))).differentiableAt
      (by simp)).hasFDerivAt
    have hP := (contDiff_planeDisc.differentiable (by simp) q).hasFDerivAt
    have hI := ((contDiffOn_planeDiscInv.contDiffAt
      (isOpen_ball.mem_nhds (planeDisc_mem q))).differentiableAt (by simp)).hasFDerivAt
    have hid := (hI.comp q hP).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq (Eventually.of_forall planeDiscInv_planeDisc))
    have hi : Injective (fderiv ℝ planeDisc q) := fun v w h => by
      simpa [h] using (DFunLike.congr_fun hid v).symm.trans
        ((congrArg _ h).trans (DFunLike.congr_fun hid w))
    have hPb : Bijective (fderiv ℝ planeDisc q) :=
      ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ planeDisc q).toLinearMap) (by simp [Complex.finrank_real_complex])).1 hi⟩
    rw [show fderiv ℝ ψ q = _ from (planeToComplex.hasFDerivAt.comp q (hF.comp q hP)).fderiv]
    exact planeToComplex.bijective.comp ((D.bijective_fderiv _ (planeDisc_mem q)).comp hPb)
  have hopen : IsOpenMap ψ := isOpenMap_of_hasStrictFDerivAt_equiv
    (f' := fun q => ContinuousLinearEquiv.ofBijective (fderiv ℝ ψ q)
      (LinearMap.ker_eq_bot.2 (hbij q).1) (LinearMap.range_eq_top.2 (hbij q).2)) fun q => by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hψ.contDiffAt.hasStrictFDerivAt (by simp)
  have hinj : Injective ψ := fun q q' h => by
    have := D.injOn (ball_subset_closedBall (planeDisc_mem q))
      (ball_subset_closedBall (planeDisc_mem q')) (planeToComplex.injective h)
    rw [← planeDiscInv_planeDisc q, this, planeDiscInv_planeDisc]
  obtain ⟨Ψ, hΨo, hΨs, hΨd, hΨ⟩ := T.exists_plane_in_face f
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hψ.continuous hinj hopen) hψ hbij
    (range_subset_iff.2 fun q => mem_image_of_mem planeToComplex
      (D.image_ball ▸ mem_image_of_mem _ (planeDisc_mem q)))
  exact ⟨Ψ, hΨo, hΨs, hΨd, fun q => (hΨ q).trans (by simp [ψ, disc])⟩

/-- A curve in the open face has a smooth lift to the open disc, immersed where the curve is. -/
lemma contDiffAt_of_disc {γ : ℝ → S.carrier} {u : ℝ → ℂ} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ γ t) (hu : ∀ᶠ s in 𝓝 t, u s ∈ ball (0 : ℂ) 1)
    (he : ∀ᶠ s in 𝓝 t, D.disc (u s) = γ s) :
    ContDiffAt ℝ ∞ u t ∧ (curveVelocity (𝓡∂ 2) γ t ≠ 0 → deriv u t ≠ 0) := by
  obtain ⟨Ψ, hΨo, hΨs, hΨd, hΨ⟩ := D.exists_plane
  set P : ℝ × ℝ → S.carrier := fun q => (Ψ q : S.carrier)
  have hPo : IsOpenEmbedding P := S.punctured.isOpen.isOpenEmbedding_subtypeVal.comp hΨo
  have hPs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ P := contMDiff_subtype_val.comp hΨs
  set q₀ := planeDiscInv (u t)
  have hPd : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) P q₀) := by
    rw [show P = Subtype.val ∘ Ψ from rfl, mfderiv_comp q₀
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((hΨs q₀).mdifferentiableAt (by simp))]
    exact ((ManifoldOrientation.isOrientationPreserving_restrict S.orientation
      S.punctured).injective_mfderiv _).comp (hΨd q₀).1
  have hev : ∀ᶠ s in 𝓝 t, γ s = P (planeDiscInv (u s)) := by
    filter_upwards [hu, he] with s hs hs'
    rw [← hs']
    exact ((hΨ _).trans (by rw [planeDisc_planeDiscInv hs])).symm
  have h0 : γ t = P q₀ := hev.self_of_nhds
  set Q := invFun P
  have hQP : ∀ q, Q (P q) = q := leftInverse_invFun hPo.injective
  have hQ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ Q (P q₀) := by
    refine MarkedSurface.contMDiffAt_of_rightInverse (by simp) (hPs q₀) hPd ?_ (hQP q₀) ?_
    · refine ((hPo.toOpenPartialHomeomorph P).continuousAt_symm (by simp)).congr ?_
      filter_upwards [hPo.isOpen_range.mem_nhds (mem_range_self q₀)] with y ⟨w, hw⟩
      subst hw
      rw [hQP]
      exact hPo.toOpenPartialHomeomorph_left_inv
    · filter_upwards [hPo.isOpen_range.mem_nhds (mem_range_self q₀)] with y ⟨w, hw⟩
      subst hw
      rw [hQP]
  have hQγ : ContDiffAt ℝ ∞ (Q ∘ γ) t := ((h0.symm ▸ hQ).comp t hγ).contDiffAt
  have heq : u =ᶠ[𝓝 t] planeDisc ∘ (Q ∘ γ) := by
    filter_upwards [hev, hu] with s hs hs'
    rw [comp_apply, comp_apply, hs, hQP, planeDisc_planeDiscInv hs']
  refine ⟨(contDiff_planeDisc.contDiffAt.comp t hQγ).congr_of_eventuallyEq heq, fun hv hd => hv ?_⟩
  have hq : HasDerivAt (planeDiscInv ∘ u) 0 t := by
    have hI := ((contDiffOn_planeDiscInv.contDiffAt
      (isOpen_ball.mem_nhds hu.self_of_nhds)).differentiableAt (by simp)).hasFDerivAt
    have := hI.comp_hasDerivAt t
      (hd ▸ (((contDiff_planeDisc.contDiffAt.comp t hQγ).congr_of_eventuallyEq
        heq).differentiableAt (by simp)).hasDerivAt : HasDerivAt u 0 t)
    simpa using this
  have h1 := ((hPs q₀).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (f := planeDiscInv ∘ u) hq.hasFDerivAt.hasMFDerivAt
  rw [curveVelocity, (h1.congr_of_eventuallyEq hev).mfderiv]
  show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) P q₀ ((1 : ℝ) • (0 : ℝ × ℝ)) = _
  rw [smul_zero]
  exact map_zero _

/-- Read in the band, the tangent of the circle is along the edge. -/
lemma snd_fderiv_eq_zero {m : Fin 3} (B : T.HalfBand (f, m)) {G : ℂ → ℝ × ℝ} {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) (hG : DifferentiableAt ℝ G ζ)
    (hev : ∀ᶠ w in 𝓝[closedBall 0 1] ζ, 0 ≤ (G w).2 ∧ B.lift (G w) = D.toFun w)
    {v : ℂ} (hv : (v * conj ζ).re = 0) : (fderiv ℝ G ζ v).2 = 0 := by
  set c : ℝ → ℂ := fun θ => ζ * Complex.exp ((θ : ℂ) * Complex.I)
  have hc : ∀ θ, ‖c θ‖ = 1 := fun θ => by simp [c, hζ, Complex.norm_exp_ofReal_mul_I]
  have hcd : HasDerivAt c (ζ * Complex.I) 0 := by
    have h0 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I
    simpa [c] using h0.cexp.const_mul ζ
  have hc0 : c 0 = ζ := by simp [c]
  have hd : HasDerivAt (fun θ => (G (c θ)).2) (fderiv ℝ G ζ (ζ * Complex.I)).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
      ((hc0.symm ▸ hG.hasFDerivAt : HasFDerivAt G _ (c 0)).comp_hasDerivAt 0 hcd)
  have hI : (fderiv ℝ G ζ (ζ * Complex.I)).2 = 0 := by
    refine hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    have ht : Tendsto c (𝓝 0) (𝓝[closedBall 0 1] ζ) := tendsto_nhdsWithin_iff.2
      ⟨hc0 ▸ hcd.continuousAt.tendsto, Eventually.of_forall fun θ => by simp [hc θ]⟩
    filter_upwards [ht.eventually hev] with θ hθ
    refine le_antisymm (not_lt.1 fun hpos => ?_) hθ.1
    exact (D.toFun_sphere (z := c θ) (by simp [hc θ])).2
      (hθ.2 ▸ (B.lift_mem_sector hpos).1)
  have hdec : v = (v * conj ζ).im • (ζ * Complex.I) := by
    have h1 : conj ζ * ζ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; simp
    calc v = v * conj ζ * ζ := by rw [mul_assoc, h1, mul_one]
      _ = _ := by
        rw [show v * conj ζ = ((v * conj ζ).im : ℂ) * Complex.I from Complex.ext (by simp [hv])
          (by simp)]
        simp only [Complex.real_smul, Complex.mul_im, Complex.I_im, Complex.I_re,
          Complex.ofReal_re, Complex.ofReal_im]
        ring_nf
  rw [hdec, map_smul, Prod.smul_snd, hI, smul_zero]

end StraightDisc

end Canon.IdealTriangulation

end
