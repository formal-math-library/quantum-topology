import Canon.Other.Proofs.Lemmas.FiniteType.Box.Straightening
import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.SphereComplementConnected
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# Framed links under maps of the sphere

A homeomorphism of the sphere which is an orientation-preserving diffeomorphism off finitely many
points carries framed links missing these points to isotopic ones. The points and the preimage of
the pole are pushed beyond a ball round the link; inside, a positive embedding of space is the
end of an ambient isotopy.

## Main results

* `Canon.AmbientIsotopy.exists_eventuallyEq_sphereHomeomorph`,
  `Canon.SpatialFramedLink.isIsotopic_of_sphereHomeomorph`.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree

namespace AmbientIsotopy

/-- A positive embedding of a ball agrees on a much smaller ball with the end of an ambient
isotopy. -/
theorem exists_eqOn_closedBall {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hR : 0 < R) (hφ : ContDiffOn ℝ ∞ φ (ball 0 (6 * R))) (hinj : InjOn φ (ball 0 (6 * R)))
    (hdet : ∀ x ∈ ball 0 (6 * R), 0 < (fderiv ℝ φ x).det) :
    ∃ ψ : AmbientIsotopy, EqOn (ψ.toFun 1) φ (closedBall 0 R) := by
  set u := Skein.boxMap R R
  have hu : ∀ q, u q ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (6 * R) := fun q => by
    obtain ⟨a, b, c⟩ := Skein.abs_boxMap_lt hR.ne' hR.ne' q
    rw [abs_of_pos hR] at a b c
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' (by positivity),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (u q 0), abs_nonneg (u q 1), abs_nonneg (u q 2)]
  have hus := Skein.contDiff_boxMap R R
  have hub : ∀ q, Bijective (differential (𝓡 3) (𝓡 3) u q) := fun q => by
    rw [Skein.Closure.differential_eq_fderiv]
    exact Skein.bijective_fderiv_boxMap hR.ne' hR.ne' q
  have huo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) u := fun q =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => hus.contMDiff.contMDiffAt.of_le (by simp)) (fun y _ => hub y) (mem_univ 0)
      (Skein.preservesOrientationAt_boxMap hR.ne' hR) (mem_univ q)
  have hat : ∀ q, ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ (u q) := fun q =>
    (hφ.contDiffAt (isOpen_ball.mem_nhds (hu q))).contMDiffAt
  have hp : Skein.IsPositiveEmbedding (standardOrientation 3) (φ ∘ u) := by
    refine Skein.isPositiveEmbedding_of_isOrientationPreserving
      (fun q => (hat q).comp q hus.contMDiff.contMDiffAt)
      (fun p q h => Skein.injective_boxMap hR.ne' hR.ne' (hinj (hu p) (hu q) h)) fun q => ?_
    exact PreservesOrientationAt.comp
      (GraphSplitting.preservesOrientationAt_iff_det_pos.2 (hdet _ (hu q))) (huo q)
      ((hat q).mdifferentiableAt (by simp)) (hus.contMDiff.mdifferentiableAt (by simp))
  have hpu : Skein.IsPositiveEmbedding (standardOrientation 3) u :=
    Skein.isPositiveEmbedding_of_isOrientationPreserving hus.contMDiff
      (Skein.injective_boxMap hR.ne' hR.ne') huo
  have hB : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := isCompact_closedBall _ _
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_eqOn_id hp hB
  obtain ⟨χ, hχ⟩ := exists_ambientIsotopy_eqOn_id hpu hB
  refine ⟨χ.trans ψ.symm, fun x hx => ?_⟩
  rw [mem_closedBall_zero_iff] at hx
  have hy : ‖R⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), inv_mul_le_iff₀ hR, mul_one]
    exact hx
  have hux : u (R⁻¹ • x) = x := by
    have hi : ∀ i, |(R⁻¹ • x) i| ≤ 1 := fun i => (PiLp.norm_apply_le _ i).trans hy
    have hs : ∀ i, R * Skein.Torus.squash ((R⁻¹ • x) i) = x i := fun i => by
      rw [Skein.Torus.squash_eq_self (hi i), PiLp.smul_apply, smul_eq_mul,
        mul_inv_cancel_left₀ hR.ne']
    ext i
    fin_cases i
    exacts [hs 0, hs 1, hs 2]
  have h1 := hψ (R⁻¹ • x) (mem_closedBall_zero_iff.2 hy)
  have h2 := hχ (R⁻¹ • x) (mem_closedBall_zero_iff.2 hy)
  rw [hux] at h2
  show ψ.invFun 1 (χ.toFun 1 x) = φ x
  rw [h2]
  conv_lhs => rw [← h1]
  rw [ψ.left_inv, comp_apply, hux]

end AmbientIsotopy

/-- Finitely many points off a compact set with connected complement are pushed into an open set
by a diffeomorphism supported in the complement. -/
theorem exists_isIsotopicToIdIn_mapsTo_finite {K U P : Set SphereThree} (hK : IsCompact K)
    (hKc : IsPreconnected Kᶜ) (hUinf : U.Infinite) (hUK : U ⊆ Kᶜ) (hP : P.Finite)
    (hPK : P ⊆ Kᶜ) :
    ∃ g : SphereThree → SphereThree, IsIsotopicToIdIn (𝓡 3) Kᶜ g ∧ MapsTo g P U := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  induction P, hP using Set.Finite.induction_on with
  | empty => exact ⟨id, IsIsotopicToIdIn.id, mapsTo_empty _ _⟩
  | @insert x P hx hP ih =>
    obtain ⟨g, hg, hgP⟩ := ih ((subset_insert x P).trans hPK)
    have hfin : (g '' P).Finite := hP.image g
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank]; simp
    have hgx : g x ∈ Kᶜ \ g '' P :=
      ⟨hg.mapsTo (hPK (mem_insert x P)), fun ⟨y, hy, e⟩ => hx (hg.bijective.1 e ▸ hy)⟩
    obtain ⟨y, hy, hyP⟩ := hUinf.exists_notMem_finite hfin
    obtain ⟨g', hg', hg'x⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3)
      (hK.isClosed.isOpen_compl.sdiff hfin.isClosed)
      (isPreconnected_diff_finite hrank hK.isClosed.isOpen_compl hKc hfin) hgx
      (show y ∈ Kᶜ \ g '' P from ⟨hUK hy, hyP⟩)
    refine ⟨g' ∘ g, (hg'.mono sdiff_subset).comp hg, ?_⟩
    rintro z (rfl | hz)
    · rw [comp_apply, hg'x]; exact hy
    · rw [comp_apply, hg'.apply_of_notMem fun h => h.2 (mem_image_of_mem g hz)]
      exact hgP hz

/-- A homeomorphism of the sphere which, off finitely many points missing a compact set of space
with connected complement in the sphere, is an orientation-preserving diffeomorphism, and keeps
the set off the pole, is near the set the end of an ambient isotopy of space. -/
theorem AmbientIsotopy.exists_eventuallyEq_sphereHomeomorph (Φ : SphereThree ≃ₜ SphereThree)
    {P : Set SphereThree} (hP : P.Finite) {K : Set (EuclideanSpace ℝ (Fin 3))} (hKcpt : IsCompact K)
    (hKc : IsPreconnected (toSphereThree '' K)ᶜ) (hPK : Disjoint P (toSphereThree '' K))
    (hN : ∀ x ∈ K, Φ (toSphereThree x) ≠ northPole)
    (hΦ : ∀ x ∉ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ x ∧
      PreservesOrientationAt (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) Φ x) :
    ∃ ψ : AmbientIsotopy, ∀ x ∈ K,
      ψ.toFun 1 =ᶠ[𝓝 x] fun p => ofSphereThree (Φ (toSphereThree p)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨C, hC⟩ := hKcpt.isBounded.exists_norm_le
  set R := |C| + 1
  have hR : 0 < R := by positivity
  have himg : ∀ x ∈ K, ‖x‖ < R := fun x hx =>
    ((hC x hx).trans (le_abs_self C)).trans_lt (lt_add_one _)
  set B : Set SphereThree := toSphereThree '' closedBall 0 (6 * R)
  have hB : IsClosed B :=
    ((isCompact_closedBall _ _).image continuous_toSphereThree).isClosed
  have hKB : toSphereThree '' K ⊆ B := image_mono fun p hp => mem_closedBall_zero_iff.2
    (by linarith [(hC _ hp).trans (le_abs_self C)])
  have hK : IsCompact (toSphereThree '' K) := hKcpt.image continuous_toSphereThree
  -- the points are pushed out of the ball
  have hP' : insert (Φ.symm northPole) P ⊆ (toSphereThree '' K)ᶜ := by
    rintro x (rfl | hx) hxK
    · obtain ⟨p, hp, e'⟩ := hxK
      exact hN p hp (by rw [e', Φ.apply_symm_apply])
    · exact disjoint_left.1 hPK hx hxK
  have hinf : Bᶜ.Infinite := by
    obtain ⟨x, hx⟩ : ∃ x, x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (6 * R))ᶜ :=
      nonempty_compl.2 (isCompact_closedBall _ _).ne_univ
    refine ((infinite_of_mem_nhds x (isClosed_closedBall.isOpen_compl.mem_nhds hx)).image
      toSphereThree_injective.injOn).mono ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e'⟩
    exact hq (toSphereThree_injective e' ▸ hq')
  obtain ⟨g, hg, hgP⟩ := exists_isIsotopicToIdIn_mapsTo_finite hK hKc hinf
    (compl_subset_compl.2 hKB) (hP.insert _) hP'
  obtain ⟨g', hg', hgl, hgr⟩ := hg.exists_inverse
  have hout : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (6 * R),
      g' (toSphereThree x) ∉ insert (Φ.symm northPole) P := fun x hx hmem => by
    have := hgP hmem
    rw [hgr] at this
    exact this (mem_image_of_mem _ (ball_subset_closedBall hx))
  set F : EuclideanSpace ℝ (Fin 3) → SphereThree := fun x => Φ (g' (toSphereThree x))
  have hFN : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (6 * R), F x ≠ northPole :=
    fun x hx hxN => hout x hx (.inl (by rw [← hxN, Φ.symm_apply_apply]))
  have hFd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (6 * R),
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ F x ∧
        PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3) F x :=
    fun x hx => by
      obtain ⟨hl, ho⟩ := hΦ _ fun hm => hout x hx (.inr hm)
      obtain ⟨G, hG⟩ := hg'.exists_diffeomorph
      have hgs := hg'.contMDiff
      refine ⟨(hl.contMDiffAt.comp x (hgs.contMDiffAt.comp x contMDiff_toSphereThree.contMDiffAt)),
        ?_⟩
      have h1 : PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3)
          (g' ∘ toSphereThree) x :=
        PreservesOrientationAt.comp (hg'.isCompactlyIsotopicToId.isOrientationPreserving _)
          (preservesOrientationAt_toSphereThree x) (hgs.mdifferentiableAt (by simp))
          (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      exact PreservesOrientationAt.comp (f := g' ∘ toSphereThree) ho h1
        (hl.mdifferentiableAt (by simp))
        ((hgs.comp contMDiff_toSphereThree).mdifferentiableAt (by simp))
  set φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => ofSphereThree (F x)
  have hφ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (6 * R), ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ x :=
    fun x hx => ((contMDiffOn_ofSphereThree.contMDiffAt
      (isOpen_compl_singleton.mem_nhds (hFN x hx))).comp x (hFd x hx).1)
  have hTφ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (6 * R),
      toSphereThree (φ x) = F x := fun x hx => toSphereThree_ofSphereThree (hFN x hx)
  have hdet : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (6 * R), 0 < (fderiv ℝ φ x).det :=
    fun x hx => GraphSplitting.preservesOrientationAt_iff_det_pos.1 <|
      (preservesOrientationAt_toSphereThree (φ x)).of_comp_left
        ((hFd x hx).2.congr (eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => hTφ y hy))
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        ((hφ x hx).mdifferentiableAt (by simp))
  have hinj : InjOn φ (ball 0 (6 * R)) := fun x hx y hy hxy => by
    refine toSphereThree_injective (hg'.bijective.1 (Φ.injective ?_))
    show F x = F y
    rw [← hTφ x hx, ← hTφ y hy, hxy]
  obtain ⟨ψ, hψ⟩ := AmbientIsotopy.exists_eqOn_closedBall hR
    (fun x hx => ((hφ x hx).contDiffAt).contDiffWithinAt) hinj hdet
  -- near the set the pushed map is the given one
  refine ⟨ψ, fun x hx => ?_⟩
  have hmem : toSphereThree x ∉ (toSphereThree '' K)ᶜ := not_not.2 (mem_image_of_mem _ hx)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (himg x hx)),
    continuous_toSphereThree.continuousAt (hg'.eventually_eq_self hmem)] with p hp hgp
  rw [hψ (ball_subset_closedBall hp)]
  show ofSphereThree (Φ (g' (toSphereThree p))) = _
  rw [hgp]

namespace SpatialFramedLink

variable {L L' : SpatialFramedLink}

/-- A homeomorphism of the sphere which, off finitely many points missing the link, is an
orientation-preserving diffeomorphism carries a framed link to an isotopic one. -/
theorem isIsotopic_of_sphereHomeomorph (Φ : SphereThree ≃ₜ SphereThree) {P : Set SphereThree}
    (hP : P.Finite) (hPL : Disjoint P L.sphereImage)
    (hΦ : ∀ x ∉ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ x ∧
      PreservesOrientationAt (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) Φ x)
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (h : Fin L.numComponents → CircleReparam)
    (hc : ∀ i t, Φ (toSphereThree (L.curve i t)) =
      toSphereThree (L'.curve (e i) ((h i).toFun t)))
    (hf : ∀ i, AreFramingsHomotopic (fun t => L'.curve (e i) ((h i).toFun t))
      (fun t => fderiv ℝ (fun p => ofSphereThree (Φ (toSphereThree p))) (L.curve i t)
        (L.framing i t))
      (fun t => L'.framing (e i) ((h i).toFun t))) :
    L.IsIsotopic L' := by
  obtain ⟨ψ, hψ⟩ := AmbientIsotopy.exists_eventuallyEq_sphereHomeomorph Φ hP
    L.toLink.isCompact_image (isPathConnected_iff_pathConnectedSpace.2
      L.toLink.pathConnectedSpace_compl_sphereImage).isConnected.isPreconnected hPL
    (fun x hx => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      rw [hc]
      exact toSphereThree_ne_northPole _) hΦ
  have hnear : ∀ i t, ψ.toFun 1 =ᶠ[𝓝 (L.curve i t)]
      fun p => ofSphereThree (Φ (toSphereThree p)) := fun i t =>
    hψ _ (mem_iUnion.2 ⟨i, t, rfl⟩)
  refine ⟨e, ψ, h, fun i t => ?_, fun i => ?_⟩
  · simp only [(hnear i t).self_of_nhds, hc, ofSphereThree_toSphereThree]
  · simpa only [(hnear i _).fderiv_eq] using hf i

end SpatialFramedLink

end Canon
