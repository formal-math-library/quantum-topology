/-
Tame links in the form of disjoint tubes and in the form of polygons.
-/
import Canon.Bridge.Proofs.Knot.Tame
import Canon.Bridge.Proofs.TuraevViro.SmoothTubes
import Canon.Lemmas.BorderedFloer.SolidTorusSphere
import Canon.Lemmas.Knot.TameLink
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.SimplyConnectedFour.Proofs.Boundary.Smoothing
import Canon.Lemmas.SpineCalculus.QHExamples.TameLinks
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# Tame links: disjoint tubes and polygons

A link of the 3-sphere is tame in the sense of `Knot.IsTameLink` when it is ambient isotopic to a
polygonal link, and in the sense of `Canon.IsTameLink` when it is the union of the cores of finitely
many disjoint tubes.  The two notions agree.

## Main results

* `SharedLemmasB.isTameLink_iff_quantumHyperbolic`: in a Hausdorff space disjoint knots with tubes
  have disjoint tubes.
* `Supplements.exists_link_ambientIsotopic`: a tame link of the 3-sphere is ambient isotopic to a
  smooth link.
* `SharedLemmasB.isTameLink_iff`: the two notions agree for the links of the 3-sphere.
-/

open Function Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB

section Squeeze

variable {M : Type*} [TopologicalSpace M] {f : Circle × ℂ → M}

/-- An open solid torus squeezed towards its core: the plane is squeezed into the disc of radius
`r`. -/
def squeezeTorus (f : Circle × ℂ → M) (r : ℝ) (p : Circle × ℂ) : M :=
  f (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) r p.2)

/-- The squeezed open solid torus is open. -/
theorem isOpenEmbedding_squeezeTorus (hf : IsOpenEmbedding f) (r : ℝ) :
    IsOpenEmbedding (squeezeTorus f r) :=
  hf.comp (IsOpenEmbedding.id.prodMap ((OpenPartialHomeomorph.univBall (0 : ℂ) r).isOpenEmbedding
    (OpenPartialHomeomorph.univBall_source _ _)))

omit [TopologicalSpace M] in
/-- The squeezed solid torus has the same core. -/
theorem squeezeTorus_core (f : Circle × ℂ → M) (r : ℝ) (z : Circle) :
    squeezeTorus f r (z, 0) = f (z, 0) := by
  rw [squeezeTorus, OpenPartialHomeomorph.univBall_apply_zero]

/-- The disc coordinate of the squeezed solid torus is smaller than `r`. -/
theorem norm_univBall_lt {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ‖OpenPartialHomeomorph.univBall (0 : ℂ) r w‖ < r := by
  have h := (OpenPartialHomeomorph.univBall (0 : ℂ) r).map_source
    (OpenPartialHomeomorph.univBall_source (0 : ℂ) r ▸ mem_univ w)
  rwa [OpenPartialHomeomorph.univBall_target (0 : ℂ) hr, mem_ball_zero_iff] at h

/-- In a Hausdorff space, the union of finitely many disjoint knots with tubes is the union of the
cores of disjoint tubes, and conversely. -/
theorem isTameLink_iff_quantumHyperbolic [T2Space M] {L : Set M} :
    Canon.IsTameLink L ↔ QuantumHyperbolic.IsTameLink L := by
  constructor
  · rintro ⟨n, τ, hτ, rfl⟩
    refine ⟨n, fun i => Canon.tubeCore (τ i), fun i j hij => ?_, rfl,
      fun i => ⟨_, Knot.isTube_of_isTube (hτ.isTube i)⟩⟩
    exact (hτ.disjoint hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  · rintro ⟨n, K, hd, rfl, hK⟩
    choose τ hτ hτK using fun i => (hK i).elim fun _ h => h.exists_isTube
    choose f hf hfτ using hτ
    have hcore : ∀ i, range (fun z : Circle => f i (z, 0)) = K i := fun i => by
      rw [← hτK i]
      exact congrArg range (funext fun z => (hfτ i (Canon.SolidTorus.core z)).symm)
    have hc : ∀ i, IsCompact (K i) := fun i => by
      rw [← hcore i]
      exact isCompact_range ((hf i).continuous.comp (by fun_prop))
    obtain ⟨s, hs, hsd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun i => 𝓝ˢ (K i))
      fun i j hij => separatedNhds_iff_disjoint.1
        (SeparatedNhds.of_isCompact_isCompact (hc i) (hc j) (hd hij))
    have hr : ∀ i, ∃ r > 0, ∀ z : Circle, ∀ w : ℂ, ‖w‖ < r → f i (z, w) ∈ s i := fun i => by
      obtain ⟨U, hU, hKU, hUs⟩ := mem_nhdsSet_iff_exists.1 (hs i)
      obtain ⟨a, b, -, hb, hua, h0b, hab⟩ := generalized_tube_lemma
        (isCompact_univ (X := Circle)) (isCompact_singleton (x := (0 : ℂ)))
        (hU.preimage (hf i).continuous) <| by
          rintro ⟨z, w⟩ ⟨-, rfl⟩
          exact hKU (hcore i ▸ mem_range_self z)
      obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 hb 0 (h0b rfl)
      exact ⟨r, hr, fun z w hw => hUs (hab ⟨hua (mem_univ z), hrb (mem_ball_zero_iff.2 hw)⟩)⟩
    choose r hr hrs using hr
    refine ⟨n, fun i p => squeezeTorus (f i) (r i) (p.1, p.2), ⟨fun i =>
      ⟨_, isOpenEmbedding_squeezeTorus (hf i) (r i), fun p => rfl⟩, fun i j hij =>
        (hsd hij).mono ?_ ?_⟩, iUnion_congr fun i => ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact hrs i _ _ (norm_univBall_lt (hr i) _)
    · rintro _ ⟨p, rfl⟩
      exact hrs j _ _ (norm_univBall_lt (hr j) _)
    · rw [← hcore i]
      exact congrArg range (funext fun z => squeezeTorus_core (f i) (r i) z)

end Squeeze

/-- The unit sphere of Euclidean four-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The cores of disjoint smooth open solid tori form a smooth link. -/
theorem exists_link_of_tubes {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] {n : ℕ}
    {t : Fin n → Circle × ℂ → X} (ht : ∀ i, Injective (t i))
    (hl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (t i))
    (hd : Pairwise fun i j => Disjoint (range (t i)) (range (t j))) :
    ∃ K : Knot.Link (𝓡 3) X n, ∀ i θ, K i θ = t i (Circle.exp θ, 0) := by
  refine ⟨⟨fun i θ => t i (Circle.exp θ, 0), fun i => ?_, fun i θ => ?_, fun i θ => ?_,
    fun i j s u h => ?_⟩, fun _ _ => rfl⟩
  · exact (hl i).contMDiff.comp (contMDiff_circleExp.prodMk contMDiff_const)
  · simp [Circle.exp_add]
  · have h₁ := (Manifold.mdifferentiableAt_circleExp θ).hasMFDerivAt.prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (0 : ℂ) θ)
    have h₂ := ((hl i (Circle.exp θ, 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp θ h₁
    intro h₀
    replace h₀ := h₂.mfderiv.symm.trans h₀
    have h₃ := ((hl i (Circle.exp θ, 0)).mfderivToContinuousLinearEquiv (by simp)).injective
      ((congrArg (fun A => A (1 : ℝ)) h₀).trans (map_zero _).symm)
    exact Manifold.circleExpVelocity_ne_zero θ (congrArg Prod.fst h₃)
  · obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) ⟨_, rfl⟩ ⟨_, h.symm⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (ht i h))
    exact ⟨rfl, m, by linarith⟩

/-- The cores of disjoint tubes in the 3-sphere are isotopic to a smooth link. -/
theorem _root_.Supplements.exists_link_isotopic_tubeCore {n : ℕ}
    {τ : Fin n → Canon.SolidTorus → S3} (hτ : Canon.IsTubeFamily τ) :
    ∃ (K : Knot.Link (𝓡 3) S3 n) (g : S3 ≃ₜ S3), (Homeomorph.refl S3).IsotopicB g ∧
      ∀ i, range (fun θ => g (K i θ)) = Canon.tubeCore (τ i) := by
  choose f hf hfτ using hτ.isTube
  -- open solid tori inside the disjoint tubes
  have hσ : ∀ i, IsOpenEmbedding (squeezeTorus (f i) 1) := fun i =>
    isOpenEmbedding_squeezeTorus (hf i) 1
  have hd : Pairwise fun i j => Disjoint (range (squeezeTorus (f i) 1))
      (range (squeezeTorus (f j) 1)) := fun i j hij => by
    have h : ∀ i, range (squeezeTorus (f i) 1) ⊆ range (τ i) := fun i => by
      rintro _ ⟨p, rfl⟩
      exact ⟨(p.1, ⟨_, mem_closedBall_zero_iff.2 (norm_univBall_lt one_pos p.2).le⟩), hfτ i _⟩
    exact (hτ.disjoint hij).mono (h i) (h j)
  have hcl : IsClosed (⋃ i, squeezeTorus (f i) 1 '' {p | p.2 = 0}) := by
    refine isClosed_iUnion_of_finite fun i => ?_
    rw [show {p : Circle × ℂ | p.2 = 0} = univ ×ˢ {0} by ext p; simp]
    exact ((isCompact_univ.prod isCompact_singleton).image (hσ i).continuous).isClosed
  obtain ⟨ν⟩ := BorderedFloer.SolidTorus.nonempty_rOrientation_sphere
  obtain ⟨X, h, t, hte, htl, htd, hth⟩ := Canon.exists_smoothTubes
    (fun y : S3 => ⟨chartAt _ y, mem_chart_source _ y⟩) hσ hd
    (TopManifold.ROrientation.exists_map_eq _ hcl.isOpen_compl.isOpenEmbedding_subtypeVal
      ν).nonempty
  obtain ⟨Φ, hΦ⟩ := SimplyConnectedFour.exists_diffeomorph_isotopicB (N := S3) h
  obtain ⟨K, hK⟩ := exists_link_of_tubes (t := fun i => Φ ∘ t i)
    (fun i => Φ.injective.comp (hte i).injective)
    (fun i p => (htl i p).comp _ _ (Φ.isLocalDiffeomorph _)) fun i j hij => by
      show Disjoint (range (Φ ∘ t i)) (range (Φ ∘ t j))
      rw [range_comp, range_comp]
      exact (disjoint_image_iff Φ.injective).2 (htd hij)
  refine ⟨K, Φ.toHomeomorph.symm.trans h, ?_, fun i => ?_⟩
  · have e := (Homeomorph.IsotopicB.refl Φ.toHomeomorph.symm).trans_homeomorph hΦ
    rwa [Homeomorph.symm_trans_self] at e
  · have hγ : ∀ θ, (Φ.toHomeomorph.symm.trans h) (K i θ) = f i (Circle.exp θ, 0) := fun θ => by
      rw [hK]
      show h (Φ.symm (Φ (t i (Circle.exp θ, 0)))) = _
      rw [Φ.symm_apply_apply, hth, show Canon.shrinkTorus (Circle.exp θ, 0) = (Circle.exp θ, 0) from
        Prod.ext rfl (by simp [Canon.shrinkTorus, Canon.shrinkPlane]), squeezeTorus_core]
    simp only [hγ]
    exact (Circle.exp_surjective.range_comp fun z => f i (z, 0)).trans
      (congrArg range (funext fun z => (hfτ i (Canon.SolidTorus.core z)).symm))

/-- **A tame link of the 3-sphere is ambient isotopic to a smooth link.** -/
theorem _root_.Supplements.exists_link_ambientIsotopic {L : Set S3}
    (hL : QuantumHyperbolic.IsTameLink L) :
    ∃ (n : ℕ) (K : Knot.Link (𝓡 3) S3 n), Knot.AmbientIsotopic K.carrier L := by
  obtain ⟨n, τ, hτ, rfl⟩ := isTameLink_iff_quantumHyperbolic.2 hL
  obtain ⟨K, g, hg, hK⟩ := Supplements.exists_link_isotopic_tubeCore hτ
  have h := (Knot.OrientedLinkAmbientIsotopic.of_isotopic hg K).ambientIsotopic
  simp only [hK] at h
  exact ⟨n, K, h⟩

/-- A link of the 3-sphere whose union is the union of the cores of disjoint tubes is ambient
isotopic to a polygonal link. -/
theorem isTameLink_of_tubes {l : ℕ} {L : Fin l → ℝ → S3} (hc : ∀ i, Continuous (L i))
    (hp : ∀ i, Periodic (L i) (2 * Real.pi))
    (hi : ∀ i j s t, L i s = L j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hL : Canon.IsTameLink (⋃ i, range (L i))) : Knot.IsTameLink L := by
  obtain ⟨n, τ, hτ, hU⟩ := hL
  obtain ⟨K, g, hg, hr⟩ := Supplements.exists_link_isotopic_tubeCore hτ
  obtain ⟨hγc, hγp, hγi, P, hP, hiso⟩ := (Knot.isTameLink_link K).comp_of_isotopic hg
  simp only [hr, hU] at hiso
  obtain rfl : l = n := by
    obtain ⟨σ, -⟩ := exists_equiv_image_eq_of_image_iUnion (K' := fun i => Canon.tubeCore (τ i))
      (fun i => isConnected_range (hc i))
      (fun i => ((hp i).compact_of_continuous Real.two_pi_pos.ne' (hc i)).isClosed)
      (fun i j hij => disjoint_left.2 fun _ ⟨s, hs⟩ ⟨t, ht⟩ =>
        hij (hi i j s t (hs.trans ht.symm)).1)
      (fun i => hr i ▸ isConnected_range (hγc i))
      (fun i => hr i ▸ ((hγp i).compact_of_continuous Real.two_pi_pos.ne' (hγc i)).isClosed)
      (fun i j hij => (hτ.disjoint hij).mono (range_comp_subset_range _ _)
        (range_comp_subset_range _ _)) (Homeomorph.refl S3) (by simpa using hU.symm)
    exact Fin.equiv_iff_eq.1 ⟨σ⟩
  exact ⟨hc, hp, hi, P, hP, hiso⟩

/-- **The two notions of tame link agree.**  Let `L` be a link of the 3-sphere, given by closed
curves of period `2π` which are pairwise disjoint embedded circles.  It is ambient isotopic to a
polygonal link exactly when its set of points is the union of the cores of finitely many disjoint
tubes. -/
theorem isTameLink_iff {l : ℕ} {L : Fin l → ℝ → S3} (hc : ∀ i, Continuous (L i))
    (hp : ∀ i, Periodic (L i) (2 * Real.pi))
    (hi : ∀ i j s t, L i s = L j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Knot.IsTameLink L ↔ Canon.IsTameLink (⋃ i, range (L i)) :=
  ⟨fun h => isTameLink_iff_quantumHyperbolic.2 (SpineCalculus.isTameLink_iUnion_range h),
    isTameLink_of_tubes hc hp hi⟩

end SharedLemmasB
