/-
A smooth map on a surface which inverts, on one side of a line, a parametrisation that is smooth
up to the line.
-/
import Canon.Lemmas.Manifold.Seam.LocalInverse
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Inverting a one-sided parametrisation of a surface

Let `q` be a homeomorphism from an open set of the plane `ℝ × ℝ` onto an open set of a surface
`M`, which is smooth on the part `t ≤ 0` of its domain, with bijective differential there.  Then
there is a map from `M` to the plane, smooth on the image of `q`, which inverts `q` on the part
`t ≤ 0` (`Manifold.Seam.exists_contMDiffOn_leftInverse`).  Near a point, such a map is the
inverse of a smooth extension of `q` read in a chart
(`Manifold.Seam.exists_contMDiffOn_leftInverse_nhds`); these local maps are glued by a partition
of unity on the image of `q`, which is Hausdorff and `σ`-compact because it is homeomorphic to an
open set of the plane.
-/

open scoped ContDiff Topology Manifold
open Set

namespace Manifold.Seam

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- The differential within a set of a map from the plane to a surface is the derivative within
that set of the map read in the chart at the image point. -/
theorem mfderivWithin_eq_fderivWithin_extChartAt {q : ℝ × ℝ → M} {s : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ}
    (h : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) q s p₀) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) q s p₀ =
      fderivWithin ℝ (fun p => extChartAt (𝓡∂ 2) (q p₀) (q p)) s p₀ := by
  rw [h.mfderivWithin]
  simp only [writtenInExtChartAt, mfld_simps]
  rfl

/-- **A local inverse of a one-sided parametrisation.**  Let `q` be a homeomorphism from an open
set of the plane onto an open set of a surface, smooth on the part `t ≤ 0` of its domain, with
bijective differential at a point `p₀` of that part.  Then on a neighbourhood of `q p₀` there is a
smooth map to the plane which inverts `q` on the part `t ≤ 0`. -/
theorem exists_contMDiffOn_leftInverse_nhds (q : OpenPartialHomeomorph (ℝ × ℝ) M)
    (hlow : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ q (q.source ∩ {p | p.2 ≤ 0}))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ q.source) (h0 : p₀.2 ≤ 0)
    (hbij : Function.Bijective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) q (q.source ∩ {p | p.2 ≤ 0}) p₀)) :
    ∃ U ∈ 𝓝 (q p₀), ∃ g : M → ℝ × ℝ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ g U ∧
      ∀ p ∈ q.source, p.2 ≤ 0 → q p ∈ U → g (q p) = p := by
  set κ := extChartAt (𝓡∂ 2) (q p₀) with hκ
  set D : Set (ℝ × ℝ) := q.source ∩ q ⁻¹' κ.source with hD
  have hDo : IsOpen D := q.continuousOn.isOpen_inter_preimage q.open_source
    (isOpen_extChartAt_source (q p₀))
  have hp₀D : p₀ ∈ D := ⟨hp₀, mem_extChartAt_source (q p₀)⟩
  set φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => κ (q p) with hφdef
  have hsub : D ∩ {p : ℝ × ℝ | p.2 ≤ 0} ⊆ q.source ∩ {p | p.2 ≤ 0} := fun p hp => ⟨hp.1.1, hp.2⟩
  have hφ : ContDiffOn ℝ ∞ φ (D ∩ {p | p.2 ≤ 0}) := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine (contMDiffOn_extChartAt (x := q p₀)).comp (hlow.mono hsub) fun p hp => ?_
    have := hp.1.2
    rwa [mem_preimage, hκ, extChartAt_source] at this
  have hbij' : Function.Bijective (fderivWithin ℝ φ (D ∩ {p | p.2 ≤ 0}) p₀) := by
    have hset : D ∩ {p : ℝ × ℝ | p.2 ≤ 0} = q.source ∩ {p | p.2 ≤ 0} ∩ D := by
      ext p
      constructor
      · exact fun hp => ⟨⟨hp.1.1, hp.2⟩, hp.1⟩
      · exact fun hp => ⟨hp.2, hp.1.2⟩
    rw [hset, fderivWithin_inter (hDo.mem_nhds hp₀D)]
    rw [mfderivWithin_eq_fderivWithin_extChartAt
      ((hlow p₀ ⟨hp₀, h0⟩).mdifferentiableWithinAt (by simp))] at hbij
    exact hbij
  obtain ⟨O, N, σ, hO, hp₀O, hOD, hN, hσ, hprop⟩ :=
    exists_contDiffOn_leftInverse hDo hφ hp₀D h0 hbij'
  have hOs : O ⊆ q.source := fun p hp => (hOD hp).1
  refine ⟨q '' O ∩ (κ.source ∩ κ ⁻¹' N), ?_, σ ∘ κ, ?_, fun p hp hp0 hqp => ?_⟩
  · refine ((q.isOpen_image_of_subset_source hO hOs).inter
      ((continuousOn_extChartAt (q p₀)).isOpen_inter_preimage
        (isOpen_extChartAt_source (q p₀)) hN)).mem_nhds
      ⟨mem_image_of_mem _ hp₀O, mem_extChartAt_source (q p₀), (hprop p₀ hp₀O h0).1⟩
  · refine hσ.contMDiffOn.comp ((contMDiffOn_extChartAt (x := q p₀)).mono fun x hx => ?_)
      fun x hx => hx.2.2
    have := hx.2.1
    rwa [hκ, extChartAt_source] at this
  · obtain ⟨p', hp', hqp'⟩ := hqp.1
    obtain rfl : p' = p := q.injOn (hOs hp') hp hqp'
    exact (hprop p' hp' hp0).2

/-- **Inverting a one-sided parametrisation.**  Let `q` be a homeomorphism from an open set of
the plane onto an open set of a surface, smooth on the part `t ≤ 0` of its domain, with bijective
differential at every point of that part.  Then there is a map from the surface to the plane,
smooth on the image of `q`, which inverts `q` on the part `t ≤ 0`. -/
theorem exists_contMDiffOn_leftInverse (q : OpenPartialHomeomorph (ℝ × ℝ) M)
    (hlow : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ q (q.source ∩ {p | p.2 ≤ 0}))
    (hbij : ∀ p ∈ q.source, p.2 ≤ 0 → Function.Bijective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) q (q.source ∩ {p | p.2 ≤ 0}) p)) :
    ∃ c : M → ℝ × ℝ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ c q.target ∧
      ∀ p ∈ q.source, p.2 ≤ 0 → c (q p) = p := by
  set A : TopologicalSpace.Opens M := ⟨q.target, q.open_target⟩ with hA
  have hloc : LocallyCompactSpace q.source := q.open_source.locallyCompactSpace
  have ht2 : T2Space A := q.toHomeomorphSourceTarget.t2Space
  have hsig : SigmaCompactSpace A :=
    q.toHomeomorphSourceTarget.symm.isClosedEmbedding.sigmaCompactSpace
  set t : A → Set (ℝ × ℝ) := fun x => {v | ∀ p ∈ q.source, p.2 ≤ 0 → q p = x.1 → v = p} with ht
  have hconv : ∀ x, Convex ℝ (t x) := by
    intro x v₁ hv₁ v₂ hv₂ a b _ _ hab p hp hp0 hqp
    rw [hv₁ p hp hp0 hqp, hv₂ p hp hp0 hqp, ← add_smul, hab, one_smul]
  have Hloc : ∀ x : A, ∃ U ∈ 𝓝 x, ∃ g : A → ℝ × ℝ,
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) g U ∧ ∀ y ∈ U, g y ∈ t y := by
    intro x
    have hx : x.1 ∈ q.target := x.2
    have hp₀ : q.symm x.1 ∈ q.source := q.map_target hx
    have hqp₀ : q (q.symm x.1) = x.1 := q.right_inv hx
    by_cases h0 : (q.symm x.1).2 ≤ 0
    · obtain ⟨U, hU, g, hg, hgq⟩ :=
        exists_contMDiffOn_leftInverse_nhds q hlow hp₀ h0 (hbij _ hp₀ h0)
      rw [hqp₀] at hU
      refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
        g ∘ Subtype.val, hg.comp contMDiff_subtype_val.contMDiffOn fun y hy => hy,
        fun y hy p hp hp0 hqp => ?_⟩
      change g y.1 = p
      rw [← hqp]
      exact hgq p hp hp0 (by rw [hqp]; exact hy)
    · have hopen : IsOpen (q '' (q.source ∩ {p | 0 < p.2})) :=
        q.isOpen_image_of_subset_source
          (q.open_source.inter (isOpen_lt continuous_const continuous_snd)) inter_subset_left
      refine ⟨Subtype.val ⁻¹' (q '' (q.source ∩ {p | 0 < p.2})),
        continuous_subtype_val.continuousAt.preimage_mem_nhds
          (hopen.mem_nhds ⟨_, ⟨hp₀, not_le.1 h0⟩, hqp₀⟩),
        fun _ => 0, contMDiffOn_const, fun y hy p hp hp0 hqp => ?_⟩
      obtain ⟨p', ⟨hp', hp'0⟩, hqp'⟩ := hy
      obtain rfl : p' = p := q.injOn hp' hp (hqp'.trans hqp.symm)
      exact absurd hp0 (not_le.2 hp'0)
  obtain ⟨c, hc⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡∂ 2) (n := ⊤) hconv Hloc
  classical
  refine ⟨fun x => if h : x ∈ q.target then c ⟨x, h⟩ else 0, fun x hx => ?_, fun p hp hp0 => ?_⟩
  · refine ContMDiffAt.contMDiffWithinAt ?_
    refine (contMDiffAt_subtype_iff (U := A) (x := ⟨x, hx⟩)).1 ?_
    have hfun : (fun y : A => if h : (y : M) ∈ q.target then c ⟨y, h⟩ else 0) = c :=
      funext fun y => dif_pos y.2
    rw [hfun]
    exact c.contMDiff.contMDiffAt
  · beta_reduce
    rw [dif_pos (q.map_source hp)]
    exact hc ⟨q p, q.map_source hp⟩ p hp hp0 rfl

end Manifold.Seam
