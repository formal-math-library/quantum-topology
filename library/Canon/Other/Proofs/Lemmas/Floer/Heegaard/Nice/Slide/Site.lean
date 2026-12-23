import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Bands
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools

/-!
# Sites of band slides

A site of a band slide is a periodic local diffeomorphism of a planar domain, two half planes
joined by narrow bridges, onto a neighbourhood of two beta circles and of an arc between them: the
lines `y = 0` and `y = 3` go to the two circles, the alpha curves are vertical lines off the
bridges, and there are no base points.

## Main definitions

* `Canon.Floer.Heegaard.bridgeDomain`: the planar domain;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite`: a site.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.isOrientedBand_levelBand`: the parallels of the two
  circles in the site have oriented bands.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard

/-- The half planes `y < 1` and `2 < y` joined by the vertical bridges of half width `r` over the
integers. -/
def bridgeDomain (r : ℝ) : Set (ℝ × ℝ) := {q | q.2 < 1 ∨ 2 < q.2 ∨ ∃ n : ℤ, |q.1 - n| < r}

/-- The domain of a site is open. -/
theorem isOpen_bridgeDomain (r : ℝ) : IsOpen (bridgeDomain r) := by
  simp only [bridgeDomain, ofPred_or, ofPred_exists]
  exact (isOpen_lt continuous_snd continuous_const).union
    ((isOpen_lt continuous_const continuous_snd).union
      (isOpen_iUnion fun n => isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const))

/-- The domain of a site has period one in the first coordinate. -/
theorem add_int_mem_bridgeDomain {r x y : ℝ} (n : ℤ) :
    (x + n, y) ∈ bridgeDomain r ↔ (x, y) ∈ bridgeDomain r := by
  simp only [bridgeDomain, mem_ofPred_eq]
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨fun ⟨l, hl⟩ => ⟨l - n, ?_⟩,
    fun ⟨l, hl⟩ => ⟨l + n, ?_⟩⟩) <;> push_cast
  · rwa [show x - ((l : ℝ) - n) = x + n - l by ring]
  · rwa [show x + n - ((l : ℝ) + n) = x - l by ring]

namespace CurveSystem

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ}

/-- A site of a band slide of the beta circle `src` over the beta circle `over`, on the side of
both on which the bridge is. -/
structure SlideSite (H : CurveSystem S m k) (o : ManifoldOrientation (𝓡 2) S) where
  /-- The circle which is slid. -/
  src : Fin m
  /-- The circle over which it is slid. -/
  over : Fin m
  src_ne_over : src ≠ over
  /-- The half width of the bridge, as a part of the length of the circles. -/
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ 1 / 8
  /-- The map of the planar domain to the surface. -/
  map : ℝ × ℝ → S
  contMDiffAt : ∀ q ∈ bridgeDomain width, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ map q
  periodic : ∀ x y, map (x + 1, y) = map (x, y)
  injective_mod : ∀ p ∈ bridgeDomain width, ∀ q ∈ bridgeDomain width, map p = map q →
    p.2 = q.2 ∧ ∃ n : ℤ, q.1 = p.1 + n
  bijective_mfderiv : ∀ q ∈ bridgeDomain width,
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) map q)
  preservesOrientationAt : ∀ q ∈ bridgeDomain width,
    PreservesOrientationAt (ManifoldOrientation.ofVectorSpace Nice.pairOrientation) o map q
  /-- The alpha curves are vertical lines on the two half planes and miss the bridges. -/
  alpha_iff : ∀ q ∈ bridgeDomain width, map q ∈ H.alphaUnion ↔
    (q.2 < 1 ∧ map (q.1, 0) ∈ H.alphaUnion) ∨ (2 < q.2 ∧ map (q.1, 3) ∈ H.alphaUnion)
  alpha_notMem : ∀ x, |x| < width → map (x, 0) ∉ H.alphaUnion ∧ map (x, 3) ∉ H.alphaUnion
  beta_iff : ∀ q ∈ bridgeDomain width, map q ∈ H.betaUnion ↔ q.2 = 0 ∨ q.2 = 3
  range_src : (range fun x => map (x, (0 : ℝ))) = H.beta src
  range_over : (range fun x => map (x, (3 : ℝ))) = H.beta over
  base_notMem : ∀ l, H.base l ∉ map '' bridgeDomain width

namespace SlideSite

variable {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S} (site : H.SlideSite o)

/-- A site has the integers as periods. -/
theorem map_add_int (x y : ℝ) (n : ℤ) : site.map (x + n, y) = site.map (x, y) :=
  apply_add_int_of_periodic site.periodic x y n

/-- A site is injective over an interval of length one of the first coordinate. -/
theorem injOn_window (a : ℝ) :
    InjOn site.map (bridgeDomain site.width ∩ {p | |p.1 - a| < 1 / 2}) := by
  intro p hp p' hp' he
  obtain ⟨h2, n, hn⟩ := site.injective_mod p hp.1 p' hp'.1 he
  obtain ⟨h3, h4⟩ := abs_lt.1 (show |p.1 - a| < 1 / 2 from hp.2)
  obtain ⟨h5, h6⟩ := abs_lt.1 (show |p'.1 - a| < 1 / 2 from hp'.2)
  obtain rfl := int_eq_zero_of_abs_lt (m := n) (abs_lt.2 ⟨by linarith, by linarith⟩)
  exact Prod.ext (by simpa using hn.symm) h2

/-- A site is a local diffeomorphism on its domain. -/
theorem isLocalDiffeomorphAt {q : ℝ × ℝ} (hq : q ∈ bridgeDomain site.width) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ site.map q :=
  isLocalDiffeomorphAt_of_injOn
    ((isOpen_bridgeDomain _).inter
      (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const))
    (fun p hp => (site.contMDiffAt p hp.1).contMDiffWithinAt) (site.injOn_window q.1)
    (fun p hp => site.bijective_mfderiv p hp.1) ⟨hq, by simp⟩

/-- A site is continuous on its domain. -/
theorem continuousOn_map : ContinuousOn site.map (bridgeDomain site.width) :=
  fun q hq => (site.contMDiffAt q hq).continuousAt.continuousWithinAt

/-- A site maps open sets of its domain to open sets. -/
theorem isOpen_image {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hVd : V ⊆ bridgeDomain site.width) :
    IsOpen (site.map '' V) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  have hl := site.isLocalDiffeomorphAt (hVd hq)
  have hi : hl.localInverse (site.map q) = q :=
    hl.localInverse_left_inv hl.localInverse_mem_target
  have hm : ∀ᶠ y in 𝓝 (site.map q), hl.localInverse y ∈ V :=
    hl.localInverse_contMDiffAt.continuousAt.eventually (by rw [hi]; exact hV.mem_nhds hq)
  filter_upwards [hm, hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source]
    with y hy hys
  exact ⟨_, hy, hl.localInverse_right_inv hys⟩

/-- The band about the parallel at height `c`. -/
def levelBand (c : ℝ) (q : ℝ × ℝ) : S := site.map (q.1, c + squeezeLine (1 / 2) q.2)

/-- The band about a parallel stays in one half plane. -/
theorem levelBand_mem {c : ℝ} (hc : c ≤ 1 / 2 ∨ 5 / 2 ≤ c) (q : ℝ × ℝ) :
    (q.1, c + squeezeLine (1 / 2) q.2) ∈ bridgeDomain site.width := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_squeezeLine_lt (w := 1 / 2) (by norm_num) q.2)
  rcases hc with hc | hc
  · exact Or.inl (by show c + _ < 1; linarith)
  · exact Or.inr (Or.inl (by show 2 < c + _; linarith))

/-- The core of the band about a parallel is the parallel. -/
@[simp]
theorem levelBand_zero (c x : ℝ) : site.levelBand c (x, 0) = site.map (x, c) := by
  simp only [levelBand, squeezeLine_zero, add_zero]

/-- The parallels of the two circles in a site have oriented bands. -/
theorem isOrientedBand_levelBand {c : ℝ} (hc : c ≤ 1 / 2 ∨ 5 / 2 ≤ c) :
    Nice.IsOrientedBand o (site.levelBand c) := by
  set h : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, c + squeezeLine (1 / 2) q.2) with hh
  have hm : ∀ q, h q ∈ bridgeDomain site.width := site.levelBand_mem hc
  have hs : ContDiff ℝ ∞ h :=
    contDiff_fst.prodMk (contDiff_const.add ((contDiff_squeezeLine _).comp contDiff_snd))
  have hd : ∀ q, ∃ s : ℝ, 0 < s ∧ HasFDerivAt h
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (s • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun q =>
    ⟨_, by have := Real.pi_pos; positivity, hasFDerivAt_fst.prodMk
      ((((Real.hasDerivAt_arctan q.2).const_mul (1 / 2 * (2 / Real.pi))).comp_hasFDerivAt q
        hasFDerivAt_snd).const_add c)⟩
  have hdiff : ∀ q, differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) h q = fderiv ℝ h q := fun q =>
    mfderiv_eq_fderiv
  have hcomp : ∀ q, differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (site.levelBand c) q =
      (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) site.map (h q)).comp (fderiv ℝ h q) := fun q => by
    rw [← hdiff]
    exact mfderiv_comp q ((site.contMDiffAt _ (hm q)).mdifferentiableAt (by simp))
      (hs.contMDiff.mdifferentiableAt (by simp))
  have hpos : ∀ q, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace Nice.pairOrientation)
      o (site.levelBand c) q := fun q => by
    obtain ⟨s, hs0, hsd⟩ := hd q
    unfold PreservesOrientationAt
    rw [hcomp, hsd.fderiv]
    refine PreservesOrientation.comp ?_ (site.preservesOrientationAt _ (hm q))
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hs0]
  refine ⟨⟨fun q => (site.contMDiffAt _ (hm q)).comp q hs.contMDiff.contMDiffAt,
    fun x s => site.periodic x _, fun p q he => ?_, fun q => (hpos q).bijective⟩, hpos⟩
  obtain ⟨h2, h1⟩ := site.injective_mod _ (hm p) _ (hm q) he
  exact ⟨(strictMono_squeezeLine (by norm_num)).injective (add_left_cancel h2), h1⟩

end SlideSite

end CurveSystem

end Canon.Floer.Heegaard

end
