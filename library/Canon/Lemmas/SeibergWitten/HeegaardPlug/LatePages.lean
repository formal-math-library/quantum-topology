/-
Pages whose points lie on a disc, for solutions near a generator at late times.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.Manifold.IdentityTheorem
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearTuple
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageTuple

/-!
# Pages with their points on a disc

Solutions for larger and larger multiples of the field of a plug may be near a generator at late
times. Let the points of their pages lie on a holomorphic disc which tends to this generator. Then
the pages are the disc: at late times both have one point near each point of the generator.

## Main result

* `SeibergWitten.HeegaardPlug.HasFieldLimit.eq_count_narrowDisc`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {ε D : ℝ} {P : PathSequence o}
  {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞}

open Classical in
/-- **Pages with their points on a disc** are the disc, if the solutions are near its end at late
times. -/
theorem HasFieldLimit.eq_count_narrowDisc (hD : IsPlugDiagram a b c T)
    (h : IsFieldSequence F A ε D P) (hL : HasFieldLimit P F ε N B E) (hε : ε ∈ Ioo 0 (1 / 8))
    {ε₁ : ℝ} (hF : F.IsFine ε₁) {x y : SymmetricProductSpace S g}
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {l : ℕ} (hl : l < T)
    {R : ℝ} (hn : ∀ t, ∀ᶠ n in atTop, ∀ s ∈ Ioo R t, IsNearLabel P F ε₁ y l n s)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y u)
    (hu' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u) {μ : ℝ} (hμ : μ ∈ Ioo 0 ε)
    (h0 : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ∀ p ≠ c.symm 0,
      p ∉ points (narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ζ) → N ζ p = 0)
    (ζ : ℂ) (hζ : ζ.re ∈ Ioo ε (1 - ε)) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω (narrowDisc ε μ fun ζ => stripForm u (ζ.re, ζ.im)) ζ ∧
      ∀ p ≠ c.symm 0,
        N ζ p = (points (narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)).count p := by
  have : Nonempty S := ⟨c.symm 0⟩
  set q := narrowDisc ε μ fun ζ => stripForm u (ζ.re, ζ.im)
  have hct : closedBall 0 1 ⊆ c.target :=
    (closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset
  have hε₁ := hF.pos
  have hl0 : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2, hμ.1]
  have hO : IsOpen {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)} := isOpen_Ioo.preimage continuous_re
  -- the disc is holomorphic
  have hq (ζ : ℂ) (hζ : ζ.re ∈ Ioo ε (1 - ε)) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω q ζ := by
    refine (contMDiffAt_stripForm hu' ?_).comp (g := fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) ζ
      ((contDiff_id.sub contDiff_const).div_const _).contMDiff.contMDiffAt
    change ((ζ - (ε - μ : ℝ)) / (1 - 2 * ε + 2 * μ : ℝ)).re ∈ Ioo (0 : ℝ) 1
    rw [div_ofReal_re, sub_re, ofReal_re, mem_Ioo, lt_div_iff₀ hl0, div_lt_one hl0]
    constructor <;> linarith [hζ.1, hζ.2, hμ.1, hμ.2]
  -- the pages
  obtain ⟨U, hU⟩ := hL.exists_contMDiffAt hD h hε hF hy hl hn fun ζ hζ => by
    have h1 : (c.symm '' closedBall 0 1).Infinite :=
      (infinite_of_mem_nhds 0 (closedBall_mem_nhds _ one_pos)).image (c.symm.injOn.mono hct)
    obtain ⟨p, -, hp⟩ :=
      h1.exists_notMem_finite (((points (q ζ)).toFinset ∪ {c.symm 0}).finite_toSet)
    rw [Finset.mem_coe, Finset.mem_union, not_or, Finset.mem_singleton, Multiset.mem_toFinset] at hp
    exact ⟨p, hp.2, by rw [h0 ζ hζ p hp.2 hp.1]; exact ENat.zero_ne_top⟩
  suffices h1 : EqOn U q {ζ | ζ.re ∈ Ioo ε (1 - ε)} from
    ⟨hq ζ hζ, fun p hp => by rw [(hU ζ hζ).2 p hp, h1 hζ]⟩
  -- late points of the disc
  obtain ⟨r, hri, hrc, rfl⟩ := hD.exists_mk_eq hy
  set W : Set (SymmetricProductSpace S g) :=
    SymmetricProductSpace.mk '' univ.pi fun i => chartDisc (r i) (2 * ε₁)
  have hsub (i : Fin g) : chartDisc (r i) (2 * ε₁) ⊆ chartDisc (r i) (3 * ε₁) :=
    image_mono (ball_subset_ball (by linarith))
  have hW : IsOpen W := isOpenMap_mk _ (isOpen_set_pi finite_univ fun i _ =>
    (chartAt ℂ (r i)).isOpen_image_symm_of_subset_target isOpen_ball
      ((ball_subset_ball (by linarith)).trans (hF.ball_subset _ (hrc i))))
  have hrW : SymmetricProductSpace.mk r ∈ W := ⟨r, fun i _ => ⟨_, mem_ball_self (by linarith),
    (chartAt ℂ (r i)).left_inv (mem_chart_source ℂ (r i))⟩, rfl⟩
  have hbase {v : SymmetricProductSpace S g} (hv : v ∈ W) {p : S} (hp : p ∈ points v) :
      p ∉ c.symm '' closedBall 0 1 := by
    obtain ⟨f, hf, rfl⟩ := hv
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
    exact hF.notMem_basepoint (hrc i) (hsub i (hf i trivial))
  have hWeq {v v' : SymmetricProductSpace S g} (hv : v ∈ W) (hv' : v' ∈ W)
      (h : ∀ p ∈ points v, p ≠ c.symm 0 → p ∈ points v') : v = v' := by
    obtain ⟨f, hf, rfl⟩ := hv
    obtain ⟨f', hf', rfl⟩ := hv'
    refine congrArg SymmetricProductSpace.mk (funext fun i => ?_)
    obtain ⟨j, hj⟩ := mem_points_mk.1 (h (f i) (mem_points_mk.2 ⟨i, rfl⟩) fun h1 =>
      hF.notMem_basepoint (hrc i) (hsub i (hf i trivial)) ⟨0, by simp, h1.symm⟩)
    obtain rfl : j = i := by
      by_contra hij
      exact disjoint_left.1 (hF.disjoint _ _ (hrc j) (hrc i) (hri.ne hij)) (hsub j (hf' j trivial))
        (hj ▸ hsub i (hf i trivial))
    exact hj.symm
  obtain ⟨R₁, hR₁⟩ := exists_forall_narrowDisc_mem (ς := 1) (ε := ε) hμ.1 (by linarith [hε.2])
    (by simpa using StripDisc.exists_mapsTo_halfStrip_top hu (hW.mem_nhds hrW))
  have hqW (ζ : ℂ) (hζ : ζ.re ∈ Ioo ε (1 - ε)) (h1 : R₁ < ζ.im) : q ζ ∈ W := by
    simpa using hR₁ ζ.re (Ioo_subset_Icc_self hζ) ζ.im h1.le
  -- a late time at which the solutions are near the generator
  set t := max R R₁ + 1
  have htR : R < t := (le_max_left R R₁).trans_lt (lt_add_one _)
  have htR₁ : R₁ < t := (le_max_right R R₁).trans_lt (lt_add_one _)
  set ζ₀ : ℂ := 1 / 2 + t * I with hζ₀
  have hre : ζ₀.re = 1 / 2 := by simp [hζ₀]
  have him : ζ₀.im = t := by simp [hζ₀]
  have hζ₀ε : ζ₀.re ∈ Ioo ε (1 - ε) := ⟨by linarith [hε.2], by linarith [hε.2]⟩
  let N' (ζ : ℂ) : S → ℕ∞ := Function.update (N ζ) (c.symm 0) 0
  have hN' (ζ : ℂ) {p : S} (hp : p ≠ c.symm 0) : N' ζ p = N ζ p := Function.update_of_ne hp _ _
  obtain ⟨w, hw, hwN⟩ := PathSequence.exists_tuple (N := N') (D := D) (k := l) (t := t) hF
    (fun p hp => by
      have h1 : (p, 2 - ζ₀.re) ∈ F.page.source := F.mk_mem_source hp (by rw [hre]; norm_num)
      have h2 : 2 - ζ₀.re ∈ Ioo (1 + ε) (2 - ε) := ⟨by linarith [hζ₀ε.2], by linarith [hζ₀ε.1]⟩
      refine ⟨h.isSteadyAt (h.isProductAt _ h1 h2).1, h.isBoxAt_pageMap (q := (ζ₀, p)) h1 h2,
        (hL.page (ζ₀, p) hp hζ₀ε).congr ?_⟩
      filter_upwards [continuous_snd.continuousAt.eventually_ne hp] with x hx
        using (hN' _ hx).symm) hrc hri ((hn (t + 1)).mono fun n hn => hn t ⟨htR, lt_add_one t⟩)
    fun p hp => by
      obtain rfl | hp0 := eq_or_ne p (c.symm 0)
      · exact Function.update_self ..
      · rw [hN' _ hp0]
        exact h0 ζ₀ hζ₀ε p hp0 fun h1 => hbase (hqW ζ₀ hζ₀ε (him ▸ htR₁)) h1 hp
  have hwU : w = U ζ₀ := by
    refine Sym.coe_injective (Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun p => ?_)
      ((card_points (U ζ₀)).trans (card_points w).symm).le)
    obtain rfl | hp := eq_or_ne p (c.symm 0)
    · exact (Multiset.count_eq_zero.2 fun h1 => hbase hw h1 ⟨0, by simp, rfl⟩).trans_le zero_le
    · have h1 := hwN p
      rw [← hζ₀, hN' _ hp, (hU ζ₀ hζ₀ε).2 p hp, Nat.cast_inj] at h1
      exact h1.ge
  refine Manifold.eqOn_of_mdifferentiableOn hO
    ((convex_Ioo _ _).linear_preimage reLm).isPreconnected
    (fun ζ hζ => ((hU ζ hζ).1.mdifferentiableAt (by simp)).mdifferentiableWithinAt)
    (fun ζ hζ => ((hq ζ hζ).mdifferentiableAt (by simp)).mdifferentiableWithinAt) hζ₀ε ?_
  filter_upwards [hO.mem_nhds hζ₀ε, (hU ζ₀ hζ₀ε).1.continuousAt.eventually_mem
    (hW.mem_nhds (hwU ▸ hw)), (isOpen_Ioi.preimage continuous_im).mem_nhds
      (show R₁ < ζ₀.im from him ▸ htR₁)] with ζ hζ h1 h2
  refine hWeq h1 (hqW ζ hζ h2) fun p hp hp0 => by_contra fun h3 => ?_
  have h4 := h0 ζ hζ p hp0 h3
  rw [(hU ζ hζ).2 p hp0, Nat.cast_eq_zero, Multiset.count_eq_zero] at h4
  exact h4 hp

end SeibergWitten.HeegaardPlug
