/-
Kauffman triples of framed curves from skein triples of bands.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.GermClass
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.ColumnBands
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.MatchedPush
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.Profiles
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.ThinPicture
import Canon.Lemmas.Links5.Proofs.StatedTangle.Stack

/-!
# Triples of curves from skein triples of bands

The members of a skein triple of stated tangles of bands are moved into a column, where their cores
are a crossing and its two smoothings.  So the classes of a skein triple are those of a Kauffman
triple of tangles of framed curves.

## Main definition

* `Links5.widen`: a multiple of the vector of a framed point.

## Main results

* `Links5.IsTripleBands.mem_coreSupport_iff`: the framed cores in the column.
* `Links5.IsTripleBands.exists_agreesInColumn`: the tangles of the cores.
* `Links5.exists_isStatedKauffmanTriple_of_isSkeinTriple`: the Kauffman triple.
-/

open Set Function Filter Skein
open Canon.Skein (FramedPoint TangleClass arcVelocity endTime thickeningModel modelBox planePoint
  column columnPiece columnEnds AgreesInColumn IsColumn IsPositivePlaneChart IsPlaneChartMap
  IsStatedKauffmanTriple)
open Skein.KRel (IsTangleGerm clampArc coreDom core)
open Skein.MarkedBridge (cubeMap)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

section Widen

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ} {w : ℝ}

/-- The framed point with the same point and `w` times the vector. -/
def widen (w : ℝ) (x : FramedPoint F) : FramedPoint F := ⟨x.proj, w • x.vector⟩

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- Bands of another width are joined to the given ones. -/
theorem areJoined_thinBand (hg : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (hw : 0 < w) :
    AreJoined c (thinBand w c) a (thinBand w a) := by
  have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.2.1, (1 + q.1 * (w - 1)) * q.2.2) := by fun_prop
  have h : KRel.IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F)
      (fun u => thinBand (1 + u * (w - 1)) c) fun u => thinBand (1 + u * (w - 1)) a := by
    refine ⟨fun i => ?_, fun j => ?_, fun u hu => hg.thinBand ?_⟩
    · exact ((hg.closed.1 i).comp hf.contMDiff).congr fun q => thinBand_apply _ _ _ _ _
    · exact ((hg.contMDiffOn j).comp hf.contMDiff.contMDiffOn fun q hq =>
        ⟨hq.2.1, mem_univ _⟩).congr fun q _ => thinBand_apply _ _ _ _ _
    · rcases hu.1.eq_or_lt with rfl | h
      · simp
      · rw [show 1 + u * (w - 1) = 1 - u + u * w by ring]
        exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hu.2) (mul_pos h hw)
  have h1 : ∀ {k : ℕ} (b : Fin k → ℝ × ℝ → F × ℝ), thinBand 1 b = b := fun b => by
    ext i p <;> simp [thinBand, widthAffine]
  have e := h.areJoined
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel, h1] at e
  exact e

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The framed points of wider bands. -/
theorem coreSupport_thinBand (hg : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) :
    coreSupport (thinBand w c) (thinBand w a) = widen w '' coreSupport c a := by
  have hc : ∀ i t, coreFrame (thinBand w c i) t = widen w (coreFrame (c i) t) := fun i t =>
    Canon.Skein.framedPoint_ext ((thinBand_apply w c i t 0).trans (by rw [mul_zero]; rfl))
      (bandWidth_thinBand w c i (((hg.closed.1 i).comp (f := fun s : ℝ => (t, s))
        (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp)))
  have ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      coreFrame (thinBand w a j) t = widen w (coreFrame (a j) t) := fun j t ht =>
    Canon.Skein.framedPoint_ext ((thinBand_apply w a j t 0).trans (by rw [mul_zero]; rfl))
      (bandWidth_thinBand w a j ((((hg.contMDiffOn j).comp (f := fun s : ℝ => (t, s))
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (s := univ)
        fun s _ => ⟨ht, mem_univ _⟩).contMDiffAt univ_mem).mdifferentiableAt (by simp)))
  rw [coreSupport, coreSupport, image_union, image_iUnion, image_iUnion]
  refine congrArg₂ (· ∪ ·) (iUnion_congr fun i => ?_) (iUnion_congr fun j => ?_)
  · rw [← range_comp]
    exact congrArg range (funext (hc i))
  · rw [image_image]
    exact image_congr (ha j)

end Widen

section Column

variable {ψ : EuclideanSpace ℝ (Fin 2) → F} {r₀ r l : ℝ}

/-- The framed core of a standing ribbon of half width `1/4` in a column. -/
theorem coreFrame_eq_of_standing {b : ℝ × ℝ → F × ℝ} {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : |q 2| ≤ 1)
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, b (s, t) = cubeChart ψ r₀ r l !₂[q 0, q 1, q 2 + t / 4]) :
    coreFrame b s = ⟨cubeChart ψ r₀ r l q, ((0 : EuclideanSpace ℝ (Fin 2)), r / 128)⟩ := by
  let b' : ℝ × ℝ → F × ℝ := fun p =>
    ((cubeChart ψ r₀ r l q).1, (cubeChart ψ r₀ r l q).2 + p.2 * (r / 128))
  have e : ∀ᶠ t in 𝓝 (0 : ℝ), b (s, t) = b' (0, t) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with t ht
    have ht' : |t / 4| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact div_le_div_of_nonneg_right (abs_le.2 ht) (by norm_num)
    rw [h t ht, cubeChart_add_vertical (hq.trans (by norm_num))
      ((abs_add_le _ _).trans (by linarith))]
    refine Prod.ext rfl ?_
    show (cubeChart ψ r₀ r l q).2 + t / 4 / 32 * r = (cubeChart ψ r₀ r l q).2 + t * (r / 128)
    ring
  have hd : HasDerivAt (fun t : ℝ => (b' (0, t)).2) (r / 128) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (r / 128)).const_add _).congr_deriv (one_mul _)
  refine (coreFrame_congr e).trans (Canon.Skein.framedPoint_ext ?_ ?_)
  · exact Prod.ext rfl (show _ + 0 * _ = _ by ring)
  · exact (bandWidth_of_vertical (fun _ => rfl) hd.differentiableAt).trans
      (Prod.ext rfl hd.deriv)

variable {n m : Fin 3 → ℕ} {c : ∀ k, Fin (n k) → ℝ × ℝ → F × ℝ}
  {a : ∀ k, Fin (m k) → ℝ × ℝ → F × ℝ} {σ : ∀ k, Fin (m k) × Bool → ℤˣ}

/-- The framed cores in the ball of a triple are those of the standard picture. -/
theorem IsTripleBands.mem_coreSupport_iff (h : IsTripleBands (cubeChart ψ r₀ r l) c a σ)
    (hinj : Injective (cubeChart ψ r₀ r l)) {k : Fin 3} {x : FramedPoint F}
    (hx : x.proj ∈ cubeChart ψ r₀ r l '' standardBall) :
    x ∈ coreSupport (c k) (a k) ↔ ∃ q ∈ pictureCores k ∩ standardBall,
      x = ⟨cubeChart ψ r₀ r l q, ((0 : EuclideanSpace ℝ (Fin 2)), r / 128)⟩ := by
  have key : ∀ y, ∀ s ∈ coreDom (n := n k) (m := m k) y,
      core (c k) (a k) y s ∈ cubeChart ψ r₀ r l '' standardBall →
      ∃ q ∈ pictureCores k ∩ standardBall, coreFrame (Sum.elim (c k) (a k) y) s =
        ⟨cubeChart ψ r₀ r l q, ((0 : EuclideanSpace ℝ (Fin 2)), r / 128)⟩ := by
    intro y s hs hys
    obtain ⟨q, hq, hqt⟩ := h.standing k y s hs hys
    exact ⟨q, hq, coreFrame_eq_of_standing (abs_two_le_of_mem_pictureCores hq.1) hqt⟩
  rw [mem_coreSupport]
  constructor
  · rintro ⟨y, s, hs, rfl⟩
    obtain ⟨q, hq, e⟩ := key y s hs (by rwa [RibbonSurgery.core_eq_elim])
    exact ⟨q, hq, e⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨y, s, hs, e⟩ := h.exists_core k q hq
    obtain ⟨q', hq', e'⟩ := key y s hs (e ▸ ⟨q, hq.2, rfl⟩)
    have e2 : cubeChart ψ r₀ r l q = cubeChart ψ r₀ r l q' := by
      rw [← e, RibbonSurgery.core_eq_elim]
      exact congrArg Bundle.TotalSpace.proj e'
    obtain rfl := hinj e2
    exact ⟨y, s, hs, e'⟩

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- **Curves from the bands of a skein triple in a column.**  The cores of the bands of a crossing
and its smoothings in a column, the ends being made transverse to the boundary, are tangles of
framed curves which differ only in the column. -/
theorem IsTripleBands.exists_agreesInColumn (h : IsTripleBands (cubeChart ψ r₀ r (1 / 3)) c a σ)
    (hψ : IsPlaneChartMap ψ) (hr : 0 < r) (h0 : 0 ≤ r₀ - r) (h1 : r₀ + r ≤ 1)
    (hc : ∀ k i p, (c k i p).2 ∈ Ioo (0 : ℝ) 1) (ha : ∀ k j p, (a k j p).2 ∈ Ioo (0 : ℝ) 1) :
    ∃ (K : Set (FramedPoint F)) (E : Set ((F × ℝ) × ℤˣ))
      (α : Fin 3 → Canon.Skein.StatedTangle F), IsColumn (ψ ∘ planePoint) modelBox r₀ r K ∧ ∀ k,
        AgreesInColumn (ψ ∘ planePoint) modelBox r₀ r K E (cubePicture (1 / 3) k) ∅ (α k) ∧
          IsGermClass (c k) (clampArc (a k)) (σ k) (TangleClass.mk (α k)) := by
  have hl : (1 : ℝ) / 8 ≤ 1 / 3 := by norm_num
  have hinj := (isOpenEmbedding_cubeChart (c := r₀) hψ hr.ne' hl).injective
  let D : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ i, |p i| < 3}
  have hbox : ∀ {p}, cubeMap (1 / 3) p ∈ modelBox ↔ p ∈ D := fun {p} =>
    (cubeMap_mem_modelBox hl (by norm_num)).trans (by norm_num [D])
  have hDB : D ⊆ standardBall := fun p hp i => (hp i).le
  have hB : IsCompact (cubeChart ψ r₀ r (1 / 3) '' standardBall) :=
    isCompact_standardBall.image (isOpenEmbedding_cubeChart hψ hr.ne' hl).continuous
  obtain ⟨a', hg, hj, htr, hend, hout, hin, hheight⟩ := exists_transverse_of_runsAlong
    h.isTangleParam hB (by rintro _ ⟨p, -, rfl⟩; exact hψ.isInteriorPoint _) h.runsAlong
  -- the framed points
  let pt : EuclideanSpace ℝ (Fin 3) → FramedPoint F := fun q =>
    ⟨cubeChart ψ r₀ r (1 / 3) q, ((0 : EuclideanSpace ℝ (Fin 2)), r / 128)⟩
  have hball : ∀ k {x : FramedPoint F}, x.proj ∈ cubeChart ψ r₀ r (1 / 3) '' standardBall →
      (x ∈ coreSupport (c k) (a' k) ↔ ∃ q ∈ pictureCores k ∩ standardBall, x = pt q) :=
    fun k x hx => (hin k x hx).trans (h.mem_coreSupport_iff hinj hx)
  have hoff : ∀ k l, ∀ x ∈ coreSupport (c k) (a' k), x.proj ∉ cubeChart ψ r₀ r (1 / 3) '' D →
      x ∈ coreSupport (c l) (a' l) := by
    intro k l x hx hxD
    by_cases hxB : x.proj ∈ cubeChart ψ r₀ r (1 / 3) '' standardBall
    · obtain ⟨q, hq, rfl⟩ := (hball k hxB).1 hx
      refine (hball l hxB).2 ⟨q, ⟨mem_pictureCores_of_far hq.1 ?_, hq.2⟩, rfl⟩
      by_contra hn
      obtain ⟨h0, h1⟩ := not_or.1 hn
      have h2 := abs_two_le_of_mem_pictureCores hq.1
      refine hxD ⟨q, fun i => ?_, rfl⟩
      fin_cases i
      exacts [(not_lt.1 h0).trans_lt (by norm_num), (not_lt.1 h1).trans_lt (by norm_num),
        h2.trans_lt (by norm_num)]
    · exact hout k l x hx hxB
  -- the tangles of the cores
  have h128 : (0 : ℝ) < 128 := by norm_num
  have hz : ∀ {k : ℕ} (b : Fin k → ℝ × ℝ → F × ℝ) i t, thinBand 128 b i (t, 0) = b i (t, 0) :=
    fun b i t => (thinBand_apply 128 b i t 0).trans (by rw [mul_zero])
  have hi : ∀ k, IsInner (thinBand 128 (c k)) (thinBand 128 (a' k)) := fun k =>
    ⟨fun i t => by rw [hz]; exact hc k i _, fun j t _ => by rw [hz, hheight]; exact ha k j _,
      fun j b => by simp only [hz]; exact htr k j b⟩
  let α : Fin 3 → Canon.Skein.StatedTangle F := fun k =>
    ⟨coreTangle ((hg k).thinBand h128) (hi k), σ k⟩
  have hα : ∀ k, (α k).support = widen 128 '' coreSupport (c k) (a' k) := fun k =>
    coreSupport_thinBand (hg k)
  have hends : ∀ k, (α k).statedEnds = coreEnds (a k) (σ k) := fun k =>
    congrArg range (funext fun p => Prod.ext ((hz (a' k) p.1 _).trans (hend k p.1 p.2)) rfl)
  refine ⟨widen 128 '' {x | x ∈ coreSupport (c 0) (a' 0) ∧
      x.proj ∉ cubeChart ψ r₀ r (1 / 3) '' D}, coreEnds (a 0) (σ 0), α, ⟨hr, h0, h1, ?_⟩,
    fun k => ⟨⟨?_, ?_⟩, _, _, (hg k).thinBand h128, hi k,
      (hj k).trans (areJoined_thinBand (hg k) h128), rfl⟩⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨x, ⟨-, hx⟩, rfl⟩, rfl⟩ ⟨y, hy, e⟩
    obtain ⟨p, rfl⟩ := (MarkedBridge.bijective_cubeMap hl).2 y
    exact hx ⟨p, hbox.1 hy, e⟩
  · rw [hα]
    have hpt : ∀ q, widen 128 (pt q) =
        ⟨column (ψ ∘ planePoint) r₀ r (cubeMap (1 / 3) q), ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩ :=
      fun q => Canon.Skein.framedPoint_ext rfl (Prod.ext (smul_zero _)
        (mul_div_cancel₀ r h128.ne'))
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxD : x.proj ∈ cubeChart ψ r₀ r (1 / 3) '' D
      · obtain ⟨q, hq, rfl⟩ := (hball k (image_mono hDB hxD)).1 hx
        obtain ⟨p, hp, e⟩ := hxD
        obtain rfl := hinj e
        exact .inr ⟨_, ⟨⟨p, hq.1, rfl⟩, hbox.2 hp⟩, (hpt p).symm⟩
      · exact .inl ⟨x, ⟨hoff k 0 x hx hxD, hxD⟩, rfl⟩
    · rintro (⟨x, ⟨hx, hxD⟩, rfl⟩ | ⟨_, ⟨⟨q, hq, rfl⟩, hb⟩, rfl⟩)
      · exact ⟨x, hoff 0 k x hx hxD, rfl⟩
      · have hqB := hDB (hbox.1 hb)
        exact ⟨pt q, (hball k ⟨q, hqB, rfl⟩).2 ⟨q, ⟨hq, hqB⟩, rfl⟩, hpt q⟩
  · rw [hends, h.ends k 0]
    simp [columnEnds]

end Column

section Triple

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- **Kauffman triples of curves from skein triples of bands.** -/
theorem exists_isStatedKauffmanTriple_of_isSkeinTriple (o : Manifold.Orientation (𝓡∂ 2) F)
    {Tp TA TB : StatedSurfaceTangle (𝓡∂ 2) F} (h : StatedTangle.IsSkeinTriple o Tp TA TB) :
    ∃ α αA αB : Canon.Skein.StatedTangle F, IsStatedKauffmanTriple o.toOther α αA αB ∧
      tangleClassEquiv o (Quot.mk _ Tp) = TangleClass.mk α ∧
      tangleClassEquiv o (Quot.mk _ TA) = TangleClass.mk αA ∧
      tangleClassEquiv o (Quot.mk _ TB) = TangleClass.mk αB := by
  obtain ⟨ψ, r₀, r, n, m, c, a, σ, hψ, hr, h0, h1, hb, hc, ha, hcl⟩ :=
    exists_isTripleBands_cubeChart o (T := ![Tp, TA, TB]) h
  obtain ⟨K, E, α, hK, hα⟩ := hb.exists_agreesInColumn hψ.isPlaneChartMap hr h0 h1 hc ha
  have hcube := MarkedBridge.isProfile_cube (k := 1 / 3) (by norm_num) le_rfl
  have h1 := (hα 0).1
  have h2 := (hα 1).1
  have h3 := (hα 2).1
  rw [cubePicture_zero (by norm_num)] at h1
  rw [cubePicture_one (by norm_num)] at h2
  rw [cubePicture_two (by norm_num)] at h3
  obtain ⟨αA, hA, hAi⟩ := exists_agreesInColumn_of_profiles hψ hK (.inl rfl) hcube
    MarkedBridge.isProfile_bendExcess h2
  obtain ⟨αB, hB, hBi⟩ := exists_agreesInColumn_of_profiles hψ hK (.inr rfl) hcube
    MarkedBridge.isProfile_bendExcess h3
  rw [← MarkedBridge.smoothingModel_eq_profileModel, ← OtherBridge.smoothingModelA_eq] at hA
  rw [← MarkedBridge.smoothingModel_eq_profileModel, ← OtherBridge.smoothingModelB_eq] at hB
  exact ⟨α 0, αA, αB, ⟨ψ, r₀, r, K, E, hψ, hK, h1, hA, hB⟩, hcl 0 _ (hα 0).2,
    (hcl 1 _ (hα 1).2).trans (Quotient.sound hAi), (hcl 2 _ (hα 2).2).trans (Quotient.sound hBi)⟩

end Triple

end Links5
