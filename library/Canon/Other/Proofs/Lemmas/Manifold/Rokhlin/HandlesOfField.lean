import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.BandSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelLift
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MorseFilling

/-!
# The middle handles of a field in general position

For an ordered Morse function with a gradient-like field whose descending orbits from the middle
critical points pass the lower level off a given closed set, the orbits between the two levels
give middle handles whose attaching tubes stay away from that set.

## Main results

* `Canon.Bordism.exists_middleHandles_of_field`.
-/

noncomputable section

open Module Set Function Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon

namespace Bordism

variable {M N N' : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {f : W.carrier → ℝ} {a b : ℝ} {ι : N.carrier → W.carrier} {ι' : N'.carrier → W.carrier}

/-- The middle critical points of an ordered Morse function, with oriented linear coordinates of
a gradient-like field, in a compact band. -/
private theorem exists_band (hf : W.IsOrderedMorse f a b)
    {V : W.Interior → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → W.Interior → W.Interior}
    (hV : IsGradientLike (n := 4) (f ∘ W.interiorIncl) V) (hφ : IsFlowOf φ V)
    (hdesc : ∀ p x, IsCriticalPoint (𝓡 4) (f ∘ W.interiorIncl) p →
      f (W.interiorIncl p) ∈ Ioo a b → x ≠ p → Tendsto (fun t => φ t x) atTop (𝓝 p) →
      ∃ t, f (W.interiorIncl (φ t x)) = a) :
    ∃ (k : ℕ) (S : Fin k → SaddleData (f ∘ W.interiorIncl) V) (lo hi : ℝ),
      IsSaddleBand (f ∘ W.interiorIncl) V φ S lo a b hi ∧ 0 < lo ∧ hi < 1 ∧
      ∀ i, IsPositiveTangentFrame W.interiorOrientation fun j =>
        tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (S i).embed
          ⟨(0 : ℂ × ℂ), (![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)] j : ℂ × ℂ)⟩ := by
  have hfs := hf.isAdapted.isMorse
  set F := f ∘ W.interiorIncl with hFdef
  have hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F := hfs.1.comp W.contMDiff_interiorIncl
  have hcrit : ∀ p, IsCriticalPoint (𝓡 4) F p →
      IsCriticalPoint (collarModel 3) f (W.interiorIncl p) := fun p =>
    (W.isCriticalPoint_interiorIncl_iff hfs.1 p).1
  have hfin := finite_criticalPoints_interior (d := 3) hf.isAdapted
  have hidx : ∀ p, IsCriticalPoint (𝓡 4) F p → F p ∈ Ioo a b → hessianIndex (𝓡 4) F p = 2 :=
    fun p hp hI => by
      rw [hFdef, hessianIndex_comp_isLocalDiffeomorphAt (W.isLocalDiffeomorph_interiorIncl p)
        (W.isInteriorPoint_interiorIncl p) (hfs.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
        (hcrit p hp)]
      exact hf.index_middle _ (hcrit p hp) hI
  set Cs := {p | IsCriticalPoint (𝓡 4) F p ∧ F p ∈ Ioo a b}
  have : Finite Cs := (hfin.subset fun p hp => hp.1).to_subtype
  obtain ⟨k, ⟨enum⟩⟩ := Finite.exists_equiv_fin Cs
  choose S hS hSor using fun i : Fin k => exists_saddleData W.interiorOrientation hV hF
    (enum.symm i).2.1 (hidx _ (enum.symm i).2.1 (enum.symm i).2.2)
  obtain ⟨ε, hε, hεa, hεb, hεc⟩ : ∃ ε, 0 < ε ∧ ε < a ∧ b + ε < 1 ∧
      ∀ p, IsCriticalPoint (𝓡 4) F p → ε < |F p - a| ∧ ε < |F p - b| := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a ∧ b + ε < 1 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hf.zero_lt),
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hf.lt_one))] with ε h1 h2
      exact ⟨h1, by linarith [show ε < 1 - b from h2]⟩
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ {p | IsCriticalPoint (𝓡 4) F p},
        ε < |F p - a| ∧ ε < |F p - b| := hfin.eventually_all.2 fun p hp => by
      obtain ⟨ha, hb⟩ := hf.ne_value _ (hcrit p hp)
      exact nhdsWithin_le_nhds ((show ∀ᶠ ε in 𝓝 (0 : ℝ), ε < |F p - a| from
        Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 ha))).and
        (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 hb))))
    obtain ⟨ε, ⟨⟨h1, h1'⟩, h2⟩, h3⟩ :=
      ((h1.and h2).and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ))).exists
    exact ⟨ε, h3, h1, h1', h2⟩
  refine ⟨k, S, a - ε, b + ε, ?_, by linarith, hεb, hSor⟩
  refine
    { gradientLike := hV
      isFlow := hφ
      contMDiff := hF
      lo_lt := by linarith
      lt_hi := by linarith
      isCompact_band := (isCompact_interior_sublevel hf.isAdapted hεb).of_isClosed_subset
        (isClosed_Icc.preimage hF.continuous) fun x hx => hx.2
      injOn_criticalPoints := fun p hp q hq he => W.isOpenEmbedding_interiorIncl.injective
        (hf.isAdapted.injOn_criticalPoints (hcrit p hp) (hcrit q hq) he)
      injective_point := fun i j he => enum.symm.injective
        (Subtype.ext (((hS i).symm.trans he).trans (hS j)))
      value_mem := fun i => by rw [hS i]; exact (enum.symm i).2.2
      exists_eq_point := fun p hp hI => ?_
      descending := fun i x hne hl => ?_ }
  · obtain ⟨h1, h2⟩ := hεc p hp
    have hI' : F p ∈ Ioo a b := by
      constructor
      · by_contra h
        rw [abs_sub_comm, abs_of_nonneg (by linarith [not_lt.1 h])] at h1
        linarith [hI.1]
      · by_contra h
        rw [abs_of_nonneg (by linarith [not_lt.1 h])] at h2
        linarith [hI.2]
    exact ⟨enum ⟨p, hp, hI'⟩, by rw [hS, enum.symm_apply_apply]⟩
  · rw [hS i] at hne hl
    exact hdesc _ x (enum.symm i).2.1 (enum.symm i).2.2 hne hl

/-- The orbits of a gradient-like field whose descending orbits from the middle points pass the
lower level off a closed set give middle handles with tubes away from that set. -/
theorem exists_middleHandles_of_field (hf : W.IsOrderedMorse f a b)
    (hι : W.IsRegularLevel f a ι) (hι' : W.IsRegularLevel f b ι')
    {V : W.Interior → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → W.Interior → W.Interior}
    (hV : IsGradientLike (n := 4) (f ∘ W.interiorIncl) V) (hφ : IsFlowOf φ V)
    {Z : Set N.carrier} (hZ : IsClosed Z)
    (hdesc : ∀ p x, IsCriticalPoint (𝓡 4) (f ∘ W.interiorIncl) p →
      f (W.interiorIncl p) ∈ Ioo a b → x ≠ p → Tendsto (fun t => φ t x) atTop (𝓝 p) →
      ∃ t z, z ∉ Z ∧ W.interiorIncl (φ t x) = ι z) :
    ∃ H : W.MiddleHandles f a b ι ι', ∀ j, Disjoint (closure (range (H.tube j))) Z := by
  have hfc := hf.isAdapted.isMorse.1
  set F := f ∘ W.interiorIncl with hFdef
  obtain ⟨k, S, lo, hi, B, hlo, hhi, hSor⟩ := exists_band hf hV hφ fun p x hp hI hne hl => by
    obtain ⟨t, z, -, hz⟩ := hdesc p x hp hI hne hl
    exact ⟨t, hz ▸ hι.apply_eq z⟩
  set κ₀ := hι.lift with hκ₀
  set κ₁ := hι'.lift with hκ₁
  have hlev : ∀ y, F (κ₀ y) = a := hι.apply_eq
  have hlev' : ∀ y, F (κ₁ y) = b := hι'.apply_eq
  have hrange : range κ₀ = F ⁻¹' {a} :=
    Subset.antisymm (range_subset_iff.2 hlev) fun y hy => hι.exists_lift_eq hy
  have hrange' : range κ₁ = F ⁻¹' {b} :=
    Subset.antisymm (range_subset_iff.2 hlev') fun y hy => hι'.exists_lift_eq hy
  have hfeet : ∀ i, ∀ z ∈ Z, ¬ Tendsto (fun t => φ t (κ₀ z)) atTop (𝓝 (S i).point) := by
    intro i z hz hxl
    have hp : F (S i).point ∈ Ioo a b := B.value_mem i
    have hne : κ₀ z ≠ (S i).point := fun e => hp.1.ne' (e ▸ hlev z)
    obtain ⟨t, z', hz', he⟩ := hdesc _ _ (S i).isCriticalPoint hp hne hxl
    have hta : F (φ t (κ₀ z)) = F (φ 0 (κ₀ z)) := by
      rw [hφ.map_zero, hlev z]
      exact (congrArg f he).trans (hι.apply_eq z')
    have ht : t = 0 := (hV.strictMono_height hφ B.contMDiff
      (hι.not_isCriticalPoint_lift hfc z)).injective hta
    rw [ht, hφ.map_zero] at he
    exact hz' (hι.isEmbedding.injective he ▸ hz)
  obtain ⟨e, δ, O, T, σ, C, w, hdisj, hT, hσ, hA, hC, hglue, hTZ⟩ := B.exists_surgeryGluing
    hf.lt hSor (hι.isFlowSlice_lift hfc hV) hι.isEmbedding_lift hrange
    (hι'.isFlowSlice_lift hfc hV) hι'.isEmbedding_lift hrange' hZ hfeet
  have hg : ∀ i, IsOrientedSaddleChart W.interiorOrientation F δ lo hi (F (S i).point)
      ((S i).chart φ e) := fun i => w.isOrientedSaddleChart B i (hSor i)
  have ha : a ∈ Ioo lo hi := ⟨B.lo_lt, hf.lt.trans B.lt_hi⟩
  have hnA : ∀ y, y ∉ (⋃ i, coreCircle (T i)) → y ∉ saddleLimitSet φ S κ₀ atTop :=
    fun y hy => hA ▸ hy
  have hAo : IsOpen (saddleLimitSet φ S κ₀ atTop)ᶜ := by
    rw [hA]
    refine @IsClosed.isOpen_compl _ _ _ (isClosed_iUnion_of_finite fun i => ?_)
    exact (isCompact_range ((hglue.link.tube i).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  have hloc : ∀ i, ∀ p ∈ saddleDomain δ lo hi (F (S i).point),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (collarModel 3) ∞ (W.interiorIncl ∘ (S i).chart φ e) p :=
    fun i p hp => ((hg i).isLocalDiffeomorphAt p hp).comp
      (K := collarModel 3) (P := W.carrier) (W.isLocalDiffeomorph_interiorIncl _)
  let orbit : N.carrier × ℝ → W.carrier := fun q =>
    W.interiorIncl (hitPoint F φ (κ₀ q.1, q.2))
  refine ⟨
    { count := k
      lo := lo
      hi := hi
      width := δ
      value := fun i => F (S i).point
      chart := fun i => W.interiorIncl ∘ (S i).chart φ e
      tube := T
      newTube := σ
      orbit := orbit
      climb := C
      lo_lt := B.lo_lt
      lt_hi := B.lt_hi
      lo_pos := hlo
      hi_lt_one := hhi
      width_pos := w.width_pos
      value_mem := B.value_mem
      chart_isLocalDiffeomorphAt := hloc
      chart_injOn := fun i => W.isOpenEmbedding_interiorIncl.injective.comp_injOn (hg i).injOn
      chart_disjoint := fun i j h => by
        simp only [image_comp]
        exact disjoint_image_of_injective W.isOpenEmbedding_interiorIncl.injective (hdisj h)
      chart_height := fun i => (hg i).height
      chart_oriented := fun i p hp => ?_
      orbit_height := fun y hy t ht =>
        apply_hitPoint (B.mem_hitDomain_level hf.lt.le (hlev y) (hnA y hy) ht)
      orbit_start := fun y hy => by
        show W.interiorIncl (hitPoint F φ (κ₀ y, a)) = ι y
        rw [← hlev y, hV.hitPoint_self hφ B.contMDiff (hι.not_isCriticalPoint_lift hfc y)]
        rfl
      orbit_isLocalDiffeomorphAt := fun y hy t ht =>
        (B.isLocalDiffeomorphAt_orbit hf.lt.le (hι.isFlowSlice_lift hfc hV) hι.injective_lift hlev
          hAo (q := (y, t)) ⟨hnA y hy, ht⟩).comp (K := collarModel 3) (P := W.carrier)
          (W.isLocalDiffeomorph_interiorIncl _)
      orbit_injOn := hA ▸
        (W.isOpenEmbedding_interiorIncl.injective.comp_injOn
          (B.injOn_orbit hf.lt.le hι.injective_lift hlev))
      orbit_image := ?_
      orbit_tube := fun i z v hv t ht => congrArg W.interiorIncl (by
        show hitPoint F φ (κ₀ (T i (z, v)), t) = _
        rw [show κ₀ (T i (z, v)) = _ from hT i z v]
        exact w.hitPoint_saddlePoint B i z hv ha ht)
      tube_eq := fun i z v => congrArg W.interiorIncl (hT i z v)
      newTube_eq := fun i u v => congrArg W.interiorIncl (hσ i u v)
      climb_eq := fun y hy => congrArg W.interiorIncl (hC y hy)
      gluing := hglue }, hTZ⟩
  · refine (iff_of_eq (congrArg _ (funext fun j => ?_))).1
      (IsOrientationPreserving.isPositiveTangentFrame W.isOrientationPreserving_interiorIncl
        ((hg i).oriented p hp))
    exact (tangentMap_comp_at _ (W.contMDiff_interiorIncl.mdifferentiable (by simp) _)
      (((hg i).isLocalDiffeomorphAt p hp).mdifferentiableAt (by simp))).symm
  · rw [← hA, show orbit = W.interiorIncl ∘ fun q : N.carrier × ℝ =>
      hitPoint F φ (κ₀ q.1, q.2) from rfl, image_comp, w.image_orbit B hf.lt.le hrange,
      image_sdiff W.isOpenEmbedding_interiorIncl.injective, image_iUnion]
    simp only [image_comp]
    congr 1
    refine Subset.antisymm (image_subset_iff.2 fun x hx => hx) fun x hx => ?_
    obtain ⟨y, rfl⟩ := W.range_interiorIncl.ge
      (isInteriorPoint_of_lt_one hf.isAdapted ((show f x < hi from hx.2).trans hhi))
    exact ⟨y, hx, rfl⟩

end Bordism

end Canon

end
