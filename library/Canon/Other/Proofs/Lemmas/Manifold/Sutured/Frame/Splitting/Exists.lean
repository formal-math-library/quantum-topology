import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.EdgeDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.PushedEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.StageFree
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.SquarePush
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Every frame splits its piece

The cores are pushed up and the piece off the squares. The discs are the copies of the free discs
and of the edges of the cores in the pushed piece, and these last are discs. What lies between them
either goes by the push into one core or into the regions, where all loops are null-homotopic. In
the first case a function cuts it off: the part of the core stretches onto the moved one.

## Main results

* `Canon.Sutured.Frame.exists_splitting`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A smooth map that does not vanish on a compact set, scaled to unit modulus there. -/
private theorem exists_unit_map {K : Set N} (hK : IsCompact K) {z : N → ℂ}
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ z) (h0 : ∀ x ∈ K, z x ≠ 0) :
    ∃ ψ : N → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ ∧ (∀ x ∈ K, ‖ψ x‖ = 1) ∧
      (∀ x ∈ K, ψ x = 1 ↔ (z x).im = 0 ∧ 0 < (z x).re) ∧
      ∀ x, z x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x =
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (z y).im) x := by
  have hq : Continuous fun x => Complex.normSq (z x) :=
    Complex.continuous_normSq.comp hz.continuous
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (a := (0 : ℝ)) hq.continuousOn
    fun x hx => Complex.normSq_pos.2 (h0 x hx)
  set c := min m 1
  have hc : 0 < c := lt_min hm one_pos
  let σ : ℝ → ℝ := fun s => Real.smoothTransition ((s - c / 2) / (c / 2))
  let f : ℝ → ℝ := fun s => s * σ s + c / 2 * (1 - σ s)
  have hfpos : ∀ s, 0 < f s := fun s => by
    rcases le_or_gt s (c / 2) with h | h
    · have : σ s = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      simp [f, this, hc]
    · have h' : 0 ≤ (s - c / 2) * σ s :=
        mul_nonneg (sub_nonneg.2 h.le) (Real.smoothTransition.nonneg _)
      show 0 < s * σ s + c / 2 * (1 - σ s)
      linarith
  have hfeq : ∀ s, c ≤ s → f s = s := fun s hs => by
    have : σ s = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div₀ (by linarith)).2 (by linarith))
    simp [f, this]
  have hf : ContDiff ℝ ∞ f := by
    have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
    fun_prop
  let g : ℝ → ℝ := fun s => (Real.sqrt (f s))⁻¹
  have hg : ContDiff ℝ ∞ g :=
    (hf.sqrt fun s => (hfpos s).ne').inv fun s => (Real.sqrt_pos.2 (hfpos s)).ne'
  have hgpos : ∀ s, 0 < g s := fun s => inv_pos.2 (Real.sqrt_pos.2 (hfpos s))
  have hnsq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => Complex.normSq (z x) := by
    have : ContDiff ℝ ∞ fun w : ℂ => w.re * w.re + w.im * w.im :=
      (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
    simpa [Complex.normSq_apply, comp_def] using this.contMDiff.comp hz
  have hscale : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => g (Complex.normSq (z x)) :=
    hg.contMDiff.comp hnsq
  have hnorm : ∀ x ∈ K, g (Complex.normSq (z x)) = ‖z x‖⁻¹ := fun x hx => by
    show (Real.sqrt (f (Complex.normSq (z x))))⁻¹ = _
    rw [hfeq _ ((min_le_left m 1).trans (hmK x hx)), Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  refine ⟨fun x => g (Complex.normSq (z x)) • z x, hscale.smul hz, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (hgpos _).le, hnorm x hx,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 x hx))]
  · have hp := hgpos (Complex.normSq (z x))
    refine ⟨fun h => ?_, fun ⟨hi, hr⟩ => ?_⟩
    · have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.one_re,
        Complex.one_im] at hre him
      exact ⟨(mul_eq_zero.1 him).resolve_left hp.ne',
        pos_of_mul_pos_right (hre.symm ▸ one_pos) hp.le⟩
    · have hw : z x = ((z x).re : ℂ) := Complex.ext rfl (by simp [hi])
      show g (Complex.normSq (z x)) • z x = 1
      rw [hnorm x hx, hw, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.real_smul,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one]
  · have h1 : g (Complex.normSq (z x)) = 1 := by
      simp [g, hx, hfeq 1 (min_le_right m 1)]
    have hi : (z x).im = 0 := by simp [hx]
    rw [show (fun y => (g (Complex.normSq (z y)) • z y).im) =
        (fun y => g (Complex.normSq (z y))) * fun y => (z y).im from
        funext fun y => by simp]
    have hd := ((hscale x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt.mul
      ((Complex.imCLM.contMDiff.comp hz x).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    refine hd.mfderiv.trans ?_
    refine ContinuousLinearMap.ext fun v => ?_
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (z y).im) x
    let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => g (Complex.normSq (z y))) x
    show g (Complex.normSq (z x)) * A v + (z x).im * B v = A v
    rw [h1, hi, one_mul, zero_mul, add_zero]

/-- A point `a (w + 1) - 1` with `‖w‖ = 1` and `a` in the unit interval, where `a = 1` if `w = 1`,
is not zero, and is real and positive just when `w = 1`. -/
private theorem affine_circle {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ = 1)
    (h1 : w = 1 → a = 1) :
    (a • (w + 1) - 1 : ℂ) ≠ 0 ∧
      ((a • (w + 1) - 1).im = 0 ∧ 0 < (a • (w + 1) - 1).re ↔ w = 1 ∧ a = 1) := by
  have hsq : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
  have hre : (a • (w + 1) - 1 : ℂ).re = a * (w.re + 1) - 1 := by simp; ring
  have him : (a • (w + 1) - 1 : ℂ).im = a * w.im := by simp
  have key : a * w.im = 0 → a * (w.re + 1) - 1 = -1 ∨ (w = 1 ∧ a = 1) := fun h => by
    rcases mul_eq_zero.1 h with h | h
    · exact .inl (by simp [h])
    · rw [h] at hsq
      have : (w.re - 1) * (w.re + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · have hw1 : w = 1 := Complex.ext (by simp; linarith) (by simp [h])
        exact .inr ⟨hw1, h1 hw1⟩
      · exact .inl (by rw [h']; simp)
  refine ⟨fun h => ?_, fun ⟨hi, hr⟩ => ?_, fun ⟨hw1, ha1⟩ => ?_⟩
  · have h0 := congrArg Complex.re h
    rw [hre, Complex.zero_re] at h0
    rcases key (by simpa [him] using congrArg Complex.im h) with hk | ⟨rfl, rfl⟩
    · linarith
    · norm_num at h0
  · rw [him] at hi
    rw [hre] at hr
    exact (key hi).resolve_left fun hk => by linarith
  · simp [hw1, ha1]

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] [SigmaCompactSpace N]
  [IsManifold (𝓡 3) ∞ N] in
/-- A component of a union of two disjoint closed sets is one of its part. -/
private theorem connectedComponentIn_union {A B : Set N} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) {x : N} (hx : x ∈ A) :
    connectedComponentIn (A ∪ B) x = connectedComponentIn A x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono x subset_union_left)
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (.inl hx)) fun y hy => ?_
  by_contra hyA
  obtain ⟨w, -, hwA, hwB⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn A B
    hA hB (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn (.inl hx), hx⟩
    ⟨y, hy, (connectedComponentIn_subset _ _ hy).resolve_left hyA⟩
  exact disjoint_left.1 hd hwA hwB

/-- Every frame splits its piece: a disc system off the cores leaves parts that are free of stages
and off the cores, or move into one core and hold it and no other and are then cut off by functions,
so less thin collars they are bodies. -/
theorem Frame.exists_splitting {O : Set SphereThree} {P : Piece SphereThree} (F : Frame O P) :
    ∃ ψ, P.IsDiscSystem ψ ∧ F.Splits ψ := by
  classical
  obtain ⟨Ψ, H, hH, hHm, hH01, hHpos, hΨk, hHk, hmiss, hfix, hΨtr, hpath,
      hshift⟩ :=
    F.exists_squarePush fun D hD => F.inter_edge_nonempty hD.1
  obtain ⟨Φ, hΦ, hΦ0, hΦh, hΦnear, hΦk, -⟩ := F.exists_coreFlow
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have hk : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core i) := fun i =>
    (F.isStage i).isCompactSide.contMDiff
  let G : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree := (Φ 1).trans Ψ
  have hGval : ∀ x, G x = Ψ (Φ 1 x) := fun x => rfl
  have hΦside : ∀ t {x}, x ∈ P.side → Φ t x ∈ P.side := fun t x hx => by
    rcases (show 0 ≤ P.height x from hx).eq_or_lt with h | h
    exacts [((hΦh t x).2.2 h.symm).ge, ((hΦh t x).1.2 h).le]
  have hΨside : ∀ {x}, x ∈ P.side → Ψ x ∈ P.side := fun {x} hx => by
    rw [← (hH01 x hx).2]
    exact hHm ⟨⟨zero_le_one, le_rfl⟩, hx⟩
  have hGside : ∀ {x}, x ∈ P.side → G x ∈ P.side := fun hx => hΨside (hΦside 1 hx)
  have hGpos : ∀ {x}, 0 < P.height x → 0 < P.height (G x) := fun {x} hx => by
    have h := (hΦh 1 x).1.2 hx
    rw [hGval, ← (hH01 _ h.le).2]
    exact hHpos 1 ⟨zero_le_one, le_rfl⟩ _ h
  have hGk : ∀ {i x}, x ∈ P.side → 0 ≤ F.core i x → 0 < F.core i (G x) := fun {i x} hx hi =>
    hΨk i _ (hΦside 1 hx) (hΦk i 1 x one_pos hi)
  -- the homotopy of the push
  let HG : ℝ × SphereThree → SphereThree := fun p => H (p.1, Φ p.1 p.2)
  have hHGm : MapsTo HG (Icc (0 : ℝ) 1 ×ˢ P.side) P.side := fun p hp =>
    hHm ⟨hp.1, hΦside p.1 hp.2⟩
  have hHG : ContinuousOn HG (Icc (0 : ℝ) 1 ×ˢ P.side) :=
    hH.comp (continuous_fst.prodMk hΦ).continuousOn fun p hp => ⟨hp.1, hΦside p.1 hp.2⟩
  have hHG01 : ∀ x ∈ P.side, HG (0, x) = x ∧ HG (1, x) = G x := fun x hx =>
    ⟨by simp [HG, hΦ0, (hH01 x hx).1], (hH01 _ (hΦside 1 hx)).2⟩
  -- the free discs
  set free := ⋃₀ F.freeDiscs
  set square := ⋃₀ F.squares
  have hfree : IsCompact free := by
    rw [show free = ⋃ D ∈ F.freeDiscs, D from sUnion_eq_biUnion]
    exact (F.finite_discs.subset sdiff_subset).isCompact_biUnion fun D hD =>
      F.isCompact_of_mem_discs hD.1
  have hsquare : IsCompact square := by
    rw [show square = ⋃ D ∈ F.squares, D from sUnion_eq_biUnion]
    exact (F.finite_discs.subset fun D hD => hD.1).isCompact_biUnion fun D hD =>
      F.isCompact_of_mem_discs hD.1
  have hfreeS : free ⊆ discSet P F.core F.disc := fun x ⟨D, hD, hx⟩ => F.subset_discSet hD.1 hx
  have hfreeN : ∀ x ∈ free, (∀ i, F.core i x < 0) ∧ x ∉ square := by
    rintro x ⟨D, hD, hx⟩
    refine ⟨fun i => ((hfreeS ⟨D, hD, hx⟩).1.2 i).lt_of_ne fun h =>
      hD.2 ⟨hD.1, i, x, hx, h⟩, ?_⟩
    rintro ⟨D', hD', hx'⟩
    exact hD.2 (((F.eq_of_mem_discs hD.1 hx).symm.trans (F.eq_of_mem_discs hD'.1 hx')) ▸ hD')
  have hsplit : ∀ x ∈ discSet P F.core F.disc, x ∉ square → x ∈ free := fun x hx hn => by
    have hD : connectedComponentIn (discSet P F.core F.disc) x ∈ F.discs := mem_image_of_mem _ hx
    exact ⟨_, ⟨hD, fun hs => hn ⟨_, hs, mem_connectedComponentIn hx⟩⟩,
      mem_connectedComponentIn hx⟩
  have hΨfree : ∀ y ∈ free, ∀ᶠ w in 𝓝 y, Ψ w = w := fun y ⟨D, hD, hy⟩ => hfix D hD y hy
  have hback : ∀ x, G x ∈ free → Φ 1 x ∈ free := fun x hx => by
    have := Ψ.injective ((hΨfree _ hx).self_of_nhds.trans (hGval x))
    rwa [← this]
  set F' : Set SphereThree := (fun x => Φ 1 x) ⁻¹' free
  have hF'side : F' ⊆ P.side := fun x hx => by
    rcases (show 0 ≤ P.height (Φ 1 x) from (hfreeS hx).1.1).eq_or_lt with h | h
    exacts [((hΦh 1 x).2.1 h.symm).ge, ((hΦh 1 x).1.1 h).le]
  have hF' : IsCompact F' := by
    rw [show F' = (Φ 1).symm '' free from Subset.antisymm
      (fun x hx => ⟨_, hx, (Φ 1).symm_apply_apply x⟩)
      (by rintro _ ⟨y, hy, rfl⟩; simpa [F'] using hy)]
    exact hfree.image (Φ 1).symm.continuous
  have hGF' : ∀ x ∈ F', G x = Φ 1 x := fun x hx => (hΨfree _ hx).self_of_nhds
  have : LocallyCompactSpace SphereThree :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  set U : Set SphereThree := (fun x => Φ 1 x) ⁻¹' squareᶜ ∩
    ((⋂ i, {x | F.core i (Φ 1 x) < 0}) ∩ ⋂ i, {x | F.core i (G x) < 0})
  have hU : IsOpen U := (hsquare.isClosed.isOpen_compl.preimage (Φ 1).continuous).inter
    ((isOpen_iInter_of_finite fun i => isOpen_lt ((hk i).continuous.comp (Φ 1).continuous)
      continuous_const).inter (isOpen_iInter_of_finite fun i =>
        isOpen_lt ((hk i).continuous.comp G.continuous) continuous_const))
  have hF'U : F' ⊆ U := fun x hx => ⟨(hfreeN _ hx).2, mem_iInter.2 (hfreeN _ hx).1,
    mem_iInter.2 fun i => by simpa [hGF' x hx] using (hfreeN _ hx).1 i⟩
  obtain ⟨L, hL, hFL, hLU⟩ := exists_compact_between hF' hU hF'U
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓡 3) (n := ⊤) hF'.isClosed hFL
  -- a width that separates the edges of the cores and the free discs
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 ∧ (∀ i, ∀ x ∈ L, F.core i (G x) ≤ -ε) ∧
      ∀ i j, i ≠ j → ∀ x ∈ P.side, |F.core i (G x)| < ε → ε ≤ |F.core j (G x)| := by
    refine (eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds |>.and
      ((eventually_all.2 fun i => ?_).and (eventually_all.2 fun i => eventually_all.2 fun j => ?_))
    · obtain ⟨m, hm, hmL⟩ := hL.exists_forall_le' (a := (0 : ℝ))
        ((hk i).continuous.comp G.continuous).neg.continuousOn
        fun x hx => neg_pos.2 (mem_iInter.1 (hLU hx).2.2 i)
      filter_upwards [Ioo_mem_nhdsGT hm] with ε hε x hx
      have : m ≤ -F.core i (G x) := hmL x hx
      linarith [hε.2]
    · by_cases hij : i = j
      · exact Eventually.of_forall fun ε h => absurd hij h
      obtain ⟨m, hm, hmK⟩ := P.isCompact_side.exists_forall_le' (a := (0 : ℝ))
        (f := fun x => max |F.core i (G x)| |F.core j (G x)|)
        (((hk i).continuous.comp G.continuous).abs.max
          ((hk j).continuous.comp G.continuous).abs).continuousOn
        fun x _ => by
          by_contra! h
          rw [max_le_iff, abs_nonpos_iff, abs_nonpos_iff] at h
          exact (F.disjoint hij).le_bot ⟨h.1.ge, h.2.ge⟩
      filter_upwards [Ioo_mem_nhdsGT hm] with ε hε _ x hx hlt
      exact hε.2.le.trans ((le_max_iff.1 (hmK x hx)).resolve_left fun h => by linarith [hε.2])
  obtain ⟨ε, ⟨hε1, hεL, hεij⟩, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  obtain ⟨ξ, hξ1, hξ0, hξI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, ℝ)) (n := ⊤) (s := ({0} : Set ℝ)) (t := Icc (-(ε / 2)) (ε / 2)) isClosed_singleton
    (by rw [interior_Icc, singleton_subset_iff]; exact ⟨by linarith, by linarith⟩)
  have hξfar : ∀ s, ε ≤ |s| → ∀ᶠ s' in 𝓝 s, ξ s' = 0 := fun s hs =>
    mem_of_superset ((isClosed_Icc (a := -(ε / 2)) (b := ε / 2)).isOpen_compl.mem_nhds fun h => by
      linarith [abs_le.2 ⟨h.1, h.2⟩]) fun s' h => hξ0 s' h
  have hξne : ∀ {s}, ξ s ≠ 0 → |s| < ε := fun {s} h => by
    by_contra h'
    exact h (hξfar s (not_lt.1 h')).self_of_nhds
  let wf : SphereThree → ℂ := fun x => F.disc (Φ 1 x)
  let wc : Fin F.card → SphereThree → ℂ := fun i x => Complex.exp ((F.core i (G x) : ℝ) * Complex.I)
  let z : SphereThree → ℂ := fun x => χ x • (wf x + 1) + ∑ i, ξ (F.core i (G x)) • (wc i x + 1) - 1
  have hwf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ wf := F.contMDiff.comp (Φ 1).contMDiff
  have hwc : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (wc i) := fun i => by
    have : ContDiff ℝ ∞ fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) :=
      Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
    exact this.contMDiff.comp ((hk i).comp G.contMDiff)
  have hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ z :=
    ((χ.contMDiff.smul (hwf.add contMDiff_const)).add (contMDiff_finsetSum fun i _ =>
      (ξ.contMDiff.comp ((hk i).comp G.contMDiff)).smul ((hwc i).add contMDiff_const))).sub
        contMDiff_const
  have hzL : ∀ x ∈ L, z x = χ x • (wf x + 1) - 1 := fun x hx => by
    have : ∀ i, ξ (F.core i (G x)) = 0 := fun i => (hξfar _ (by
      rw [abs_of_neg (by linarith [hεL i x hx])]
      linarith [hεL i x hx])).self_of_nhds
    simp [z, this]
  have hzi : ∀ x ∈ P.side, ∀ i, ξ (F.core i (G x)) ≠ 0 →
      z x = ξ (F.core i (G x)) • (wc i x + 1) - 1 := fun x hx i hi => by
    have hxL : x ∉ L := fun h => by
      have h1 := hξne hi
      rw [abs_of_neg (by linarith [hεL i x h])] at h1
      linarith [hεL i x h]
    have hj : ∀ j ∈ Finset.univ, j ≠ i → ξ (F.core j (G x)) • (wc j x + 1) = 0 :=
      fun j _ hji => by
        rw [(hξfar _ (hεij i j (Ne.symm hji) x hx (hξne hi))).self_of_nhds, zero_smul]
    simp only [z, hχ0 x hxL, zero_smul, zero_add]
    rw [Finset.sum_eq_single i hj fun h => absurd (Finset.mem_univ i) h]
  have hχF' : ∀ x ∈ L, x ∈ P.side → wf x = 1 → x ∈ F' := fun x hxL hx h => by
    refine hsplit _ ⟨⟨hΦside 1 hx, fun i => ?_⟩, h⟩ (hLU hxL).1
    exact (show F.core i (Φ 1 x) < 0 from mem_iInter.1 (hLU hxL).2.1 i).le
  have hwfn : ∀ x ∈ L, x ∈ P.side → ‖wf x‖ = 1 := fun x hxL hx => F.norm_eq_one _
    ⟨hΦside 1 hx, fun i => (show F.core i (Φ 1 x) < 0 from mem_iInter.1 (hLU hxL).2.1 i).le⟩
  have hχone : ∀ x ∈ F', χ x = 1 := fun x hx =>
    (show ∀ᶠ y in 𝓝 x, χ y = 1 from mem_nhdsSet_iff_forall.1 hχ1 x hx).self_of_nhds
  have hξone : ξ (0 : ℝ) = 1 := (show ∀ᶠ s in 𝓝 (0 : ℝ), ξ s = 1 from
    mem_nhdsSet_iff_forall.1 hξ1 0 rfl).self_of_nhds
  have hwc1 : ∀ x i, |F.core i (G x)| < ε → wc i x = 1 → F.core i (G x) = 0 := fun x i h h1 => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    have hn' : F.core i (G x) = n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simpa using this
    obtain rfl : n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rw [hn', abs_mul, abs_of_pos Real.two_pi_pos] at h
      nlinarith [Real.two_le_pi]
    simpa using hn'
  have key : ∀ x ∈ P.side, z x ≠ 0 ∧
      ((z x).im = 0 ∧ 0 < (z x).re ↔ x ∈ F' ∨ ∃ i, F.core i (G x) = 0) := by
    intro x hx
    by_cases hi : ∃ i, ξ (F.core i (G x)) ≠ 0
    · obtain ⟨i, hi⟩ := hi
      rw [hzi x hx i hi]
      obtain ⟨h1, h2⟩ := affine_circle (hξI (F.core i (G x))) (w := wc i x)
        (Complex.norm_exp_ofReal_mul_I _) fun h => by rw [hwc1 x i (hξne hi) h, hξone]
      refine ⟨h1, h2.trans ⟨fun h => .inr ⟨i, hwc1 x i (hξne hi) h.1⟩, ?_⟩⟩
      rintro (h | ⟨j, hj⟩)
      · refine absurd (hξfar _ ?_).self_of_nhds hi
        rw [abs_of_neg (by linarith [hεL i x (interior_subset (hFL h))])]
        linarith [hεL i x (interior_subset (hFL h))]
      · obtain rfl : j = i := by
          by_contra hne
          exact ((hεij j i hne x hx (by simpa [hj] using hε)).trans_lt (hξne hi)).false
        exact ⟨by simp [wc, hj], by rw [hj, hξone]⟩
    push Not at hi
    have hnc : ∀ i, F.core i (G x) ≠ 0 := fun i h => by simpa [h, hξone] using hi i
    by_cases hxL : x ∈ L
    · rw [hzL x hxL]
      obtain ⟨h1, h2⟩ := affine_circle (hχI x) (hwfn x hxL hx) fun h =>
        hχone x (hχF' x hxL hx h)
      refine ⟨h1, h2.trans ⟨fun h => .inl (hχF' x hxL hx h.1), ?_⟩⟩
      rintro (h | ⟨j, hj⟩)
      exacts [⟨(hfreeS h).2, hχone x h⟩, absurd hj (hnc j)]
    · have hz1 : z x = -1 := by simp [z, hi, hχ0 x hxL]
      rw [hz1]
      refine ⟨by simp, iff_of_false (by simp) ?_⟩
      rintro (h | ⟨j, hj⟩)
      exacts [hxL (interior_subset (hFL h)), hnc j hj]
  obtain ⟨ψ, hψ, hψn, hψ1, hψd⟩ := exists_unit_map P.isCompact_side hz fun x hx => (key x hx).1
  have hones : ∀ x ∈ P.side, ψ x = 1 ↔ x ∈ F' ∨ ∃ i, F.core i (G x) = 0 := fun x hx =>
    (hψ1 x hx).trans (key x hx).2
  -- the differentials at the ones
  have hdfree : ∀ x ∈ F', mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc (Φ 1 y)).im) x := fun x hx => by
    refine (hψd x (by simp [hzL x (interior_subset (hFL hx)), hχone x hx, wf,
      show F.disc (Φ 1 x) = 1 from (hfreeS hx).2])).trans (Filter.EventuallyEq.mfderiv_eq ?_)
    filter_upwards [mem_nhdsSet_iff_forall.1 hχ1 x hx, mem_interior_iff_mem_nhds.1 (hFL hx)]
      with y hy hyL
    simp [hzL y hyL, show χ y = 1 from hy, wf]
  have hdcore : ∀ i, ∀ x ∈ P.side, F.core i (G x) = 0 → ∀ w : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x w =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => F.core i (G y)) x w := fun i x hx hi w => by
    have hxL : x ∉ L := fun h => by linarith [hεL i x h]
    have hne : ξ (F.core i (G x)) ≠ 0 := by rw [hi, hξone]; exact one_ne_zero
    have hnear : z =ᶠ[𝓝 x] wc i := by
      have h1 : ∀ᶠ y in 𝓝 x, ξ (F.core i (G y)) = 1 :=
        ((hk i).continuous.comp G.continuous).continuousAt.eventually
          (show ∀ᶠ s in 𝓝 (F.core i (G x)), ξ s = 1 from
            hi ▸ mem_nhdsSet_iff_forall.1 hξ1 0 rfl)
      have h2 : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → ξ (F.core j (G y)) = 0 := eventually_all.2 fun j => by
        by_cases hji : j = i
        · exact Eventually.of_forall fun y h => absurd hji h
        · exact (((hk j).continuous.comp G.continuous).continuousAt.eventually
            (hξfar _ (hεij i j (Ne.symm hji) x hx (hξne hne)))).mono fun y hy _ => hy
      filter_upwards [h1, h2, hL.isClosed.isOpen_compl.mem_nhds hxL] with y hy1 hy2 hyL
      simp only [z, hχ0 y hyL, zero_smul, zero_add]
      rw [Finset.sum_eq_single i (fun j _ hji => by rw [hy2 j hji, zero_smul])
        fun h => absurd (Finset.mem_univ i) h, hy1, one_smul, add_sub_cancel_right]
    have hsin : (fun y => (z y).im) =ᶠ[𝓝 x] fun y => Real.sin (F.core i (G y)) :=
      hnear.mono fun y hy => by simp [hy, wc, Complex.exp_ofReal_mul_I_im]
    rw [hψd x (hnear.self_of_nhds.trans (by simp [wc, hi])), hsin.mfderiv_eq]
    have hd := (Real.hasDerivAt_sin (F.core i (G x))).hasFDerivAt.hasMFDerivAt.comp x
      (((hk i).comp G.contMDiff x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    rw [show (fun y => Real.sin (F.core i (G y))) = Real.sin ∘ (F.core i ∘ ⇑G) from rfl,
      hd.mfderiv]
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => F.core i (G y)) x
    show A w • Real.cos (F.core i (G x)) = A w
    rw [hi, Real.cos_zero, smul_eq_mul, mul_one]
  -- composites with diffeomorphisms keep independence
  have hcomp : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : SphereThree → V}
      (T : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (x : SphereThree),
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (T x) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) f (T x)) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) (fun y => f (T y)) x) := fun {V} _ _ {f} T x hf hs => by
    rw [show (fun y => f (T y)) = f ∘ ⇑T from rfl,
      mfderiv_comp x hf ((T.contMDiff x).mdifferentiableAt (by simp))]
    exact hs.comp (T.mfderivToContinuousLinearEquiv (by simp) x).surjective
  have himd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x := fun x =>
    (Complex.imCLM.contMDiff.comp hψ).mdifferentiableAt (by simp)
  have hhd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height x := fun x =>
    hh.mdifferentiableAt (by simp)
  have hdisc : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) x := fun x =>
    (Complex.imCLM.contMDiff.comp F.contMDiff).mdifferentiableAt (by simp)
  -- the parts of the sheet
  set A : Fin F.card → Set SphereThree := fun i => {x | x ∈ P.side ∧ F.core i (G x) = 0}
  have hA : ∀ i, IsClosed (A i) := fun i => P.isCompact_side.isClosed.inter
    (isClosed_eq ((hk i).continuous.comp G.continuous) continuous_const)
  have hAF : ∀ i, Disjoint F' (A i) := fun i => disjoint_left.2 fun x hx hxA => by
    linarith [hεL i x (interior_subset (hFL hx)), hxA.2]
  have hAA : ∀ i j, j ≠ i → Disjoint (A i) (A j) := fun i j hji => disjoint_left.2
    fun x hi hj => (F.disjoint hji).le_bot ⟨hj.2.ge, hi.2.ge⟩
  set l : SphereThree → ℝ := fun y => P.height (G.symm y)
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l := hh.comp G.symm.contMDiff
  have hlΨ : ∀ y, (l y < 0 ↔ P.height (Ψ.symm y) < 0) := fun y => by
    have h : l y = P.height ((Φ 1).symm (Ψ.symm y)) := rfl
    obtain ⟨h1, h2⟩ := hΦh 1 ((Φ 1).symm (Ψ.symm y))
    rw [(Φ 1).apply_symm_apply] at h1 h2
    rw [h]
    rcases lt_trichotomy (P.height (Ψ.symm y)) 0 with h' | h' | h'
    · refine iff_of_true (lt_of_not_ge fun hge => ?_) h'
      rcases hge.eq_or_lt with he | hp
      exacts [h'.ne (h2.2 he.symm), (h1.2 hp).not_gt h']
    · exact iff_of_false (h2.1 h').not_lt h'.not_lt
    · exact iff_of_false (h1.1 h').not_gt h'.not_gt
  have htrans : ∀ i x, P.height x = 0 → F.core i (G x) = 0 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F.core i (G y))) x) := fun i x h0 hi => by
    have hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height (Φ 1 y), F.core i (Ψ (Φ 1 y)))) x) :=
      hcomp (Φ 1) x ((hh.prodMk_space ((hk i).comp Ψ.contMDiff)).mdifferentiableAt (by simp))
        (hΨtr i _ ((hΦh 1 x).2.2 h0) hi)
    have hE : (fun y => (P.height (Φ 1 y), F.core i (Ψ (Φ 1 y)))) =ᶠ[𝓝 x]
        fun y => (P.height y, F.core i (G y)) := by
      filter_upwards [hΦnear 1 x h0] with y hy
      exact Prod.ext hy rfl
    rwa [hE.mfderiv_eq] at hs
  have hD : P.IsDiscSystem ψ := by
    refine ⟨hψ, fun x hx => hψn x hx, fun x hx => ?_, fun x hx h0 => ?_, fun x hx => ?_⟩
    · rcases (hones x hx.1).1 hx.2 with h | ⟨i, hi⟩
      · intro h0
        refine F.regular _ (hfreeS h) (ContinuousLinearMap.ext fun v => ?_)
        obtain ⟨u, rfl⟩ := ((Φ 1).mfderivToContinuousLinearEquiv
          (by simp : (∞ : WithTop ℕ∞) ≠ 0) x).surjective v
        have hd := DFunLike.congr_fun ((hdfree x h).symm.trans h0) u
        rw [show (fun y => (F.disc (Φ 1 y)).im) = (fun y => (F.disc y).im) ∘ ⇑(Φ 1) from rfl,
          mfderiv_comp x (hdisc _) (((Φ 1).contMDiff x).mdifferentiableAt (by simp))] at hd
        exact hd
      · intro h0
        refine (F.isStage i).isCompactSide.regular _ hi (ContinuousLinearMap.ext fun v => ?_)
        obtain ⟨u, rfl⟩ := (G.mfderivToContinuousLinearEquiv
          (by simp : (∞ : WithTop ℕ∞) ≠ 0) x).surjective v
        have hd := (hdcore i x hx.1 hi u).symm.trans (DFunLike.congr_fun h0 u)
        rw [show (fun y => F.core i (G y)) = F.core i ∘ ⇑G from rfl,
          mfderiv_comp x ((hk i _).mdifferentiableAt (by simp))
            ((G.contMDiff x).mdifferentiableAt (by simp))] at hd
        exact hd
    · intro p
      rcases (hones x hx.1).1 hx.2 with h | ⟨i, hi⟩
      · have hs := hcomp (Φ 1) x ((hh.prodMk_space
          (Complex.imCLM.contMDiff.comp F.contMDiff)).mdifferentiableAt (by simp))
          (F.transverse_edge _ (hfreeS h) ((hΦh 1 x).2.2 h0))
        have hE : (fun y => (P.height (Φ 1 y), (F.disc (Φ 1 y)).im)) =ᶠ[𝓝 x]
            fun y => (P.height y, (F.disc (Φ 1 y)).im) := by
          filter_upwards [hΦnear 1 x h0] with y hy
          exact Prod.ext hy rfl
        have hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (P.height (Φ 1 y), (F.disc (Φ 1 y)).im)) x) := hs
        rw [hE.mfderiv_eq] at hs
        obtain ⟨w, hw⟩ := hs p
        refine ⟨w, (mfderiv_pair_apply (hhd x) (himd x) w).trans (Eq.trans ?_ hw)⟩
        refine Eq.trans ?_ 
          (mfderiv_pair_apply (g := fun y => (F.disc (Φ 1 y)).im) (hhd x)
            ((Complex.imCLM.contMDiff.comp hwf).mdifferentiableAt (by simp)) w).symm
        exact Prod.ext rfl (DFunLike.congr_fun (hdfree x h) w)
      · obtain ⟨w, hw⟩ := htrans i x h0 hi p
        refine ⟨w, (mfderiv_pair_apply (hhd x) (himd x) w).trans (Eq.trans ?_ hw)⟩
        refine Eq.trans ?_ 
          (mfderiv_pair_apply (g := fun y => F.core i (G y)) (hhd x)
            (((hk i).comp G.contMDiff).mdifferentiableAt (by simp)) w).symm
        exact Prod.ext rfl (hdcore i x hx.1 hi w)
    · have hsheet : P.sheet ψ = F' ∪ ⋃ i, A i := ext fun y => by
        refine ⟨fun hy => ((hones y hy.1).1 hy.2).imp id fun ⟨i, hi⟩ => mem_iUnion.2 ⟨i, hy.1, hi⟩,
          fun hy => ?_⟩
        rcases hy with hy | hy
        · exact ⟨hF'side hy, (hones y (hF'side hy)).2 (.inl hy)⟩
        · obtain ⟨i, hy, hi⟩ := mem_iUnion.1 hy
          exact ⟨hy, (hones y hy).2 (.inr ⟨i, hi⟩)⟩
      rcases (hones x hx.1).1 hx.2 with h | ⟨i, hi⟩
      · rw [hsheet, connectedComponentIn_union hF'.isClosed (isClosed_iUnion_of_finite hA)
          (disjoint_iUnion_right.2 hAF) h]
        obtain ⟨D, hD, hxD⟩ := h
        have hcompD : connectedComponentIn free (Φ 1 x) = D := Subset.antisymm
          ((connectedComponentIn_mono _ hfreeS).trans (F.eq_of_mem_discs hD.1 hxD).le)
          ((F.isPreconnected_of_mem_discs hD.1).subset_connectedComponentIn hxD
            fun y hy => ⟨D, hD, hy⟩)
        have himage : (Φ 1).toHomeomorph '' connectedComponentIn F' x = D := by
          rw [(Φ 1).toHomeomorph.image_connectedComponentIn (show x ∈ F' from ⟨D, hD, hxD⟩),
            show (Φ 1).toHomeomorph '' F' = free from
              image_preimage_eq free (Φ 1).toHomeomorph.surjective]
          exact hcompD
        obtain ⟨y, hy, rfl⟩ := hD.1
        obtain ⟨e⟩ := F.isDisc y hy
        exact ⟨((((Φ 1).toHomeomorph.image _).trans (Homeomorph.setCongr himage))).trans e⟩
      · have hother : (F' ∪ ⋃ j, A j) = A i ∪ (F' ∪ ⋃ j ∈ {j | j ≠ i}, A j) := by
          ext y
          simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
          constructor
          · rintro (hy | ⟨j, hy⟩)
            · exact .inr (.inl hy)
            · by_cases hji : j = i
              exacts [.inl (hji ▸ hy), .inr (.inr ⟨j, hji, hy⟩)]
          · rintro (hy | hy | ⟨j, -, hy⟩)
            exacts [.inr ⟨i, hy⟩, .inl hy, .inr ⟨j, hy⟩]
        have hrest : IsClosed (F' ∪ ⋃ j ∈ {j | j ≠ i}, A j) :=
          hF'.isClosed.union ((toFinite _).isClosed_biUnion fun j _ => hA j)
        have hdis : Disjoint (A i) (F' ∪ ⋃ j ∈ {j | j ≠ i}, A j) :=
          disjoint_union_right.2 ⟨(hAF i).symm, disjoint_iUnion₂_right.2 fun j hj => hAA i j hj⟩
        rw [hsheet, hother, connectedComponentIn_union (hA i) hrest hdis ⟨hx.1, hi⟩]
        have himgA : G.toHomeomorph '' A i = {y | F.core i y = 0 ∧ 0 ≤ l y} := by
          ext y
          constructor
          · rintro ⟨w, ⟨hw, hwi⟩, rfl⟩
            refine ⟨hwi, ?_⟩
            show 0 ≤ P.height (G.symm (G w))
            rwa [G.symm_apply_apply]
          · rintro ⟨h1, h2⟩
            exact ⟨G.symm y, ⟨h2, by simpa using h1⟩, G.apply_symm_apply y⟩
        have himage := G.toHomeomorph.image_connectedComponentIn (show x ∈ A i from ⟨hx.1, hi⟩)
        rw [himgA] at himage
        obtain ⟨e⟩ := F.nonempty_homeomorph_edge_lowered (i := i) hl
          (fun y hy => by
            have h := hGside (show G.symm y ∈ P.side from hy)
            rw [G.apply_symm_apply] at h
            exact h)
          (fun D hD y hy => not_le.1 fun h => hmiss D hD _
            (hΦside 1 (show G.symm y ∈ P.side from h))
            (by rw [← hGval, G.apply_symm_apply]; exact hy))
          (fun y hy hly => by
            have hs := hcomp G.symm y ((hh.prodMk_space ((hk i).comp G.contMDiff)).mdifferentiableAt
              (by simp)) (htrans i _ hly (by simpa using hy))
            rw [show (fun z => (l z, F.core i z)) = fun z => (P.height (G.symm z),
              F.core i (G (G.symm z))) from funext fun z => by rw [G.apply_symm_apply]]
            exact hs)
          (fun y hy h0 hly => by
            obtain ⟨C, hC, hyC, hsub, hw⟩ := hpath i y hy h0 ((hlΨ y).1 hly)
            exact ⟨C, hC, hyC, fun w hw => ⟨(hsub hw).1, (hlΨ w).2 (hsub hw).2⟩, hw⟩)
          (x := G x) hi (show 0 ≤ P.height (G.symm (G x)) by simpa using hx.1)
        exact ⟨((G.toHomeomorph.image _).trans (Homeomorph.setCongr himage)).trans e⟩
  refine ⟨ψ, hD, fun i x hx hi h => ?_, fun x hx hne => ?_⟩
  · rcases (hones x hx).1 h with h' | ⟨j, hj⟩
    · exact ((hGk hx hi).trans (mem_iInter.1 (hF'U h').2.2 i)).false
    · rcases eq_or_ne j i with rfl | hne
      · exact (hGk hx hi).ne' hj
      · exact (F.disjoint hne).le_bot ⟨hj.ge, (hGk hx hi).le⟩
  -- the parts between the discs
  intro V
  set T : Set SphereThree := {y | 0 < P.height y ∧ ψ y ≠ 1}
  have hVT : V ⊆ T := connectedComponentIn_subset T x
  have hxV : x ∈ V := mem_connectedComponentIn (show x ∈ T from ⟨hx, hne⟩)
  have hnz : ∀ y ∈ T, ∀ i, F.core i (G y) ≠ 0 := fun y hy i hi =>
    hy.2 ((hones y hy.1.le).2 (.inr ⟨i, hi⟩))
  have hconst : ∀ i, ∀ y ∈ V, (0 < F.core i (G y) ↔ 0 < F.core i (G x)) := fun i y hy => by
    have hc := ((hk i).continuous.comp G.continuous).continuousOn (s := V)
    constructor <;> intro hp <;> by_contra hn
    · obtain ⟨w, hw, hw0⟩ := isPreconnected_connectedComponentIn.intermediate_value hxV hy hc
        ⟨not_lt.1 hn, hp.le⟩
      exact hnz w (hVT hw) i hw0
    · obtain ⟨w, hw, hw0⟩ := isPreconnected_connectedComponentIn.intermediate_value hy hxV hc
        ⟨not_lt.1 hn, hp.le⟩
      exact hnz w (hVT hw) i hw0
  by_cases hcore : ∃ i, 0 < F.core i (G x)
  · obtain ⟨i, hi⟩ := hcore
    set W' : Set SphereThree := {y | 0 < P.height y ∧ 0 < F.core i (Ψ y)}
    set C' : Set SphereThree := {y | 0 < P.height y ∧ 0 < F.core i y}
    have hC'W : C' ⊆ W' := fun y hy => ⟨hy.1, hΨk i y hy.1.le hy.2⟩
    have hline : ∀ y ∈ W', ∃ S ⊆ W', IsPreconnected S ∧ y ∈ S ∧ (S ∩ C').Nonempty := fun y hy => by
      refine ⟨(fun t => H (t, y)) '' Icc 0 1, ?_, isPreconnected_Icc.image _
        (hH.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht => ⟨ht, hy.1.le⟩), ⟨0, ⟨le_rfl, zero_le_one⟩, (hH01 y hy.1.le).1⟩,
        H (1, y), ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hHpos 1 ⟨zero_le_one, le_rfl⟩ y hy.1, ?_⟩
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨hHpos t ht y hy.1, hHk i t ht y hy.1 hy.2⟩
      · show 0 < F.core i (H (1, y))
        rw [(hH01 y hy.1.le).2]
        exact hy.2
    have hW' : IsPreconnected W' := isPreconnected_of_forall_pair fun a ha b hb => by
      obtain ⟨S, hS, hSc, haS, u, hu, huC⟩ := hline a ha
      obtain ⟨S', hS', hSc', hbS', v, hv, hvC⟩ := hline b hb
      exact ⟨S ∪ C' ∪ S', union_subset (union_subset hS hC'W) hS', .inl (.inl haS), .inr hbS',
        (hSc.union u hu huC (F.isConnected_core_pos i).2).union v (.inr hvC) hv hSc'⟩
    set W : Set SphereThree := {y | 0 < P.height y ∧ 0 < F.core i (G y)}
    have hW : IsPreconnected W := by
      have : (Φ 1).toHomeomorph '' W = W' := by
        ext y
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨(hΦh 1 w).1.2 hw.1, hw.2⟩
        · intro hy
          refine ⟨(Φ 1).symm y, ⟨(hΦh 1 _).1.1 (by rw [(Φ 1).apply_symm_apply]; exact hy.1), ?_⟩,
            (Φ 1).apply_symm_apply y⟩
          show 0 < F.core i (Ψ (Φ 1 ((Φ 1).symm y)))
          rw [(Φ 1).apply_symm_apply]
          exact hy.2
      rw [← (Φ 1).toHomeomorph.isPreconnected_image, this]
      exact hW'
    have hWT : W ⊆ T := fun y hy => ⟨hy.1, fun h => by
      rcases (hones y hy.1.le).1 h with h' | ⟨j, hj⟩
      · exact (hy.2.trans (mem_iInter.1 (hF'U h').2.2 i)).false
      · rcases eq_or_ne j i with rfl | hji
        · exact hy.2.ne' hj
        · exact (F.disjoint hji).le_bot ⟨hj.ge, hy.2.le⟩⟩
    refine .inr ⟨i, fun K hKV hK => ⟨G, HG, ?_, hHG, hHGm, hHG01⟩, fun y hy => ?_, fun j hji =>
      disjoint_left.2 fun y hy hyj => ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨hGpos (hVT (hKV hy)).1, (hconst i y (hKV hy)).2 hi⟩
    · exact hW.subset_connectedComponentIn (show x ∈ W from ⟨hx, hi⟩) hWT
        (show y ∈ W from ⟨hy.1, hGk hy.1.le hy.2⟩)
    · exact (F.disjoint hji).le_bot
        ⟨(hGk (hVT hy).1.le hyj).le, ((hconst i y hy).2 hi).le⟩
    -- less a thin collar the part is a body
    have hVW : V = W := Subset.antisymm (fun y hy => ⟨(hVT hy).1, (hconst i y hy).2 hi⟩)
      (hW.subset_connectedComponentIn (show x ∈ W from ⟨hx, hi⟩) hWT)
    have hgreg : ∀ y, F.core i (G y) = 0 →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => F.core i (G z)) y ≠ 0 := fun y hy h0 => by
      obtain ⟨w, hw⟩ := hcomp G y ((hk i _).mdifferentiableAt (by simp))
        (fun c => exists_mfderiv_single ((F.isStage i).isCompactSide.regular _ hy) c) (1 : ℝ)
      exact one_ne_zero (α := ℝ) (hw.symm.trans (DFunLike.congr_fun h0 w))
    have hcomp : ∀ y ∈ P.side, F.core i (G y) = 0 →
        ∀ z ∈ connectedComponentIn (P.sheet ψ) y, F.core i (G z) = 0 := fun y hy h0 => by
      have hys : y ∈ P.sheet ψ := ⟨hy, (hones y hy).2 (.inr ⟨i, h0⟩)⟩
      intro z hz
      by_contra hne'
      obtain ⟨w, hw, hwi, hwr⟩ := isPreconnected_closed_iff.1
        (isPreconnected_connectedComponentIn (F := P.sheet ψ) (x := y)) (A i)
        (F' ∪ ⋃ j ∈ {j | j ≠ i}, A j) (hA i)
        (hF'.isClosed.union ((toFinite _).isClosed_biUnion fun j _ => hA j))
        (fun w hw => by
          obtain ⟨hw1, hw2⟩ := connectedComponentIn_subset _ _ hw
          rcases (hones w hw1).1 hw2 with h' | ⟨j, hj⟩
          · exact .inr (.inl h')
          · by_cases hji : j = i
            exacts [.inl ⟨hw1, hji ▸ hj⟩, .inr (.inr (mem_biUnion hji ⟨hw1, hj⟩))])
        ⟨y, mem_connectedComponentIn hys, hy, h0⟩ ⟨z, hz, by
          obtain ⟨hz1, hz2⟩ := connectedComponentIn_subset _ _ hz
          rcases (hones z hz1).1 hz2 with h' | ⟨j, hj⟩
          · exact .inl h'
          · exact .inr (mem_biUnion (show j ≠ i from fun he => hne' (he ▸ hj)) ⟨hz1, hj⟩)⟩
      rcases hwr with h' | h'
      · exact disjoint_left.1 (hAF i) h' hwi
      · obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 h'
        exact disjoint_left.1 (hAA i j hj) hwi hwj
    obtain ⟨Q, R, hR, hRm, hR01, hQ⟩ := hshift i
    obtain ⟨hconn, hret⟩ := isConnected_discsRetreat_preimage (Φ 1).toHomeomorph
      (fun y hy => hΦside 1 hy) (F.isConnected_discsRetreat_of_moved i Q hR hRm hR01 hQ)
    have hedge : (Φ 1).toHomeomorph ⁻¹' {y | min (P.height y) (F.core i (Ψ y)) = 0} =
        {y | min (P.height y) (F.core i (G y)) = 0} :=
      preimage_zeros_min (fun y => Φ 1 y) (hΦh 1)
    rw [hedge] at hconn hret
    exact ⟨fun y => F.core i (G y), ⟨(hk i).comp G.contMDiff, hgreg, htrans i,
      fun y hy h0 => (hones y hy).2 (.inr ⟨i, h0⟩),
      fun y h1 h2 => (hWT (show y ∈ W from ⟨h1, h2⟩)).2, hcomp, hconn, hret⟩, hVW⟩
  push Not at hcore
  have hneg : ∀ y ∈ V, ∀ i, F.core i (G y) < 0 := fun y hy i => lt_of_le_of_ne
    (not_lt.1 fun h => (hcore i).not_gt ((hconst i y hy).1 h)) (hnz y (hVT hy) i)
  refine .inl ⟨Piece.isStageFree_of_nullhomotopic (fun y hy => (hVT hy).1.le) fun γ hγ => ?_,
    fun i => disjoint_left.2 fun y hy hyi => (hGk (hVT hy).1.le hyi).not_gt (hneg y hy i)⟩
  have hreg : G '' V ⊆ F.regionSet := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hGpos (hVT hy).1, hneg y hy, fun h => ?_⟩
    have hd : G y ∈ discSet P F.core F.disc :=
      ⟨⟨(hGpos (hVT hy).1).le, fun i => (hneg y hy i).le⟩, h⟩
    have hn : G y ∉ square := fun ⟨D, hD, hyD⟩ => hmiss D hD _ (hΦside 1 (hVT hy).1.le) hyD
    exact (hVT hy).2 ((hones y (hVT hy).1.le).2 (.inl (hback y (hsplit _ hd hn))))
  have hGx : G x ∈ F.regionSet := hreg (mem_image_of_mem G hxV)
  set R := connectedComponentIn F.regionSet (G x)
  have hVR : ∀ y ∈ V, G y ∈ R := fun y hy =>
    (isPreconnected_connectedComponentIn.image G G.continuous.continuousOn)
      |>.subset_connectedComponentIn (mem_image_of_mem G hxV) hreg (mem_image_of_mem G hy)
  have : SimplyConnectedSpace R := F.simplyConnected _ hGx.1 hGx.2.1 hGx.2.2
  let γR : C(Circle, R) := ⟨fun w => ⟨G (γ w), hVR _ (hγ w)⟩, by fun_prop⟩
  have hRP : R ⊆ P.side := fun y hy => (connectedComponentIn_subset F.regionSet (G x) hy).1.le
  let ι : C(R, P.side) := ⟨inclusion hRP, continuous_inclusion hRP⟩
  obtain ⟨c, hc⟩ := (nullhomotopic_of_simplyConnectedSpace γR).comp_right ι
  refine ⟨c, ContinuousMap.Homotopic.trans ⟨{
    toFun := fun q => ⟨HG (q.1, γ q.2), hHGm ⟨q.1.2, (γ q.2).2⟩⟩
    continuous_toFun := (hHG.comp_continuous (by fun_prop)
      fun q => ⟨q.1.2, (γ q.2).2⟩).subtype_mk _
    map_zero_left := fun w => Subtype.ext (hHG01 _ (γ w).2).1
    map_one_left := fun w => Subtype.ext (hHG01 _ (γ w).2).2 }⟩ hc⟩

end Canon.Sutured

end
