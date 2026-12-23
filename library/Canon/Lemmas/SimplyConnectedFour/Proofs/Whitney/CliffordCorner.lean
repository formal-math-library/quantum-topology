/-
Coordinates at one corner of each Whitney disc.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordMeridian
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Wedge

/-!
# Coordinates at the corners

Near the corner `(-1, 0)` of a model two coordinates `p`, `q` vanish on the two sheets and are
real and positive on the open disc.  Squashed into a small ball they are coordinates of the whole
plane pair which no other disc meets.

## Main definitions

* `SimplyConnectedFour.cornerPoint`: the coordinates as a map into the model.

## Main results

* `SimplyConnectedFour.exists_cornerCharts`: the coordinates of a family of models.
-/

open Set Function Filter Topology Metric Canon HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The point of the model with given coordinates at the corner. -/
def cornerPoint (w : ℂ × ℂ) : ℂ × ℂ :=
  (⟨-√(1 - w.1.re - w.2.re), w.1.re⟩, ⟨w.2.im, w.1.im⟩)

/-- The coordinates of a point of the model. -/
private def cornerCoord (z : ℂ × ℂ) : ℂ × ℂ :=
  (⟨z.1.im, z.2.im⟩, ⟨1 - z.1.re ^ 2 - z.1.im, z.2.re⟩)

/-- The coordinates invert the point. -/
private theorem cornerCoord_cornerPoint {w : ℂ × ℂ} (h : w.1.re + w.2.re ≤ 1) :
    cornerCoord (cornerPoint w) = w := by
  refine Prod.ext (Complex.ext rfl rfl) (Complex.ext ?_ rfl)
  show 1 - (-√(1 - w.1.re - w.2.re)) ^ 2 - w.1.re = w.2.re
  rw [neg_sq, Real.sq_sqrt (by linarith)]
  ring

/-- The sheets in the coordinates. -/
theorem cornerPoint_mem_sheets {w : ℂ × ℂ} (h : w.1.re + w.2.re ≤ 1) :
    (cornerPoint w ∈ sheet ↔ w.1 = 0) ∧ (cornerPoint w ∈ sheet' ↔ w.2 = 0) := by
  have hs : (-√(1 - w.1.re - w.2.re)) ^ 2 = 1 - w.1.re - w.2.re := by
    rw [neg_sq, Real.sq_sqrt (by linarith)]
  constructor
  · simp [cornerPoint, sheet, Complex.ext_iff]
  · simp only [cornerPoint, sheet', mem_ofPred_eq, hs, Complex.ext_iff, Complex.zero_re,
      Complex.zero_im]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-- The corner map is a local diffeomorphism where it is used. -/
theorem isLocalDiffeomorphAt_cornerPoint {w : ℂ × ℂ} (h : w.1.re + w.2.re < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ cornerPoint w := by
  have hopen : ∀ᶠ v : ℂ × ℂ in 𝓝 w, 0 < 1 - v.1.re - v.2.re :=
    (show Continuous fun v : ℂ × ℂ => 1 - v.1.re - v.2.re by fun_prop).continuousAt
      |>.eventually_const_lt (show 0 < 1 - w.1.re - w.2.re by linarith)
  have hre : ContDiff ℝ ∞ fun v : ℂ × ℂ => v.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have hre' : ContDiff ℝ ∞ fun v : ℂ × ℂ => v.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun v : ℂ × ℂ => v.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have him' : ContDiff ℝ ∞ fun v : ℂ × ℂ => v.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hd : ∀ v : ℂ × ℂ, 0 < 1 - v.1.re - v.2.re → ContDiffAt ℝ ∞ cornerPoint v := fun v hv =>
    (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp v
      ((((contDiffAt_const.sub hre.contDiffAt).sub hre'.contDiffAt).sqrt hv.ne').neg.prodMk
        hre.contDiffAt)).prodMk
      (Complex.equivRealProdCLM.symm.contDiff.comp (him'.prodMk him)).contDiffAt
  refine isLocalDiffeomorphAt_of_injective_fderiv (hopen.mono hd) ?_
  have hc : ContDiff ℝ ∞ cornerCoord :=
    (Complex.equivRealProdCLM.symm.contDiff.comp (((Complex.imCLM.contDiff.comp contDiff_fst)).prodMk
      (Complex.imCLM.contDiff.comp contDiff_snd))).prodMk
      (Complex.equivRealProdCLM.symm.contDiff.comp (((contDiff_const.sub
        ((Complex.reCLM.contDiff.comp contDiff_fst).pow 2)).sub
        (Complex.imCLM.contDiff.comp contDiff_fst)).prodMk
        (Complex.reCLM.contDiff.comp contDiff_snd)))
  have hf := ((hd w hopen.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
  have hid := ((((hc.differentiable (by simp)) _).hasFDerivAt.comp w hf).congr_of_eventuallyEq
    (hopen.mono fun v hv => (cornerCoord_cornerPoint (by linarith)).symm)).unique (hasFDerivAt_id w)
  intro u v e
  have hu := congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L u) hid
  have hv := congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L v) hid
  exact hu.symm.trans ((congrArg (fderiv ℝ cornerCoord (cornerPoint w)) e).trans hv)

/-- Two small coordinates squashed. -/
private theorem squash_small {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 4) (w : ℂ × ℂ) :
    (squash ε w.1).re + (squash ε w.2).re < 1 := by
  have h1 := (Complex.re_le_norm _).trans_lt (norm_squash_lt hε w.1)
  have h2 := (Complex.re_le_norm _).trans_lt (norm_squash_lt hε w.2)
  linarith

/-- The corner. -/
private theorem cornerPoint_zero : cornerPoint 0 = ((-1, 0) : ℂ × ℂ) := by
  simp [cornerPoint, Complex.ext_iff]

/-- A positive real squashes to a positive real and conversely. -/
private theorem squash_pos_iff {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    (0 < (squash ε w).re ∧ (squash ε w).im = 0) ↔ 0 < w.re ∧ w.im = 0 := by
  have h := squashFactor_pos hε w
  rw [squash, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    mul_pos_iff_of_pos_left h, mul_eq_zero, or_iff_right h.ne']

variable {X : ClosedFour} {S : Set X.carrier} {κ : Type}
  {F G : κ → SphereModel → X.carrier} {Φ : κ → ℂ × ℂ → X.carrier} {U N : κ → Set (ℂ × ℂ)}

/-- **The discs near a corner.**  Only its own disc comes near a corner, and only in its
coordinates. -/
theorem exists_corner_radius [Finite κ] (hΦ : ∀ k, IsFullModel S (F k) (G k) (Φ k) (U k) (N k))
    (hdisj : Pairwise (Disjoint on fun k => Φ k '' U k)) (k : κ) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ w : ℂ × ℂ, cornerPoint (squash ε w.1, squash ε w.2) ∈ U k ∧
      ∀ l, ∀ x ∈ whitneyDisc, Φ l (x, 0) = Φ k (cornerPoint (squash ε w.1, squash ε w.2)) →
        l = k ∧ (x, (0 : ℂ)) = cornerPoint (squash ε w.1, squash ε w.2) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have h0 : ((-1, 0) : ℂ × ℂ) ∈ U k := (hΦ k).edge_subset
    ⟨⟨⟨by simp, by simp⟩, Or.inl (by simp)⟩, rfl⟩
  have hnotS : Φ k (-1, 0) ∉ S := fun h =>
    ((hΦ k).mem_iff _ ((hΦ k).subset h0)).1 h (Or.inl ⟨by simp, by simp⟩)
  have hcorner : ContinuousAt cornerPoint (0 : ℂ × ℂ) :=
    (isLocalDiffeomorphAt_cornerPoint (w := 0) (by simp)).contMDiffAt.continuousAt
  -- near the corner
  have hev : ∀ l, ∀ x ∈ whitneyDisc, ∀ᶠ p : ℂ × (ℂ × ℂ) in 𝓝 (x, (0 : ℂ × ℂ)),
      Φ l (p.1, 0) = Φ k (cornerPoint p.2) → l = k ∧ (p.1, (0 : ℂ)) = cornerPoint p.2 := by
    intro l x hx
    have hxN : ((x, 0) : ℂ × ℂ) ∈ N l := (hΦ l).disc_subset ⟨hx, rfl⟩
    have hc0 : ContinuousAt (fun p : ℂ × (ℂ × ℂ) => cornerPoint p.2) (x, 0) :=
      ContinuousAt.comp' (g := cornerPoint) hcorner continuousAt_snd
    have hck : ContinuousAt (fun p : ℂ × (ℂ × ℂ) => Φ k (cornerPoint p.2)) (x, 0) := by
      refine ContinuousAt.comp' (g := Φ k) ?_ hc0
      show ContinuousAt (Φ k) (cornerPoint 0)
      rw [cornerPoint_zero]
      exact ((hΦ k).isLocalDiffeomorphAt _ ((hΦ k).subset h0)).contMDiffAt.continuousAt
    have hcl : ContinuousAt (fun p : ℂ × (ℂ × ℂ) => Φ l (p.1, 0)) (x, 0) := by
      have h1 : ContinuousAt (fun p : ℂ × (ℂ × ℂ) => (p.1, (0 : ℂ))) (x, 0) :=
        continuousAt_fst.prodMk continuousAt_const
      exact ContinuousAt.comp' (g := Φ l)
        (show ContinuousAt (Φ l) (x, 0) from
          ((hΦ l).isLocalDiffeomorphAt _ hxN).contMDiffAt.continuousAt) h1
    by_cases hne : Φ l (x, 0) = Φ k (-1, 0)
    · have hxU : ((x, 0) : ℂ × ℂ) ∈ U l := by
        rcases mem_edge_or_mem_interior hx with he | hi
        · exact (hΦ l).edge_subset ⟨he, rfl⟩
        · exact absurd (hne ▸ ((hΦ l).mem_iff _ hxN).2 (notMem_sheets hi)) hnotS
      have hlk : l = k := by
        by_contra hlk
        exact disjoint_left.1 (hdisj hlk) ⟨_, hxU, rfl⟩ (hne ▸ ⟨_, h0, rfl⟩)
      subst hlk
      filter_upwards [(continuousAt_fst.prodMk continuousAt_const).preimage_mem_nhds
        ((hΦ l).isOpen_nhd.mem_nhds hxU), hc0.preimage_mem_nhds ((hΦ l).isOpen_nhd.mem_nhds
          (by rw [cornerPoint_zero]; exact h0))] with p hp hp' he
      exact ⟨rfl, (hΦ l).injOn hp hp' he⟩
    · have : Φ l (x, 0) ≠ Φ k (cornerPoint 0) := by rwa [cornerPoint_zero]
      exact ((hcl.prodMk hck).preimage_mem_nhds
        ((isClosed_diagonal (X := X.carrier)).isOpen_compl.mem_nhds this)) |>
          mem_of_superset <| fun p hp he => absurd he hp
  have hsmall : ∀ᶠ w in 𝓝 (0 : ℂ × ℂ), cornerPoint w ∈ U k ∧ ∀ l, ∀ x ∈ whitneyDisc,
      Φ l (x, 0) = Φ k (cornerPoint w) → l = k ∧ (x, (0 : ℂ)) = cornerPoint w := by
    have hU0 : cornerPoint ⁻¹' U k ∈ 𝓝 (0 : ℂ × ℂ) :=
      hcorner.preimage_mem_nhds ((hΦ k).isOpen_nhd.mem_nhds (by rw [cornerPoint_zero]; exact h0))
    refine Eventually.and hU0 (eventually_all.2 fun l =>
      DiscEmbedding.isCompact_whitneyDisc.eventually_forall_of_forall_eventually fun x hx => ?_)
    exact (continuous_swap.tendsto ((0 : ℂ × ℂ), x)).eventually (hev l x hx)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
  refine ⟨min (r / 2) (1 / 4), lt_min (by linarith) (by norm_num), min_le_right _ _, fun w => ?_⟩
  refine hball ?_
  rw [dist_zero_right, Prod.norm_def]
  have hb : ∀ u : ℂ, ‖squash (min (r / 2) (1 / 4)) u‖ < r := fun u =>
    (norm_squash_lt (lt_min (by linarith) (by norm_num)) u).trans_le
      ((min_le_left _ _).trans (by linarith))
  exact max_lt (hb _) (hb _)

/-- **Coordinates at the corners.** -/
theorem exists_cornerCharts [Finite κ] (hΦ : ∀ k, IsFullModel S (F k) (G k) (Φ k) (U k) (N k))
    (hdisj : Pairwise (Disjoint on fun k => Φ k '' U k))
    (hgood : ∀ k, ∀ z ∈ U k, z ∈ sheet' → z ∉ sheet →
      IsSpinOn X.orientation S → IsSpinNear X S (Φ k z)) :
    ∃ e : κ → ℂ × ℂ → X.carrier,
      (∀ k, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (e k)) ∧ (∀ k, Injective (e k)) ∧
      (∀ k z, e k z ∈ S ↔ z.1 ≠ 0 ∧ z.2 ≠ 0) ∧
      (∀ k, IsSpinOn X.orientation S → IsSpinNear X S (e k (-1, 0))) ∧
      Pairwise (Disjoint on fun k => range (e k)) ∧
      (∀ k l v z, modelDisc (Φ l) v = e k z →
        l = k ∧ (0 < z.1.re ∧ z.1.im = 0) ∧ 0 < z.2.re ∧ z.2.im = 0) ∧
      ∀ k (a b : ℝ), 0 < a → 0 < b → ∃! v, modelDisc (Φ k) v = e k ((a : ℂ), (b : ℂ)) := by
  choose ε hε hε4 hr using exists_corner_radius hΦ hdisj
  set e : κ → ℂ × ℂ → X.carrier := fun k w =>
    Φ k (cornerPoint (squash (ε k) w.1, squash (ε k) w.2)) with he
  have hsum := fun k (w : ℂ × ℂ) => squash_small (hε k) (hε4 k) w
  have hsheets : ∀ k (w : ℂ × ℂ), (cornerPoint (squash (ε k) w.1, squash (ε k) w.2) ∈ sheet ↔ w.1 = 0) ∧
      (cornerPoint (squash (ε k) w.1, squash (ε k) w.2) ∈ sheet' ↔ w.2 = 0) := fun k w => by
    obtain ⟨h1, h2⟩ := cornerPoint_mem_sheets (w := (squash (ε k) w.1, squash (ε k) w.2)) (hsum k w).le
    exact ⟨h1.trans (squash_eq_zero_iff (hε k)), h2.trans (squash_eq_zero_iff (hε k))⟩
  have hinj : ∀ k, Injective (e k) := fun k w w' h => by
    have h' := (hΦ k).injOn (hr k w).1 (hr k w').1 h
    have h'' := congrArg cornerCoord h'
    rw [cornerCoord_cornerPoint (hsum k w).le, cornerCoord_cornerPoint (hsum k w').le,
      Prod.mk.injEq] at h''
    exact Prod.ext (injective_squash (hε k) h''.1) (injective_squash (hε k) h''.2)
  -- a point of a disc in the coordinates
  have hdisc : ∀ k l v (z : ℂ × ℂ), modelDisc (Φ l) v = e k z → l = k ∧
      (discPoint (Complex.orthonormalBasisOneI.repr.symm v), (0 : ℂ)) =
        cornerPoint (squash (ε k) z.1, squash (ε k) z.2) := fun k l v z h =>
    (hr k z).2 l _ (whitneyInterior_subset (discPoint_mem _)) h
  refine ⟨e, fun k z => ?_, hinj, fun k z => ?_, fun k hsp => ?_, fun k l hkl => ?_,
    fun k l v z h => ?_, fun k a b ha hb => ?_⟩
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
        (Prod.map (squash (ε k)) (squash (ε k))) z := by
      have h := ((isLocalDiffeomorph_squash (E := ℂ) (hε k)) z.1).prodMap
        ((isLocalDiffeomorph_squash (E := ℂ) (hε k)) z.2)
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      exact h
    exact IsLocalDiffeomorphAt.comp (g := Φ k) (f := fun w : ℂ × ℂ =>
      cornerPoint (squash (ε k) w.1, squash (ε k) w.2)) _ _
      (IsLocalDiffeomorphAt.comp _ _ h1 (isLocalDiffeomorphAt_cornerPoint (hsum k z)))
      ((hΦ k).isLocalDiffeomorphAt _ ((hΦ k).subset (hr k z).1))
  · refine ((hΦ k).mem_iff _ ((hΦ k).subset (hr k z).1)).trans ?_
    rw [mem_union, not_or, (hsheets k z).1, (hsheets k z).2]
  · exact hgood k _ (hr k _).1 ((hsheets k _).2.2 rfl) (fun h => by
      have := (hsheets k (-1, 0)).1.1 h
      norm_num at this) hsp
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨w', hw'⟩ := hx'
    exact disjoint_left.1 (hdisj hkl) ⟨_, (hr k w).1, rfl⟩ ⟨_, (hr l w').1, hw'⟩
  · obtain ⟨hlk, heq⟩ := hdisc k l v z h
    have hp := discPoint_mem (Complex.orthonormalBasisOneI.repr.symm v)
    have hc := congrArg cornerCoord heq
    rw [cornerCoord_cornerPoint (hsum k z).le] at hc
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    refine ⟨hlk, (squash_pos_iff (hε k) _).1 ?_, (squash_pos_iff (hε k) _).1 ?_⟩
    · simp only at h1
      rw [← h1]
      exact ⟨hp.1, rfl⟩
    · simp only at h2
      rw [← h2]
      exact ⟨sub_pos.2 hp.2, rfl⟩
  · set z : ℂ × ℂ := ((a : ℂ), (b : ℂ))
    have hz1 := (squash_pos_iff (hε k) z.1).2 ⟨by simpa [z] using ha, by simp [z]⟩
    have hz2 := (squash_pos_iff (hε k) z.2).2 ⟨by simpa [z] using hb, by simp [z]⟩
    set P := cornerPoint (squash (ε k) z.1, squash (ε k) z.2) with hP
    have hsq : P.1.re ^ 2 = 1 - (squash (ε k) z.1).re - (squash (ε k) z.2).re := by
      show (-√(1 - (squash (ε k) z.1).re - (squash (ε k) z.2).re)) ^ 2 = _
      rw [neg_sq, Real.sq_sqrt (by linarith [hsum k z])]
    have him : P.1.im = (squash (ε k) z.1).re := rfl
    have hint : P.1 ∈ whitneyInterior := ⟨by rw [him]; exact hz1.1, by rw [him]; linarith [hz2.1]⟩
    have hP2 : P.2 = 0 := Complex.ext hz2.2 hz1.2
    refine ⟨Complex.orthonormalBasisOneI.repr (discCoordinate P.1), ?_, fun v hv => ?_⟩
    · show Φ k (discPoint (Complex.orthonormalBasisOneI.repr.symm
        (Complex.orthonormalBasisOneI.repr (discCoordinate P.1))), 0) = Φ k P
      rw [LinearIsometryEquiv.symm_apply_apply, discPoint_discCoordinate hint, ← hP2]
    · have h' := congrArg Prod.fst (hdisc k k v z hv).2
      rw [← h', discCoordinate_discPoint, LinearIsometryEquiv.apply_symm_apply]

end SimplyConnectedFour
