import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SurfaceLink
import Canon.Other.Proofs.Lemmas.Topology.DiscSquare

/-!
# Grooves along band cores pushed into a side

Over each band the side is dented upwards in a triangle around the pushed core: the middle of the
band to height two, its edges not at all. The triangle is the unit ball of a homogeneous function
on the discs of the tubes.

## Main definitions

* `Canon.SurgeryDiagram.grooveNorm`, `Canon.SurgeryDiagram.grooveLoop`: the triangle and its
  boundary;
* `Canon.SurgeryDiagram.tent`: the height of the dent over a point of the surface;
* `Canon.SurgeryDiagram.dent`: the dent.

## Main results

* `Canon.SurgeryDiagram.continuousOn_dent`, `Canon.SurgeryDiagram.injOn_dent`;
* `Canon.SurgeryDiagram.mem_image_dent_iff`: the dented side.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.SurgeryDiagram

/-- The gauge of the triangle with corners `(±1, -1)` and `(0, 1)`. -/
def grooveNorm (w : ℂ) : ℝ := max (-w.im) (2 * |w.re| + w.im)

theorem grooveNorm_smul {r : ℝ} (hr : 0 ≤ r) (w : ℂ) : grooveNorm (r • w) = r * grooveNorm w := by
  simp only [grooveNorm, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, abs_mul, abs_of_nonneg hr,
    mul_max_of_nonneg _ _ hr]
  ring_nf

theorem grooveNorm_pos {w : ℂ} (hw : w ≠ 0) : 0 < grooveNorm w := by
  by_contra h
  obtain ⟨h1, h2⟩ := max_le_iff.1 (not_lt.1 h)
  have : |w.re| = 0 := le_antisymm (by linarith) (abs_nonneg _)
  exact hw (Complex.ext (abs_eq_zero.1 this) (show w.im = 0 by linarith))

theorem ne_zero_of_grooveNorm_eq_one {w : ℂ} (hw : grooveNorm w = 1) : w ≠ 0 := by
  rintro rfl
  simp [grooveNorm] at hw

/-- The boundary of the triangle, the top at the parameters up to one and the bottom beyond. -/
def grooveLoop (x : ℝ) : ℂ :=
  ⟨x - 2 * max (x - 1) 0 + 2 * max (-x - 1) 0, max (1 - 2 * |x|) (-1)⟩

theorem continuous_grooveLoop : Continuous grooveLoop :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun x : ℝ =>
      (x - 2 * max (x - 1) 0 + 2 * max (-x - 1) 0, max (1 - 2 * |x|) (-1)))

theorem grooveLoop_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : grooveLoop x = ⟨x, 1 - 2 * |x|⟩ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [grooveLoop, max_eq_right (by linarith : x - 1 ≤ 0), max_eq_right (by linarith : -x - 1 ≤ 0),
    max_eq_left (by linarith : (-1 : ℝ) ≤ 1 - 2 * |x|)]
  simp

theorem grooveLoop_of_one_le {x : ℝ} (hx : 1 ≤ x) : grooveLoop x = ⟨2 - x, -1⟩ := by
  rw [grooveLoop, max_eq_left (by linarith : 0 ≤ x - 1), max_eq_right (by linarith : -x - 1 ≤ 0),
    abs_of_nonneg (by linarith), max_eq_right (by linarith : 1 - 2 * x ≤ -1)]
  apply Complex.ext <;> simp; ring

theorem grooveLoop_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : grooveLoop x = ⟨-2 - x, -1⟩ := by
  rw [grooveLoop, max_eq_right (by linarith : x - 1 ≤ 0), max_eq_left (by linarith : 0 ≤ -x - 1),
    abs_of_nonpos (by linarith), max_eq_right (by linarith : 1 - 2 * -x ≤ -1)]
  apply Complex.ext <;> simp; ring

theorem grooveNorm_grooveLoop {x : ℝ} (hx : |x| ≤ 2) : grooveNorm (grooveLoop x) = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rcases le_total |x| 1 with h | h
  · rw [grooveLoop_of_abs_le h, grooveNorm]
    simp only
    rw [max_eq_right (by linarith)]
    ring
  rcases le_total x 0 with h0 | h0
  · rw [abs_of_nonpos h0] at h
    rw [grooveLoop_of_le_neg_one (by linarith), grooveNorm]
    simp only [neg_neg]
    have : |-2 - x| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [max_eq_left (by linarith)]
  · rw [abs_of_nonneg h0] at h
    rw [grooveLoop_of_one_le h, grooveNorm]
    simp only [neg_neg]
    have : |2 - x| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [max_eq_left (by linarith)]

/-- Off the middle half of the bottom the boundary is traced once. -/
theorem grooveLoop_injOn : InjOn grooveLoop (Icc (-(3 / 2)) (3 / 2)) := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ h
  have key : ∀ {x : ℝ}, -(3 / 2) ≤ x → x ≤ 3 / 2 →
      (|x| ≤ 1 ∧ grooveLoop x = ⟨x, 1 - 2 * |x|⟩) ∨
      (1 < x ∧ (grooveLoop x).re = 2 - x ∧ (grooveLoop x).im = -1 ∧ 1 / 2 ≤ (grooveLoop x).re) ∨
      (x < -1 ∧ (grooveLoop x).re = -2 - x ∧ (grooveLoop x).im = -1 ∧
        (grooveLoop x).re ≤ -(1 / 2)) := by
    intro x hx hx'
    rcases le_or_gt |x| 1 with h | h
    · exact .inl ⟨h, grooveLoop_of_abs_le h⟩
    rcases lt_abs.1 h with h | h
    · rw [grooveLoop_of_one_le h.le]
      exact .inr (.inl ⟨h, rfl, rfl, by simp only; linarith⟩)
    · rw [grooveLoop_of_le_neg_one (by linarith)]
      exact .inr (.inr ⟨by linarith, rfl, rfl, by simp only; linarith⟩)
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rcases key hx hx' with ⟨a, e⟩ | ⟨a, e1, e2, e3⟩ | ⟨a, e1, e2, e3⟩ <;>
    rcases key hy hy' with ⟨b, f⟩ | ⟨b, f1, f2, f3⟩ | ⟨b, f1, f2, f3⟩
  all_goals try rw [e] at hre him
  all_goals try rw [f] at hre him
  all_goals try simp only at hre him
  all_goals try linarith
  all_goals
    exfalso
    rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;>
      linarith

/-- A point of the boundary is on the middle half of the bottom or is traced by the loop. -/
theorem exists_grooveLoop_eq {w : ℂ} (hw : grooveNorm w = 1) :
    (w.im = -1 ∧ |w.re| < 1 / 2) ∨ ∃ x ∈ Icc (-(3 / 2) : ℝ) (3 / 2), grooveLoop x = w := by
  obtain ⟨h1, h2⟩ := max_le_iff.1 hw.le
  obtain ⟨hr, hr'⟩ := abs_le.1 (show |w.re| ≤ 1 by linarith)
  by_cases him : w.im = -1
  · rcases lt_or_ge |w.re| (1 / 2) with h | h
    · exact .inl ⟨him, h⟩
    refine .inr ?_
    rcases le_abs.1 h with h | h
    · refine ⟨2 - w.re, ⟨by linarith, by linarith⟩, ?_⟩
      rw [grooveLoop_of_one_le (by linarith)]
      exact Complex.ext (by simp) (by simp [him])
    · refine ⟨-2 - w.re, ⟨by linarith, by linarith⟩, ?_⟩
      rw [grooveLoop_of_le_neg_one (by linarith)]
      exact Complex.ext (by simp) (by simp [him])
  · refine .inr ⟨w.re, ⟨by linarith, by linarith⟩, ?_⟩
    rw [grooveLoop_of_abs_le (abs_le.2 ⟨hr, hr'⟩)]
    refine Complex.ext rfl ?_
    have : 2 * |w.re| + w.im = 1 := by
      rcases le_total (-w.im) (2 * |w.re| + w.im) with h | h
      · rwa [grooveNorm, max_eq_right h] at hw
      · rw [grooveNorm, max_eq_left h] at hw
        exact absurd (by linarith) him
    simp only
    linarith

/-- The middle half of the bottom is not traced by the loop. -/
theorem grooveLoop_ne_floor {x : ℝ} (hx : x ∈ Icc (-(3 / 2) : ℝ) (3 / 2)) {w : ℂ} (him : w.im = -1)
    (hre : |w.re| < 1 / 2) : grooveLoop x ≠ w := by
  intro h
  obtain ⟨h1, h2⟩ := abs_lt.1 hre
  rcases le_or_gt |x| 1 with hx1 | hx1
  · rw [grooveLoop_of_abs_le hx1] at h
    subst h
    simp only at him hre
    linarith
  rcases lt_abs.1 hx1 with hx1 | hx1
  · rw [grooveLoop_of_one_le hx1.le] at h
    subst h
    simp only at h1 h2
    linarith [hx.2]
  · rw [grooveLoop_of_le_neg_one (by linarith)] at h
    subst h
    simp only at h1 h2
    linarith [hx.1]

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The height of the dent of one band. -/
def tentOn (b : SignedBand F) : F → ℝ := extend b.band (fun q => 2 * max (1 - |q.2|) 0) 0

theorem tentOn_apply (b : SignedBand F) (q : ℝ × ℝ) :
    tentOn b (b.band q) = 2 * max (1 - |q.2|) 0 :=
  (b.isAnnularBand.factorsThrough (g := fun q => 2 * max (1 - |q.2|) 0)
    fun _ _ _ => rfl).extend_apply _ q

theorem tentOn_of_notMem (b : SignedBand F) {p : F} (hp : p ∉ range b.band) : tentOn b p = 0 :=
  extend_apply' _ _ _ hp

theorem tentOn_mem_Icc (b : SignedBand F) (p : F) : tentOn b p ∈ Icc (0 : ℝ) 2 := by
  by_cases hp : p ∈ range b.band
  · obtain ⟨q, rfl⟩ := hp
    rw [tentOn_apply]
    exact ⟨by positivity, by
      linarith [max_le (show 1 - |q.2| ≤ 1 by linarith [abs_nonneg q.2]) zero_le_one]⟩
  · rw [tentOn_of_notMem b hp]
    simp

theorem continuous_tentOn [IsManifold (𝓡 2) ∞ F] [T2Space F] (b : SignedBand F) :
    Continuous (tentOn b) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p ∈ range b.band
  · obtain ⟨q, rfl⟩ := hp
    rw [ContinuousAt, ← b.isAnnularBand.isLocalDiffeomorph.isLocalHomeomorph.map_nhds_eq q,
      Filter.tendsto_map'_iff, tentOn_apply,
      show tentOn b ∘ b.band = fun q => 2 * max (1 - |q.2|) 0 from funext (tentOn_apply b)]
    exact (by fun_prop : Continuous fun q : ℝ × ℝ => 2 * max (1 - |q.2|) 0).continuousAt
  · have hK : IsClosed (b.band '' Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      ((isCompact_Icc.prod isCompact_Icc).image b.isAnnularBand.contMDiff.continuous).isClosed
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun h => hp (image_subset_range _ _ h)] with x hx
    by_cases hxb : x ∈ range b.band
    · obtain ⟨⟨t, s⟩, rfl⟩ := hxb
      rw [tentOn_apply, max_eq_right, mul_zero]
      by_contra hs
      refine hx ⟨(Int.fract t, s), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        abs_le.1 (by linarith [not_le.1 hs])⟩, ?_⟩
      conv_rhs => rw [show t = Int.fract t + (⌊t⌋ : ℝ) from (Int.fract_add_floor t).symm]
      exact (b.isAnnularBand.apply_add_int _ s _).symm
    · exact (tentOn_of_notMem b hxb).symm

variable {m : ℕ} (b : Fin m → SignedBand F)

/-- The height of the dent over a point of the surface. -/
def tent (p : F) : ℝ := ∑ i, tentOn (b i) p

theorem continuous_tent [IsManifold (𝓡 2) ∞ F] [T2Space F] : Continuous (tent b) :=
  continuous_finsetSum _ fun i _ => continuous_tentOn (b i)

section

variable {b} (hb : Pairwise (Disjoint on fun i => range (b i).band))
include hb

theorem tent_apply (i : Fin m) (q : ℝ × ℝ) : tent b ((b i).band q) = 2 * max (1 - |q.2|) 0 := by
  rw [tent, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj =>
    tentOn_of_notMem _ fun h => disjoint_left.1 (hb hj) h (mem_range_self q), tentOn_apply]

theorem exists_of_tent_pos {p : F} (hp : 0 < tent b p) :
    ∃ i q, (b i).band q = p ∧ |q.2| < 1 ∧ tent b p = 2 * (1 - |q.2|) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨q, rfl⟩ : p ∈ range (b i).band := by_contra fun h => hi (tentOn_of_notMem _ h)
  rw [tent_apply hb] at hp ⊢
  have hq : |q.2| < 1 := by
    by_contra h
    rw [max_eq_right (by linarith), mul_zero] at hp
    exact hp.false
  exact ⟨i, q, rfl, hq, by rw [max_eq_left (by linarith)]⟩

theorem tent_mem_Icc (p : F) : tent b p ∈ Icc (0 : ℝ) 2 := by
  refine ⟨Finset.sum_nonneg fun i _ => (tentOn_mem_Icc (b i) p).1, not_lt.1 fun h => ?_⟩
  obtain ⟨i, q, -, -, e⟩ := exists_of_tent_pos hb (by linarith)
  linarith [abs_nonneg q.2]

end

variable (c : LayerCollar F)

/-- The collar in the three-sphere. -/
def sphereCollar (a : F × ℝ) : SphereThree := toSphereThree (c.toFun a)

theorem isOpenEmbedding_sphereCollar : IsOpenEmbedding (sphereCollar c) :=
  isOpenEmbedding_toSphereThree.comp <| .of_continuous_injective_isOpenMap
    c.isLocalDiffeomorph.contMDiff.continuous c.injective c.isLocalDiffeomorph.isOpenMap

/-- The height after the dent. -/
def lift (h z : ℝ) : ℝ := z + h * max (1 - z / 4) 0

theorem lift_strictMono {h : ℝ} (h0 : 0 ≤ h) (h2 : h ≤ 2) : StrictMono (lift h) := by
  intro x y hxy
  have : max (1 - x / 4) 0 - max (1 - y / 4) 0 ≤ (y - x) / 4 := by
    rcases le_total 0 (1 - x / 4) with a | a <;> rcases le_total 0 (1 - y / 4) with a' | a' <;>
      simp [a, a'] <;> linarith
  unfold lift
  nlinarith [mul_le_mul_of_nonneg_left this h0]

theorem exists_lift_eq {h z : ℝ} (h2 : h ≤ 2) (hz : h ≤ z) : ∃ y, 0 ≤ y ∧ lift h y = z := by
  rcases le_total 4 z with h4 | h4
  · exact ⟨z, by linarith, by rw [lift, max_eq_right (by linarith), mul_zero, add_zero]⟩
  · have hd : 0 < 1 - h / 4 := by linarith
    refine ⟨(z - h) / (1 - h / 4), div_nonneg (by linarith) hd.le, ?_⟩
    have : (z - h) / (1 - h / 4) ≤ 4 := (div_le_iff₀ hd).2 (by linarith)
    rw [lift, max_eq_left (by linarith)]
    have hd' : (4 : ℝ) - h ≠ 0 := by linarith
    field_simp
    ring

/-- The dent: over the bands the heights go up by the tents, less so higher up. -/
def dent : SphereThree → SphereThree :=
  extend (sphereCollar c) (fun a => sphereCollar c (a.1, lift (tent b a.1) a.2)) id

theorem dent_apply (a : F × ℝ) :
    dent b c (sphereCollar c a) = sphereCollar c (a.1, lift (tent b a.1) a.2) :=
  (isOpenEmbedding_sphereCollar c).injective.extend_apply _ _ a

theorem dent_of_notMem {x : SphereThree} (hx : x ∉ range (sphereCollar c)) : dent b c x = x :=
  extend_apply' _ _ _ hx

variable {b c} {W : Set SphereThree}
  (hside : ∀ p t, toSphereThree (c.toFun (p, t)) ∈ W ↔ 0 ≤ t)
include hside

theorem continuousOn_dent [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] :
    ContinuousOn (dent b c) W := fun x hx => by
  have hC := isOpenEmbedding_sphereCollar c
  by_cases hxr : x ∈ range (sphereCollar c)
  · obtain ⟨a, rfl⟩ := hxr
    refine ContinuousAt.continuousWithinAt (hC.continuousAt_iff.1 ?_)
    rw [show dent b c ∘ sphereCollar c = fun a => sphereCollar c (a.1, lift (tent b a.1) a.2)
      from funext (dent_apply b c)]
    exact (hC.continuous.comp (continuous_fst.prodMk (continuous_snd.add
      (((continuous_tent b).comp continuous_fst).mul
        ((continuous_const.sub (continuous_snd.div_const 4)).max continuous_const))))).continuousAt
  have hK : IsClosed (sphereCollar c '' univ ×ˢ Icc (0 : ℝ) 4) :=
    ((isCompact_univ.prod isCompact_Icc).image hC.continuous).isClosed
  have hid : EqOn (dent b c) id (W ∩ (sphereCollar c '' univ ×ˢ Icc (0 : ℝ) 4)ᶜ) := fun y hy => by
    by_cases hyr : y ∈ range (sphereCollar c)
    · obtain ⟨⟨p, z⟩, rfl⟩ := hyr
      have h4 : 4 < z := not_le.1 fun h4 => hy.2 ⟨(p, z), ⟨mem_univ _, (hside p z).1 hy.1, h4⟩, rfl⟩
      rw [dent_apply, lift, max_eq_right (by linarith), mul_zero, add_zero]
      rfl
    · exact dent_of_notMem b c hyr
  have hxK : x ∈ (sphereCollar c '' univ ×ˢ Icc (0 : ℝ) 4)ᶜ :=
    fun h => hxr (image_subset_range _ _ h)
  have h := (continuousWithinAt_id (s := W ∩ (sphereCollar c '' univ ×ˢ Icc (0 : ℝ) 4)ᶜ)
    (x := x)).congr hid (hid ⟨hx, hxK⟩)
  exact (continuousWithinAt_inter (hK.isOpen_compl.mem_nhds hxK)).1 h

variable (hb : Pairwise (Disjoint on fun i => range (b i).band))
include hb

omit hside in
theorem injOn_dent : InjOn (dent b c) W := fun x hx y hy h => by
  by_cases hxr : x ∈ range (sphereCollar c) <;> by_cases hyr : y ∈ range (sphereCollar c)
  · obtain ⟨a, rfl⟩ := hxr
    obtain ⟨a', rfl⟩ := hyr
    rw [dent_apply, dent_apply] at h
    have h' := Prod.ext_iff.1 ((isOpenEmbedding_sphereCollar c).injective h)
    simp only at h'
    obtain ⟨h0, h2⟩ := tent_mem_Icc hb a.1
    rw [← h'.1] at h'
    exact congrArg _ (Prod.ext (Prod.ext_iff.1 ((isOpenEmbedding_sphereCollar c).injective h)).1
      ((lift_strictMono h0 h2).injective h'.2))
  · obtain ⟨a, rfl⟩ := hxr
    rw [dent_apply, dent_of_notMem b c hyr] at h
    exact absurd ⟨_, h⟩ hyr
  · obtain ⟨a, rfl⟩ := hyr
    rw [dent_apply, dent_of_notMem b c hxr] at h
    exact absurd ⟨_, h.symm⟩ hxr
  · rwa [dent_of_notMem b c hxr, dent_of_notMem b c hyr] at h

theorem mem_image_dent_iff {x : SphereThree} :
    x ∈ dent b c '' W ↔ x ∈ W ∧ ∀ a, sphereCollar c a = x → tent b a.1 ≤ a.2 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases hyr : y ∈ range (sphereCollar c)
    · obtain ⟨⟨p, z⟩, rfl⟩ := hyr
      obtain ⟨h0, h2⟩ := tent_mem_Icc hb p
      have hl : tent b p ≤ lift (tent b p) z := by
        have := (lift_strictMono h0 h2).monotone ((hside p z).1 hy)
        simpa [lift] using this
      rw [dent_apply]
      refine ⟨(hside _ _).2 (h0.trans hl), fun a ha => ?_⟩
      rw [(isOpenEmbedding_sphereCollar c).injective ha]
      exact hl
    · rw [dent_of_notMem b c hyr]
      exact ⟨hy, fun a ha => absurd ⟨a, ha⟩ hyr⟩
  · rintro ⟨hx, h⟩
    by_cases hxr : x ∈ range (sphereCollar c)
    · obtain ⟨⟨p, z⟩, rfl⟩ := hxr
      obtain ⟨y, hy, e⟩ := exists_lift_eq (tent_mem_Icc hb p).2 (h (p, z) rfl)
      exact ⟨sphereCollar c (p, y), (hside p y).2 hy, by rw [dent_apply]; simp [e]⟩
    · exact ⟨x, hx, dent_of_notMem b c hxr⟩

/-- Only the undented points of the surface go to the surface. -/
theorem dent_mem_middle_iff {x : SphereThree} (hx : x ∈ W) :
    dent b c x ∈ middle c ↔ ∃ p, x = sphereCollar c (p, 0) ∧ tent b p = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    by_cases hxr : x ∈ range (sphereCollar c)
    · obtain ⟨⟨p', z⟩, rfl⟩ := hxr
      rw [dent_apply] at hp
      have e := Prod.ext_iff.1 ((isOpenEmbedding_sphereCollar c).injective hp)
      simp only at e
      obtain ⟨h0, h2⟩ := tent_mem_Icc hb p'
      have hz := (hside p' z).1 hx
      have hl : tent b p' ≤ lift (tent b p') z := by
        simpa [lift] using (lift_strictMono h0 h2).monotone hz
      have ht : tent b p' = 0 := by linarith [e.2]
      refine ⟨p', ?_, ht⟩
      rw [show z = 0 by simpa [lift, ht] using e.2.symm]
    · rw [dent_of_notMem b c hxr] at hp
      exact absurd ⟨(p, 0), hp⟩ hxr
  · rintro ⟨p, rfl, hp⟩
    refine ⟨p, ?_⟩
    rw [dent_apply]
    simp [sphereCollar, lift, hp]

/-- The dented side misses the link. -/
theorem dent_notMem_sphereImage {x : SphereThree} (hx : x ∈ W) :
    dent b c x ∉ (surfaceLink c b hb).toLink.sphereImage := by
  rintro ⟨y, hy, e⟩
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
  have := ((mem_image_dent_iff hside hb).1 ⟨x, hx, rfl⟩).2 ((b i).band (t, 0), 1 + 0) e
  rw [tent_apply hb i (t, 0)] at this
  norm_num at this

end Canon.SurgeryDiagram
