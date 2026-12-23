import Canon.Lemmas.Skein.Wall.CupAnalysis
import Canon.Lemmas.Skein.Wall.XShear
import Canon.Lemmas.Skein.Fibred.Shear

/-!
# The strand of a tangency after the event, and its needles

Analysis, in the coordinates of a wall chart, of the strand of a tangle which has just crossed
the wall at a tangency: the shear which flattens the strand into a plane beside the wall
(`Skein.KRel.flatProfile`), the auxiliary functions of the strand (`Skein.KRel.IsCupStrand`),
and the zeros of the first coordinate of the strand under the needles which push the flattened
strand back through the wall.  Everything here is calculus on the line and in `ℝ³`.
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ## Bumps -/

/-- A smooth function with values in `[0, 1]`, equal to `1` on `[b, c]` and to `0` outside
`(a, d)`. -/
structure IsBump (χ : ℝ → ℝ) (a b c d : ℝ) : Prop where
  /-- The bump is smooth. -/
  contDiff : ContDiff ℝ ∞ χ
  /-- The values of the bump lie in `[0, 1]`. -/
  mem_Icc : ∀ x, χ x ∈ Icc (0 : ℝ) 1
  /-- The bump is `1` on the inner interval. -/
  eq_one : ∀ x ∈ Icc b c, χ x = 1
  /-- The bump vanishes outside the outer interval. -/
  eq_zero : ∀ x, x ∉ Ioo a d → χ x = 0

/-- There is a bump with given inner and outer intervals. -/
theorem exists_isBump {a b c d : ℝ} (hab : a < b) (hcd : c < d) : ∃ χ, IsBump χ a b c d := by
  obtain ⟨f, hf, h0, h1, hone, hl, hr⟩ := Skein.Fibred.exists_contDiff_cutoff hab hcd
  refine ⟨f, hf, fun x => ⟨h0 x, h1 x⟩, fun x hx => hone x hx.1 hx.2, fun x hx => ?_⟩
  rcases le_or_gt x a with h | h
  · exact hl x h
  · exact hr x (not_lt.1 fun h' => hx ⟨h, h'⟩)

/-- A bump vanishes outside the closed outer interval. -/
theorem IsBump.eq_zero_of_notMem_Icc {χ : ℝ → ℝ} {a b c d : ℝ} (h : IsBump χ a b c d) {x : ℝ}
    (hx : x ∉ Icc a d) : χ x = 0 :=
  h.eq_zero x fun hx' => hx (Ioo_subset_Icc_self hx')

/-! ## The slide and the flattening shear -/

/-- An increasing diffeomorphism of the line which is the translation by `-3` on `[-1, 1]` and
the identity outside `(-8, 8)`. -/
def slidePush : ℝ → ℝ :=
  Classical.choose exists_slidePush

/-- The slide is smooth. -/
theorem contDiff_slidePush : ContDiff ℝ ∞ slidePush :=
  (Classical.choose_spec exists_slidePush).1

/-- The slide has positive derivative. -/
theorem deriv_slidePush_pos (x : ℝ) : 0 < deriv slidePush x :=
  (Classical.choose_spec exists_slidePush).2.1 x

/-- The slide is the translation by `-3` on `[-1, 1]`. -/
theorem slidePush_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : slidePush x = x - 3 :=
  (Classical.choose_spec exists_slidePush).2.2.1 x hx

/-- The slide is the identity outside `(-8, 8)`. -/
theorem slidePush_of_eight_le_abs {x : ℝ} (hx : 8 ≤ |x|) : slidePush x = x :=
  (Classical.choose_spec exists_slidePush).2.2.2 x hx

/-- The amplitude of the flattening shear at the point with the last two coordinates `p`. -/
def flatAmplitude (ς d : ℝ) (ξ χY χZ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (ς * ξ p.1 + 2 * d) / (3 * d) * χY p.1 * χZ p.2

/-- The profile of the **flattening shear**, at the stage `t`: the convex combination of the
identity and of the slide of size `d` towards the side `ς x < 0`, with the amplitude
`t * flatAmplitude`.  In the slab `|x| < d` it is the translation by
`- t (ξ y + 2 d ς) χY y χZ z`. -/
def flatProfile (t ς d : ℝ) (ξ χY χZ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 - t * flatAmplitude ς d ξ χY χZ (q 1, q 2)) * q 0 +
    t * flatAmplitude ς d ξ χY χZ (q 1, q 2) * (d * ς * slidePush (q 0 / (d * ς)))

section Flat

variable {ς d Y₁ Y₁' Y₂' Y₂ Z₁ Z₁' Z₂' Z₂ : ℝ} {ξ χY χZ : ℝ → ℝ}

/-- The flattening shear in the slab `|x| < d`. -/
theorem flatProfile_of_abs_lt (hς : ς = 1 ∨ ς = -1) (hd : 0 < d) (t : ℝ) (ξ χY χZ : ℝ → ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : |q 0| < d) :
    flatProfile t ς d ξ χY χZ q = q 0 - t * ((ξ (q 1) + 2 * d * ς) * χY (q 1) * χZ (q 2)) := by
  have hdς : d * ς ≠ 0 := by
    rcases hς with rfl | rfl <;> simp [hd.ne']
  have h1 : |q 0 / (d * ς)| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hd]
    have : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
    rw [this, mul_one, div_le_one hd]
    exact hq.le
  rw [flatProfile, slidePush_of_abs_le_one h1, flatAmplitude]
  rcases hς with rfl | rfl <;> field_simp <;> ring

/-- At the stage `0` the flattening shear is the identity. -/
@[simp]
theorem flatProfile_zero (ς d : ℝ) (ξ χY χZ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    flatProfile 0 ς d ξ χY χZ q = q 0 := by
  simp [flatProfile]

/-- The flattening shear at a point of the slab `|x| < d`, in coordinates. -/
theorem flatProfile_vec_of_abs_lt (hς : ς = 1 ∨ ς = -1) (hd : 0 < d) (t : ℝ) (ξ χY χZ : ℝ → ℝ)
    {x y z : ℝ} (hx : |x| < d) :
    flatProfile t ς d ξ χY χZ !₂[x, y, z] = x - t * ((ξ y + 2 * d * ς) * χY y * χZ z) :=
  flatProfile_of_abs_lt hς hd t ξ χY χZ (q := !₂[x, y, z]) hx

/-- The amplitude of the flattening shear is nonnegative where `|ξ| < d` on the support of the
cut-off. -/
theorem flatAmplitude_nonneg (hς : ς = 1 ∨ ς = -1) (hd : 0 < d)
    (hξ : ∀ y ∈ Icc Y₁ Y₂, |ξ y| < d) (hY : IsBump χY Y₁ Y₁' Y₂' Y₂)
    (hZ : IsBump χZ Z₁ Z₁' Z₂' Z₂) (p : ℝ × ℝ) :
    0 ≤ (ς * ξ p.1 + 2 * d) * χY p.1 * χZ p.2 := by
  by_cases hp : p.1 ∈ Icc Y₁ Y₂
  · have h1 := abs_lt.1 (hξ p.1 hp)
    have h2 : 0 ≤ ς * ξ p.1 + 2 * d := by
      rcases hς with rfl | rfl <;> linarith
    exact mul_nonneg (mul_nonneg h2 (hY.mem_Icc _).1) (hZ.mem_Icc _).1
  · rw [hY.eq_zero_of_notMem_Icc hp]
    simp

/-- The amplitude of the flattening shear lies in `[0, 1]`. -/
theorem flatAmplitude_mem_Icc (hς : ς = 1 ∨ ς = -1) (hd : 0 < d)
    (hξ : ∀ y ∈ Icc Y₁ Y₂, |ξ y| < d) (hY : IsBump χY Y₁ Y₁' Y₂' Y₂)
    (hZ : IsBump χZ Z₁ Z₁' Z₂' Z₂) (p : ℝ × ℝ) :
    flatAmplitude ς d ξ χY χZ p ∈ Icc (0 : ℝ) 1 := by
  by_cases hp : p.1 ∈ Icc Y₁ Y₂
  · have h1 := abs_lt.1 (hξ p.1 hp)
    have h2 : 0 ≤ (ς * ξ p.1 + 2 * d) / (3 * d) := by
      apply div_nonneg _ (by positivity)
      rcases hς with rfl | rfl <;> linarith
    have h3 : (ς * ξ p.1 + 2 * d) / (3 * d) ≤ 1 := by
      rw [div_le_one (by positivity)]
      rcases hς with rfl | rfl <;> linarith
    refine ⟨mul_nonneg (mul_nonneg h2 (hY.mem_Icc _).1) (hZ.mem_Icc _).1, ?_⟩
    have h4 : (ς * ξ p.1 + 2 * d) / (3 * d) * χY p.1 ≤ 1 :=
      mul_le_one₀ h3 (hY.mem_Icc _).1 (hY.mem_Icc _).2
    exact mul_le_one₀ h4 (hZ.mem_Icc _).1 (hZ.mem_Icc _).2
  · rw [flatAmplitude, hY.eq_zero_of_notMem_Icc hp]
    simp

/-- **The flattening shears are a family of shears.**  The profiles of the flattening shear at
the stages `t v` are a family of shears with support in the box `|x| ≤ 8 d` over
`[Y₁, Y₂] × [Z₁, Z₂]`. -/
theorem isXShearFamily_flatProfile (hς : ς = 1 ∨ ς = -1) (hd : 0 < d) (hξs : ContDiff ℝ ∞ ξ)
    (hξ : ∀ y ∈ Icc Y₁ Y₂, |ξ y| < d) (hY : IsBump χY Y₁ Y₁' Y₂' Y₂)
    (hZ : IsBump χZ Z₁ Z₁' Z₂' Z₂) {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t)
    (ht01 : ∀ v, t v ∈ Icc (0 : ℝ) 1) :
    IsXShearFamily (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => flatProfile (t z.1) ς d ξ χY χZ z.2)
      {q | |q 0| ≤ 8 * d ∧ (q 1, q 2) ∈ Icc Y₁ Y₂ ×ˢ Icc Z₁ Z₂} := by
  have hdς : d * ς ≠ 0 := by
    rcases hς with rfl | rfl <;> simp [hd.ne']
  have habs : |d * ς| = d := by
    rw [abs_mul, abs_of_pos hd]
    rcases hς with rfl | rfl <;> simp
  have hΦ : ContDiff ℝ ∞ fun x : ℝ => d * ς * slidePush (x / (d * ς)) :=
    contDiff_const.mul (contDiff_slidePush.comp (contDiff_id.div_const _))
  have hΦ' : ∀ x, 0 < deriv (fun x : ℝ => d * ς * slidePush (x / (d * ς))) x := fun x => by
    rw [(hasDerivAt_mul_comp_div contDiff_slidePush hdς x).deriv]
    exact deriv_slidePush_pos _
  have hΦR : ∀ x : ℝ, 8 * d ≤ |x| → d * ς * slidePush (x / (d * ς)) = x := fun x hx => by
    have h8 : 8 ≤ |x / (d * ς)| := by
      rw [abs_div, habs, le_div_iff₀ hd]
      exact hx
    rw [slidePush_of_eight_le_abs h8, mul_div_cancel₀ _ hdς]
  have hB : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => t z.1 * flatAmplitude ς d ξ χY χZ z.2 := by
    refine (ht.comp contDiff_fst).mul ?_
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.1 := contDiff_fst.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.2 := contDiff_snd.comp contDiff_snd
    exact ((((contDiff_const.mul (hξs.comp h1)).add contDiff_const).div_const _).mul
      (hY.contDiff.comp h1)).mul (hZ.contDiff.comp h2)
  have hB01 : ∀ z : ℝ × ℝ × ℝ, t z.1 * flatAmplitude ς d ξ χY χZ z.2 ∈ Icc (0 : ℝ) 1 := fun z => by
    have h1 := flatAmplitude_mem_Icc hς hd hξ hY hZ z.2
    exact ⟨mul_nonneg (ht01 _).1 h1.1, mul_le_one₀ (ht01 _).2 h1.1 h1.2⟩
  have hBK : ∀ (a : ℝ) (y : ℝ × ℝ), y ∉ Icc Y₁ Y₂ ×ˢ Icc Z₁ Z₂ →
      t a * flatAmplitude ς d ξ χY χZ y = 0 := fun a y hy => by
    have : χY y.1 = 0 ∨ χZ y.2 = 0 := by
      by_cases h1 : y.1 ∈ Icc Y₁ Y₂
      · by_cases h2 : y.2 ∈ Icc Z₁ Z₂
        · exact absurd ⟨h1, h2⟩ hy
        · exact Or.inr (hZ.eq_zero_of_notMem_Icc h2)
      · exact Or.inl (hY.eq_zero_of_notMem_Icc h1)
    rcases this with h | h <;> simp [flatAmplitude, h]
  exact isXShearFamily_blend hΦ hΦ' hΦR hB hB01 (isCompact_Icc.prod isCompact_Icc) hBK

/-- **The flattening shear keeps a strand beside the wall beside the wall.**  A point of the
slab `|x| < d` on the side `ς x < 0` of the wall stays on this side under the flattening shear
at every stage. -/
theorem flatProfile_neg_of_neg (hς : ς = 1 ∨ ς = -1) (hd : 0 < d)
    (hξ : ∀ y ∈ Icc Y₁ Y₂, |ξ y| < d) (hY : IsBump χY Y₁ Y₁' Y₂' Y₂)
    (hZ : IsBump χZ Z₁ Z₁' Z₂' Z₂) {t : ℝ} (ht : 0 ≤ t) {x y z : ℝ} (hx : |x| < d)
    (hneg : ς * x < 0) : ς * flatProfile t ς d ξ χY χZ !₂[x, y, z] < 0 := by
  rw [flatProfile_vec_of_abs_lt hς hd t ξ χY χZ hx]
  have h1 := flatAmplitude_nonneg hς hd hξ hY hZ (y, z)
  have h2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  have h3 : ς * (x - t * ((ξ y + 2 * d * ς) * χY y * χZ z)) =
      ς * x - t * ((ς * ξ y + 2 * d * (ς * ς)) * χY y * χZ z) := by
    ring
  rw [h3, h2, mul_one]
  nlinarith [mul_nonneg ht h1]

/-- **The flattened strand is beside the wall.**  A point of the slab `|x| < d` over the inner
intervals of the two cut-offs is carried by the flattening shear to the side `ς x < 0` of the
wall. -/
theorem flatProfile_neg_of_mem (hς : ς = 1 ∨ ς = -1) (hd : 0 < d)
    (hξ : ∀ y ∈ Icc Y₁ Y₂, |ξ y| < d) (hY : IsBump χY Y₁ Y₁' Y₂' Y₂)
    (hZ : IsBump χZ Z₁ Z₁' Z₂' Z₂) (hY1 : Y₁ < Y₁') (hY2 : Y₂' < Y₂) {x y z : ℝ} (hx : |x| < d)
    (hy : y ∈ Ioo Y₁' Y₂') (hz : z ∈ Ioo Z₁' Z₂') :
    ς * flatProfile 1 ς d ξ χY χZ !₂[x, y, z] < 0 := by
  rw [flatProfile_vec_of_abs_lt hς hd 1 ξ χY χZ hx]
  have h2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hξy := abs_lt.1 (hξ y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hx' := abs_lt.1 hx
  rw [hY.eq_one y (Ioo_subset_Icc_self hy), hZ.eq_one z (Ioo_subset_Icc_self hz)]
  have h3 : ς * (x - 1 * ((ξ y + 2 * d * ς) * 1 * 1)) = ς * x - ς * ξ y - 2 * d * (ς * ς) := by
    ring
  rw [h3, h2]
  rcases hς with rfl | rfl <;> linarith

end Flat

/-! ## Needles -/

/-- **The needles are a family of shears.**  The profiles of the needles with hills `κ (v, ·)`,
a cut-off `χ` and cut-offs of the heights `ζ (v, ·)` are a family of shears with support in a
box. -/
theorem isXShearFamily_needleProfile {xa R : ℝ} (hxa : xa ≠ 0) (hR : 3 * |xa| ≤ R)
    {κ ζ : ℝ × ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hζ : ContDiff ℝ ∞ ζ)
    (hζ01 : ∀ p, ζ p ∈ Icc (0 : ℝ) 1) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ01 : ∀ y, χ y ∈ Icc (0 : ℝ) 1) {Ky Kz : Set ℝ} (hKy : IsCompact Ky) (hKz : IsCompact Kz)
    (hχK : ∀ y, y ∉ Ky → χ y = 0) (hζK : ∀ v z, z ∉ Kz → ζ (v, z) = 0) :
    IsXShearFamily
      (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
        needleProfile xa (fun y => κ (z.1, y)) χ (fun z' => ζ (z.1, z')) z.2)
      {q | |q 0| ≤ R ∧ (q 1, q 2) ∈ Ky ×ˢ Kz} := by
  have hxa' : -xa ≠ 0 := neg_ne_zero.2 hxa
  have hΦ : ContDiff ℝ ∞ fun x : ℝ => -xa * fingerPush (x / -xa) :=
    contDiff_const.mul (contDiff_fingerPush.comp (contDiff_id.div_const _))
  have hΦ' : ∀ x, 0 < deriv (fun x : ℝ => -xa * fingerPush (x / -xa)) x := fun x => by
    rw [(hasDerivAt_mul_comp_div contDiff_fingerPush hxa' x).deriv]
    exact deriv_fingerPush_pos _
  have hΦR : ∀ x : ℝ, R ≤ |x| → -xa * fingerPush (x / -xa) = x := fun x hx => by
    have h3 : 3 ≤ |x / -xa| := by
      rw [abs_div, abs_neg, le_div_iff₀ (abs_pos.2 hxa)]
      exact hR.trans hx
    rw [fingerPush_of_three_le_abs h3, mul_div_cancel₀ _ hxa']
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (z.1, z.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (z.1, z.2.2) :=
    contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hB : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ =>
      hill (κ (z.1, z.2.1)) * χ z.2.1 * ζ (z.1, z.2.2) :=
    ((contDiff_hill.comp (hκ.comp h1)).mul (hχ.comp (contDiff_fst.comp contDiff_snd))).mul
      (hζ.comp h2)
  have hB01 : ∀ z : ℝ × ℝ × ℝ,
      hill (κ (z.1, z.2.1)) * χ z.2.1 * ζ (z.1, z.2.2) ∈ Icc (0 : ℝ) 1 := fun z => by
    have e1 : 0 ≤ hill (κ (z.1, z.2.1)) * χ z.2.1 := mul_nonneg (hill_nonneg _) (hχ01 _).1
    have e2 : hill (κ (z.1, z.2.1)) * χ z.2.1 ≤ 1 :=
      mul_le_one₀ (hill_le_one _) (hχ01 _).1 (hχ01 _).2
    exact ⟨mul_nonneg e1 (hζ01 _).1, mul_le_one₀ e2 (hζ01 _).1 (hζ01 _).2⟩
  have hBK : ∀ (a : ℝ) (y : ℝ × ℝ), y ∉ Ky ×ˢ Kz →
      hill (κ (a, y.1)) * χ y.1 * ζ (a, y.2) = 0 := fun a y hy => by
    by_cases h1 : y.1 ∈ Ky
    · by_cases h2 : y.2 ∈ Kz
      · exact absurd ⟨h1, h2⟩ hy
      · rw [hζK a y.2 h2, mul_zero]
    · rw [hχK y.1 h1, mul_zero, zero_mul]
  exact isXShearFamily_blend hΦ hΦ' hΦR hB hB01 (hKy.prod hKz) hBK

/-- The parameter of the hill of the needle at the stage `t` between the thin needle of size `μ`
centred at the parameter `sc` (`t = 0`) and the needle through the two wall points (`t = 1`),
as a function of the parameter of the strand. -/
def hillParam (Z ℓ : ℝ → ℝ) (sc εZ μ t s : ℝ) : ℝ :=
  (1 - t) * (2 * (Z s - Z sc) / μ) + t * (εZ * ℓ s / √2)

/-- The size `μ` of a needle centred at the middle of the two wall points `sm`, `sp` is small:
the hill of the needle lives over the window `(sm', sp')` of parameters and its heights lie in
`[Z₁, Z₂]`. -/
def IsSmallNeedle (Z : ℝ → ℝ) (sm sp sm' sp' εZ Z₁ Z₂ μ : ℝ) : Prop :=
  0 < μ ∧ μ ≤ 2 * (εZ * (Z sp' - Z ((sm + sp) / 2))) ∧
    μ ≤ 2 * (εZ * (Z ((sm + sp) / 2) - Z sm')) ∧ 3 * μ ≤ Z ((sm + sp) / 2) - Z₁ ∧
    3 * μ ≤ Z₂ - Z ((sm + sp) / 2)

/-- **The strand after the event, with its auxiliary functions.**  `X`, `Y`, `Z` are the
coordinates of the strand `|s - s₀| ≤ r` in the wall chart; the strand lies in the slab
`|x| < d`, on the side `ς x < 0` of the wall outside its middle half, and crosses the wall at the
two simple zeros `sm < sp` of `X`.  `σb` is a left inverse of `Y` along the strand, `h` a
diffeomorphism of the line with `Z = h ∘ Y` along the strand, `εZ` the sign of the derivative of
`Z`; `χY`, `χZ` are bumps on the intervals of the box, `χs` a bump on a window `[sm', sp']` of
parameters around the two wall points, and `ℓ` an increasing function with the values
`-2, -1, 1, 2` at `sm', sm, sp, sp'`. -/
structure IsCupStrand (X Y Z : ℝ → ℝ)
    (s₀ r ς d Y₁ Y₁' Y₂' Y₂ Z₁ Z₁' Z₂' Z₂ sm sp sm' sp' εZ : ℝ) (σb h χY χZ χs ℓ : ℝ → ℝ) :
    Prop where
  /-- The first coordinate of the strand is smooth. -/
  contDiff_x : ContDiff ℝ ∞ X
  /-- The second coordinate of the strand is smooth. -/
  contDiff_y : ContDiff ℝ ∞ Y
  /-- The height of the strand is smooth. -/
  contDiff_z : ContDiff ℝ ∞ Z
  /-- The side of the wall is a sign. -/
  sign : ς = 1 ∨ ς = -1
  /-- The strand is not a point. -/
  r_pos : 0 < r
  /-- The size of the slab is positive. -/
  d_pos : 0 < d
  /-- The outer interval of the second coordinate begins before the inner one. -/
  y_lt : Y₁ < Y₁'
  /-- The outer interval of the second coordinate ends after the inner one. -/
  y_lt' : Y₂' < Y₂
  /-- The outer interval of the heights begins before the inner one. -/
  z_lt : Z₁ < Z₁'
  /-- The outer interval of the heights ends after the inner one. -/
  z_lt' : Z₂' < Z₂
  /-- The strand lies in the slab. -/
  abs_x : ∀ s ∈ Icc (s₀ - r) (s₀ + r), |X s| < d
  /-- The heights of the strand lie in the inner interval. -/
  z_mem : ∀ s ∈ Icc (s₀ - r) (s₀ + r), Z s ∈ Ioo Z₁' Z₂'
  /-- The middle half of the strand lies over the inner interval of the second coordinate. -/
  y_mem : ∀ s ∈ Icc (s₀ - r / 2) (s₀ + r / 2), Y s ∈ Ioo Y₁' Y₂'
  /-- Outside its middle half the strand is beside the wall. -/
  side : ∀ s ∈ Icc (s₀ - r) (s₀ + r), s ∉ Ioo (s₀ - r / 2) (s₀ + r / 2) → ς * X s < 0
  /-- The window of parameters begins in the middle half. -/
  lt_sm' : s₀ - r / 2 < sm'
  /-- The window of parameters begins before the first wall point. -/
  sm'_lt : sm' < sm
  /-- The two wall points. -/
  sm_lt : sm < sp
  /-- The window of parameters ends after the second wall point. -/
  sp_lt : sp < sp'
  /-- The window of parameters ends in the middle half. -/
  sp'_lt : sp' < s₀ + r / 2
  /-- The first wall point. -/
  x_sm : X sm = 0
  /-- The second wall point. -/
  x_sp : X sp = 0
  /-- The strand crosses the wall at the first wall point. -/
  deriv_sm : 0 < ς * deriv X sm
  /-- The strand crosses the wall back at the second wall point. -/
  deriv_sp : ς * deriv X sp < 0
  /-- The strand is beyond the wall exactly between the two wall points. -/
  pos_iff : ∀ s ∈ Icc (s₀ - r) (s₀ + r),
    (0 < ς * X s ↔ s ∈ Ioo sm sp) ∧ (X s = 0 → s = sm ∨ s = sp)
  /-- The left inverse of the second coordinate is smooth. -/
  contDiff_σ : ContDiff ℝ ∞ σb
  /-- The left inverse of the second coordinate along the strand. -/
  σ_y : ∀ s ∈ Icc (s₀ - r) (s₀ + r), σb (Y s) = s
  /-- Over the outer interval of the second coordinate, the first coordinate of the strand as a
  function of the second is less than `d`. -/
  abs_ξ : ∀ y ∈ Icc Y₁ Y₂, |X (σb y)| < d
  /-- The height as a function of the second coordinate is smooth. -/
  contDiff_h : ContDiff ℝ ∞ h
  /-- The height as a function of the second coordinate has no critical point. -/
  deriv_h : ∀ y, deriv h y ≠ 0
  /-- The height as a function of the second coordinate is onto. -/
  surjective_h : Surjective h
  /-- The height as a function of the second coordinate along the strand. -/
  h_y : ∀ s ∈ Icc (s₀ - r) (s₀ + r), h (Y s) = Z s
  /-- The direction of the heights is a sign. -/
  sign_z : εZ = 1 ∨ εZ = -1
  /-- The heights are monotone along the strand. -/
  deriv_z : ∀ s ∈ Icc (s₀ - r) (s₀ + r), 0 < εZ * deriv Z s
  /-- The bump of the second coordinate. -/
  bump_y : IsBump χY Y₁ Y₁' Y₂' Y₂
  /-- The bump of the heights. -/
  bump_z : IsBump χZ Z₁ Z₁' Z₂' Z₂
  /-- The bump of the parameters. -/
  bump_s : IsBump χs (s₀ - r / 2) sm' sp' (s₀ + r / 2)
  /-- The bump of the parameters, as a function of the second coordinate, vanishes outside the
  outer interval. -/
  bump_σ : ∀ y, y ∉ Icc Y₁ Y₂ → χs (σb y) = 0
  /-- The four-point function is smooth. -/
  contDiff_ℓ : ContDiff ℝ ∞ ℓ
  /-- The four-point function is increasing. -/
  deriv_ℓ : ∀ s, 0 < deriv ℓ s
  /-- The four-point function at the beginning of the window. -/
  ℓ_sm' : ℓ sm' = -2
  /-- The four-point function at the first wall point. -/
  ℓ_sm : ℓ sm = -1
  /-- The four-point function at the second wall point. -/
  ℓ_sp : ℓ sp = 1
  /-- The four-point function at the end of the window. -/
  ℓ_sp' : ℓ sp' = 2

/-- **The auxiliary functions of a strand after the event exist.** -/
theorem exists_isCupStrand {X Y Z : ℝ → ℝ} {s₀ r ς d Y₁ Y₁' Y₂' Y₂ Z₁ Z₁' Z₂' Z₂ : ℝ}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) (hς : ς = 1 ∨ ς = -1)
    (hr : 0 < r) (hd : 0 < d) (hY1 : Y₁ < Y₁') (hY2 : Y₂' < Y₂) (hZ1 : Z₁ < Z₁') (hZ2 : Z₂' < Z₂)
    (hstrand : ∀ s ∈ Icc (s₀ - r) (s₀ + r), |X s| < d ∧ deriv Y s ≠ 0 ∧ deriv Z s ≠ 0 ∧
      Z s ∈ Ioo Z₁' Z₂' ∧ (|s - s₀| ≤ r / 2 → Y s ∈ Ioo Y₁' Y₂') ∧
      (r / 2 ≤ |s - s₀| → ς * X s < 0))
    (hsurj : ∀ y ∈ Icc Y₁ Y₂, ∃ s ∈ Icc (s₀ - r) (s₀ + r), Y s = y)
    (hcross : ∃ sm sp : ℝ, s₀ - r / 2 < sm ∧ sm < sp ∧ sp < s₀ + r / 2 ∧ X sm = 0 ∧ X sp = 0 ∧
      0 < ς * deriv X sm ∧ ς * deriv X sp < 0 ∧
      ∀ s ∈ Icc (s₀ - r) (s₀ + r), (0 < ς * X s ↔ s ∈ Ioo sm sp) ∧ (X s = 0 → s = sm ∨ s = sp)) :
    ∃ (sm sp sm' sp' εZ : ℝ) (σb h χY χZ χs ℓ : ℝ → ℝ),
      IsCupStrand X Y Z s₀ r ς d Y₁ Y₁' Y₂' Y₂ Z₁ Z₁' Z₂' Z₂ sm sp sm' sp' εZ σb h χY χZ χs ℓ := by
  obtain ⟨sm, sp, hsm, hsmsp, hsp, hxm, hxp, hdm, hdp, hpos⟩ := hcross
  have hab : s₀ - r ≤ s₀ + r := by linarith
  obtain ⟨FY, GY, εY, hFY, hGY, -, hFY', hGF, hFG, hFYeq, -⟩ :=
    exists_diffeo_extension hY hab fun s hs => (hstrand s hs).2.1
  obtain ⟨FZ, GZ, εZ, hFZ, -, hεZ, hFZ', hGFZ, hFGZ, hFZeq, hZ'⟩ :=
    exists_diffeo_extension hZ hab fun s hs => (hstrand s hs).2.2.1
  obtain ⟨χY, hχY⟩ := exists_isBump hY1 hY2
  obtain ⟨χZ, hχZ⟩ := exists_isBump hZ1 hZ2
  have h1 : s₀ - r / 2 < (s₀ - r / 2 + sm) / 2 := by linarith
  have h2 : (s₀ - r / 2 + sm) / 2 < sm := by linarith
  have h3 : sp < (sp + (s₀ + r / 2)) / 2 := by linarith
  have h4 : (sp + (s₀ + r / 2)) / 2 < s₀ + r / 2 := by linarith
  obtain ⟨χs, hχs⟩ := exists_isBump h1 h4
  obtain ⟨ℓ, hℓ, hℓ', hℓ1, hℓ2, hℓ3, hℓ4⟩ := exists_fourPoint h2 hsmsp h3
  have hmid : ∀ s, s ∈ Icc (s₀ - r / 2) (s₀ + r / 2) → s ∈ Icc (s₀ - r) (s₀ + r) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hσ : ∀ s ∈ Icc (s₀ - r) (s₀ + r), GY (Y s) = s := fun s hs => by
    rw [← hFYeq s hs, hGF]
  have hGY' : ∀ y, deriv GY y ≠ 0 := by
    intro y h0
    have e1 : HasDerivAt (fun y => FY (GY y)) (deriv FY (GY y) * deriv GY y) y :=
      ((hFY.differentiable (by simp)).differentiableAt.hasDerivAt).comp y
        ((hGY.differentiable (by simp)).differentiableAt.hasDerivAt)
    have e2 : HasDerivAt (fun y => FY (GY y)) 1 y := by
      rw [show (fun y => FY (GY y)) = fun y => y from funext hFG]
      exact hasDerivAt_id' y
    have e3 := e1.unique e2
    rw [h0, mul_zero] at e3
    exact zero_ne_one e3
  refine ⟨sm, sp, (s₀ - r / 2 + sm) / 2, (sp + (s₀ + r / 2)) / 2, εZ, GY, fun y => FZ (GY y),
    χY, χZ, χs, ℓ, ?_⟩
  refine
    { contDiff_x := hX, contDiff_y := hY, contDiff_z := hZ, sign := hς, r_pos := hr, d_pos := hd,
      y_lt := hY1, y_lt' := hY2, z_lt := hZ1, z_lt' := hZ2,
      abs_x := fun s hs => (hstrand s hs).1,
      z_mem := fun s hs => (hstrand s hs).2.2.2.1,
      y_mem := fun s hs => (hstrand s (hmid s hs)).2.2.2.2.1 (abs_le.2
        ⟨by linarith [hs.1], by linarith [hs.2]⟩),
      side := fun s hs hs' => (hstrand s hs).2.2.2.2.2 ?_,
      lt_sm' := h1, sm'_lt := h2, sm_lt := hsmsp, sp_lt := h3, sp'_lt := h4, x_sm := hxm,
      x_sp := hxp, deriv_sm := hdm, deriv_sp := hdp, pos_iff := hpos, contDiff_σ := hGY,
      σ_y := hσ,
      abs_ξ := fun y hy => ?_,
      contDiff_h := hFZ.comp hGY,
      deriv_h := fun y => ?_,
      surjective_h := fun z => ⟨FY (GZ z), by simp only [hGF, hFGZ]⟩,
      h_y := fun s hs => by rw [hσ s hs, hFZeq s hs],
      sign_z := hεZ, deriv_z := hZ', bump_y := hχY, bump_z := hχZ, bump_s := hχs,
      bump_σ := fun y hy => ?_,
      contDiff_ℓ := hℓ, deriv_ℓ := hℓ', ℓ_sm' := hℓ1, ℓ_sm := hℓ2, ℓ_sp := hℓ3, ℓ_sp' := hℓ4 }
  · by_contra hcon
    rw [not_le, abs_lt] at hcon
    exact hs' ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
  · obtain ⟨s, hs, rfl⟩ := hsurj y hy
    rw [hσ s hs]
    exact (hstrand s hs).1
  · have e1 : HasDerivAt (fun y => FZ (GY y)) (deriv FZ (GY y) * deriv GY y) y :=
      ((hFZ.differentiable (by simp)).differentiableAt.hasDerivAt).comp y
        ((hGY.differentiable (by simp)).differentiableAt.hasDerivAt)
    rw [e1.deriv]
    refine mul_ne_zero (fun h0 => ?_) (hGY' y)
    have := hFZ' (GY y)
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  · by_contra hne
    have hmem : GY y ∈ Ioo (s₀ - r / 2) (s₀ + r / 2) := by
      by_contra hnot
      exact hne (hχs.eq_zero _ hnot)
    have hmem' := hmid _ (Ioo_subset_Icc_self hmem)
    have hy' : Y (GY y) = y := by rw [← hFYeq _ hmem', hFG]
    have := (hstrand _ hmem').2.2.2.2.1 (abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
    rw [hy'] at this
    exact hy ⟨by linarith [this.1], by linarith [this.2]⟩

namespace IsCupStrand

variable {X Y Z : ℝ → ℝ} {s₀ r ς d Y₁ Y₁' Y₂' Y₂ Z₁ Z₁' Z₂' Z₂ sm sp sm' sp' εZ : ℝ}
  {σb h χY χZ χs ℓ : ℝ → ℝ}
  (hc : IsCupStrand X Y Z s₀ r ς d Y₁ Y₁' Y₂' Y₂ Z₁ Z₁' Z₂' Z₂ sm sp sm' sp' εZ σb h χY χZ χs ℓ)

include hc

/-- The middle half of the strand is part of the strand. -/
theorem mem_Icc_of_mem_mid {s : ℝ} (hs : s ∈ Icc (s₀ - r / 2) (s₀ + r / 2)) :
    s ∈ Icc (s₀ - r) (s₀ + r) :=
  ⟨by linarith [hs.1, hc.r_pos], by linarith [hs.2, hc.r_pos]⟩

/-- The window of parameters lies in the middle half of the strand. -/
theorem mem_mid_of_mem_window {s : ℝ} (hs : s ∈ Icc sm' sp') :
    s ∈ Ioo (s₀ - r / 2) (s₀ + r / 2) :=
  ⟨by linarith [hs.1, hc.lt_sm'], by linarith [hs.2, hc.sp'_lt]⟩

/-- The middle of the two wall points lies in the window of parameters. -/
theorem centre_mem : (sm + sp) / 2 ∈ Ioo sm' sp' :=
  ⟨by linarith [hc.sm'_lt, hc.sm_lt], by linarith [hc.sp_lt, hc.sm_lt]⟩

/-- The middle of the two wall points is a parameter of the strand. -/
theorem centre_mem_Icc : (sm + sp) / 2 ∈ Icc (s₀ - r) (s₀ + r) :=
  hc.mem_Icc_of_mem_mid (Ioo_subset_Icc_self (hc.mem_mid_of_mem_window
    (Ioo_subset_Icc_self hc.centre_mem)))

/-- The plane of the flattened strand is not the wall. -/
theorem xa_ne_zero : -2 * d * ς ≠ 0 := by
  have := hc.d_pos.ne'
  rcases hc.sign with rfl | rfl <;> simpa

/-- The plane of the flattened strand is at the distance `2 d` from the wall. -/
theorem abs_xa : |-2 * d * ς| = 2 * d := by
  rcases hc.sign with rfl | rfl <;> simp [abs_of_pos hc.d_pos]

/-- **The flattened strand is flat.**  The flattening shear carries the middle half of the
strand into the plane `x = -2 d ς`. -/
theorem flat_eq {s : ℝ} (hs : s ∈ Icc (s₀ - r / 2) (s₀ + r / 2)) :
    flatProfile 1 ς d (fun y => X (σb y)) χY χZ !₂[X s, Y s, Z s] = -2 * d * ς := by
  have hs' := hc.mem_Icc_of_mem_mid hs
  rw [flatProfile_vec_of_abs_lt hc.sign hc.d_pos 1 _ χY χZ (hc.abs_x s hs'), hc.σ_y s hs',
    hc.bump_y.eq_one _ (Ioo_subset_Icc_self (hc.y_mem s hs)),
    hc.bump_z.eq_one _ (Ioo_subset_Icc_self (hc.z_mem s hs'))]
  ring

/-- **The flattened strand is beside the wall.** -/
theorem flat_neg {s : ℝ} (hs : s ∈ Icc (s₀ - r) (s₀ + r)) :
    ς * flatProfile 1 ς d (fun y => X (σb y)) χY χZ !₂[X s, Y s, Z s] < 0 := by
  by_cases hmid : s ∈ Ioo (s₀ - r / 2) (s₀ + r / 2)
  · exact flatProfile_neg_of_mem hc.sign hc.d_pos hc.abs_ξ hc.bump_y hc.bump_z hc.y_lt hc.y_lt'
      (hc.abs_x s hs) (hc.y_mem s (Ioo_subset_Icc_self hmid)) (hc.z_mem s hs)
  · exact flatProfile_neg_of_neg hc.sign hc.d_pos hc.abs_ξ hc.bump_y hc.bump_z zero_le_one
      (hc.abs_x s hs) (hc.side s hs hmid)

/-- Outside the middle half of the strand a needle does not move the flattened strand. -/
theorem needle_eq_of_notMem (κ ζ : ℝ → ℝ) {s : ℝ} (hs : s ∈ Icc (s₀ - r) (s₀ + r))
    (hmid : s ∉ Ioo (s₀ - r / 2) (s₀ + r / 2)) :
    needleProfile (-2 * d * ς) κ (fun y => χs (σb y)) ζ
        (xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X s, Y s, Z s]) =
      flatProfile 1 ς d (fun y => X (σb y)) χY χZ !₂[X s, Y s, Z s] := by
  have h0 : hill (κ (Y s)) * χs (σb (Y s)) * ζ (Z s) = 0 := by
    rw [hc.σ_y s hs, hc.bump_s.eq_zero s hmid]
    ring
  exact needleProfile_of_amplitude_eq_zero (-2 * d * ς) (κ := κ) (χ := fun y => χs (σb y))
    (ζ := ζ) (q := xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X s, Y s, Z s]) h0

/-- **A needle on the flattened strand.**  On the middle half of the strand, where the strand is
flat, a needle whose cut-offs are `1` on the support of its hill moves the strand to
`x = (1 - 2 hill) (-2 d ς)`. -/
theorem needle_eq {κ ζ K : ℝ → ℝ} (hK : ∀ s ∈ Icc (s₀ - r) (s₀ + r), κ (Y s) = K s)
    (hA : ∀ s ∈ Icc (s₀ - r / 2) (s₀ + r / 2), hill (K s) ≠ 0 → χs s = 1 ∧ ζ (Z s) = 1) {s : ℝ}
    (hs : s ∈ Icc (s₀ - r / 2) (s₀ + r / 2)) :
    needleProfile (-2 * d * ς) κ (fun y => χs (σb y)) ζ
        (xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X s, Y s, Z s]) =
      (1 - 2 * hill (K s)) * (-2 * d * ς) := by
  have hs' := hc.mem_Icc_of_mem_mid hs
  have h1 : needleProfile (-2 * d * ς) κ (fun y => χs (σb y)) ζ
      (xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X s, Y s, Z s]) =
      (1 - 2 * (hill (κ (Y s)) * χs (σb (Y s)) * ζ (Z s))) * (-2 * d * ς) :=
    needleProfile_plane hc.xa_ne_zero κ (fun y => χs (σb y)) ζ
      (q := xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X s, Y s, Z s])
      (hc.flat_eq hs)
  rw [h1, hK s hs', hc.σ_y s hs']
  by_cases h0 : hill (K s) = 0
  · rw [h0]
    ring
  · obtain ⟨e1, e2⟩ := hA s hs h0
    rw [e1, e2]
    ring

/-- **The zeros of a needle on the flattened strand are simple.**  Let the hill of a needle be
`hill ∘ K` along the strand, with `K` of nonzero derivative where `K² = 1/2`, and let its
cut-offs be `1` on the support of the hill.  Then the first coordinate of the strand pushed by
the flattening shear and the needle has only simple zeros. -/
theorem needle_deriv_ne_zero {κ ζ K : ℝ → ℝ} (hK : ∀ s ∈ Icc (s₀ - r) (s₀ + r), κ (Y s) = K s)
    (hA : ∀ s ∈ Icc (s₀ - r / 2) (s₀ + r / 2), hill (K s) ≠ 0 → χs s = 1 ∧ ζ (Z s) = 1)
    (hKd : ∀ s, DifferentiableAt ℝ K s)
    (hK' : ∀ s ∈ Icc (s₀ - r / 2) (s₀ + r / 2), K s * K s = 1 / 2 → deriv K s ≠ 0) {s : ℝ}
    (hs : s ∈ Icc (s₀ - r) (s₀ + r))
    (h0 : needleProfile (-2 * d * ς) κ (fun y => χs (σb y)) ζ
      (xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X s, Y s, Z s]) = 0) :
    deriv (fun t => needleProfile (-2 * d * ς) κ (fun y => χs (σb y)) ζ
      (xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X t, Y t, Z t])) s ≠ 0 := by
  by_cases hmid : s ∈ Ioo (s₀ - r / 2) (s₀ + r / 2)
  · have hs' := Ioo_subset_Icc_self hmid
    rw [hc.needle_eq hK hA hs'] at h0
    have hhalf : hill (K s) = 1 / 2 := by
      have := (mul_eq_zero.1 h0).resolve_right hc.xa_ne_zero
      linarith
    have hKs : K s * K s = 1 / 2 := hill_eq_half_iff.1 hhalf
    have hev : (fun t => needleProfile (-2 * d * ς) κ (fun y => χs (σb y)) ζ
        (xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X t, Y t, Z t])) =ᶠ[𝓝 s]
        fun t => (1 - 2 * hill (K t)) * (-2 * d * ς) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hmid) fun t ht =>
        hc.needle_eq hK hA (Ioo_subset_Icc_self ht)
    rw [hev.deriv_eq, (hasDerivAt_one_sub_two_hill (hKd s).hasDerivAt hKs _).deriv]
    have hKne : K s ≠ 0 := by
      intro h
      rw [h] at hKs
      norm_num at hKs
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hKne) (hK' s hs' hKs))
      hc.xa_ne_zero
  · rw [hc.needle_eq_of_notMem κ ζ hs hmid] at h0
    have := hc.flat_neg hs
    rw [h0, mul_zero] at this
    exact absurd this (lt_irrefl _)

/-- The heights, taken with their direction, increase along the strand. -/
theorem strictMonoOn_z : StrictMonoOn (fun s => εZ * Z s) (Icc (s₀ - r) (s₀ + r)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_const.mul hc.contDiff_z.continuous).continuousOn fun s hs => ?_
  rw [deriv_const_mul_field]
  exact hc.deriv_z s (interior_subset hs)

/-- Small needles exist. -/
theorem exists_isSmallNeedle :
    ∃ μ₁ > 0, ∀ μ : ℝ, 0 < μ → μ ≤ μ₁ → IsSmallNeedle Z sm sp sm' sp' εZ Z₁ Z₂ μ := by
  have hsc := hc.centre_mem
  have hscI := hc.centre_mem_Icc
  have hsm'I : sm' ∈ Icc (s₀ - r) (s₀ + r) :=
    hc.mem_Icc_of_mem_mid (Ioo_subset_Icc_self (hc.mem_mid_of_mem_window
      (left_mem_Icc.2 (by linarith [hc.sm'_lt, hc.sm_lt, hc.sp_lt]))))
  have hsp'I : sp' ∈ Icc (s₀ - r) (s₀ + r) :=
    hc.mem_Icc_of_mem_mid (Ioo_subset_Icc_self (hc.mem_mid_of_mem_window
      (right_mem_Icc.2 (by linarith [hc.sm'_lt, hc.sm_lt, hc.sp_lt]))))
  have h1 : 0 < εZ * (Z sp' - Z ((sm + sp) / 2)) := by
    have := hc.strictMonoOn_z hscI hsp'I hsc.2
    simp only at this
    linarith [mul_sub εZ (Z sp') (Z ((sm + sp) / 2))]
  have h2 : 0 < εZ * (Z ((sm + sp) / 2) - Z sm') := by
    have := hc.strictMonoOn_z hsm'I hscI hsc.1
    simp only at this
    linarith [mul_sub εZ (Z ((sm + sp) / 2)) (Z sm')]
  have hz := hc.z_mem _ hscI
  have h3 : 0 < Z ((sm + sp) / 2) - Z₁ := by linarith [hz.1, hc.z_lt]
  have h4 : 0 < Z₂ - Z ((sm + sp) / 2) := by linarith [hz.2, hc.z_lt']
  refine ⟨min (min (2 * (εZ * (Z sp' - Z ((sm + sp) / 2))))
    (2 * (εZ * (Z ((sm + sp) / 2) - Z sm'))))
    (min ((Z ((sm + sp) / 2) - Z₁) / 3) ((Z₂ - Z ((sm + sp) / 2)) / 3)),
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)),
    fun μ hμ hle => ⟨hμ, ?_, ?_, ?_, ?_⟩⟩
  · exact hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  · exact hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  · have := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  · have := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith

/-- The hill of the needles along the strand. -/
theorem kappa_eq (μ t : ℝ) {s : ℝ} (hs : s ∈ Icc (s₀ - r) (s₀ + r)) :
    (1 - t) * (2 * (h (Y s) - h (Y ((sm + sp) / 2))) / μ) + t * (εZ * ℓ (σb (Y s)) / √2) =
      hillParam Z ℓ ((sm + sp) / 2) εZ μ t s := by
  rw [hc.h_y s hs, hc.h_y _ hc.centre_mem_Icc, hc.σ_y s hs, hillParam]

/-- **The hills of the needles live over the window of parameters.** -/
theorem mem_Ioo_of_hill_ne_zero {μ t : ℝ} (hμ : IsSmallNeedle Z sm sp sm' sp' εZ Z₁ Z₂ μ)
    (ht : t ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (s₀ - r) (s₀ + r))
    (hne : hill (hillParam Z ℓ ((sm + sp) / 2) εZ μ t s) ≠ 0) : s ∈ Ioo sm' sp' := by
  obtain ⟨hμ0, hμ1, hμ2, -, -⟩ := hμ
  have hεε : εZ * εZ = 1 := by rcases hc.sign_z with rfl | rfl <;> norm_num
  have hsqrt : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hsqrt2 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hscI := hc.centre_mem_Icc
  have hsm'I : sm' ∈ Icc (s₀ - r) (s₀ + r) :=
    hc.mem_Icc_of_mem_mid (Ioo_subset_Icc_self (hc.mem_mid_of_mem_window
      (left_mem_Icc.2 (by linarith [hc.sm'_lt, hc.sm_lt, hc.sp_lt]))))
  have hsp'I : sp' ∈ Icc (s₀ - r) (s₀ + r) :=
    hc.mem_Icc_of_mem_mid (Ioo_subset_Icc_self (hc.mem_mid_of_mem_window
      (right_mem_Icc.2 (by linarith [hc.sm'_lt, hc.sm_lt, hc.sp_lt]))))
  have habs : |hillParam Z ℓ ((sm + sp) / 2) εZ μ t s| < 1 := by
    by_contra hcon
    exact hne (hill_of_one_le_abs (not_lt.1 hcon))
  have hεabs : |εZ * hillParam Z ℓ ((sm + sp) / 2) εZ μ t s| < 1 := by
    rw [abs_mul]
    rcases hc.sign_z with rfl | rfl <;> simpa using habs
  have hexp : εZ * hillParam Z ℓ ((sm + sp) / 2) εZ μ t s =
      (1 - t) * (2 * (εZ * Z s - εZ * Z ((sm + sp) / 2)) / μ) + t * (ℓ s / √2) := by
    rw [hillParam]
    have : εZ * (t * (εZ * ℓ s / √2)) = t * ((εZ * εZ) * ℓ s / √2) := by ring
    rw [mul_add, this, hεε]
    ring
  rw [hexp] at hεabs
  have ht0 : 0 ≤ 1 - t := by linarith [ht.2]
  constructor
  · by_contra hcon
    rw [not_lt] at hcon
    -- the parameter is before the window: both terms are at most `-1`
    have e1 : εZ * Z s ≤ εZ * Z sm' := hc.strictMonoOn_z.monotoneOn hs hsm'I hcon
    have e2 : 2 * (εZ * Z s - εZ * Z ((sm + sp) / 2)) / μ ≤ -1 := by
      rw [div_le_iff₀ hμ0]
      linarith [mul_sub εZ (Z ((sm + sp) / 2)) (Z sm')]
    have e3 : ℓ s ≤ -2 := by
      rw [← hc.ℓ_sm']
      exact (strictMono_of_deriv_pos hc.deriv_ℓ).monotone hcon
    have e4 : ℓ s / √2 ≤ -1 := by
      rw [div_le_iff₀ hsqrt]
      linarith
    have := (abs_lt.1 hεabs).1
    nlinarith [mul_le_mul_of_nonneg_left e2 ht0, mul_le_mul_of_nonneg_left e4 ht.1]
  · by_contra hcon
    rw [not_lt] at hcon
    have e1 : εZ * Z sp' ≤ εZ * Z s := hc.strictMonoOn_z.monotoneOn hsp'I hs hcon
    have e2 : 1 ≤ 2 * (εZ * Z s - εZ * Z ((sm + sp) / 2)) / μ := by
      rw [le_div_iff₀ hμ0]
      linarith [mul_sub εZ (Z sp') (Z ((sm + sp) / 2))]
    have e3 : 2 ≤ ℓ s := by
      rw [← hc.ℓ_sp']
      exact (strictMono_of_deriv_pos hc.deriv_ℓ).monotone hcon
    have e4 : 1 ≤ ℓ s / √2 := by
      rw [le_div_iff₀ hsqrt]
      linarith
    have := (abs_lt.1 hεabs).2
    nlinarith [mul_le_mul_of_nonneg_left e2 ht0, mul_le_mul_of_nonneg_left e4 ht.1]

/-- The derivative of the parameter of the hill. -/
theorem hasDerivAt_hillParam (μ t s : ℝ) :
    HasDerivAt (hillParam Z ℓ ((sm + sp) / 2) εZ μ t)
      ((1 - t) * (2 * deriv Z s / μ) + t * (εZ * deriv ℓ s / √2)) s := by
  have hZ : HasDerivAt Z (deriv Z s) s :=
    (hc.contDiff_z.differentiable (by simp)).differentiableAt.hasDerivAt
  have hℓ : HasDerivAt ℓ (deriv ℓ s) s :=
    (hc.contDiff_ℓ.differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun s => 2 * (Z s - Z ((sm + sp) / 2)) / μ) (2 * deriv Z s / μ) s :=
    ((hZ.sub_const _).const_mul 2).div_const μ
  have h2 : HasDerivAt (fun s => εZ * ℓ s / √2) (εZ * deriv ℓ s / √2) s :=
    (hℓ.const_mul εZ).div_const _
  exact (h1.const_mul (1 - t)).add (h2.const_mul t)

/-- **The parameter of the hill is monotone along the strand.** -/
theorem deriv_hillParam_pos {μ t : ℝ} (hμ : 0 < μ) (ht : t ∈ Icc (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (s₀ - r) (s₀ + r)) :
    0 < εZ * deriv (hillParam Z ℓ ((sm + sp) / 2) εZ μ t) s := by
  have hεε : εZ * εZ = 1 := by rcases hc.sign_z with rfl | rfl <;> norm_num
  have hsqrt : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  rw [(hc.hasDerivAt_hillParam μ t s).deriv]
  have hexp : εZ * ((1 - t) * (2 * deriv Z s / μ) + t * (εZ * deriv ℓ s / √2)) =
      (1 - t) * (2 * (εZ * deriv Z s) / μ) + t * (deriv ℓ s / √2) := by
    have : εZ * (t * (εZ * deriv ℓ s / √2)) = t * ((εZ * εZ) * deriv ℓ s / √2) := by ring
    rw [mul_add, this, hεε]
    ring
  rw [hexp]
  have ha : 0 < 2 * (εZ * deriv Z s) / μ := div_pos (mul_pos two_pos (hc.deriv_z s hs)) hμ
  have hb : 0 < deriv ℓ s / √2 := div_pos (hc.deriv_ℓ s) hsqrt
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
    simpa using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) ha.le) (mul_pos h hb)

/-- The cut-off of the heights of a small needle vanishes outside the interval of the box. -/
theorem heightCut_eq_zero {μ : ℝ} (hμ : IsSmallNeedle Z sm sp sm' sp' εZ Z₁ Z₂ μ) {z : ℝ}
    (hz : z ∉ Icc Z₁ Z₂) : heightCut ((z - h (Y ((sm + sp) / 2))) / μ) = 0 := by
  obtain ⟨hμ0, -, -, hμ3, hμ4⟩ := hμ
  rw [hc.h_y _ hc.centre_mem_Icc]
  refine heightCut_of_three_le_abs ?_
  rw [abs_div, abs_of_pos hμ0, le_div_iff₀ hμ0]
  rcases lt_or_ge z Z₁ with h1 | h1
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · have h2 : Z₂ < z := not_le.1 fun h2 => hz ⟨h1, h2⟩
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- **The first stage of the needles.**  For a small needle centred at the middle of the two
wall points, with the cut-off of the heights at any stage between the cut-off of the thin
needle and the bump of the heights, the first coordinate of the strand pushed by the flattening
shear and the needle has only simple zeros. -/
theorem deriv_ne_zero_of_heightCut {μ : ℝ} (hμ : IsSmallNeedle Z sm sp sm' sp' εZ Z₁ Z₂ μ)
    (t : ℝ) {s : ℝ} (hs : s ∈ Icc (s₀ - r) (s₀ + r))
    (h0 : needleProfile (-2 * d * ς) (fun y => 2 * (h y - h (Y ((sm + sp) / 2))) / μ)
      (fun y => χs (σb y))
      (fun z => (1 - t) * heightCut ((z - h (Y ((sm + sp) / 2))) / μ) + t * χZ z)
      (xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X s, Y s, Z s]) = 0) :
    deriv (fun s' => needleProfile (-2 * d * ς)
      (fun y => 2 * (h y - h (Y ((sm + sp) / 2))) / μ) (fun y => χs (σb y))
      (fun z => (1 - t) * heightCut ((z - h (Y ((sm + sp) / 2))) / μ) + t * χZ z)
      (xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X s', Y s', Z s'])) s ≠ 0 := by
  have hμ0 := hμ.1
  have hK : ∀ s ∈ Icc (s₀ - r) (s₀ + r), 2 * (h (Y s) - h (Y ((sm + sp) / 2))) / μ =
      2 * (Z s - Z ((sm + sp) / 2)) / μ := fun s hs => by
    rw [hc.h_y s hs, hc.h_y _ hc.centre_mem_Icc]
  have hparam : ∀ s, hillParam Z ℓ ((sm + sp) / 2) εZ μ 0 s =
      2 * (Z s - Z ((sm + sp) / 2)) / μ := fun s => by simp [hillParam]
  have hKd : ∀ s, HasDerivAt (fun s => 2 * (Z s - Z ((sm + sp) / 2)) / μ)
      (2 * deriv Z s / μ) s := fun s =>
    (((hc.contDiff_z.differentiable (by simp)).differentiableAt.hasDerivAt.sub_const _).const_mul
      2).div_const μ
  refine hc.needle_deriv_ne_zero (K := fun s => 2 * (Z s - Z ((sm + sp) / 2)) / μ) hK
    (fun s hs hne => ?_) (fun s => (hKd s).differentiableAt) (fun s hs _ => ?_) hs h0
  · have hs' := hc.mem_Icc_of_mem_mid hs
    have hwin := hc.mem_Ioo_of_hill_ne_zero hμ (t := 0) ⟨le_rfl, zero_le_one⟩ hs'
      (by rw [hparam]; exact hne)
    refine ⟨hc.bump_s.eq_one s (Ioo_subset_Icc_self hwin), ?_⟩
    have habs : |2 * (Z s - Z ((sm + sp) / 2)) / μ| < 1 := by
      by_contra hcon
      exact hne (hill_of_one_le_abs (not_lt.1 hcon))
    have h1 : heightCut ((Z s - h (Y ((sm + sp) / 2))) / μ) = 1 := by
      rw [hc.h_y _ hc.centre_mem_Icc]
      refine heightCut_of_abs_le_one ?_
      have : 2 * (Z s - Z ((sm + sp) / 2)) / μ = 2 * ((Z s - Z ((sm + sp) / 2)) / μ) := by ring
      rw [this, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at habs
      linarith [abs_nonneg ((Z s - Z ((sm + sp) / 2)) / μ)]
    rw [h1, hc.bump_z.eq_one _ (Ioo_subset_Icc_self (hc.z_mem s hs'))]
    ring
  · rw [(hKd s).deriv]
    have := hc.deriv_z s (hc.mem_Icc_of_mem_mid hs)
    have hZ' : deriv Z s ≠ 0 := fun h => by
      rw [h, mul_zero] at this
      exact lt_irrefl _ this
    exact div_ne_zero (mul_ne_zero two_ne_zero hZ') hμ0.ne'

/-- **The second stage of the needles.**  For a small needle centred at the middle of the two
wall points, with the parameter of the hill at any stage between the thin needle and the needle
through the two wall points, the first coordinate of the strand pushed by the flattening shear
and the needle has only simple zeros. -/
theorem deriv_ne_zero_of_hillParam {μ t : ℝ} (hμ : IsSmallNeedle Z sm sp sm' sp' εZ Z₁ Z₂ μ)
    (ht : t ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (s₀ - r) (s₀ + r))
    (h0 : needleProfile (-2 * d * ς)
      (fun y => (1 - t) * (2 * (h y - h (Y ((sm + sp) / 2))) / μ) + t * (εZ * ℓ (σb y) / √2))
      (fun y => χs (σb y)) χZ
      (xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X s, Y s, Z s]) = 0) :
    deriv (fun s' => needleProfile (-2 * d * ς)
      (fun y => (1 - t) * (2 * (h y - h (Y ((sm + sp) / 2))) / μ) + t * (εZ * ℓ (σb y) / √2))
      (fun y => χs (σb y)) χZ
      (xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X s', Y s', Z s'])) s ≠ 0 := by
  refine hc.needle_deriv_ne_zero (K := hillParam Z ℓ ((sm + sp) / 2) εZ μ t)
    (fun s hs => hc.kappa_eq μ t hs) (fun s hs hne => ?_)
    (fun s => (hc.hasDerivAt_hillParam μ t s).differentiableAt) (fun s hs _ h => ?_) hs h0
  · have hs' := hc.mem_Icc_of_mem_mid hs
    have hwin := hc.mem_Ioo_of_hill_ne_zero hμ ht hs' hne
    exact ⟨hc.bump_s.eq_one s (Ioo_subset_Icc_self hwin),
      hc.bump_z.eq_one _ (Ioo_subset_Icc_self (hc.z_mem s hs'))⟩
  · have := hc.deriv_hillParam_pos hμ.1 ht (hc.mem_Icc_of_mem_mid hs)
    rw [h, mul_zero] at this
    exact lt_irrefl _ this

/-- **The last stage of the needles.**  The convex combinations of the first coordinate of the
strand pushed by the flattening shear and the needle through the two wall points, and of the
first coordinate of the strand itself, have only simple zeros: the two functions have the same
signs and the same two simple zeros. -/
theorem deriv_ne_zero_of_convex {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (s₀ - r) (s₀ + r))
    (h0 : (1 - t) * needleProfile (-2 * d * ς) (fun y => εZ * ℓ (σb y) / √2)
      (fun y => χs (σb y)) χZ
      (xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X s, Y s, Z s]) + t * X s = 0) :
    deriv (fun s' => (1 - t) * needleProfile (-2 * d * ς) (fun y => εZ * ℓ (σb y) / √2)
      (fun y => χs (σb y)) χZ
      (xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X s', Y s', Z s']) + t * X s')
      s ≠ 0 := by
  have hςς : ς * ς = 1 := by rcases hc.sign with rfl | rfl <;> norm_num
  have hεε : εZ * εZ = 1 := by rcases hc.sign_z with rfl | rfl <;> norm_num
  have hsqrt : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hsqrt2 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hℓmono : StrictMono ℓ := strictMono_of_deriv_pos hc.deriv_ℓ
  have hd := hc.d_pos
  -- the needle through the two wall points along the strand
  have hK : ∀ s ∈ Icc (s₀ - r) (s₀ + r), εZ * ℓ (σb (Y s)) / √2 = εZ * ℓ s / √2 :=
    fun s hs => by rw [hc.σ_y s hs]
  have hKK : ∀ s, (εZ * ℓ s / √2) * (εZ * ℓ s / √2) = ℓ s * ℓ s / 2 := fun s => by
    have : (εZ * ℓ s / √2) * (εZ * ℓ s / √2) = (εZ * εZ) * (ℓ s * ℓ s) / (√2 * √2) := by
      field_simp
    rw [this, hεε, hsq, one_mul]
  have hA : ∀ s ∈ Icc (s₀ - r / 2) (s₀ + r / 2), hill (εZ * ℓ s / √2) ≠ 0 →
      χs s = 1 ∧ χZ (Z s) = 1 := by
    intro s hs hne
    have habs : |εZ * ℓ s / √2| < 1 := by
      by_contra hcon
      exact hne (hill_of_one_le_abs (not_lt.1 hcon))
    have hℓs : |ℓ s| < 2 := by
      rw [abs_div, abs_mul, abs_of_pos hsqrt, div_lt_one hsqrt] at habs
      have : |εZ| = 1 := by rcases hc.sign_z with rfl | rfl <;> simp
      rw [this, one_mul] at habs
      linarith
    rw [abs_lt] at hℓs
    have h1 : sm' < s := hℓmono.lt_iff_lt.1 (by rw [hc.ℓ_sm']; exact hℓs.1)
    have h2 : s < sp' := hℓmono.lt_iff_lt.1 (by rw [hc.ℓ_sp']; exact hℓs.2)
    exact ⟨hc.bump_s.eq_one s ⟨h1.le, h2.le⟩,
      hc.bump_z.eq_one _ (Ioo_subset_Icc_self (hc.z_mem s (hc.mem_Icc_of_mem_mid hs)))⟩
  have hmidm : sm ∈ Ioo (s₀ - r / 2) (s₀ + r / 2) :=
    hc.mem_mid_of_mem_window ⟨hc.sm'_lt.le, by linarith [hc.sm_lt, hc.sp_lt]⟩
  have hmidp : sp ∈ Ioo (s₀ - r / 2) (s₀ + r / 2) :=
    hc.mem_mid_of_mem_window ⟨by linarith [hc.sm_lt, hc.sm'_lt], hc.sp_lt.le⟩
  -- the derivative at a wall point
  have hder : ∀ p ∈ Ioo (s₀ - r / 2) (s₀ + r / 2), ℓ p * ℓ p = 1 →
      HasDerivAt (fun s' => needleProfile (-2 * d * ς) (fun y => εZ * ℓ (σb y) / √2)
        (fun y => χs (σb y)) χZ
        (xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X s', Y s', Z s']))
        (8 * (εZ * ℓ p / √2) * (εZ * deriv ℓ p / √2) * (-2 * d * ς)) p := by
    intro p hp hℓp
    have hev : (fun s' => needleProfile (-2 * d * ς) (fun y => εZ * ℓ (σb y) / √2)
        (fun y => χs (σb y)) χZ
        (xShear (flatProfile 1 ς d (fun y => X (σb y)) χY χZ) !₂[X s', Y s', Z s'])) =ᶠ[𝓝 p]
        fun s' => (1 - 2 * hill (εZ * ℓ s' / √2)) * (-2 * d * ς) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hp) fun s' hs' =>
        hc.needle_eq (K := fun s => εZ * ℓ s / √2) hK hA (Ioo_subset_Icc_self hs')
    have hk : HasDerivAt (fun s => εZ * ℓ s / √2) (εZ * deriv ℓ p / √2) p :=
      (((hc.contDiff_ℓ.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul
        εZ).div_const _
    have hhalf : (εZ * ℓ p / √2) * (εZ * ℓ p / √2) = 1 / 2 := by rw [hKK, hℓp]
    exact (hasDerivAt_one_sub_two_hill hk hhalf _).congr_of_eventuallyEq hev
  have hval : ∀ p L : ℝ, ς * (8 * (εZ * ℓ p / √2) * (εZ * L / √2) * (-2 * d * ς)) =
      -(8 * d * (ℓ p * L)) := fun p L => by
    have : ς * (8 * (εZ * ℓ p / √2) * (εZ * L / √2) * (-2 * d * ς)) =
        -((ς * ς) * (εZ * εZ) * (16 * d * (ℓ p * L)) / (√2 * √2)) := by
      field_simp
      ring
    rw [this, hςς, hεε, hsq]
    ring
  have hdm := hder sm hmidm (by rw [hc.ℓ_sm]; norm_num)
  have hdp := hder sp hmidp (by rw [hc.ℓ_sp]; norm_num)
  refine deriv_ne_zero_of_convex_of_signs' hc.sign ht (fun s hs => ?_) hc.pos_iff
    ⟨hdm.differentiableAt, hdp.differentiableAt⟩
    ⟨(hc.contDiff_x.differentiable (by simp)).differentiableAt,
      (hc.contDiff_x.differentiable (by simp)).differentiableAt⟩ ?_ hc.deriv_sm ?_ hc.deriv_sp
    hs h0
  · by_cases hmid : s ∈ Ioo (s₀ - r / 2) (s₀ + r / 2)
    · rw [hc.needle_eq (K := fun s => εZ * ℓ s / √2) hK hA (Ioo_subset_Icc_self hmid)]
      have hexp : ς * ((1 - 2 * hill (εZ * ℓ s / √2)) * (-2 * d * ς)) =
          (ς * ς) * (2 * d * (2 * hill (εZ * ℓ s / √2) - 1)) := by ring
      rw [hexp, hςς, one_mul]
      constructor
      · constructor
        · intro hpos
          have h1 : 1 / 2 < hill (εZ * ℓ s / √2) := by
            by_contra hcon
            nlinarith [not_lt.1 hcon]
          have h2 := half_lt_hill_iff.1 h1
          rw [hKK] at h2
          have h3 : ℓ s * ℓ s < 1 := by linarith
          have h4 : -1 < ℓ s := by nlinarith
          have h5 : ℓ s < 1 := by nlinarith
          exact ⟨hℓmono.lt_iff_lt.1 (by rw [hc.ℓ_sm]; exact h4),
            hℓmono.lt_iff_lt.1 (by rw [hc.ℓ_sp]; exact h5)⟩
        · intro hmem
          have h4 : -1 < ℓ s := by rw [← hc.ℓ_sm]; exact hℓmono hmem.1
          have h5 : ℓ s < 1 := by rw [← hc.ℓ_sp]; exact hℓmono hmem.2
          have h3 : ℓ s * ℓ s < 1 := by nlinarith
          have h1 : 1 / 2 < hill (εZ * ℓ s / √2) := half_lt_hill_iff.2 (by rw [hKK]; linarith)
          nlinarith
      · intro hzero
        have h1 : hill (εZ * ℓ s / √2) = 1 / 2 := by
          have := (mul_eq_zero.1 hzero).resolve_right hc.xa_ne_zero
          linarith
        have h2 := hill_eq_half_iff.1 h1
        rw [hKK] at h2
        have h3 : ℓ s * ℓ s = 1 := by linarith
        rcases mul_self_eq_one_iff.1 h3 with h | h
        · exact Or.inr (hℓmono.injective (by rw [h, hc.ℓ_sp]))
        · exact Or.inl (hℓmono.injective (by rw [h, hc.ℓ_sm]))
    · rw [hc.needle_eq_of_notMem _ _ hs hmid]
      have hneg := hc.flat_neg hs
      refine ⟨⟨fun hpos => absurd hpos (not_lt.2 hneg.le), fun hmem => ?_⟩, fun hzero => ?_⟩
      · exact absurd ⟨by linarith [hmidm.1, hmem.1], by linarith [hmidp.2, hmem.2]⟩ hmid
      · rw [hzero, mul_zero] at hneg
        exact absurd hneg (lt_irrefl _)
  · rw [hdm.deriv, hval, hc.ℓ_sm]
    nlinarith [hc.deriv_ℓ sm]
  · rw [hdp.deriv, hval, hc.ℓ_sp]
    nlinarith [hc.deriv_ℓ sp]

end IsCupStrand

end Skein.KRel
