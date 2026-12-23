/-
A polyhedral solid torus round a coordinate circle of a torus, inside its collar.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.LowDimensionalTopology.Tower.Drilled
import Canon.Lemmas.LowDimensionalTopology.Tower.SuperlevelPolyhedron
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusLift

/-!
# Drilling a coordinate circle in a collar

A piece of space has a collar `c` of its frontier, a torus with flat coordinates `χ`.  In the
collar the points of height and second coordinate within a quarter of one half form a solid torus
round the circle `χ (u + i / 2)` at height one half.  The greater of the two distances, continued
by one half off the collar, is a function with boundedly many pieces, so what the open solid torus
leaves of the piece is a polyhedron of bounded size.

## Main results

* `LowDimensionalTopology.Tower.exists_collarDrill`
-/

open Set Metric Topology Complex

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The greater absolute coordinate. -/
def squareNorm (w : ℂ) : ℝ := max |w.re| |w.im|

/-- The radial map that carries the round norm to the square norm. -/
def roundToSquare (w : ℂ) : ℂ := (‖w‖ / squareNorm w) • w

/-- The line pressed into the interval from minus one half to one half, taking one to a quarter. -/
def squash (r : ℝ) : ℝ := r / (2 * (1 + |r|))

/-- The plane pressed onto the open square of side one, the unit disc onto that of side one half. -/
def toSquare (w : ℂ) : ℂ := squash (roundToSquare w).re + squash (roundToSquare w).im * I

theorem squareNorm_nonneg (w : ℂ) : 0 ≤ squareNorm w := le_max_of_le_left (abs_nonneg _)

theorem squareNorm_smul {a : ℝ} (ha : 0 ≤ a) (w : ℂ) : squareNorm (a • w) = a * squareNorm w := by
  simp [squareNorm, abs_mul, abs_of_nonneg ha, mul_max_of_nonneg _ _ ha]

theorem squareNorm_eq_zero {w : ℂ} : squareNorm w = 0 ↔ w = 0 := by
  refine ⟨fun h => Complex.ext ?_ ?_, fun h => by simp [squareNorm, h]⟩
  · exact abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans h.le) (abs_nonneg _))
  · exact abs_eq_zero.1 (le_antisymm ((le_max_right _ _).trans h.le) (abs_nonneg _))

theorem norm_le_two_mul_squareNorm (w : ℂ) : ‖w‖ ≤ 2 * squareNorm w := by
  have h := Complex.norm_le_abs_re_add_abs_im w
  have := le_max_left |w.re| |w.im|
  have := le_max_right |w.re| |w.im|
  unfold squareNorm
  linarith

theorem squareNorm_roundToSquare (w : ℂ) : squareNorm (roundToSquare w) = ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [roundToSquare, squareNorm]
  rw [roundToSquare, squareNorm_smul (div_nonneg (norm_nonneg _) (squareNorm_nonneg _)),
    div_mul_cancel₀ _ (squareNorm_eq_zero.not.2 hw)]

theorem continuous_squareNorm : Continuous squareNorm :=
  (Complex.continuous_re.abs).max Complex.continuous_im.abs

theorem continuous_roundToSquare : Continuous roundToSquare := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : roundToSquare 0 = 0 := by simp [roundToSquare]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun w => 2 * ‖w‖) (fun w => ?_)
      (by simpa using ((continuous_norm (E := ℂ)).const_mul (2 : ℝ)).tendsto 0)
    exact (norm_le_two_mul_squareNorm _).trans_eq (by rw [squareNorm_roundToSquare])
  · exact (continuous_norm.continuousAt.div continuous_squareNorm.continuousAt
      (squareNorm_eq_zero.not.2 hw)).smul continuousAt_id

theorem roundToSquare_injective : Function.Injective roundToSquare := by
  intro v w h
  have hn : ‖v‖ = ‖w‖ := by rw [← squareNorm_roundToSquare v, h, squareNorm_roundToSquare]
  rcases eq_or_ne v 0 with rfl | hv
  · rw [norm_zero, eq_comm, norm_eq_zero] at hn
    exact hn.symm
  have hw : w ≠ 0 := fun e => hv (norm_eq_zero.1 (by rw [hn, e, norm_zero]))
  unfold roundToSquare at h
  have ha : 0 < ‖v‖ / squareNorm v :=
    div_pos (norm_pos_iff.2 hv) ((squareNorm_nonneg v).lt_of_ne' (squareNorm_eq_zero.not.2 hv))
  have hb : 0 < ‖w‖ / squareNorm w :=
    div_pos (norm_pos_iff.2 hw) ((squareNorm_nonneg w).lt_of_ne' (squareNorm_eq_zero.not.2 hw))
  have hab : ‖v‖ / squareNorm v = ‖w‖ / squareNorm w := by
    have := congrArg norm h
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, ← hn] at this
    rw [← hn]
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hv) this
  rw [← hab] at h
  exact smul_right_injective ℂ ha.ne' h

theorem roundToSquare_surjective : Function.Surjective roundToSquare := by
  intro v
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨0, by simp [roundToSquare]⟩
  have hn := norm_pos_iff.2 hv
  have hs := (squareNorm_nonneg v).lt_of_ne' (squareNorm_eq_zero.not.2 hv)
  refine ⟨(squareNorm v / ‖v‖) • v, ?_⟩
  rw [roundToSquare, squareNorm_smul (by positivity), norm_smul,
    Real.norm_of_nonneg (by positivity), smul_smul]
  rw [show squareNorm v / ‖v‖ * ‖v‖ / (squareNorm v / ‖v‖ * squareNorm v) *
    (squareNorm v / ‖v‖) = 1 by field_simp, one_smul]

theorem abs_squash (r : ℝ) : |squash r| = |r| / (2 * (1 + |r|)) := by
  rw [squash, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 + |r|))]

theorem abs_squash_lt (r : ℝ) : |squash r| < 1 / 2 := by
  rw [abs_squash, div_lt_iff₀ (by positivity)]
  linarith

theorem abs_squash_lt_quarter {r : ℝ} : |squash r| < 1 / 4 ↔ |r| < 1 := by
  rw [abs_squash, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem continuous_squash : Continuous squash :=
  continuous_id.div (by fun_prop) fun r => (by positivity : (0 : ℝ) < 2 * (1 + |r|)).ne'

/-- The inverse of the pressing. -/
theorem squash_inverse (r : ℝ) : 2 * squash r / (1 - 2 * |squash r|) = r := by
  have h : (0 : ℝ) < 1 + |r| := by positivity
  rw [abs_squash]
  unfold squash
  field_simp
  ring

theorem exists_squash_eq {u : ℝ} (hu : |u| < 1 / 2) : ∃ r, squash r = u := by
  refine ⟨2 * u / (1 - 2 * |u|), ?_⟩
  have h : (0 : ℝ) < 1 - 2 * |u| := by linarith
  rw [squash, abs_div, abs_mul, abs_two, abs_of_pos h]
  field_simp
  ring

theorem continuous_toSquare : Continuous toSquare :=
  ((continuous_ofReal.comp (continuous_squash.comp
    (Complex.continuous_re.comp continuous_roundToSquare)))).add
  ((continuous_ofReal.comp (continuous_squash.comp
    (Complex.continuous_im.comp continuous_roundToSquare))).mul continuous_const)

theorem toSquare_re (w : ℂ) : (toSquare w).re = squash (roundToSquare w).re := by simp [toSquare]

theorem toSquare_im (w : ℂ) : (toSquare w).im = squash (roundToSquare w).im := by simp [toSquare]

theorem toSquare_injective : Function.Injective toSquare := fun v w h =>
  roundToSquare_injective (Complex.ext
    ((squash_inverse _).symm.trans (by rw [← toSquare_re, h, toSquare_re, squash_inverse]))
    ((squash_inverse _).symm.trans (by rw [← toSquare_im, h, toSquare_im, squash_inverse])))

theorem squareNorm_toSquare_lt (w : ℂ) : squareNorm (toSquare w) < 1 / 2 := by
  rw [squareNorm, toSquare_re, toSquare_im]
  exact max_lt (abs_squash_lt _) (abs_squash_lt _)

/-- The unit disc goes onto the open square of side one half. -/
theorem squareNorm_toSquare_lt_quarter {w : ℂ} :
    squareNorm (toSquare w) < 1 / 4 ↔ ‖w‖ < 1 := by
  rw [squareNorm, toSquare_re, toSquare_im, max_lt_iff, abs_squash_lt_quarter,
    abs_squash_lt_quarter, ← max_lt_iff]
  exact iff_of_eq (congrArg (· < 1) (squareNorm_roundToSquare w))

theorem exists_toSquare_eq {u : ℂ} (hu : squareNorm u < 1 / 2) : ∃ w, toSquare w = u := by
  obtain ⟨a, ha⟩ := exists_squash_eq ((le_max_left _ _).trans_lt hu)
  obtain ⟨b, hb⟩ := exists_squash_eq ((le_max_right _ _).trans_lt hu)
  obtain ⟨w, hw⟩ := roundToSquare_surjective (a + b * I)
  exact ⟨w, Complex.ext (by simp [toSquare_re, hw, ha]) (by simp [toSquare_im, hw, hb])⟩

/-- **Drilling in a collar.**  The solid torus lies in the interior, with core the circle of second
coordinate one half at height one half, and what it leaves is a polyhedron. -/
theorem exists_collarDrill {t K N : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ}
    {χ : ℂ → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hX : IsPolyhedronWith t X) (hc : ContinuousOn c (frontier X ×ˢ Icc (0 : ℝ) 1))
    (hmaps : MapsTo c (frontier X ×ˢ Icc (0 : ℝ) 1) X)
    (hinv : InvOn ci c (frontier X ×ˢ Icc (0 : ℝ) 1) (c '' (frontier X ×ˢ Icc (0 : ℝ) 1)))
    (hci : ContinuousOn ci (c '' (frontier X ×ˢ Icc (0 : ℝ) 1)))
    (hc0 : ∀ x ∈ frontier X, c (x, 0) = x)
    (hnhd : ∀ x ∈ frontier X, c '' (frontier X ×ˢ Ico (0 : ℝ) 1) ∈ 𝓝[X] x)
    (hcip : HasPiecesOn K ci (c '' (frontier X ×ˢ Icc (0 : ℝ) 1)))
    (hχ : IsTorusChart N (frontier X) χ d) :
    ∃ τ : SolidTori 1, closure τ.openSet ⊆ interior X ∧
      IsPolyhedronWith ((128 * t + 2 * (4 * (K * (N + 1)) + 1) ^ 2 + 2) ^ 12 * 200 ^ 12)
        (X \ τ.openSet) ∧
      τ.openSet = (fun p : ℂ × ℝ => c (χ p.1, p.2)) ''
        {p | |Int.fract p.1.im - 1 / 2| < 1 / 4 ∧ |p.2 - 1 / 2| < 1 / 4} ∧
      ∀ u : ℝ, τ.map 0 (Circle.exp u, 0) =
        c (χ ((u / (2 * Real.pi) : ℝ) + (1 / 2 : ℝ) * I), 1 / 2) := by
  classical
  set C := c '' (frontier X ×ˢ Icc (0 : ℝ) 1) with hCdef
  have hXc : IsClosed X := hX.isClosed
  have hfX : frontier X ⊆ X := hXc.frontier_subset
  have hCc : IsCompact C := ((hX.isCompact.of_isClosed_subset isClosed_frontier hfX).prod
    isCompact_Icc).image_of_continuousOn hc
  have hχmem : ∀ z, χ z ∈ frontier X := fun z => hχ.range_eq ▸ mem_range_self z
  have hp : ∀ (z : ℂ) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → (χ z, s) ∈ frontier X ×ˢ Icc (0 : ℝ) 1 :=
    fun z s hs => ⟨hχmem z, hs⟩
  -- the open collar is open
  let q : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => c (χ p.1, p.2)
  have hqc : ContinuousOn q (univ ×ˢ Icc 0 1) :=
    hc.comp ((hχ.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp' => hp p.1 p.2 hp'.2
  have hqopen : ∀ U : Set (ℂ × ℝ), IsOpen U → U ⊆ univ ×ˢ Ioo 0 1 → IsOpen (q '' U) := by
    intro U hU hsub
    have hcover : q '' U = ⋃ p : ℂ × ℝ, q '' (U ∩ ball p (1 / 2)) := by
      rw [← image_iUnion, ← inter_iUnion]
      congr 1
      exact (inter_eq_left.2 fun x _ => mem_iUnion.2 ⟨x, mem_ball_self (by norm_num)⟩).symm
    rw [hcover]
    refine isOpen_iUnion fun p => Brouwer.isOpen_image_of_injOn_of_finrank_eq
      (by simp [Module.finrank_prod, Complex.finrank_real_complex]) (hU.inter isOpen_ball)
      (hqc.mono fun x hx => ⟨mem_univ _, Ioo_subset_Icc_self (hsub hx.1).2⟩) ?_
    intro x hx y hy hxy
    have hx' := Ioo_subset_Icc_self (hsub hx.1).2
    have hy' := Ioo_subset_Icc_self (hsub hy.1).2
    have he := (hinv.1 (hp x.1 _ hx')).symm.trans ((congrArg ci hxy).trans (hinv.1 (hp y.1 _ hy')))
    simp only [Prod.mk.injEq] at he
    obtain ⟨a, b, hab⟩ := (hχ.eq_iff _ _).1 he.1
    have h1 : dist x.1 y.1 < 1 := by
      have := (max_lt_iff.1 ((Prod.dist_eq (x := x) (y := p)) ▸ mem_ball.1 hx.2)).1
      have := (max_lt_iff.1 ((Prod.dist_eq (x := y) (y := p)) ▸ mem_ball.1 hy.2)).1
      linarith [dist_triangle_right x.1 y.1 p.1]
    rw [dist_eq_norm, hab] at h1
    have ha : |(a : ℝ)| < 1 := by
      simpa using (Complex.abs_re_le_norm _).trans_lt h1
    have hb : |(b : ℝ)| < 1 := by
      simpa using (Complex.abs_im_le_norm _).trans_lt h1
    have ha0 : a = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast ha)
    have hb0 : b = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hb)
    refine Prod.ext (sub_eq_zero.1 ?_) he.2
    rw [hab, ha0, hb0]
    simp
  -- the height function
  let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    if x ∈ C then max |(d (ci x).1).im - 1 / 2| |(ci x).2 - 1 / 2| else 1 / 2
  let per : ℂ → ℝ := fun z => |Int.fract z.im - 1 / 2|
  have hperc : Continuous per := by
    have hcont : ContinuousOn (fun x : ℝ => |x - 1 / 2|) (Icc (0 : ℝ) 1) := by fun_prop
    exact (ContinuousOn.comp_fract'' hcont (by norm_num)).comp Complex.continuous_im
  -- the second coordinate read off any preimage
  have hper : ∀ z, |(d (χ z)).im - 1 / 2| = per z := fun z => by
    obtain ⟨hd, hsq⟩ := hχ.section_spec _ (hχmem z)
    obtain ⟨a, b, hab⟩ := (hχ.eq_iff _ _).1 hd
    have him : z.im = (d (χ z)).im + (-b : ℤ) := by
      have := congrArg Complex.im hab
      simp at this
      push_cast
      linarith
    simp only [per, him, Int.fract_add_intCast]
    rcases hsq.2.2.lt_or_eq with h | h
    · rw [Int.fract_eq_self.2 ⟨hsq.2.1, h⟩]
    · rw [h, Int.fract_one]; norm_num
  have hqC : ∀ z s, s ∈ Icc (0 : ℝ) 1 → q (z, s) ∈ C ∧ G (q (z, s)) = max (per z) |s - 1 / 2| :=
    fun z s hs => by
      have hmem : q (z, s) ∈ C := mem_image_of_mem c (hp z s hs)
      refine ⟨hmem, ?_⟩
      simp only [G, if_pos hmem]
      rw [hinv.1 (hp z s hs), hper]
  have hC : ∀ x ∈ C, ∃ z s, s ∈ Icc (0 : ℝ) 1 ∧ q (z, s) = x := by
    rintro _ ⟨⟨p, s⟩, ⟨hp', hs⟩, rfl⟩
    obtain ⟨z, rfl⟩ := hχ.range_eq.symm.subset hp'
    exact ⟨z, s, hs, rfl⟩
  -- continuity on the two parts
  have hGC : ContinuousOn G C := by
    let e : C → ↥(frontier X) := fun x => ⟨(ci x).1, by
      obtain ⟨⟨p, s⟩, hps, hx⟩ := x.2
      rw [← hx, hinv.1 hps]
      exact hps.1⟩
    have hec : Continuous e := (continuous_fst.comp
      (continuousOn_iff_continuous_domRestrict.1 hci)).subtype_mk _
    let χ' : ℂ → ↥(frontier X) := fun z => ⟨χ z, hχmem z⟩
    have hχ'c : Continuous χ' := hχ.continuous.subtype_mk _
    -- the chart of the square is a quotient map
    let sq : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1
    have hsqc : IsCompact sq := isCompact_Icc.reProdIm isCompact_Icc
    have := isCompact_iff_compactSpace.1 hsqc
    have hquot : Topology.IsQuotientMap fun z : sq => χ' z := by
      refine IsClosedMap.isQuotientMap ((hχ'c.comp continuous_subtype_val).isClosedMap)
        (hχ'c.comp continuous_subtype_val) fun y => ?_
      exact ⟨⟨d y, (hχ.section_spec _ y.2).2⟩, Subtype.ext (hχ.section_spec _ y.2).1⟩
    have hD : Continuous fun y : ↥(frontier X) => |(d y).im - 1 / 2| := by
      rw [hquot.continuous_iff]
      exact (hperc.comp continuous_subtype_val).congr fun z => (hper z).symm
    rw [continuousOn_iff_continuous_domRestrict]
    refine (((hD.comp hec)).max ((continuous_snd.comp
      (continuousOn_iff_continuous_domRestrict.1 hci)).sub
      (continuous_const (y := (1 / 2 : ℝ)))).abs).congr fun x => ?_
    simp only [Set.domRestrict_apply, G, if_pos x.2]
    rfl
  have hopen : IsOpen (q '' (univ ×ˢ Ioo 0 1)) := hqopen _ (isOpen_univ.prod isOpen_Ioo) subset_rfl
  have hedge : ∀ x ∈ closure (X \ C), x ∈ C → G x = 1 / 2 := by
    intro x hx hxC
    obtain ⟨z, s, hs, rfl⟩ := hC x hxC
    rw [(hqC z s hs).2]
    have hle : per z ≤ 1 / 2 := abs_le.2 ⟨by linarith [Int.fract_nonneg z.im],
      by linarith [Int.fract_lt_one z.im]⟩
    rcases hs.2.lt_or_eq with h1 | rfl
    · exfalso
      rcases hs.1.lt_or_eq with h0 | rfl
      · obtain ⟨y, hy, hyC⟩ := mem_closure_iff.1 hx _ hopen ⟨(z, s), ⟨mem_univ _, h0, h1⟩, rfl⟩
        obtain ⟨p, hp', rfl⟩ := hy
        exact hyC.2 (hqC p.1 p.2 (Ioo_subset_Icc_self hp'.2)).1
      · have hq0 : q (z, 0) = χ z := hc0 _ (hχmem z)
        rw [hq0] at hx
        obtain ⟨U, hU, hxU, hsub⟩ := mem_nhdsWithin.1 (hnhd _ (hχmem z))
        obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hx U hU hxU
        exact hy.2 (image_mono (prod_mono le_rfl Ico_subset_Icc_self) (hsub ⟨hyU, hy.1⟩))
    · norm_num [max_eq_right hle]
  have hGX : ContinuousOn G X := by
    have hcover : X ⊆ C ∪ closure (X \ C) := fun x hx => by
      by_cases h : x ∈ C
      · exact Or.inl h
      · exact Or.inr (subset_closure ⟨hx, h⟩)
    refine (ContinuousOn.union_of_isClosed hGC ?_ hCc.isClosed isClosed_closure).mono hcover
    refine (continuousOn_const (c := (1 / 2 : ℝ))).congr fun x hx => ?_
    by_cases h : x ∈ C
    · exact hedge x hx h
    · simp only [G, if_neg h]
  -- the pieces
  have hGp : HasPiecesOn (4 * (K * (N + 1)) + 1) G X := by
    have hlast : HasPiecesOn 1 G (X \ C) :=
      (hasPiecesOn_affine (AffineMap.const ℝ _ (1 / 2 : ℝ)) _).congr fun x hx => by
        simp only [G, if_neg hx.2]; rfl
    have hfirst : HasPiecesOn (4 * (K * (N + 1))) G C := by
      obtain ⟨B, hB⟩ := hcip
      obtain ⟨A, hA⟩ := hχ.piecesSection
      let sgn : Fin 4 → ℝ := ![1, -1, 1, -1]
      let fn : Fin 4 → Fin K → Fin (N + 1) → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ := fun m i j =>
        sgn m • ((if m = 0 ∨ m = 1 then if h : (j : ℕ) < N then
          Complex.imCLM.toLinearMap.toAffineMap.comp ((A ⟨j, h⟩).comp
            ((LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).toAffineMap.comp (B i)))
          else AffineMap.const ℝ _ 0
          else (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).toAffineMap.comp (B i)) -
          AffineMap.const ℝ _ (1 / 2 : ℝ))
      let e : Fin (4 * (K * (N + 1))) ≃ Fin 4 × Fin K × Fin (N + 1) :=
        (Fintype.equivFinOfCardEq (by simp)).symm
      refine ⟨fun p => fn (e p).1 (e p).2.1 (e p).2.2, fun x hx => ?_⟩
      obtain ⟨i, hi⟩ := hB x hx
      have hfr : (ci x).1 ∈ frontier X := by
        obtain ⟨⟨p, s⟩, hps, rfl⟩ := hx
        rw [hinv.1 hps]
        exact hps.1
      obtain ⟨j, hj⟩ := hA _ hfr
      have hv : G x = max |(d (ci x).1).im - 1 / 2| |(ci x).2 - 1 / 2| := if_pos hx
      have hj' : d (B i x).1 = A j (B i x).1 := hi ▸ hj
      rw [hv, hi]
      suffices ∃ (m : Fin 4) (k : Fin (N + 1)),
          max |(d (B i x).1).im - 1 / 2| |(B i x).2 - 1 / 2| = fn m i k x by
        obtain ⟨m, k, h⟩ := this
        exact ⟨e.symm (m, i, k), by simp only [Equiv.apply_symm_apply]; exact h⟩
      rcases max_choice |(d (B i x).1).im - 1 / 2| |(B i x).2 - 1 / 2| with h | h <;> rw [h]
      · rcases abs_choice ((d (B i x).1).im - 1 / 2) with h' | h' <;> rw [h', hj']
        · exact ⟨0, j.castSucc, by simp [fn, sgn]⟩
        · exact ⟨1, j.castSucc, by simp [fn, sgn]⟩
      · rcases abs_choice ((B i x).2 - 1 / 2) with h' | h' <;> rw [h']
        · exact ⟨2, 0, by simp [fn, sgn]⟩
        · exact ⟨3, 0, by simp [fn, sgn]⟩
    refine ((hfirst.union hlast).mono_set fun x hx => ?_)
    by_cases h : x ∈ C
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  -- the coordinates of the solid torus
  let L : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p =>
    q ((p.1 : ℂ) + (1 / 2 + (toSquare p.2).re : ℝ) * I, 1 / 2 + (toSquare p.2).im)
  have hheight : ∀ w : ℂ, (1 / 2 + (toSquare w).im) ∈ Ioo (0 : ℝ) 1 := fun w => by
    have := abs_lt.1 ((le_max_right _ _).trans_lt (squareNorm_toSquare_lt w))
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hLc : Continuous L := hqc.comp_continuous
    (((continuous_ofReal.comp continuous_fst).add ((continuous_ofReal.comp (continuous_const.add
      (Complex.continuous_re.comp (continuous_toSquare.comp continuous_snd)))).mul
      continuous_const)).prodMk (continuous_const.add
      (Complex.continuous_im.comp (continuous_toSquare.comp continuous_snd))))
    fun p => ⟨mem_univ _, Ioo_subset_Icc_self (hheight _)⟩
  have hLeq : ∀ p p', L p = L p' ↔ p.2 = p'.2 ∧ ∃ a : ℤ, p.1 - p'.1 = a := by
    rintro ⟨u, w⟩ ⟨u', w'⟩
    constructor
    · intro h
      have he := (hinv.1 (hp _ _ (Ioo_subset_Icc_self (hheight w)))).symm.trans
        ((congrArg ci h).trans (hinv.1 (hp _ _ (Ioo_subset_Icc_self (hheight w')))))
      simp only [Prod.mk.injEq, add_right_inj] at he
      obtain ⟨a, b, hab⟩ := (hχ.eq_iff _ _).1 he.1
      have hre : u - u' = a := by simpa using congrArg Complex.re hab
      have him : (toSquare w).re - (toSquare w').re = b := by
        simpa using congrArg Complex.im hab
      have hb : b = 0 := by
        refine Int.abs_lt_one_iff.1 ?_
        have h1 := abs_lt.1 ((le_max_left _ _).trans_lt (squareNorm_toSquare_lt w))
        have h2 := abs_lt.1 ((le_max_left _ _).trans_lt (squareNorm_toSquare_lt w'))
        have : |(b : ℝ)| < 1 := by
          rw [← him, abs_lt]
          exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        exact_mod_cast this
      rw [hb, Int.cast_zero, sub_eq_zero] at him
      exact ⟨toSquare_injective (Complex.ext him he.2), a, hre⟩
    · rintro ⟨hw, a, ha⟩
      simp only at hw ha
      subst hw
      refine congrArg (fun z => c (z, 1 / 2 + (toSquare w).im)) ((hχ.eq_iff _ _).2 ⟨a, 0, ?_⟩)
      apply Complex.ext <;> simp [ha]
  let E : ℝ × ℂ → Circle × ℂ := fun p => (Circle.exp (2 * Real.pi * p.1), p.2)
  have hEeq : ∀ p p', E p = E p' ↔ p.2 = p'.2 ∧ ∃ a : ℤ, p.1 - p'.1 = a := fun p p' => by
    simp only [E, Prod.mk.injEq, Circle.exp_eq_exp]
    constructor
    · rintro ⟨⟨m, hm⟩, h⟩
      refine ⟨h, m, ?_⟩
      have : (2 * Real.pi) * (p.1 - p'.1 - m) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' (by positivity)
      · linarith
    · rintro ⟨h, a, ha⟩
      exact ⟨⟨a, by rw [show p.1 = p'.1 + a by linarith]; ring⟩, h⟩
  have hEs : Function.Surjective E := fun p => by
    obtain ⟨u, hu⟩ := Circle.exp_surjective p.1
    refine ⟨(u / (2 * Real.pi), p.2), Prod.ext ?_ rfl⟩
    simp only [E]
    rw [mul_div_cancel₀ _ (by positivity)]
    exact hu
  let T : Circle × ℂ → EuclideanSpace ℝ (Fin 3) := fun p => L (Function.surjInv hEs p)
  have hTE : ∀ p, T (E p) = L p := fun p =>
    (hLeq _ _).2 ((hEeq _ _).1 (Function.surjInv_eq hEs _))
  have hEq : IsOpenQuotientMap E := by
    show IsOpenQuotientMap (Prod.map (fun u : ℝ => Circle.exp (2 * Real.pi * u)) (id : ℂ → ℂ))
    refine IsOpenQuotientMap.prodMap ?_ IsOpenQuotientMap.id
    refine ⟨fun z => ?_, by fun_prop, ?_⟩
    · obtain ⟨u, hu⟩ := Circle.exp_surjective z
      exact ⟨u / (2 * Real.pi), by rw [mul_div_cancel₀ _ (by positivity)]; exact hu⟩
    · exact (isLocalHomeomorph_circleExp.isOpenMap).comp
        (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap
  have hTc : Continuous T := hEq.isQuotientMap.continuous_iff.2 (hLc.congr fun p => (hTE p).symm)
  have hTinj : Function.Injective T := fun p p' h => by
    obtain ⟨a, rfl⟩ := hEs p
    obtain ⟨a', rfl⟩ := hEs p'
    rw [hTE, hTE] at h
    exact (hEeq _ _).2 ((hLeq _ _).1 h)
  have hTopen : IsOpenMap T := by
    intro U hU
    rw [show T '' U = L '' (E ⁻¹' U) by
      rw [← image_preimage_eq U hEs, image_image, preimage_image_preimage]
      exact image_congr fun p _ => hTE p]
    have hV : IsOpen (E ⁻¹' U) := hU.preimage hEq.continuous
    rw [show L '' (E ⁻¹' U) = ⋃ p : ℝ × ℂ, L '' (E ⁻¹' U ∩ ball p (1 / 2)) by
      rw [← image_iUnion, ← inter_iUnion]
      congr 1
      exact (inter_eq_left.2 fun x _ => mem_iUnion.2 ⟨x, mem_ball_self (by norm_num)⟩).symm]
    refine isOpen_iUnion fun p => Brouwer.isOpen_image_of_injOn_of_finrank_eq
      (by simp [Module.finrank_prod, Complex.finrank_real_complex]) (hV.inter isOpen_ball)
      hLc.continuousOn fun x hx y hy h => ?_
    obtain ⟨hw, a, ha⟩ := (hLeq x y).1 h
    have h1 := (max_lt_iff.1 ((Prod.dist_eq (x := x) (y := p)) ▸ mem_ball.1 hx.2)).1
    have h2 := (max_lt_iff.1 ((Prod.dist_eq (x := y) (y := p)) ▸ mem_ball.1 hy.2)).1
    have h3 := dist_triangle_right x.1 y.1 p.1
    rw [Real.dist_eq, ha] at h3
    have ha0 : a = 0 := Int.abs_lt_one_iff.1 (by
      have : |(a : ℝ)| < 1 := by linarith
      exact_mod_cast this)
    rw [ha0, Int.cast_zero, sub_eq_zero] at ha
    exact Prod.ext ha hw
  let τ : SolidTori 1 :=
    ⟨fun _ => T, fun _ => IsOpenEmbedding.of_continuous_injective_isOpenMap hTc hTinj hTopen,
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have hrange : range T ⊆ interior X := by
    rw [← hEs.range_comp T, show T ∘ E = L from funext hTE]
    rintro _ ⟨p, rfl⟩
    exact interior_maximal
      (by rintro _ ⟨y, hy, rfl⟩; exact hmaps (hp _ _ (Ioo_subset_Icc_self hy.2)))
      hopen ⟨_, ⟨mem_univ _, hheight p.2⟩, rfl⟩
  have hTG : ∀ p, T p ∈ C ∧ G (T p) = squareNorm (toSquare p.2) := fun p => by
    obtain ⟨a, rfl⟩ := hEs p
    rw [hTE]
    obtain ⟨h1, h2⟩ := hqC _ _ (Ioo_subset_Icc_self (hheight a.2))
    refine ⟨h1, h2.trans ?_⟩
    have := abs_lt.1 ((le_max_left _ _).trans_lt (squareNorm_toSquare_lt a.2))
    show max |Int.fract ((a.1 : ℂ) + ((1 / 2 + (toSquare a.2).re : ℝ) : ℂ) * I).im - 1 / 2| _ = _
    rw [show ((a.1 : ℂ) + ((1 / 2 + (toSquare a.2).re : ℝ) : ℂ) * I).im =
      1 / 2 + (toSquare a.2).re by simp, Int.fract_eq_self.2 ⟨by linarith [this.1],
      by linarith [this.2]⟩, add_sub_cancel_left, add_sub_cancel_left]
    rfl
  have hO : τ.openSet = X ∩ {x | G x < 1 / 4} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, p, ⟨-, hp'⟩, rfl⟩ := mem_iUnion.1 hx
      refine ⟨interior_subset (hrange ⟨p, rfl⟩), ?_⟩
      show G (T p) < 1 / 4
      rw [(hTG p).2]
      exact squareNorm_toSquare_lt_quarter.2 (mem_ball_zero_iff.1 hp')
    · rintro ⟨hx, hG : G x < 1 / 4⟩
      by_cases hxC : x ∈ C
      swap
      · simp only [G, if_neg hxC] at hG
        norm_num at hG
      obtain ⟨z, s, hs, rfl⟩ := hC x hxC
      rw [(hqC z s hs).2, max_lt_iff] at hG
      have hu : squareNorm ((Int.fract z.im - 1 / 2 : ℝ) + (s - 1 / 2 : ℝ) * I) < 1 / 4 := by
        simpa [squareNorm, per] using hG
      obtain ⟨w, hw⟩ := exists_toSquare_eq (hu.trans (by norm_num))
      refine mem_iUnion.2 ⟨0, E (z.re, w),
        ⟨mem_univ _, mem_ball_zero_iff.2 (squareNorm_toSquare_lt_quarter.1 (hw ▸ hu))⟩, ?_⟩
      show T (E (z.re, w)) = _
      rw [hTE]
      have h1 : (toSquare w).re = Int.fract z.im - 1 / 2 := by simp [hw]
      have h2 : (toSquare w).im = s - 1 / 2 := by simp [hw]
      simp only [L, h1, h2, add_sub_cancel]
      refine congrArg (fun y => c (y, s)) ((hχ.eq_iff _ _).2 ⟨0, -⌊z.im⌋, ?_⟩)
      apply Complex.ext <;> simp [← Int.self_sub_floor]
  refine ⟨τ, ?_, ?_, ?_, fun u => ?_⟩
  · rw [SolidTori.closure_openSet]
    exact iUnion_subset fun _ => (image_subset_range _ _).trans hrange
  · rw [show X \ τ.openSet = X ∩ {x | 1 / 4 ≤ G x} by
      rw [hO]; ext x; simp only [mem_sdiff, mem_inter_iff, mem_ofPred_eq, not_and, not_lt]; tauto]
    exact hX.superlevel hGp hGX _
  · rw [hO]
    ext x
    constructor
    · rintro ⟨-, hG : G x < 1 / 4⟩
      have hxC : x ∈ C := by
        by_contra h
        simp only [G, if_neg h] at hG
        norm_num at hG
      obtain ⟨z, s, hs, rfl⟩ := hC x hxC
      rw [(hqC z s hs).2, max_lt_iff] at hG
      exact ⟨(z, s), hG, rfl⟩
    · rintro ⟨⟨z, s⟩, h, rfl⟩
      have hs : s ∈ Icc (0 : ℝ) 1 := by
        have := abs_lt.1 h.2
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      exact ⟨hmaps (hp z s hs), ((hqC z s hs).2.trans_lt (max_lt h.1 h.2) :)⟩
  · show T (Circle.exp u, 0) = _
    have hE0 : E (u / (2 * Real.pi), 0) = (Circle.exp u, 0) := by
      simp only [E]
      rw [mul_div_cancel₀ _ (by positivity)]
    rw [← hE0, hTE]
    simp [L, q, toSquare, roundToSquare, squash]

end LowDimensionalTopology.Tower

end
