import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle
import Mathlib.Topology.UnitInterval

/-!
# The Möbius band as a twisted interval bundle over the circle

The Möbius band is realised inside `Circle × ℂ` as the set of pairs `(z, v)` with `v` on the
segment joining the two square roots of `z`.  Its projection to the circle is locally trivial
with fibre the unit interval (`CompactMoebiusBand.exists_trivialization`) but it is not a
product (`CompactMoebiusBand.not_isHomeomorphicTrivialFiberBundle`): in a product the end points
of the fibres form two circles, whereas here they form the single circle `w ↦ (w ^ 2, w)`.

Everything is stated in terms of Mathlib's `Bundle.Trivialization`.
-/

open Bundle Complex

noncomputable section

/-- The total space of the Möbius band: pairs `(z, v)` of a point `z` of the unit circle and a
complex number `v` whose square lies on the segment from `0` to `z`.  The fibre over `z` is the
segment from `-√z` to `√z`, which makes a half turn as `z` runs once around the circle. -/
def CompactMoebiusBand : Type :=
  {x : Circle × ℂ // ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x.2 ^ 2 = (s : ℂ) * (x.1 : ℂ)}

namespace CompactMoebiusBand

instance : TopologicalSpace CompactMoebiusBand := instTopologicalSpaceSubtype

/-- The projection of the Möbius band onto its core circle, `(z, v) ↦ z`. -/
def proj (x : CompactMoebiusBand) : Circle := x.1.1

/-- The point `(r ^ 2, t • r)` of the fibre over `r ^ 2`, for `t` in `[-1, 1]`. -/
def mk (r : Circle) (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : CompactMoebiusBand :=
  ⟨(r ^ 2, (t : ℂ) * (r : ℂ)), t ^ 2, sq_nonneg t, by
    have := abs_le.2 ht
    nlinarith [abs_nonneg t, sq_abs t], by
    push_cast; ring⟩

/-- The coordinate of a point `(z, v)` along a unit vector `r`: the real part of `v / r`. -/
def coord (x : CompactMoebiusBand) (r : Circle) : ℝ := (x.1.2 / (r : ℂ)).re

/-- The Möbius band carries the topology induced from `Circle × ℂ`. -/
theorem isInducing_val : Topology.IsInducing (fun x : CompactMoebiusBand => x.1) :=
  Topology.IsInducing.subtypeVal

/-- The projection to the circle is continuous. -/
theorem continuous_proj : Continuous proj :=
  continuous_fst.comp continuous_subtype_val

/-- The point `(r ^ 2, t • r)` lies over `r ^ 2`. -/
@[simp] theorem proj_mk (r : Circle) (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    proj (mk r t ht) = r ^ 2 := rfl

/-- The second component of `mk r t` is `t • r`. -/
theorem mk_snd (r : Circle) (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (mk r t ht).1.2 = (t : ℂ) * (r : ℂ) := rfl

/-- `mk r t` does not depend on the proof that `t` lies in `[-1, 1]`. -/
theorem mk_congr (r : Circle) {t t' : ℝ} (h : t = t') (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Set.Icc (-1 : ℝ) 1) : mk r t ht = mk r t' ht' := by
  subst h; rfl

/-- Coordinates in a fibre: if `r` is a square root of the base point of `x = (z, v)`, then
`v = t • r` for the real number `t = coord x r`, which lies in `[-1, 1]`. -/
theorem coord_mem_and_eq (x : CompactMoebiusBand) (r : Circle) (hr : r ^ 2 = proj x) :
    coord x r ∈ Set.Icc (-1 : ℝ) 1 ∧ x.1.2 = (coord x r : ℂ) * (r : ℂ) := by
  obtain ⟨⟨z, v⟩, s, hs0, hs1, hv⟩ := x
  simp only [proj] at hr
  subst hr
  simp only [coord] at hv ⊢
  have hr0 : (r : ℂ) ≠ 0 := r.coe_ne_zero
  set w : ℂ := v / (r : ℂ) with hw
  have hw2 : w ^ 2 = (s : ℂ) := by
    rw [hw, div_pow, hv]
    push_cast
    field_simp
  have him : w.im = 0 := by
    have h1 := congrArg Complex.im hw2
    have h2 := congrArg Complex.re hw2
    simp only [sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re] at h1 h2
    by_contra h
    have hre : w.re = 0 := by
      have : w.re * w.im = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · exact absurd h' h
    rw [hre] at h2
    have : w.im * w.im ≤ 0 := by linarith
    have h3 : w.im * w.im = 0 := le_antisymm this (mul_self_nonneg _)
    exact h (mul_self_eq_zero.1 h3)
  have hre2 : w.re ^ 2 = s := by
    have h2 := congrArg Complex.re hw2
    simp only [sq, Complex.mul_re, Complex.ofReal_re, him, mul_zero, sub_zero] at h2
    rw [sq]; exact h2
  have hwre : (w.re : ℂ) = w := by
    apply Complex.ext <;> simp [him]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · nlinarith [sq_nonneg (w.re + 1)]
  · nlinarith [sq_nonneg (w.re - 1)]
  · rw [hwre, hw]; field_simp

/-- Every point of the fibre over `r ^ 2` is `mk r t` for its coordinate `t` along `r`. -/
theorem eq_mk (x : CompactMoebiusBand) (r : Circle) (hr : r ^ 2 = proj x) :
    x = mk r (coord x r) (coord_mem_and_eq x r hr).1 := by
  apply Subtype.ext
  apply Prod.ext
  · exact hr.symm
  · exact (coord_mem_and_eq x r hr).2

/-- On a fixed fibre, `t ↦ mk w t` is injective. -/
theorem mk_right_injective (w : Circle) {t t' : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Set.Icc (-1 : ℝ) 1) (h : mk w t ht = mk w t' ht') : t = t' := by
  have h2 := congrArg (fun x : CompactMoebiusBand => x.1.2) h
  simp only [mk_snd] at h2
  exact_mod_cast mul_right_cancel₀ w.coe_ne_zero h2

/-- The parametrisation `t ↦ mk w t` of the fibre over `w ^ 2` is continuous. -/
theorem continuous_mk (w : Circle) :
    Continuous fun t : Set.Icc (-1 : ℝ) 1 => mk w t.1 t.2 := by
  rw [isInducing_val.continuous_iff]
  exact continuous_const.prodMk
    ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)

/-- A square root on the circle that is continuous away from `-z₀`: the product of a square
root of `z₀` with the principal square root of `z / z₀`. -/
def sqrtAt (z₀ z : Circle) : Circle :=
  Circle.exp (arg (z₀ : ℂ) / 2) * Circle.exp (arg ((z / z₀ : Circle) : ℂ) / 2)

/-- `sqrtAt z₀ z` is a square root of `z`. -/
theorem sqrtAt_sq (z₀ z : Circle) : sqrtAt z₀ z ^ 2 = z := by
  have h : ∀ w : Circle, Circle.exp (arg (w : ℂ) / 2) ^ 2 = w := by
    intro w
    rw [← Circle.exp_nsmul]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    exact Circle.exp_arg w
  rw [sqrtAt, mul_pow, h, h, mul_div_cancel]

/-- The square root `sqrtAt z₀` is continuous on the complement of `-z₀`. -/
theorem continuousOn_sqrtAt (z₀ : Circle) : ContinuousOn (sqrtAt z₀) {z | z ≠ -z₀} := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  unfold sqrtAt
  apply ContinuousAt.mul continuousAt_const
  apply Circle.exp.continuous.continuousAt.comp
  apply ContinuousAt.div_const
  have hmem : ((z / z₀ : Circle) : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff_not_le_zero]
    intro hle
    apply hz
    generalize hw : z / z₀ = w at hle
    have hn : ‖(w : ℂ)‖ = 1 := Circle.norm_coe _
    have him : (w : ℂ).im = 0 := (Complex.nonpos_iff.1 hle).2
    have hre : (w : ℂ).re ≤ 0 := (Complex.nonpos_iff.1 hle).1
    have hsq := Complex.sq_norm (w : ℂ)
    rw [hn, Complex.normSq_apply, him] at hsq
    have hre1 : (w : ℂ).re = -1 := by nlinarith
    have h2 : w = -1 := by
      apply Circle.ext
      apply Complex.ext
      · rw [hre1]; simp
      · rw [him]; simp
    rw [h2, div_eq_iff_eq_mul] at hw
    rw [hw]; simp
  have hc : Continuous fun z : Circle => ((z / z₀ : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_id.div_const z₀)
  exact ContinuousAt.comp (g := arg) (f := fun z : Circle => ((z / z₀ : Circle) : ℂ))
    (Complex.continuousAt_arg hmem) hc.continuousAt

/-- For `s` in `[0, 1]` the number `2 s - 1` lies in `[-1, 1]`. -/
theorem two_mul_sub_one_mem (s : unitInterval) : 2 * (s : ℝ) - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  have h0 := s.2.1
  have h1 := s.2.2
  constructor <;> linarith

/-- For `t` in `[-1, 1]` the number `(1 + t) / 2` lies in `[0, 1]`. -/
theorem half_mem {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (1 + t) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  constructor <;> linarith

/-- The local trivialisation of the Möbius band over the complement of `-z₀` in the circle:
`(z, t • √z) ↦ (z, (1 + t) / 2)`, for the square root `√z = sqrtAt z₀ z`. -/
def trivAt (z₀ : Circle) : Trivialization unitInterval proj where
  toFun x :=
    (proj x, Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + coord x (sqrtAt z₀ (proj x))) / 2))
  invFun y := mk (sqrtAt z₀ y.1) (2 * (y.2 : ℝ) - 1) (two_mul_sub_one_mem y.2)
  source := proj ⁻¹' {z | z ≠ -z₀}
  target := {z | z ≠ -z₀} ×ˢ Set.univ
  map_source' x hx := ⟨hx, Set.mem_univ _⟩
  map_target' y hy := by
    have : proj (mk (sqrtAt z₀ y.1) (2 * (y.2 : ℝ) - 1) (two_mul_sub_one_mem y.2)) = y.1 := by
      rw [proj_mk, sqrtAt_sq]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, this]
    exact hy.1
  left_inv' x _ := by
    obtain ⟨h1, h2⟩ := coord_mem_and_eq x (sqrtAt z₀ (proj x)) (sqrtAt_sq _ _)
    conv_rhs => rw [eq_mk x (sqrtAt z₀ (proj x)) (sqrtAt_sq _ _)]
    apply mk_congr
    rw [Set.projIcc_of_mem zero_le_one (half_mem h1)]
    ring
  right_inv' y hy := by
    have hp :
        proj (mk (sqrtAt z₀ y.1) (2 * (y.2 : ℝ) - 1) (two_mul_sub_one_mem y.2)) = y.1 := by
      rw [proj_mk, sqrtAt_sq]
    apply Prod.ext
    · exact hp
    · simp only [hp, coord, mk_snd]
      have hr0 : (sqrtAt z₀ y.1 : ℂ) ≠ 0 := Circle.coe_ne_zero _
      rw [mul_div_cancel_right₀ _ hr0, Complex.ofReal_re]
      have : (1 + (2 * (y.2 : ℝ) - 1)) / 2 = (y.2 : ℝ) := by ring
      rw [this]
      exact Set.projIcc_val zero_le_one y.2
  open_source := isOpen_ne.preimage continuous_proj
  open_target := isOpen_ne.prod isOpen_univ
  continuousOn_toFun := by
    apply ContinuousOn.prodMk continuous_proj.continuousOn
    apply continuous_projIcc.comp_continuousOn
    apply ContinuousOn.div_const
    apply ContinuousOn.add continuousOn_const
    apply Complex.continuous_re.comp_continuousOn
    apply ContinuousOn.div
    · exact (continuous_snd.comp continuous_subtype_val).continuousOn
    · exact continuous_subtype_val.comp_continuousOn
        ((continuousOn_sqrtAt z₀).comp continuous_proj.continuousOn (fun x hx => hx))
    · intro x _
      exact Circle.coe_ne_zero _
  continuousOn_invFun := by
    rw [isInducing_val.continuousOn_iff]
    have hs : ContinuousOn (fun y : Circle × unitInterval => sqrtAt z₀ y.1)
        ({z | z ≠ -z₀} ×ˢ Set.univ) :=
      (continuousOn_sqrtAt z₀).comp continuous_fst.continuousOn (fun y hy => hy.1)
    apply ContinuousOn.prodMk
    · exact hs.pow 2
    · apply ContinuousOn.mul
      · exact (Complex.continuous_ofReal.comp ((continuous_const.mul
          (continuous_subtype_val.comp continuous_snd)).sub continuous_const)).continuousOn
      · exact continuous_subtype_val.comp_continuousOn hs
  baseSet := {z | z ≠ -z₀}
  open_baseSet := isOpen_ne
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The Möbius band is locally trivial over the circle with fibre the unit interval: every
point of the circle lies in the base set of a local trivialisation. -/
theorem exists_trivialization (z : Circle) :
    ∃ e : Trivialization unitInterval proj, z ∈ e.baseSet :=
  ⟨trivAt z, (Circle.neg_ne_self z).symm⟩

/-- The boundary circle of the Möbius band, parametrised by a square root `w` of the base
point: `edge w` is the end point `w` of the fibre over `w ^ 2`. -/
def edge (w : Circle) : CompactMoebiusBand := mk w 1 ⟨by norm_num, le_rfl⟩

/-- The boundary circle is a continuous curve. -/
theorem continuous_edge : Continuous edge := by
  rw [isInducing_val.continuous_iff]
  exact (continuous_id.pow 2).prodMk (continuous_const.mul continuous_subtype_val)

/-- `edge (-w)` is the other end point of the fibre through `edge w`. -/
theorem edge_neg (w : Circle) : edge (-w) = mk w (-1) ⟨le_rfl, by norm_num⟩ := by
  apply Subtype.ext
  apply Prod.ext
  · simp [edge, mk]
  · simp [edge, mk]

/-- In a global trivialisation of the Möbius band the end point `edge w` of a fibre would have
second coordinate `0` or `1`: an interior value would be taken a second time on the rest of
the fibre, by the intermediate value theorem. -/
theorem snd_edge_eq_zero_or_one (e : CompactMoebiusBand ≃ₜ Circle × unitInterval)
    (he : ∀ x, (e x).1 = proj x) (w : Circle) :
    ((e (edge w)).2 : ℝ) = 0 ∨ ((e (edge w)).2 : ℝ) = 1 := by
  by_contra hcon
  obtain ⟨hne0, hne1⟩ := not_or.1 hcon
  have hc0 : 0 < ((e (edge w)).2 : ℝ) := lt_of_le_of_ne (e (edge w)).2.2.1 (Ne.symm hne0)
  have hc1 : ((e (edge w)).2 : ℝ) < 1 := lt_of_le_of_ne (e (edge w)).2.2.2 hne1
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  let ψ : ℝ → ℝ := fun t =>
    ((e (mk w (Set.projIcc (-1) 1 h11 t).1 (Set.projIcc (-1) 1 h11 t).2)).2 : ℝ)
  have hψ : Continuous ψ :=
    continuous_subtype_val.comp (continuous_snd.comp (e.continuous.comp
      ((continuous_mk w).comp continuous_projIcc)))
  have hψmk :
      ∀ (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1), ψ t = ((e (mk w t ht)).2 : ℝ) := by
    intro t ht
    simp only [ψ]
    congr 4
    · rw [Set.projIcc_of_mem h11 ht]
  have hsurj : ∀ s : unitInterval, ∃ t ∈ Set.Icc (-1 : ℝ) 1, ψ t = s := by
    intro s
    have hx : proj (e.symm (w ^ 2, s)) = w ^ 2 := by
      rw [← he]; simp
    refine ⟨_, (coord_mem_and_eq _ w hx.symm).1, ?_⟩
    rw [hψmk _ (coord_mem_and_eq _ w hx.symm).1, ← eq_mk _ w hx.symm]
    simp
  obtain ⟨t₀, ht₀, h₀⟩ := hsurj 0
  obtain ⟨t₁, ht₁, h₁⟩ := hsurj 1
  have hψ1 : ψ 1 = ((e (edge w)).2 : ℝ) := hψmk 1 ⟨h11, le_rfl⟩
  have ht₀1 : t₀ < 1 := by
    refine lt_of_le_of_ne ht₀.2 ?_
    rintro rfl
    rw [hψ1] at h₀
    simp only [Set.Icc.coe_zero] at h₀
    linarith
  have ht₁1 : t₁ < 1 := by
    refine lt_of_le_of_ne ht₁.2 ?_
    rintro rfl
    rw [hψ1] at h₁
    simp only [Set.Icc.coe_one] at h₁
    linarith
  have hmem : ((e (edge w)).2 : ℝ) ∈ Set.uIcc (ψ t₀) (ψ t₁) := by
    rw [h₀, h₁]
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one]
    rw [Set.uIcc_of_le zero_le_one]
    exact ⟨hc0.le, hc1.le⟩
  obtain ⟨t, ht, htc⟩ := intermediate_value_uIcc hψ.continuousOn hmem
  have htI : t ∈ Set.Icc (-1 : ℝ) 1 := Set.uIcc_subset_Icc ht₀ ht₁ ht
  have ht1 : t < 1 :=
    lt_of_le_of_lt ((Set.mem_uIcc.1 ht).elim (fun h => h.2.trans (le_max_right _ _))
      (fun h => h.2.trans (le_max_left _ _))) (max_lt ht₀1 ht₁1)
  have hEq : e (mk w t htI) = e (edge w) := by
    apply Prod.ext
    · rw [he, he]; rfl
    · apply Subtype.ext
      rw [← hψmk t htI]
      exact htc
  have := mk_right_injective w htI ⟨h11, le_rfl⟩ (e.injective hEq)
  linarith

/-- The Möbius band is not a trivial bundle: no homeomorphism onto `Circle × [0, 1]` commutes
with the projections.  In a trivialisation the end points of the fibres would form two disjoint
closed sets, whereas the boundary of the Möbius band is a single circle. -/
theorem not_isHomeomorphicTrivialFiberBundle :
    ¬ IsHomeomorphicTrivialFiberBundle unitInterval proj := by
  rintro ⟨e, he⟩
  have key := snd_edge_eq_zero_or_one e he
  let g : Circle → ℝ := fun w => ((e (edge w)).2 : ℝ)
  have hg : Continuous g :=
    continuous_subtype_val.comp (continuous_snd.comp (e.continuous.comp continuous_edge))
  have hne : g (-1) ≠ g 1 := by
    intro h
    have hEq : e (edge (-1)) = e (edge 1) := by
      apply Prod.ext
      · rw [he, he]
        change (-1 : Circle) ^ 2 = 1 ^ 2
        simp
      · exact Subtype.ext h
    have h2 := e.injective hEq
    rw [edge_neg] at h2
    have := mk_right_injective 1 _ _ h2
    norm_num at this
  have hhalf : (1 / 2 : ℝ) ∈ Set.range g := by
    rcases key 1 with h1 | h1 <;> rcases key (-1) with h2 | h2
    · exact absurd (h2.trans h1.symm) hne
    · apply intermediate_value_univ (1 : Circle) (-1) hg
      change (1 / 2 : ℝ) ∈ Set.Icc ((e (edge 1)).2 : ℝ) ((e (edge (-1))).2 : ℝ)
      rw [h1, h2]
      constructor <;> norm_num
    · apply intermediate_value_univ (-1 : Circle) 1 hg
      change (1 / 2 : ℝ) ∈ Set.Icc ((e (edge (-1))).2 : ℝ) ((e (edge 1)).2 : ℝ)
      rw [h1, h2]
      constructor <;> norm_num
    · exact absurd (h2.trans h1.symm) hne
  obtain ⟨w, hw⟩ := hhalf
  rcases key w with h | h
  · change ((e (edge w)).2 : ℝ) = 1 / 2 at hw
    rw [h] at hw
    norm_num at hw
  · change ((e (edge w)).2 : ℝ) = 1 / 2 at hw
    rw [h] at hw
    norm_num at hw

/-- The Möbius band times a circle, over the torus, is not a product either: its part over a
circle of the torus is the Möbius band. -/
theorem not_isHomeomorphicTrivialFiberBundle_prodMap :
    ¬ IsHomeomorphicTrivialFiberBundle unitInterval (Prod.map proj (id : Circle → Circle)) := by
  rintro ⟨h, hh⟩
  apply not_isHomeomorphicTrivialFiberBundle
  have hfst : ∀ x : CompactMoebiusBand, (h (x, 1)).1 = (proj x, 1) := fun x => hh (x, 1)
  have hsymm : ∀ (z : Circle) (s : unitInterval),
      (proj (h.symm ((z, 1), s)).1, (h.symm ((z, 1), s)).2) = (z, 1) := by
    intro z s
    have := hh (h.symm ((z, 1), s))
    rw [h.apply_symm_apply] at this
    exact this.symm
  refine ⟨
    { toFun := fun x => ((h (x, 1)).1.1, (h (x, 1)).2)
      invFun := fun y => (h.symm ((y.1, 1), y.2)).1
      left_inv := fun x => by
        have h1 : ((h (x, 1)).1.1, (1 : Circle)) = (h (x, 1)).1 := by
          rw [hfst x]
        simp only [h1, Prod.mk.eta, h.symm_apply_apply]
      right_inv := fun y => by
        obtain ⟨z, s⟩ := y
        have h2 : (h.symm ((z, 1), s)).2 = 1 := (Prod.ext_iff.1 (hsymm z s)).2
        have h3 : ((h.symm ((z, 1), s)).1, (1 : Circle)) = h.symm ((z, 1), s) :=
          Prod.ext rfl h2.symm
        change ((h ((h.symm ((z, 1), s)).1, 1)).1.1, (h ((h.symm ((z, 1), s)).1, 1)).2) = (z, s)
        rw [h3, h.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun x => ?_⟩
  exact (Prod.ext_iff.1 (hfst x)).1

end CompactMoebiusBand

end
