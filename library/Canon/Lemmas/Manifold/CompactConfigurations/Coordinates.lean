/-
Coordinates for configurations with given screens.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Screens

/-!
# Coordinates for configurations with given screens

Fix a nested family of sets of points and for each of its sets a screen of norm one.  Then every
configuration of points of three-space is described by its means over the blocks, one screen for
each set whose component along the fixed screen is one, and this component of the configuration
itself, one number for each set.

## Main definitions

* `Manifold.ScreenFamily m`: a nested family of sets with a screen for each set.
* `Manifold.ScreenFamily.decode`: the coordinates of a configuration.

## Main results

* `Manifold.ScreenFamily.decode_encode`, `Manifold.ScreenFamily.encode_decode`: the coordinates are
  a bijection.
-/

open Set Jacobi.PointClusters Gauge.AxelrodSinger FurtherNotions.StratumCoordinates
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold

variable {m : ℕ} {𝒮 : Finset (Finset (Fin m))}

/-! ### Sums of screens -/

/-- The projections to the screens are additive. -/
theorem screenProjection_add_sum (S : Finset (Fin m)) (b : Fin m → E3) (v : ↥𝒮 → Fin m → E3) :
    screenProjection 𝒮 S (fun i => b i + ∑ T, v T i) =
      fun i => screenProjection 𝒮 S b i + ∑ T, screenProjection 𝒮 S (v T) i := by
  have h := fun A : Finset (Fin m) => blockMean_add_sum A b 1 v
  simp only [Pi.one_apply, one_smul] at h
  funext i
  unfold screenProjection
  split_ifs
  · rw [h, h, Finset.sum_sub_distrib]
    abel
  · simp

/-- The screens of a sum of screens and a configuration constant on the sets of the family. -/
theorem screenProjection_sum_screens (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)
    {b : Fin m → E3} (hb : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, b i = b j) {v : ↥𝒮 → Fin m → E3}
    (hv : ∀ S, IsScreen 𝒮 S.1 (v S)) (S : ↥𝒮) :
    screenProjection 𝒮 S.1 (fun i => b i + ∑ T, v T i) = v S := by
  rw [screenProjection_add_sum]
  funext i
  have hb0 : screenProjection 𝒮 S.1 b i = 0 := by
    rcases S.1.eq_empty_or_nonempty with h | ⟨k, hk⟩
    · exact if_neg (h ▸ Finset.notMem_empty i)
    · exact (screenProjection_smul (v := 0) (κ := 0) (a := b k)
        (fun j hj => by rw [zero_smul, add_zero, hb S.1 S.2 j hj k hk]) i).trans (zero_smul ℝ _)
  rw [hb0, zero_add, Finset.sum_eq_single S (fun T _ hT => by
    rw [(hv T).screenProjection_of_ne hn S.2 T.2 fun e => hT (Subtype.ext e.symm), Pi.zero_apply])
      fun e => absurd (Finset.mem_univ _) e, (hv S).screenProjection_self]

/-- The means of a sum of screens and a configuration constant on the sets of the family. -/
theorem blockMean_sum_screens (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)
    {b : Fin m → E3} (hb : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, b i = b j) {v : ↥𝒮 → Fin m → E3}
    (hv : ∀ S, IsScreen 𝒮 S.1 (v S)) (i : Fin m) :
    blockMean (nestedBlock 𝒮 i) (fun i => b i + ∑ T, v T i) = b i := by
  have h := blockMean_add_sum (nestedBlock 𝒮 i) b 1 v
  simp only [Pi.one_apply, one_smul] at h
  rw [h, Finset.sum_eq_zero fun T _ =>
    (hv T).blockMean_eq_zero (subset_nestedBlock_or_disjoint hn T.2 i), add_zero,
    blockMean_nestedBlock hb]

/-- A screen is orthogonal to the configurations that are constant on its set. -/
theorem IsScreen.sum_inner_eq_zero_of_const {S : Finset (Fin m)} {w y : Fin m → E3}
    (h : IsScreen 𝒮 S w) (hy : ∀ i ∈ S, ∀ j ∈ S, y i = y j) : ∑ i, ⟪w i, y i⟫ = 0 := by
  rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [h.eq_zero i hi,
    inner_zero_left]]
  rcases S.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · rfl
  · rw [Finset.sum_congr rfl fun i hi => by rw [hy i hi k hk], ← sum_inner, h.sum_eq_zero,
      inner_zero_left]

/-- The screens of different sets are orthogonal. -/
theorem IsScreen.sum_inner_eq_zero (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)
    {S T : Finset (Fin m)} {w w' : Fin m → E3} (h : IsScreen 𝒮 S w) (h' : IsScreen 𝒮 T w')
    (hS : S ∈ 𝒮) (hT : T ∈ 𝒮) (hne : S ≠ T) : ∑ i, ⟪w i, w' i⟫ = 0 := by
  rcases hn S hS T hT with hST | hTS | hST
  · exact h.sum_inner_eq_zero_of_const (h'.constant S hS (hST.ssubset_of_ne hne))
  · simp only [real_inner_comm (w' _)]
    exact h'.sum_inner_eq_zero_of_const (h.constant T hT (hTS.ssubset_of_ne hne.symm))
  · exact h.sum_inner_eq_zero_of_const fun i hi j hj => by
      rw [h'.eq_zero i (Finset.disjoint_left.1 hST hi),
        h'.eq_zero j (Finset.disjoint_left.1 hST hj)]

/-! ### Families of screens -/

/-- A nested family of sets of points with a screen of norm one for each of its sets. -/
structure ScreenFamily (m : ℕ) where
  /-- The sets of the family. -/
  sets : Finset (Finset (Fin m))
  /-- Every set has at least two points. -/
  two_le_card : ∀ S ∈ sets, 2 ≤ S.card
  /-- Any two sets are nested or disjoint. -/
  nested : ∀ S ∈ sets, ∀ T ∈ sets, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T
  /-- The screens of the sets. -/
  screen : ↥sets → Fin m → E3
  /-- They are screens. -/
  isScreen : ∀ S, IsScreen sets S.1 (screen S)
  /-- They have norm one. -/
  sum_norm_sq : ∀ S, ∑ i, ‖screen S i‖ ^ 2 = 1

namespace ScreenFamily

variable (F : ScreenFamily m)

/-- The component of a configuration along the screen of a set. -/
def scale (S : ↥F.sets) : (Fin m → E3) →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ (F.screen S i)).comp (ContinuousLinearMap.proj i)

theorem scale_apply (S : ↥F.sets) (y : Fin m → E3) : F.scale S y = ∑ i, ⟪F.screen S i, y i⟫ := by
  simp [scale]

theorem scale_screen (S : ↥F.sets) : F.scale S (F.screen S) = 1 := by
  simp only [scale_apply, real_inner_self_eq_norm_sq, F.sum_norm_sq]

variable {F}

theorem scale_eq_zero {S T : ↥F.sets} {w : Fin m → E3} (hw : IsScreen F.sets T.1 w) (hne : S ≠ T) :
    F.scale S w = 0 := by
  rw [scale_apply]
  exact (F.isScreen S).sum_inner_eq_zero F.nested hw S.2 T.2 fun e => hne (Subtype.ext e)

/-- The component along a screen of a sum of screens and a configuration constant on the sets. -/
theorem scale_sum_screens {b : Fin m → E3} (hb : ∀ S ∈ F.sets, ∀ i ∈ S, ∀ j ∈ S, b i = b j)
    {v : ↥F.sets → Fin m → E3} (hv : ∀ S, IsScreen F.sets S.1 (v S)) (S : ↥F.sets) :
    F.scale S (fun i => b i + ∑ T, v T i) = F.scale S (v S) := by
  have h1 : (fun i => b i + ∑ T, v T i) = b + ∑ T, v T := funext fun i => by simp
  have h2 : F.scale S b = 0 := by
    rw [scale_apply]
    exact (F.isScreen S).sum_inner_eq_zero_of_const (hb S.1 S.2)
  rw [h1, map_add, h2, zero_add, map_sum, Finset.sum_eq_single S
    (fun T _ hT => scale_eq_zero (hv T) hT.symm) fun e => absurd (Finset.mem_univ _) e]

variable (F)

/-- The parameters `q` are coordinates for the family: the positions are constant on its sets and
the screens have component one along the fixed screens. -/
structure IsCoordinates (q : StratumParameters F.sets) : Prop where
  /-- The positions are constant on the sets. -/
  constant : ∀ S ∈ F.sets, ∀ i ∈ S, ∀ j ∈ S, q.1 i = q.1 j
  /-- The screens are screens. -/
  isScreen : ∀ S, IsScreen F.sets S.1 (q.2.1 S)
  /-- Their component along the fixed screens is one. -/
  scale_eq_one : ∀ S, F.scale S (q.2.1 S) = 1

/-- The configuration with given coordinates. -/
def encode (q : StratumParameters F.sets) (i : Fin m) : E3 :=
  q.1 i + ∑ S, (q.2.1 S + (q.2.2 S - 1) • F.screen S) i

/-- The coordinates of a configuration. -/
def decode (y : Fin m → E3) : StratumParameters F.sets :=
  (fun i => blockMean (nestedBlock F.sets i) y,
    fun S => screenProjection F.sets S.1 y + (1 - F.scale S y) • F.screen S, fun S => F.scale S y)

theorem encode_decode (y : Fin m → E3) : F.encode (F.decode y) = y := by
  funext i
  refine Eq.trans ?_ (eq_blockMean_add_sum y F.nested i).symm
  rw [encode, ← Finset.sum_coe_sort F.sets fun S => screenProjection F.sets S y i]
  refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
  simp only [decode, Pi.add_apply, Pi.smul_apply, add_assoc, ← add_smul]
  simp

/-- The component along a screen is that of the projection to the screens of the set. -/
theorem scale_screenProjection (S : ↥F.sets) (y : Fin m → E3) :
    F.scale S (screenProjection F.sets S.1 y) = F.scale S y := by
  have h3 : y = fun i => blockMean (nestedBlock F.sets i) y +
      ∑ T : ↥F.sets, screenProjection F.sets T.1 y i := funext fun i => by
    rw [Finset.sum_coe_sort F.sets fun S => screenProjection F.sets S y i]
    exact eq_blockMean_add_sum y F.nested i
  conv_rhs => rw [h3]
  exact (scale_sum_screens (b := fun i => blockMean (nestedBlock F.sets i) y)
    (fun S hS i hi j hj => congrArg (blockMean · y) (nestedBlock_congr F.nested hS hi hj))
    (fun S => isScreen_screenProjection F.nested S.1 y) S).symm

theorem isCoordinates_decode (y : Fin m → E3) : F.IsCoordinates (F.decode y) := by
  refine ⟨fun S hS i hi j hj => congrArg (blockMean · y) (nestedBlock_congr F.nested hS hi hj),
    fun S => (isScreen_screenProjection F.nested S.1 y).add ((F.isScreen S).smul _), fun S => ?_⟩
  show F.scale S (_ + _ • _) = 1
  rw [map_add, map_smul, F.scale_screen, F.scale_screenProjection, smul_eq_mul, mul_one,
    add_sub_cancel]

variable {F}

theorem decode_encode {q : StratumParameters F.sets} (hq : F.IsCoordinates q) :
    F.decode (F.encode q) = q := by
  have h1 : ∀ S, IsScreen F.sets S.1 (q.2.1 S + (q.2.2 S - 1) • F.screen S) := fun S =>
    (hq.isScreen S).add ((F.isScreen S).smul _)
  have h2 : ∀ S, F.scale S (F.encode q) = q.2.2 S := fun S => by
    refine (scale_sum_screens hq.constant h1 S).trans ?_
    rw [map_add, map_smul, hq.scale_eq_one, F.scale_screen, smul_eq_mul, mul_one, add_sub_cancel]
  refine Prod.ext (funext fun i => blockMean_sum_screens F.nested hq.constant h1 i)
    (Prod.ext (funext fun S => ?_) (funext h2))
  show screenProjection F.sets S.1 (F.encode q) + (1 - F.scale S (F.encode q)) • F.screen S = _
  rw [h2, show F.encode q = fun i => q.1 i + ∑ S, (q.2.1 S + (q.2.2 S - 1) • F.screen S) i from rfl,
    screenProjection_sum_screens F.nested hq.constant h1 S, add_assoc, ← add_smul]
  simp

theorem contDiff_encode : ContDiff ℝ ∞ F.encode := by
  refine contDiff_pi.2 fun i => ?_
  unfold encode
  fun_prop

theorem contDiff_decode : ContDiff ℝ ∞ F.decode := by
  refine (contDiff_pi.2 fun i => contDiff_blockMean _).prodMk
    ((contDiff_pi.2 fun S => contDiff_pi.2 fun i => ?_).prodMk
      (contDiff_pi.2 fun S => (F.scale S).contDiff))
  exact (contDiff_screenProjection S.1 i).add
    ((contDiff_const.sub (F.scale S).contDiff).smul contDiff_const)

end ScreenFamily

end Manifold

end
