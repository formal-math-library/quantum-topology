/-
The standard closed surface of genus `g₁ + g₂` is the union of a surface of type `(g₁, 1, 0)` and
a surface of type `(g₂, 1, 0)` along a circle.
-/
import Canon.Lemmas.Surface.RoundDouble
import Canon.Lemmas.Surface.DiscShrink
import Canon.Lemmas.Surface.PlanarType

/-!
# The standard surface as a sum along a circle

* `Surface.exists_cut_standard`: the standard closed surface of genus `g₁ + g₂` is the union of
  two closed subsets `L` and `R`, of types `(g₁, 1, 0)` and `(g₂, 1, 0)`, which meet in an
  embedded circle `c`; and a homeomorphism `μ` of the surface preserves `R` and reverses the
  circle: `μ (c z) = c z⁻¹`.

The model is the double of the closed unit disc with `g₁` round holes in the strip
`-9/10 < x < -1/2` and `g₂` round holes in the strip `1/2 < x < 9/10`, which is the standard
surface of genus `g₁ + g₂` by `Surface.nonempty_homeomorph_doubleSet_roundProfile`.  The cut is
by the plane `x = 0`, and `μ` is the reflection `z ↦ -z` which exchanges the two sheets.

* `Surface.exists_circle_doubleSet`: the section of a double by the plane `x = 0` is an embedded
  circle, reversed by the reflection.
* `Surface.exists_isOpenEmbedding_doubleSet_front`: the part `x > 0` of a double which has no
  hole in the half-plane `x > -1/2` is a disc: after rescaling the heights it is the front
  hemisphere of the round sphere.
* `Surface.isOfType_doubleSet_roundProfile_left`, `Surface.isOfType_doubleSet_roundProfile_right`:
  so the part `x ≤ 0` of the double of a disc with `g` round holes in the half-plane `x ≤ -1/2`
  has type `(g, 1, 0)`, and likewise on the right.
* `Surface.isOfType_doubleSet_append_left`, `Surface.isOfType_doubleSet_append_right`: with two
  clusters of holes, the half `x ≤ 0` of the double is, after rescaling the heights by the
  factors of the holes on the right, the half `x ≤ 0` of the double with the holes on the left
  only.
-/

open Set Metric Topology Function

noncomputable section

namespace Surface

/-! ### The front hemisphere of the sphere -/

/-- The reflection `(x, y, z) ↦ (z, y, x)` of the standard surface of genus zero. -/
def swapZero : standard 0 ≃ₜ standard 0 where
  toFun q := ⟨point₃ ((q : EuclideanSpace ℝ (Fin 3)) 2) ((q : EuclideanSpace ℝ (Fin 3)) 1)
    ((q : EuclideanSpace ℝ (Fin 3)) 0), by
      apply point₃_mem_standard_zero
      have := mem_standard_zero.1 q.2
      linarith⟩
  invFun q := ⟨point₃ ((q : EuclideanSpace ℝ (Fin 3)) 2) ((q : EuclideanSpace ℝ (Fin 3)) 1)
    ((q : EuclideanSpace ℝ (Fin 3)) 0), by
      apply point₃_mem_standard_zero
      have := mem_standard_zero.1 q.2
      linarith⟩
  left_inv q := by
    apply Subtype.ext
    simp only [point₃_zero, point₃_one, point₃_two]
    exact point₃_eta _
  right_inv q := by
    apply Subtype.ext
    simp only [point₃_zero, point₃_one, point₃_two]
    exact point₃_eta _
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_point₃ ?_ ?_ ?_) _
    · exact (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_point₃ ?_ ?_ ?_) _
    · exact (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val

/-- The reflection is an involution. -/
theorem swapZero_swapZero (q : standard 0) : swapZero (swapZero q) = q :=
  swapZero.left_inv q

/-- Some open embedding of the plane into the standard surface of genus zero carries the open
unit disc onto the open front hemisphere `x > 0` and the closed unit disc onto the closed front
hemisphere `x ≥ 0`. -/
theorem exists_isOpenEmbedding_front :
    ∃ D : EuclideanSpace ℝ (Fin 2) → standard 0, IsOpenEmbedding D ∧
      D '' ball 0 1 = {q : standard 0 | 0 < (q : EuclideanSpace ℝ (Fin 3)) 0} ∧
      D '' closedBall 0 1 = {q : standard 0 | 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 0} := by
  refine ⟨fun v => swapZero (stereoUpper v),
    swapZero.isOpenEmbedding.comp isOpenEmbedding_stereoUpper, ?_, ?_⟩
  · rw [← image_image swapZero stereoUpper, image_stereoUpper_ball]
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hq
      exact ⟨swapZero q, hq, swapZero_swapZero q⟩
  · rw [← image_image swapZero stereoUpper, image_stereoUpper_closedBall]
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hq
      exact ⟨swapZero q, hq, swapZero_swapZero q⟩

/-- The standard surface of genus zero is the double of the closed unit disc. -/
theorem standard_zero_eq_doubleSet :
    standard 0 = doubleSet fun w : EuclideanSpace ℝ (Fin 2) => 1 - ‖w‖ ^ 2 := by
  ext q
  rw [mem_standard_zero]
  change _ ↔ q 2 ^ 2 = 1 - ‖planePoint (q 0) (q 1)‖ ^ 2
  rw [norm_sq_fin_two, planePoint_zero, planePoint_one]
  constructor <;> intro h <;> linarith

/-! ### The front cap of a double -/

/-- **The front cap of a double is a disc.**  Let `Φ = ρ (1 - ‖w‖²)` on the half-plane
`x > -1/2`, where `ρ` is positive and continuous there.  Then some open embedding of the plane
into the double of `{Φ ≥ 0}` carries the open unit disc onto the part `x > 0` of the double. -/
theorem exists_isOpenEmbedding_doubleSet_front {Φ ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρc : ContinuousOn ρ {w | -1 / 2 < w 0}) (hρ : ∀ w ∈ {w | -1 / 2 < w 0}, 0 < ρ w)
    (hΦ : ∀ w ∈ {w | -1 / 2 < w 0}, Φ w = ρ w * (1 - ‖w‖ ^ 2)) :
    ∃ D : EuclideanSpace ℝ (Fin 2) → ↥(doubleSet Φ), IsOpenEmbedding D ∧
      D '' ball 0 1 = {q : ↥(doubleSet Φ) | 0 < (q : EuclideanSpace ℝ (Fin 3)) 0} := by
  -- the front hemisphere, with a chart inside the part `x > -1/2` of the sphere
  obtain ⟨D₀, hD₀, hball₀, hcball₀⟩ := exists_isOpenEmbedding_front
  have hO₀ : IsOpen {q : standard 0 | -1 / 2 < (q : EuclideanSpace ℝ (Fin 3)) 0} :=
    isOpen_lt continuous_const
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val)
  obtain ⟨D₁, hD₁, hrange₁, -, hball₁, -, -⟩ := exists_isOpenEmbedding_range_subset hD₀ hO₀
    (by
      rw [hcball₀]
      intro q hq
      have hq' : 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 0 := hq
      change -1 / 2 < (q : EuclideanSpace ℝ (Fin 3)) 0
      linarith)
  rw [hball₀] at hball₁
  -- the sphere as a double, and the parts `x > -1/2` of the two doubles
  let j₀ : ↥(standard 0) ≃ₜ ↥(doubleSet fun w : EuclideanSpace ℝ (Fin 2) => 1 - ‖w‖ ^ 2) :=
    Homeomorph.setCongr standard_zero_eq_doubleSet
  let e := doubleRescale hρc hρ hΦ
  have hOΦ : IsOpen {q : ↥(doubleSet Φ) |
      (doubleBase q : EuclideanSpace ℝ (Fin 2)) ∈ {w : EuclideanSpace ℝ (Fin 2) | -1 / 2 < w 0}} :=
    isOpen_lt continuous_const
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val)
  have hOS : IsOpen {q : ↥(doubleSet fun w : EuclideanSpace ℝ (Fin 2) => 1 - ‖w‖ ^ 2) |
      (doubleBase q : EuclideanSpace ℝ (Fin 2)) ∈ {w : EuclideanSpace ℝ (Fin 2) | -1 / 2 < w 0}} :=
    isOpen_lt continuous_const
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val)
  let D₂ : EuclideanSpace ℝ (Fin 2) → ↥{q : ↥(doubleSet fun w : EuclideanSpace ℝ (Fin 2) =>
      1 - ‖w‖ ^ 2) | (doubleBase q : EuclideanSpace ℝ (Fin 2)) ∈
        {w : EuclideanSpace ℝ (Fin 2) | -1 / 2 < w 0}} :=
    fun v => ⟨j₀ (D₁ v), hrange₁ (mem_range_self v)⟩
  have hD₂ : IsOpenEmbedding D₂ :=
    IsOpenEmbedding.of_comp _ hOS.isOpenEmbedding_subtypeVal (j₀.isOpenEmbedding.comp hD₁)
  refine ⟨fun v => (e.symm (D₂ v) : ↥(doubleSet Φ)),
    hOΦ.isOpenEmbedding_subtypeVal.comp (e.symm.isOpenEmbedding.comp hD₂), ?_⟩
  have hzero : ∀ q, ((e.symm q : ↥(doubleSet Φ)) : EuclideanSpace ℝ (Fin 3)) 0 =
      ((q : ↥(doubleSet fun w : EuclideanSpace ℝ (Fin 2) => 1 - ‖w‖ ^ 2)) :
        EuclideanSpace ℝ (Fin 3)) 0 := fun q => rfl
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h1 : D₁ v ∈ {q : standard 0 | 0 < (q : EuclideanSpace ℝ (Fin 3)) 0} :=
      hball₁ ▸ mem_image_of_mem D₁ hv
    change 0 < ((e.symm (D₂ v) : ↥(doubleSet Φ)) : EuclideanSpace ℝ (Fin 3)) 0
    rw [hzero]
    exact h1
  · intro hq
    have hq' : 0 < (q : EuclideanSpace ℝ (Fin 3)) 0 := hq
    have hqA : (doubleBase q : EuclideanSpace ℝ (Fin 2)) ∈
        {w : EuclideanSpace ℝ (Fin 2) | -1 / 2 < w 0} := by
      change -1 / 2 < (q : EuclideanSpace ℝ (Fin 3)) 0
      linarith
    have h1 : j₀.symm (e ⟨q, hqA⟩ : ↥(doubleSet fun w : EuclideanSpace ℝ (Fin 2) =>
        1 - ‖w‖ ^ 2)) ∈ D₁ '' ball 0 1 := by
      rw [hball₁]
      exact hq'
    obtain ⟨v, hv, hvq⟩ := h1
    refine ⟨v, hv, ?_⟩
    have h2 : D₂ v = e ⟨q, hqA⟩ := by
      apply Subtype.ext
      change j₀ (D₁ v) = _
      rw [hvq, j₀.apply_symm_apply]
    change (e.symm (D₂ v) : ↥(doubleSet Φ)) = q
    rw [h2, e.symm_apply_apply]

/-- The complement of an open disc in a space homeomorphic to the standard surface of genus `g`
has type `(g, 1, 0)`. -/
theorem isOfType_compl_image_ball {X : Type*} [TopologicalSpace X] {g : ℕ}
    (e : X ≃ₜ standard g) {D : EuclideanSpace ℝ (Fin 2) → X} (hD : IsOpenEmbedding D) :
    IsOfType ↥(D '' ball 0 1)ᶜ g 1 0 := by
  refine ⟨fun _ => e ∘ D, ∅, fun _ => e.isOpenEmbedding.comp hD,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => by simp, rfl,
    ⟨e.subtype fun x => ?_⟩⟩
  rw [iUnion_const, Finset.coe_empty, union_empty, image_comp, mem_compl_iff, mem_compl_iff,
    e.injective.mem_set_image]

/-! ### The product of the factors of the holes -/

section Holes

variable {g : ℕ} {a : Fin g → EuclideanSpace ℝ (Fin 2)} {r : Fin g → ℝ}

/-- The product `∏ i, (‖w - a i‖² - r i ²)` of the factors of the round holes. -/
def holeProduct (a : Fin g → EuclideanSpace ℝ (Fin 2)) (r : Fin g → ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∏ i, (‖w - a i‖ ^ 2 - r i ^ 2)

/-- The profile of a round-holed disc is the factor of the unit disc times the product of the
factors of the holes. -/
theorem roundProfile_eq_mul_holeProduct (a : Fin g → EuclideanSpace ℝ (Fin 2)) (r : Fin g → ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : roundProfile a r w = (1 - ‖w‖ ^ 2) * holeProduct a r w :=
  rfl

/-- The product of the factors of the holes is continuous. -/
theorem continuous_holeProduct (a : Fin g → EuclideanSpace ℝ (Fin 2)) (r : Fin g → ℝ) :
    Continuous (holeProduct a r) := by
  unfold holeProduct
  fun_prop

/-- The product of the factors of the holes is positive off the closed round discs. -/
theorem holeProduct_pos (hr : ∀ i, 0 < r i) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : ∀ i, r i < dist w (a i)) : 0 < holeProduct a r w :=
  Finset.prod_pos fun i _ => not_le.1 fun h =>
    absurd ((norm_sq_sub_sq_nonpos_iff hr w i).1 h) (not_le.2 (hw i))

/-- The absolute value of the first coordinate of a point of the plane is at most its norm. -/
theorem abs_apply_zero_le_norm (w : EuclideanSpace ℝ (Fin 2)) : |w 0| ≤ ‖w‖ := by
  have h := norm_sq_fin_two w
  exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w 1)]) (norm_nonneg w)

/-- A point with `x ≥ x₀` lies off every closed round disc contained in `x < x₀`. -/
theorem lt_dist_of_add_lt {w c : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (h : c 0 + ρ < w 0) :
    ρ < dist w c := by
  have h1 := abs_apply_zero_le_norm (w - c)
  have h2 : (w - c) 0 = w 0 - c 0 := rfl
  rw [h2] at h1
  rw [dist_eq_norm]
  linarith [le_abs_self (w 0 - c 0)]

/-- A point with `x ≤ x₀` lies off every closed round disc contained in `x > x₀`. -/
theorem lt_dist_of_lt_sub {w c : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (h : w 0 < c 0 - ρ) :
    ρ < dist w c := by
  have h1 := abs_apply_zero_le_norm (w - c)
  have h2 : (w - c) 0 = w 0 - c 0 := rfl
  rw [h2] at h1
  rw [dist_eq_norm]
  linarith [neg_abs_le (w 0 - c 0)]

/-- **The left half of a double with holes on the left.**  If all the closed round holes lie in
the half-plane `x ≤ -1/2`, the part `x ≤ 0` of the double of the round-holed disc with `g` holes
has type `(g, 1, 0)`: the other part is a disc. -/
theorem isOfType_doubleSet_roundProfile_left (hr : ∀ i, 0 < r i) (hin : ∀ i, ‖a i‖ + r i < 1)
    (hdisj : Pairwise fun i j => r i + r j < dist (a i) (a j))
    (hleft : ∀ i, (a i) 0 + r i ≤ -1 / 2) :
    IsOfType ↥{q : ↥(doubleSet (roundProfile a r)) | (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ 0}
      g 1 0 := by
  obtain ⟨e⟩ := nonempty_homeomorph_doubleSet_roundProfile a r hr hin hdisj
  obtain ⟨D, hD, hball⟩ := exists_isOpenEmbedding_doubleSet_front (Φ := roundProfile a r)
    (ρ := holeProduct a r) (continuous_holeProduct a r).continuousOn
    (fun w hw => holeProduct_pos hr fun i => lt_dist_of_add_lt (lt_of_le_of_lt (hleft i) hw))
    (fun w _ => mul_comm _ _)
  have h := isOfType_compl_image_ball e hD
  rw [hball] at h
  refine h.of_homeomorph (Homeomorph.setCongr ?_)
  ext q
  simp

end Holes

/-! ### Two clusters of holes -/

section Clusters

variable {g₁ g₂ : ℕ} {a₁ : Fin g₁ → EuclideanSpace ℝ (Fin 2)} {r₁ : Fin g₁ → ℝ}
  {a₂ : Fin g₂ → EuclideanSpace ℝ (Fin 2)} {r₂ : Fin g₂ → ℝ}

/-- The radii of two systems of round holes put together are positive. -/
theorem append_radius_pos (hr₁ : ∀ i, 0 < r₁ i) (hr₂ : ∀ i, 0 < r₂ i) (i : Fin (g₁ + g₂)) :
    0 < Fin.append r₁ r₂ i := by
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hr₁ i
  | right i => rw [Fin.append_right]; exact hr₂ i

/-- The closed discs of two systems of round holes put together lie in the open unit disc. -/
theorem append_norm_add_lt (h₁ : ∀ i, ‖a₁ i‖ + r₁ i < 1) (h₂ : ∀ i, ‖a₂ i‖ + r₂ i < 1)
    (i : Fin (g₁ + g₂)) : ‖Fin.append a₁ a₂ i‖ + Fin.append r₁ r₂ i < 1 := by
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left, Fin.append_left]; exact h₁ i
  | right i => rw [Fin.append_right, Fin.append_right]; exact h₂ i

/-- The closed discs of two systems of round holes put together are pairwise disjoint when
those of each system are and no disc of the first meets a disc of the second. -/
theorem append_pairwise (h₁ : Pairwise fun i j => r₁ i + r₁ j < dist (a₁ i) (a₁ j))
    (h₂ : Pairwise fun i j => r₂ i + r₂ j < dist (a₂ i) (a₂ j))
    (h₁₂ : ∀ i j, r₁ i + r₂ j < dist (a₁ i) (a₂ j)) :
    Pairwise fun i j => Fin.append r₁ r₂ i + Fin.append r₁ r₂ j <
      dist (Fin.append a₁ a₂ i) (Fin.append a₁ a₂ j) := by
  intro i j hij
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      exact h₁ fun h => hij (congrArg _ h)
    | right j =>
      simp only [Fin.append_left, Fin.append_right]
      exact h₁₂ i j
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left, Fin.append_right]
      rw [add_comm, dist_comm]
      exact h₁₂ j i
    | right j =>
      simp only [Fin.append_right]
      exact h₂ fun h => hij (congrArg _ h)

/-- The product of the factors of the holes of two systems put together. -/
theorem holeProduct_append (a₁ : Fin g₁ → EuclideanSpace ℝ (Fin 2)) (r₁ : Fin g₁ → ℝ)
    (a₂ : Fin g₂ → EuclideanSpace ℝ (Fin 2)) (r₂ : Fin g₂ → ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    holeProduct (Fin.append a₁ a₂) (Fin.append r₁ r₂) w =
      holeProduct a₁ r₁ w * holeProduct a₂ r₂ w := by
  unfold holeProduct
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

end Clusters

/-! ### A cluster of holes on the left -/

section Left

/-- The abscissa `-9/10 + (2 i + 1) / (5 n)` of the centre of the `i`-th of `n` round holes in
the strip `-9/10 < x < -1/2`. -/
def leftAbscissa (n : ℕ) (i : Fin n) : ℝ := -9 / 10 + (2 * (i : ℝ) + 1) / (5 * n)

/-- The common radius `1 / (15 n)` of `n` round holes in the strip `-9/10 < x < -1/2`. -/
def leftRadius (n : ℕ) : ℝ := 1 / (15 * (n : ℝ))

variable {n : ℕ}

/-- The radius of the holes is positive (when there is a hole). -/
theorem leftRadius_pos (i : Fin n) : 0 < leftRadius n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos i)
  unfold leftRadius
  positivity

/-- The abscissa of a centre is `-9/10` plus an odd multiple of three radii. -/
theorem leftAbscissa_eq (i : Fin n) :
    leftAbscissa n i = -9 / 10 + (2 * (i : ℝ) + 1) * (3 * leftRadius n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos i)
  unfold leftAbscissa leftRadius
  field_simp
  ring

/-- Fifteen radii times the number of holes make one. -/
theorem cast_add_one_mul_leftRadius_le (i : Fin n) : ((i : ℝ) + 1) * leftRadius n ≤ 1 / 15 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos i)
  have hi : (i : ℝ) + 1 ≤ n := by
    have := i.isLt
    exact_mod_cast this
  unfold leftRadius
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Every closed hole lies in the half-plane `x ≤ -1/2`. -/
theorem leftAbscissa_add_leftRadius_le (i : Fin n) : leftAbscissa n i + leftRadius n ≤ -1 / 2 := by
  have h1 := cast_add_one_mul_leftRadius_le i
  have h2 := leftRadius_pos i
  rw [leftAbscissa_eq]
  linarith

/-- Every closed hole lies in the half-plane `x > -9/10`. -/
theorem lt_leftAbscissa_sub_leftRadius (i : Fin n) : -9 / 10 < leftAbscissa n i - leftRadius n := by
  have h2 := leftRadius_pos i
  have h3 : (0 : ℝ) ≤ (i : ℝ) * leftRadius n := mul_nonneg (Nat.cast_nonneg _) h2.le
  rw [leftAbscissa_eq]
  linarith

/-- The centres of two distinct holes are at least six radii apart. -/
theorem six_mul_leftRadius_le_abs_sub {i j : Fin n} (hij : i ≠ j) :
    6 * leftRadius n ≤ |leftAbscissa n i - leftAbscissa n j| := by
  have hr := leftRadius_pos i
  have e : leftAbscissa n i - leftAbscissa n j = 6 * leftRadius n * ((i : ℝ) - (j : ℝ)) := by
    rw [leftAbscissa_eq, leftAbscissa_eq]
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 6 * leftRadius n)]
  have : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    have hne : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
      intro h0
      apply hij
      ext
      omega
    have := Int.one_le_abs hne
    have h' : ((1 : ℤ) : ℝ) ≤ ((|((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| : ℤ) : ℝ) := by
      exact_mod_cast this
    simpa using h'
  nlinarith

end Left

/-! ### The section by the plane `x = 0` -/

section Circle

variable {Φ ρ : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- **The section of a double by the plane `x = 0`.**  Let `Φ = ρ (1 - ‖w‖²)` on the line
`x = 0`, where `ρ` is continuous and positive there.  Then the part `x = 0` of the double of
`{Φ ≥ 0}` is an embedded circle, and the reflection which exchanges the sheets reverses it. -/
theorem exists_circle_doubleSet (hρc : Continuous ρ)
    (hρ : ∀ w : EuclideanSpace ℝ (Fin 2), w 0 = 0 → 0 < ρ w)
    (hΦ : ∀ w : EuclideanSpace ℝ (Fin 2), w 0 = 0 → Φ w = ρ w * (1 - ‖w‖ ^ 2)) :
    ∃ c : Circle → ↥(doubleSet Φ), Continuous c ∧ Injective c ∧
      range c = {q : ↥(doubleSet Φ) | (q : EuclideanSpace ℝ (Fin 3)) 0 = 0} ∧
      ∀ z, doubleFlip Φ (c z) = c z⁻¹ := by
  have hpos : ∀ y : ℝ, 0 < ρ (planePoint 0 y) := fun y => hρ _ rfl
  have hval : ∀ y : ℝ, Φ (planePoint 0 y) = ρ (planePoint 0 y) * (1 - y ^ 2) := by
    intro y
    rw [hΦ _ rfl, norm_sq_fin_two, planePoint_zero, planePoint_one]
    ring
  have hmem : ∀ z : Circle, point₃ 0 (z : ℂ).re ((z : ℂ).im * √(ρ (planePoint 0 (z : ℂ).re))) ∈
      doubleSet Φ := by
    intro z
    change _ ^ 2 = Φ (planePoint _ _)
    simp only [point₃_zero, point₃_one, point₃_two]
    rw [hval, mul_pow, Real.sq_sqrt (hpos _).le]
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    linear_combination ρ (planePoint 0 (z : ℂ).re) * h
  have hre : Continuous fun z : Circle => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun z : Circle => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  refine ⟨fun z => ⟨_, hmem z⟩, ?_, ?_, ?_, ?_⟩
  · refine Continuous.subtype_mk (continuous_point₃ continuous_const hre ?_) _
    exact him.mul (hρc.comp (continuous_planePoint continuous_const hre)).sqrt
  · intro z z' h
    have h' := congrArg Subtype.val h
    have h1 : (z : ℂ).re = (z' : ℂ).re := by
      have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h'
      simpa using this
    have h2 : (z : ℂ).im * √(ρ (planePoint 0 (z : ℂ).re)) =
        (z' : ℂ).im * √(ρ (planePoint 0 (z' : ℂ).re)) := by
      have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h'
      simpa using this
    rw [← h1] at h2
    exact Subtype.ext (Complex.ext h1
      (mul_right_cancel₀ (Real.sqrt_pos.2 (hpos _)).ne' h2))
  · ext q
    constructor
    · rintro ⟨z, rfl⟩
      rfl
    · intro hq
      have hq0 : (q : EuclideanSpace ℝ (Fin 3)) 0 = 0 := hq
      have hq2 : (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 =
          ρ (planePoint 0 ((q : EuclideanSpace ℝ (Fin 3)) 1)) *
            (1 - (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) := by
        rw [← hval, ← hq0]
        exact q.2
      have hs := Real.sqrt_pos.2 (hpos ((q : EuclideanSpace ℝ (Fin 3)) 1))
      have hs2 := Real.sq_sqrt (hpos ((q : EuclideanSpace ℝ (Fin 3)) 1)).le
      have hsq : (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 + ((q : EuclideanSpace ℝ (Fin 3)) 2 /
          √(ρ (planePoint 0 ((q : EuclideanSpace ℝ (Fin 3)) 1)))) ^ 2 = 1 := by
        rw [div_pow, hs2, hq2, mul_div_cancel_left₀ _ (hpos _).ne']
        ring
      have hz : ‖(⟨(q : EuclideanSpace ℝ (Fin 3)) 1, (q : EuclideanSpace ℝ (Fin 3)) 2 /
          √(ρ (planePoint 0 ((q : EuclideanSpace ℝ (Fin 3)) 1)))⟩ : ℂ)‖ = 1 := by
        have h0 : 0 ≤ ‖(⟨(q : EuclideanSpace ℝ (Fin 3)) 1, (q : EuclideanSpace ℝ (Fin 3)) 2 /
          √(ρ (planePoint 0 ((q : EuclideanSpace ℝ (Fin 3)) 1)))⟩ : ℂ)‖ := norm_nonneg _
        have h1 : ‖(⟨(q : EuclideanSpace ℝ (Fin 3)) 1, (q : EuclideanSpace ℝ (Fin 3)) 2 /
          √(ρ (planePoint 0 ((q : EuclideanSpace ℝ (Fin 3)) 1)))⟩ : ℂ)‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simpa [sq] using hsq
        nlinarith
      refine ⟨⟨⟨(q : EuclideanSpace ℝ (Fin 3)) 1, (q : EuclideanSpace ℝ (Fin 3)) 2 /
          √(ρ (planePoint 0 ((q : EuclideanSpace ℝ (Fin 3)) 1)))⟩,
          mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext ?_⟩
      change point₃ 0 ((q : EuclideanSpace ℝ (Fin 3)) 1)
        ((q : EuclideanSpace ℝ (Fin 3)) 2 /
          √(ρ (planePoint 0 ((q : EuclideanSpace ℝ (Fin 3)) 1))) *
          √(ρ (planePoint 0 ((q : EuclideanSpace ℝ (Fin 3)) 1)))) = q
      rw [div_mul_cancel₀ _ hs.ne', ← hq0]
      exact point₃_eta _
  · intro z
    apply Subtype.ext
    have h1 : ((z⁻¹ : Circle) : ℂ).re = (z : ℂ).re := by
      rw [Circle.coe_inv_eq_conj, Complex.conj_re]
    have h2 : ((z⁻¹ : Circle) : ℂ).im = -(z : ℂ).im := by
      rw [Circle.coe_inv_eq_conj, Complex.conj_im]
    change point₃ 0 (z : ℂ).re (-((z : ℂ).im * √(ρ (planePoint 0 (z : ℂ).re)))) =
      point₃ 0 ((z⁻¹ : Circle) : ℂ).re
        (((z⁻¹ : Circle) : ℂ).im * √(ρ (planePoint 0 ((z⁻¹ : Circle) : ℂ).re)))
    rw [h1, h2, neg_mul]

end Circle

/-! ### The two halves of a double with two clusters of holes -/

section Halves

variable {g : ℕ} {a : Fin g → EuclideanSpace ℝ (Fin 2)} {r : Fin g → ℝ}

/-- The profile of the round-holed disc with the opposite centres is the profile at the
opposite point. -/
theorem roundProfile_neg_neg (a : Fin g → EuclideanSpace ℝ (Fin 2)) (r : Fin g → ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    roundProfile (fun i => -a i) r (-w) = roundProfile a r w := by
  unfold roundProfile
  simp only [norm_neg, neg_sub_neg, norm_sub_rev (a _) w]

/-- **The right half of a double with holes on the right.**  If all the closed round holes lie
in the half-plane `x ≥ 1/2`, the part `x ≥ 0` of the double of the round-holed disc with `g`
holes has type `(g, 1, 0)`. -/
theorem isOfType_doubleSet_roundProfile_right (hr : ∀ i, 0 < r i) (hin : ∀ i, ‖a i‖ + r i < 1)
    (hdisj : Pairwise fun i j => r i + r j < dist (a i) (a j))
    (hright : ∀ i, 1 / 2 ≤ (a i) 0 - r i) :
    IsOfType ↥{q : ↥(doubleSet (roundProfile a r)) | 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 0}
      g 1 0 := by
  have hleft := isOfType_doubleSet_roundProfile_left (a := fun i => -a i) (r := r) hr
    (fun i => by rw [norm_neg]; exact hin i)
    (fun i j hij => by
      change r i + r j < dist (-a i) (-a j)
      rw [dist_neg_neg]
      exact hdisj hij)
    (fun i => by
      have h := hright i
      change -(a i) 0 + r i ≤ -1 / 2
      linarith)
  -- the half turn of the plane induces a homeomorphism of the doubles
  let e : ↥{w | 0 ≤ roundProfile a r w} ≃ₜ ↥{w | 0 ≤ roundProfile (fun i => -a i) r w} :=
    (Homeomorph.neg (EuclideanSpace ℝ (Fin 2))).subtype fun w => by
      change 0 ≤ roundProfile a r w ↔ 0 ≤ roundProfile (fun i => -a i) r (-w)
      rw [roundProfile_neg_neg]
  have he : ∀ w : ↥{w | 0 ≤ roundProfile a r w},
      roundProfile a r w = 0 ↔ roundProfile (fun i => -a i) r (e w) = 0 := by
    intro w
    change _ ↔ roundProfile (fun i => -a i) r (-(w : EuclideanSpace ℝ (Fin 2))) = 0
    rw [roundProfile_neg_neg]
  let F := doubleHomeomorph (continuous_roundProfile a r)
    (continuous_roundProfile (fun i => -a i) r) e he
  refine hleft.of_homeomorph (F.subtype fun q => ?_).symm
  change 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 0 ↔ -(q : EuclideanSpace ℝ (Fin 3)) 0 ≤ 0
  rw [neg_nonpos]

variable {g₁ g₂ : ℕ} {a₁ : Fin g₁ → EuclideanSpace ℝ (Fin 2)} {r₁ : Fin g₁ → ℝ}
  {a₂ : Fin g₂ → EuclideanSpace ℝ (Fin 2)} {r₂ : Fin g₂ → ℝ}

/-- The profile of a round-holed disc with two systems of holes put together. -/
theorem roundProfile_append (a₁ : Fin g₁ → EuclideanSpace ℝ (Fin 2)) (r₁ : Fin g₁ → ℝ)
    (a₂ : Fin g₂ → EuclideanSpace ℝ (Fin 2)) (r₂ : Fin g₂ → ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    roundProfile (Fin.append a₁ a₂) (Fin.append r₁ r₂) w =
      (1 - ‖w‖ ^ 2) * (holeProduct a₁ r₁ w * holeProduct a₂ r₂ w) := by
  rw [roundProfile_eq_mul_holeProduct, holeProduct_append]

/-- **The left half of a double with two clusters of holes.**  Let the closed round holes of a
first system lie in the half-plane `x ≤ -1/2` and those of a second system in the half-plane
`x ≥ 1/2`.  Then the part `x ≤ 0` of the double of the disc with all these holes has the type
`(g₁, 1, 0)` given by the number `g₁` of holes of the first system. -/
theorem isOfType_doubleSet_append_left (hr₁ : ∀ i, 0 < r₁ i) (hin₁ : ∀ i, ‖a₁ i‖ + r₁ i < 1)
    (hdisj₁ : Pairwise fun i j => r₁ i + r₁ j < dist (a₁ i) (a₁ j))
    (hleft : ∀ i, (a₁ i) 0 + r₁ i ≤ -1 / 2) (hr₂ : ∀ i, 0 < r₂ i)
    (hright : ∀ i, 1 / 2 ≤ (a₂ i) 0 - r₂ i) :
    IsOfType ↥{q : ↥(doubleSet (roundProfile (Fin.append a₁ a₂) (Fin.append r₁ r₂))) |
      (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ 0} g₁ 1 0 := by
  refine (isOfType_doubleSet_roundProfile_left hr₁ hin₁ hdisj₁ hleft).of_homeomorph
    (doubleRescale (A := {w : EuclideanSpace ℝ (Fin 2) | w 0 ≤ 0}) (ρ := holeProduct a₂ r₂)
      (continuous_holeProduct a₂ r₂).continuousOn (fun w hw => ?_) (fun w _ => ?_)).symm
  · refine holeProduct_pos hr₂ fun i => lt_dist_of_lt_sub ?_
    have h1 : w 0 ≤ 0 := hw
    have h2 := hright i
    linarith
  · rw [roundProfile_append, roundProfile_eq_mul_holeProduct]
    ring

/-- **The right half of a double with two clusters of holes.**  Let the closed round holes of a
first system lie in the half-plane `x ≤ -1/2` and those of a second system in the half-plane
`x ≥ 1/2`.  Then the part `x ≥ 0` of the double of the disc with all these holes has the type
`(g₂, 1, 0)` given by the number `g₂` of holes of the second system. -/
theorem isOfType_doubleSet_append_right (hr₁ : ∀ i, 0 < r₁ i)
    (hleft : ∀ i, (a₁ i) 0 + r₁ i ≤ -1 / 2) (hr₂ : ∀ i, 0 < r₂ i)
    (hin₂ : ∀ i, ‖a₂ i‖ + r₂ i < 1)
    (hdisj₂ : Pairwise fun i j => r₂ i + r₂ j < dist (a₂ i) (a₂ j))
    (hright : ∀ i, 1 / 2 ≤ (a₂ i) 0 - r₂ i) :
    IsOfType ↥{q : ↥(doubleSet (roundProfile (Fin.append a₁ a₂) (Fin.append r₁ r₂))) |
      0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 0} g₂ 1 0 := by
  refine (isOfType_doubleSet_roundProfile_right hr₂ hin₂ hdisj₂ hright).of_homeomorph
    (doubleRescale (A := {w : EuclideanSpace ℝ (Fin 2) | 0 ≤ w 0}) (ρ := holeProduct a₁ r₁)
      (continuous_holeProduct a₁ r₁).continuousOn (fun w hw => ?_) (fun w _ => ?_)).symm
  · refine holeProduct_pos hr₁ fun i => lt_dist_of_add_lt ?_
    have h1 : 0 ≤ w 0 := hw
    have h2 := hleft i
    linarith
  · rw [roundProfile_append, roundProfile_eq_mul_holeProduct]
    ring

end Halves

/-! ### The cut of the standard surface -/

/-- **The standard surface of genus `g₁ + g₂` cut along a circle.**  It is the union of two
closed subsets of types `(g₁, 1, 0)` and `(g₂, 1, 0)` whose intersection is an embedded circle
`c`, and some homeomorphism `μ` of the surface preserves the second piece and reverses the
circle. -/
theorem exists_cut_standard (g₁ g₂ : ℕ) :
    ∃ (L R : Set (standard (g₁ + g₂))) (c : Circle → standard (g₁ + g₂))
      (μ : standard (g₁ + g₂) ≃ₜ standard (g₁ + g₂)),
      IsClosed L ∧ IsClosed R ∧ L ∪ R = univ ∧ Continuous c ∧ Injective c ∧ L ∩ R = range c ∧
        μ '' R = R ∧ (∀ z, μ (c z) = c z⁻¹) ∧ IsOfType ↥L g₁ 1 0 ∧ IsOfType ↥R g₂ 1 0 := by
  -- the model: `g₁` holes on the left and `g₂` holes on the right
  set a₁ : Fin g₁ → EuclideanSpace ℝ (Fin 2) := fun i => !₂[leftAbscissa g₁ i, 0]
  set a₂ : Fin g₂ → EuclideanSpace ℝ (Fin 2) := fun i => !₂[-leftAbscissa g₂ i, 0]
  set r₁ : Fin g₁ → ℝ := fun _ => leftRadius g₁
  set r₂ : Fin g₂ → ℝ := fun _ => leftRadius g₂
  have hr₁ : ∀ i, 0 < r₁ i := fun i => leftRadius_pos i
  have hr₂ : ∀ i, 0 < r₂ i := fun i => leftRadius_pos i
  have hleft : ∀ i, (a₁ i) 0 + r₁ i ≤ -1 / 2 := fun i => leftAbscissa_add_leftRadius_le i
  have hright : ∀ i, 1 / 2 ≤ (a₂ i) 0 - r₂ i := fun i => by
    have h := leftAbscissa_add_leftRadius_le i
    change 1 / 2 ≤ -leftAbscissa g₂ i - leftRadius g₂
    linarith
  have hin₁ : ∀ i, ‖a₁ i‖ + r₁ i < 1 := fun i => by
    have h1 := leftAbscissa_add_leftRadius_le i
    have h2 := lt_leftAbscissa_sub_leftRadius i
    have h3 := leftRadius_pos i
    change ‖(!₂[leftAbscissa g₁ i, 0] : EuclideanSpace ℝ (Fin 2))‖ + leftRadius g₁ < 1
    rw [norm_axis_point, abs_of_neg (by linarith)]
    linarith
  have hin₂ : ∀ i, ‖a₂ i‖ + r₂ i < 1 := fun i => by
    have h1 := leftAbscissa_add_leftRadius_le i
    have h2 := lt_leftAbscissa_sub_leftRadius i
    have h3 := leftRadius_pos i
    change ‖(!₂[-leftAbscissa g₂ i, 0] : EuclideanSpace ℝ (Fin 2))‖ + leftRadius g₂ < 1
    rw [norm_axis_point, abs_of_pos (by linarith)]
    linarith
  have hdisj₁ : Pairwise fun i j => r₁ i + r₁ j < dist (a₁ i) (a₁ j) := fun i j hij => by
    have h := six_mul_leftRadius_le_abs_sub hij
    have h3 := leftRadius_pos i
    change leftRadius g₁ + leftRadius g₁ < dist (!₂[leftAbscissa g₁ i, 0] :
      EuclideanSpace ℝ (Fin 2)) !₂[leftAbscissa g₁ j, 0]
    rw [dist_axis_point]
    linarith
  have hdisj₂ : Pairwise fun i j => r₂ i + r₂ j < dist (a₂ i) (a₂ j) := fun i j hij => by
    have h := six_mul_leftRadius_le_abs_sub hij
    have h3 := leftRadius_pos i
    change leftRadius g₂ + leftRadius g₂ < dist (!₂[-leftAbscissa g₂ i, 0] :
      EuclideanSpace ℝ (Fin 2)) !₂[-leftAbscissa g₂ j, 0]
    rw [dist_axis_point, neg_sub_neg, abs_sub_comm]
    linarith
  have hcross : ∀ i j, r₁ i + r₂ j < dist (a₁ i) (a₂ j) := fun i j => by
    have h1 := leftAbscissa_add_leftRadius_le i
    have h2 := leftAbscissa_add_leftRadius_le j
    have h3 := leftRadius_pos i
    have h4 := leftRadius_pos j
    change leftRadius g₁ + leftRadius g₂ < dist (!₂[leftAbscissa g₁ i, 0] :
      EuclideanSpace ℝ (Fin 2)) !₂[-leftAbscissa g₂ j, 0]
    rw [dist_axis_point, abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  set a := Fin.append a₁ a₂ with ha
  set r := Fin.append r₁ r₂ with hr
  have hrpos : ∀ i, 0 < r i := append_radius_pos hr₁ hr₂
  have hin : ∀ i, ‖a i‖ + r i < 1 := append_norm_add_lt hin₁ hin₂
  have hdisj : Pairwise fun i j => r i + r j < dist (a i) (a j) :=
    append_pairwise hdisj₁ hdisj₂ hcross
  obtain ⟨e⟩ := nonempty_homeomorph_doubleSet_roundProfile a r hrpos hin hdisj
  -- the section by the plane `x = 0`
  obtain ⟨c, hc, hcinj, hcrange, hcflip⟩ := exists_circle_doubleSet (Φ := roundProfile a r)
    (ρ := holeProduct a r) (continuous_holeProduct a r)
    (fun w hw => by
      rw [ha, hr, holeProduct_append]
      refine mul_pos (holeProduct_pos hr₁ fun i => lt_dist_of_add_lt ?_)
        (holeProduct_pos hr₂ fun i => lt_dist_of_lt_sub ?_)
      · have := hleft i
        linarith
      · have := hright i
        linarith)
    (fun w _ => mul_comm _ _)
  have hL := isOfType_doubleSet_append_left hr₁ hin₁ hdisj₁ hleft hr₂ hright
  have hR := isOfType_doubleSet_append_right hr₁ hleft hr₂ hin₂ hdisj₂ hright
  rw [← ha, ← hr] at hL hR
  set L' : Set ↥(doubleSet (roundProfile a r)) :=
    {q | (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ 0} with hL'
  set R' : Set ↥(doubleSet (roundProfile a r)) :=
    {q | 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 0} with hR'
  have hcoord : Continuous fun q : ↥(doubleSet (roundProfile a r)) =>
      (q : EuclideanSpace ℝ (Fin 3)) 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val
  have hflipR : doubleFlip (roundProfile a r) '' R' = R' := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hq
      exact ⟨doubleFlip (roundProfile a r) q, hq, (doubleFlip (roundProfile a r)).left_inv q⟩
  refine ⟨e '' L', e '' R', fun z => e (c z),
    e.symm.trans ((doubleFlip (roundProfile a r)).trans e), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact e.isClosed_image.2 (isClosed_le hcoord continuous_const)
  · exact e.isClosed_image.2 (isClosed_le continuous_const hcoord)
  · rw [← image_union, ← e.surjective.range_eq, ← image_univ]
    congr 1
    ext q
    simp only [hL', hR', mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  · exact e.continuous.comp hc
  · exact e.injective.comp hcinj
  · rw [← image_inter e.injective, range_comp' e c]
    congr 1
    rw [hcrange]
    ext q
    simp only [hL', hR', mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  · rw [image_image]
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rw [← image_image e, hflipR]
  · intro z
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hcflip]
  · exact hL.of_homeomorph (e.image L')
  · exact hR.of_homeomorph (e.image R')

end Surface
