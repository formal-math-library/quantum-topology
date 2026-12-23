/-
Doubles of round-holed discs: the double of the closed unit disc with `g` open round discs
removed is the standard closed surface of genus `g`, wherever the discs are.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.HoledTorus
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.StandardSurface
import Canon.Lemmas.Surface.TypeNormalForm

/-!
# Doubles of round-holed discs

The standard closed surface `Surface.standard g` is the double of the closed unit disc with `g`
round holes in a fixed position.  The position of the holes does not matter:

* `Surface.doubleSet Φ`: the subset `z² = Φ (x, y)` of `ℝ³`, the double of `{Φ ≥ 0}` along
  `{Φ = 0}`.
* `Surface.doubleHomeomorph`: a homeomorphism from `{Φ ≥ 0}` onto `{Ψ ≥ 0}` which matches the
  zeros of `Φ` with the zeros of `Ψ` induces a homeomorphism of the doubles.
* `Surface.doubleRescale`: if `Φ = ρ Ψ` with `ρ` positive on a set `A` of the plane, the parts
  over `A` of the doubles of `{Φ ≥ 0}` and of `{Ψ ≥ 0}` are homeomorphic; `Surface.doubleFlip`:
  the reflection which exchanges the two sheets of a double.
* `Surface.roundProfile a r`: the function `(1 - ‖w‖²) ∏ i, (‖w - a i‖² - r i ²)`, which is
  non-negative exactly on the closed unit disc with the open round discs of centres `a i` and
  radii `r i` removed (when the closed round discs are pairwise disjoint and inside the open
  unit disc).
* `Surface.roundProfile_neg_iff`, `Surface.roundProfile_nonpos_iff`: the sign of the profile.
* `Surface.exists_homeomorph_roundProfile`: two round-holed discs with the same number of holes
  are homeomorphic, by a homeomorphism which matches the boundary circles.
* `Surface.nonempty_homeomorph_doubleSet_roundProfile`: the double of a round-holed disc with
  `g` holes is homeomorphic to `Surface.standard g`.

The proof: a homeomorphism between the closed sets `{Φ ≥ 0}` and `{Ψ ≥ 0}` which matches the
zero sets induces a homeomorphism of the doubles, sheet by sheet; and two round-holed discs
with the same number of holes are homeomorphic by the disc theorem on the sphere
(`Surface.exists_homeomorph_discs` on `Surface.standard 0`): the inverse stereographic
projection carries a round-holed disc onto the complement of `g + 1` open discs of the sphere,
the images of the holes and the upper hemisphere, and the boundary circles onto the frontiers
of these discs.
-/

open Set Metric Topology Function

noncomputable section

namespace Surface

/-- The double of the closed set `{Φ ≥ 0}` of the plane along `{Φ = 0}`, as the subset
`z² = Φ (x, y)` of `ℝ³`. -/
def doubleSet (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 2 ^ 2 = Φ !₂[q 0, q 1]}

/-- The defining function of the closed unit disc with the open round discs of centres `a i`
and radii `r i` removed: `(1 - ‖w‖²) ∏ i, (‖w - a i‖² - r i ²)`. -/
def roundProfile {g : ℕ} (a : Fin g → EuclideanSpace ℝ (Fin 2)) (r : Fin g → ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - ‖w‖ ^ 2) * ∏ i, (‖w - a i‖ ^ 2 - r i ^ 2)

section Double

variable {Φ Ψ : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- The point of `{Φ ≥ 0}` under a point of the double. -/
def doubleBase (q : ↥(doubleSet Φ)) : ↥{w | 0 ≤ Φ w} :=
  ⟨!₂[(q : EuclideanSpace ℝ (Fin 3)) 0, (q : EuclideanSpace ℝ (Fin 3)) 1], by
    have h : (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 =
      Φ !₂[(q : EuclideanSpace ℝ (Fin 3)) 0, (q : EuclideanSpace ℝ (Fin 3)) 1] := q.2
    rw [mem_ofPred_eq, ← h]
    exact sq_nonneg _⟩

/-- The height of a point of the double is a square root of the value of `Φ` under it. -/
theorem doubleSet_sq_two (q : ↥(doubleSet Φ)) :
    (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = Φ (doubleBase q) := q.2

/-- The point under a point of the double depends continuously on it. -/
theorem continuous_doubleBase : Continuous (doubleBase (Φ := Φ)) :=
  Continuous.subtype_mk (continuous_planePoint
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val)
    ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val)) _

/-- The map of doubles over a map `e` from `{Φ ≥ 0}` to `{Ψ ≥ 0}`: the point at height `z` over
`w` goes to the point over `e w` at the height of the same sign. -/
def doubleMap (e : ↥{w | 0 ≤ Φ w} → ↥{w | 0 ≤ Ψ w}) (q : ↥(doubleSet Φ)) : ↥(doubleSet Ψ) :=
  ⟨point₃ ((e (doubleBase q) : EuclideanSpace ℝ (Fin 2)) 0)
    ((e (doubleBase q) : EuclideanSpace ℝ (Fin 2)) 1)
    (if 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2 then √(Ψ (e (doubleBase q)))
      else -√(Ψ (e (doubleBase q)))), by
    have h0 : 0 ≤ Ψ (e (doubleBase q)) := (e (doubleBase q)).2
    change _ ^ 2 = Ψ (planePoint _ _)
    simp only [point₃_zero, point₃_one, point₃_two]
    rw [planePoint_eta]
    split_ifs
    · exact Real.sq_sqrt h0
    · rw [neg_sq, Real.sq_sqrt h0]⟩

/-- The point under the image of a point of the double is the image of the point under it. -/
theorem doubleBase_doubleMap (e : ↥{w | 0 ≤ Φ w} → ↥{w | 0 ≤ Ψ w}) (q : ↥(doubleSet Φ)) :
    doubleBase (doubleMap e q) = e (doubleBase q) :=
  Subtype.ext (planePoint_eta _)

/-- The height of the image of a point of the double. -/
theorem doubleMap_two (e : ↥{w | 0 ≤ Φ w} → ↥{w | 0 ≤ Ψ w}) (q : ↥(doubleSet Φ)) :
    (doubleMap e q : EuclideanSpace ℝ (Fin 3)) 2 =
      if 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2 then √(Ψ (e (doubleBase q)))
      else -√(Ψ (e (doubleBase q))) := rfl

/-- The map of doubles over a continuous map which sends the zeros of `Φ` to zeros of `Ψ` is
continuous. -/
theorem continuous_doubleMap (hΨ : Continuous Ψ) {e : ↥{w | 0 ≤ Φ w} → ↥{w | 0 ≤ Ψ w}}
    (he : Continuous e) (h0 : ∀ w : ↥{w | 0 ≤ Φ w}, Φ w = 0 → Ψ (e w) = 0) :
    Continuous (doubleMap e) := by
  have hb : Continuous fun q : ↥(doubleSet Φ) => (e (doubleBase q) : EuclideanSpace ℝ (Fin 2)) :=
    continuous_subtype_val.comp (he.comp continuous_doubleBase)
  have hs : Continuous fun q : ↥(doubleSet Φ) => √(Ψ (e (doubleBase q))) :=
    (hΨ.comp hb).sqrt
  refine Continuous.subtype_mk (continuous_point₃ ?_ ?_ ?_) _
  · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp hb
  · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp hb
  · refine Continuous.if_le hs hs.neg continuous_const
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val) fun q hq => ?_
    have h2 : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 := hq.symm
    have h3 : Φ (doubleBase q) = 0 := by rw [← doubleSet_sq_two q, h2]; norm_num
    rw [h0 _ h3, Real.sqrt_zero, neg_zero]

/-- The map of doubles over `e'` inverts the map of doubles over `e` when `e'` inverts `e` and
`e` sends the points where `Φ` does not vanish to points where `Ψ` does not vanish. -/
theorem doubleMap_doubleMap {e : ↥{w | 0 ≤ Φ w} → ↥{w | 0 ≤ Ψ w}}
    {e' : ↥{w | 0 ≤ Ψ w} → ↥{w | 0 ≤ Φ w}} (hee : ∀ w, e' (e w) = w)
    (h0 : ∀ w : ↥{w | 0 ≤ Φ w}, Ψ (e w) = 0 → Φ w = 0) (q : ↥(doubleSet Φ)) :
    doubleMap e' (doubleMap e q) = q := by
  apply Subtype.ext
  have hb : doubleBase (doubleMap e' (doubleMap e q)) = doubleBase q := by
    rw [doubleBase_doubleMap, doubleBase_doubleMap, hee]
  have h01 : (doubleMap e' (doubleMap e q) : EuclideanSpace ℝ (Fin 3)) 0 =
        (q : EuclideanSpace ℝ (Fin 3)) 0 ∧
      (doubleMap e' (doubleMap e q) : EuclideanSpace ℝ (Fin 3)) 1 =
        (q : EuclideanSpace ℝ (Fin 3)) 1 := by
    exact ⟨congrArg (fun w : ↥{w | 0 ≤ Φ w} => (w : EuclideanSpace ℝ (Fin 2)) 0) hb,
      congrArg (fun w : ↥{w | 0 ≤ Φ w} => (w : EuclideanSpace ℝ (Fin 2)) 1) hb⟩
  have h2 : (doubleMap e' (doubleMap e q) : EuclideanSpace ℝ (Fin 3)) 2 =
      (q : EuclideanSpace ℝ (Fin 3)) 2 := by
    rw [doubleMap_two, doubleBase_doubleMap, hee, doubleMap_two, ← doubleSet_sq_two q]
    by_cases hq : 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2
    · rw [if_pos hq, if_pos (Real.sqrt_nonneg _), Real.sqrt_sq hq]
    · rw [if_neg hq]
      have hq' : (q : EuclideanSpace ℝ (Fin 3)) 2 < 0 := not_le.1 hq
      have hΦ : Φ (doubleBase q) ≠ 0 := by
        rw [← doubleSet_sq_two q]
        exact pow_ne_zero 2 hq'.ne
      have hΨ : 0 < Ψ (e (doubleBase q)) :=
        lt_of_le_of_ne (e (doubleBase q)).2 fun h => hΦ (h0 _ h.symm)
      rw [if_neg (not_le.2 (neg_lt_zero.2 (Real.sqrt_pos.2 hΨ))), Real.sqrt_sq_eq_abs,
        abs_of_neg hq', neg_neg]
  rw [← point₃_eta (doubleMap e' (doubleMap e q) : EuclideanSpace ℝ (Fin 3)),
    ← point₃_eta (q : EuclideanSpace ℝ (Fin 3)), h01.1, h01.2, h2]

/-- **Doubles of homeomorphic sets.**  A homeomorphism from `{Φ ≥ 0}` onto `{Ψ ≥ 0}` which
matches the zeros of `Φ` with the zeros of `Ψ` induces a homeomorphism of the doubles, sheet by
sheet. -/
def doubleHomeomorph (hΦ : Continuous Φ) (hΨ : Continuous Ψ)
    (e : ↥{w | 0 ≤ Φ w} ≃ₜ ↥{w | 0 ≤ Ψ w})
    (he : ∀ w : ↥{w | 0 ≤ Φ w}, Φ w = 0 ↔ Ψ (e w) = 0) :
    ↥(doubleSet Φ) ≃ₜ ↥(doubleSet Ψ) where
  toFun := doubleMap e
  invFun := doubleMap e.symm
  left_inv := doubleMap_doubleMap e.symm_apply_apply fun w => (he w).2
  right_inv := doubleMap_doubleMap e.apply_symm_apply fun w h => by
    have := (he (e.symm w)).1 h
    rwa [e.apply_symm_apply] at this
  continuous_toFun := continuous_doubleMap hΨ e.continuous fun w => (he w).1
  continuous_invFun := continuous_doubleMap hΦ e.symm.continuous fun w h => by
    rw [he, e.apply_symm_apply]
    exact h

end Double

section Rescale

variable {Φ Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {A : Set (EuclideanSpace ℝ (Fin 2))}
  {σ σ' ρ : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- Multiplying the heights by a factor `σ` which depends on the point of the plane: a map from
the part of the double of `{Φ ≥ 0}` over a set `A` to the part of the double of `{σ² Φ ≥ 0}`
over `A`. -/
def doubleScale (h : ∀ w ∈ A, Ψ w = σ w ^ 2 * Φ w)
    (q : ↥{q : ↥(doubleSet Φ) | (doubleBase q : EuclideanSpace ℝ (Fin 2)) ∈ A}) :
    ↥{q : ↥(doubleSet Ψ) | (doubleBase q : EuclideanSpace ℝ (Fin 2)) ∈ A} :=
  ⟨⟨point₃ (((q : ↥(doubleSet Φ)) : EuclideanSpace ℝ (Fin 3)) 0)
    (((q : ↥(doubleSet Φ)) : EuclideanSpace ℝ (Fin 3)) 1)
    (((q : ↥(doubleSet Φ)) : EuclideanSpace ℝ (Fin 3)) 2 *
      σ (doubleBase (q : ↥(doubleSet Φ)))), by
    change _ ^ 2 = Ψ (doubleBase (q : ↥(doubleSet Φ)))
    simp only [point₃_two]
    rw [h _ q.2, mul_pow, doubleSet_sq_two, mul_comm]⟩, q.2⟩

/-- Multiplying the heights by a factor which is continuous on `A` is continuous. -/
theorem continuous_doubleScale (h : ∀ w ∈ A, Ψ w = σ w ^ 2 * Φ w) (hσ : ContinuousOn σ A) :
    Continuous (doubleScale h) := by
  have hv : Continuous fun q : ↥{q : ↥(doubleSet Φ) |
      (doubleBase q : EuclideanSpace ℝ (Fin 2)) ∈ A} =>
      ((q : ↥(doubleSet Φ)) : EuclideanSpace ℝ (Fin 3)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hb : Continuous fun q : ↥{q : ↥(doubleSet Φ) |
      (doubleBase q : EuclideanSpace ℝ (Fin 2)) ∈ A} =>
      (doubleBase (q : ↥(doubleSet Φ)) : EuclideanSpace ℝ (Fin 2)) :=
    continuous_subtype_val.comp (continuous_doubleBase.comp continuous_subtype_val)
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_point₃ ?_ ?_ ?_) _) _
  · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp hv
  · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp hv
  · exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp hv).mul
      (hσ.comp_continuous hb fun q => q.2)

/-- Multiplying the heights by `σ` and then by `σ'` gives back the point when `σ σ' = 1`. -/
theorem doubleScale_doubleScale (h : ∀ w ∈ A, Ψ w = σ w ^ 2 * Φ w)
    (h' : ∀ w ∈ A, Φ w = σ' w ^ 2 * Ψ w) (hσ : ∀ w ∈ A, σ w * σ' w = 1)
    (q : ↥{q : ↥(doubleSet Φ) | (doubleBase q : EuclideanSpace ℝ (Fin 2)) ∈ A}) :
    doubleScale h' (doubleScale h q) = q := by
  apply Subtype.ext
  apply Subtype.ext
  have h2 : ((q : ↥(doubleSet Φ)) : EuclideanSpace ℝ (Fin 3)) 2 *
      σ (doubleBase (q : ↥(doubleSet Φ))) * σ' (doubleBase (q : ↥(doubleSet Φ))) =
      ((q : ↥(doubleSet Φ)) : EuclideanSpace ℝ (Fin 3)) 2 := by
    rw [mul_assoc, hσ _ q.2, mul_one]
  change point₃ (((q : ↥(doubleSet Φ)) : EuclideanSpace ℝ (Fin 3)) 0)
    (((q : ↥(doubleSet Φ)) : EuclideanSpace ℝ (Fin 3)) 1)
    (((q : ↥(doubleSet Φ)) : EuclideanSpace ℝ (Fin 3)) 2 *
      σ (doubleBase (q : ↥(doubleSet Φ))) * σ' (doubleBase (q : ↥(doubleSet Φ)))) = _
  rw [h2]
  exact point₃_eta _

/-- **Rescaling the heights of a double.**  If `Φ = ρ Ψ` on a set `A` of the plane, where `ρ`
is positive and continuous on `A`, then the parts over `A` of the doubles of `{Φ ≥ 0}` and of
`{Ψ ≥ 0}` are homeomorphic: divide the heights by `√ρ`. -/
def doubleRescale (hρc : ContinuousOn ρ A) (hρ : ∀ w ∈ A, 0 < ρ w)
    (hΦ : ∀ w ∈ A, Φ w = ρ w * Ψ w) :
    ↥{q : ↥(doubleSet Φ) | (doubleBase q : EuclideanSpace ℝ (Fin 2)) ∈ A} ≃ₜ
      ↥{q : ↥(doubleSet Ψ) | (doubleBase q : EuclideanSpace ℝ (Fin 2)) ∈ A} where
  toFun := doubleScale (σ := fun w => (√(ρ w))⁻¹) fun w hw => by
    rw [inv_pow, Real.sq_sqrt (hρ w hw).le, hΦ w hw, inv_mul_cancel_left₀ (hρ w hw).ne']
  invFun := doubleScale (σ := fun w => √(ρ w)) fun w hw => by
    rw [Real.sq_sqrt (hρ w hw).le, hΦ w hw]
  left_inv := doubleScale_doubleScale _ _ fun w hw =>
    inv_mul_cancel₀ (Real.sqrt_pos.2 (hρ w hw)).ne'
  right_inv := doubleScale_doubleScale _ _ fun w hw =>
    mul_inv_cancel₀ (Real.sqrt_pos.2 (hρ w hw)).ne'
  continuous_toFun := continuous_doubleScale _
    ((Real.continuous_sqrt.comp_continuousOn hρc).inv₀ fun w hw =>
      (Real.sqrt_pos.2 (hρ w hw)).ne')
  continuous_invFun := continuous_doubleScale _ (Real.continuous_sqrt.comp_continuousOn hρc)

/-- The reflection of a double in the plane: it exchanges the two sheets. -/
def doubleFlip (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) : ↥(doubleSet Φ) ≃ₜ ↥(doubleSet Φ) where
  toFun q := ⟨point₃ ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1)
    (-(q : EuclideanSpace ℝ (Fin 3)) 2), by
      change _ ^ 2 = Φ (doubleBase q)
      simp only [point₃_two]
      rw [neg_sq, doubleSet_sq_two]⟩
  invFun q := ⟨point₃ ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1)
    (-(q : EuclideanSpace ℝ (Fin 3)) 2), by
      change _ ^ 2 = Φ (doubleBase q)
      simp only [point₃_two]
      rw [neg_sq, doubleSet_sq_two]⟩
  left_inv q := by
    apply Subtype.ext
    simp only [point₃_zero, point₃_one, point₃_two, neg_neg]
    exact point₃_eta _
  right_inv q := by
    apply Subtype.ext
    simp only [point₃_zero, point₃_one, point₃_two, neg_neg]
    exact point₃_eta _
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_point₃ ?_ ?_ ?_) _
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val
    · exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val).neg
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_point₃ ?_ ?_ ?_) _
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val
    · exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val).neg

end Rescale

section Sign

/-- **The sign of a product with at most one factor that is not positive.**  Let `u` and
`f i` be real numbers of which at most one is not positive.  Then the product `u ∏ i, f i` is
negative exactly when one of them is negative. -/
theorem mul_prod_neg_iff {ι : Type*} [Fintype ι] {u : ℝ} {f : ι → ℝ}
    (h1 : ∀ i, f i ≤ 0 → 0 < u) (h2 : ∀ i j, i ≠ j → f i ≤ 0 → 0 < f j) :
    u * ∏ i, f i < 0 ↔ u < 0 ∨ ∃ i, f i < 0 := by
  classical
  by_cases h : ∃ i, f i ≤ 0
  · obtain ⟨i₀, hi₀⟩ := h
    have hu := h1 i₀ hi₀
    have hQ : 0 < ∏ j ∈ Finset.univ.erase i₀, f j :=
      Finset.prod_pos fun j hj => h2 i₀ j (Finset.ne_of_mem_erase hj).symm hi₀
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)]
    constructor
    · intro hneg
      refine Or.inr ⟨i₀, ?_⟩
      by_contra hge
      have h0 : f i₀ = 0 := le_antisymm hi₀ (not_lt.1 hge)
      rw [h0] at hneg
      simp at hneg
    · rintro (hu' | ⟨i, hi⟩)
      · exact absurd hu (not_lt.2 hu'.le)
      · have hii : i = i₀ := by
          by_contra hne
          exact absurd (h2 i₀ i (Ne.symm hne) hi₀) (not_lt.2 hi.le)
        rw [hii] at hi
        exact mul_neg_of_pos_of_neg hu (mul_neg_of_neg_of_pos hi hQ)
  · have hpos : ∀ i, 0 < f i := fun i => not_le.1 fun hi => h ⟨i, hi⟩
    have hP : 0 < ∏ i, f i := Finset.prod_pos fun i _ => hpos i
    constructor
    · intro hneg
      refine Or.inl ?_
      by_contra hge
      exact absurd hneg (not_lt.2 (mul_nonneg (not_lt.1 hge) hP.le))
    · rintro (hu | ⟨i, hi⟩)
      · exact mul_neg_of_neg_of_pos hu hP
      · exact absurd (hpos i) (not_lt.2 hi.le)

/-- Let `u` and `f i` be real numbers of which at most one is not positive.  Then the product
`u ∏ i, f i` is not positive exactly when one of them is not positive. -/
theorem mul_prod_nonpos_iff {ι : Type*} [Fintype ι] {u : ℝ} {f : ι → ℝ}
    (h1 : ∀ i, f i ≤ 0 → 0 < u) (h2 : ∀ i j, i ≠ j → f i ≤ 0 → 0 < f j) :
    u * ∏ i, f i ≤ 0 ↔ u ≤ 0 ∨ ∃ i, f i ≤ 0 := by
  classical
  by_cases h : ∃ i, f i ≤ 0
  · obtain ⟨i₀, hi₀⟩ := h
    have hu := h1 i₀ hi₀
    have hQ : 0 < ∏ j ∈ Finset.univ.erase i₀, f j :=
      Finset.prod_pos fun j hj => h2 i₀ j (Finset.ne_of_mem_erase hj).symm hi₀
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)]
    exact ⟨fun _ => Or.inr ⟨i₀, hi₀⟩, fun _ =>
      mul_nonpos_of_nonneg_of_nonpos hu.le (mul_nonpos_of_nonpos_of_nonneg hi₀ hQ.le)⟩
  · have hpos : ∀ i, 0 < f i := fun i => not_le.1 fun hi => h ⟨i, hi⟩
    have hP : 0 < ∏ i, f i := Finset.prod_pos fun i _ => hpos i
    constructor
    · intro hle
      refine Or.inl ?_
      by_contra hgt
      exact absurd hle (not_le.2 (mul_pos (not_le.1 hgt) hP))
    · rintro (hu | ⟨i, hi⟩)
      · exact mul_nonpos_of_nonpos_of_nonneg hu hP.le
      · exact absurd hi (not_le.2 (hpos i))

variable {g : ℕ} {a : Fin g → EuclideanSpace ℝ (Fin 2)} {r : Fin g → ℝ}

/-- The factor of a round disc is not positive exactly on the closed disc. -/
theorem norm_sq_sub_sq_nonpos_iff (hr : ∀ i, 0 < r i) (w : EuclideanSpace ℝ (Fin 2)) (i : Fin g) :
    ‖w - a i‖ ^ 2 - r i ^ 2 ≤ 0 ↔ dist w (a i) ≤ r i := by
  rw [sub_nonpos, pow_le_pow_iff_left₀ (norm_nonneg _) (hr i).le two_ne_zero, dist_eq_norm]

/-- The factor of a round disc is negative exactly on the open disc. -/
theorem norm_sq_sub_sq_neg_iff (hr : ∀ i, 0 < r i) (w : EuclideanSpace ℝ (Fin 2)) (i : Fin g) :
    ‖w - a i‖ ^ 2 - r i ^ 2 < 0 ↔ dist w (a i) < r i := by
  rw [sub_neg, pow_lt_pow_iff_left₀ (norm_nonneg _) (hr i).le two_ne_zero, dist_eq_norm]

/-- A point of a closed round disc inside the open unit disc lies in the open unit disc. -/
theorem one_sub_norm_sq_pos (hr : ∀ i, 0 < r i) (hin : ∀ i, ‖a i‖ + r i < 1)
    {w : EuclideanSpace ℝ (Fin 2)} {i : Fin g} (h : ‖w - a i‖ ^ 2 - r i ^ 2 ≤ 0) :
    0 < 1 - ‖w‖ ^ 2 := by
  rw [norm_sq_sub_sq_nonpos_iff hr, dist_eq_norm] at h
  have h1 : ‖w‖ ≤ ‖w - a i‖ + ‖a i‖ := by
    calc ‖w‖ = ‖w - a i + a i‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - a i‖ + ‖a i‖ := norm_add_le _ _
  have h2 := hin i
  nlinarith [norm_nonneg w]

/-- A point of one of several pairwise disjoint closed round discs lies outside the others. -/
theorem norm_sq_sub_sq_pos (hr : ∀ i, 0 < r i)
    (hdisj : Pairwise fun i j => r i + r j < dist (a i) (a j)) {w : EuclideanSpace ℝ (Fin 2)}
    {i j : Fin g} (hij : i ≠ j) (h : ‖w - a i‖ ^ 2 - r i ^ 2 ≤ 0) :
    0 < ‖w - a j‖ ^ 2 - r j ^ 2 := by
  rw [norm_sq_sub_sq_nonpos_iff hr] at h
  have h1 := hdisj hij
  have h2 : dist (a i) (a j) ≤ dist w (a i) + dist w (a j) := dist_triangle_left _ _ _
  have h3 : r j < ‖w - a j‖ := by
    rw [← dist_eq_norm]
    linarith
  have h4 := hr j
  nlinarith

/-- The profile of a round-holed disc is negative exactly outside the closed unit disc and in
the open round discs. -/
theorem roundProfile_neg_iff (hr : ∀ i, 0 < r i) (hin : ∀ i, ‖a i‖ + r i < 1)
    (hdisj : Pairwise fun i j => r i + r j < dist (a i) (a j)) (w : EuclideanSpace ℝ (Fin 2)) :
    roundProfile a r w < 0 ↔ 1 < ‖w‖ ∨ ∃ i, dist w (a i) < r i := by
  unfold roundProfile
  rw [mul_prod_neg_iff (fun i => one_sub_norm_sq_pos hr hin)
    (fun i j hij => norm_sq_sub_sq_pos hr hdisj hij), sub_neg,
    one_lt_sq_iff₀ (norm_nonneg w)]
  simp only [norm_sq_sub_sq_neg_iff hr]

/-- The profile of a round-holed disc is not positive exactly outside the open unit disc and in
the closed round discs. -/
theorem roundProfile_nonpos_iff (hr : ∀ i, 0 < r i) (hin : ∀ i, ‖a i‖ + r i < 1)
    (hdisj : Pairwise fun i j => r i + r j < dist (a i) (a j)) (w : EuclideanSpace ℝ (Fin 2)) :
    roundProfile a r w ≤ 0 ↔ 1 ≤ ‖w‖ ∨ ∃ i, dist w (a i) ≤ r i := by
  unfold roundProfile
  rw [mul_prod_nonpos_iff (fun i => one_sub_norm_sq_pos hr hin)
    (fun i j hij => norm_sq_sub_sq_pos hr hdisj hij), sub_nonpos,
    one_le_sq_iff₀ (norm_nonneg w)]
  simp only [norm_sq_sub_sq_nonpos_iff hr]

/-- The profile of a round-holed disc is continuous. -/
theorem continuous_roundProfile (a : Fin g → EuclideanSpace ℝ (Fin 2)) (r : Fin g → ℝ) :
    Continuous (roundProfile a r) := by
  unfold roundProfile
  fun_prop

end Sign

section Sphere

/-- The inverse stereographic projection sends exactly the outside of the closed unit disc to
the open upper hemisphere. -/
theorem stereoPlane_mem_image_stereoUpper_ball (w : EuclideanSpace ℝ (Fin 2)) :
    stereoPlane w ∈ stereoUpper '' ball 0 1 ↔ 1 < ‖w‖ := by
  rw [image_stereoUpper_ball]
  change 0 < (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) ↔ _
  rw [div_pos_iff_of_pos_right (by positivity), sub_pos, one_lt_sq_iff₀ (norm_nonneg w)]

/-- The inverse stereographic projection sends exactly the outside of the open unit disc to
the closed upper hemisphere. -/
theorem stereoPlane_mem_image_stereoUpper_closedBall (w : EuclideanSpace ℝ (Fin 2)) :
    stereoPlane w ∈ stereoUpper '' closedBall 0 1 ↔ 1 ≤ ‖w‖ := by
  rw [image_stereoUpper_closedBall]
  change 0 ≤ (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) ↔ _
  rw [le_div_iff₀ (by positivity), zero_mul, sub_nonneg, one_le_sq_iff₀ (norm_nonneg w)]

variable {g : ℕ} (a : Fin g → EuclideanSpace ℝ (Fin 2)) (r : Fin g → ℝ)

/-- The discs of the sphere complementary to a round-holed disc of the plane: the images of
the round holes under the inverse stereographic projection and, last, the upper hemisphere,
which is the image of the outside of the unit disc. -/
def roundDisc : Fin (g + 1) → EuclideanSpace ℝ (Fin 2) → standard 0 :=
  Fin.lastCases (motive := fun _ => EuclideanSpace ℝ (Fin 2) → standard 0) stereoUpper
    fun i x => stereoPlane (a i + r i • x)

/-- The last disc is the upper hemisphere. -/
theorem roundDisc_last : roundDisc a r (Fin.last g) = stereoUpper := by
  rw [roundDisc, Fin.lastCases_last]

/-- The other discs are the images of the round holes. -/
theorem roundDisc_castSucc (i : Fin g) :
    roundDisc a r i.castSucc = fun x => stereoPlane (a i + r i • x) := by
  rw [roundDisc, Fin.lastCases_castSucc]

variable {a r}

/-- The discs of the sphere complementary to a round-holed disc are given by open embeddings of
the plane. -/
theorem isOpenEmbedding_roundDisc (hr : ∀ i, 0 < r i) (j : Fin (g + 1)) :
    IsOpenEmbedding (roundDisc a r j) := by
  induction j using Fin.lastCases with
  | last =>
    rw [roundDisc_last]
    exact isOpenEmbedding_stereoUpper
  | cast i =>
    rw [roundDisc_castSucc]
    exact isOpenEmbedding_stereoPlane.comp (isOpenEmbedding_affine (a i) (hr i))

/-- The open disc of the sphere of a round hole is the image of the open round disc. -/
theorem image_roundDisc_ball (hr : ∀ i, 0 < r i) (i : Fin g) :
    roundDisc a r i.castSucc '' ball 0 1 = stereoPlane '' ball (a i) (r i) := by
  rw [roundDisc_castSucc, ← image_affine_ball (a i) (hr i), image_image]

/-- The closed disc of the sphere of a round hole is the image of the closed round disc. -/
theorem image_roundDisc_closedBall (hr : ∀ i, 0 < r i) (i : Fin g) :
    roundDisc a r i.castSucc '' closedBall 0 1 = stereoPlane '' closedBall (a i) (r i) := by
  rw [roundDisc_castSucc, ← image_affine_closedBall (a i) (hr i), image_image]

/-- The inverse stereographic projection sends exactly the outside of the closed unit disc and
the open round holes into the open discs of the sphere. -/
theorem stereoPlane_mem_iUnion_ball_iff (hr : ∀ i, 0 < r i) (w : EuclideanSpace ℝ (Fin 2)) :
    stereoPlane w ∈ ⋃ j, roundDisc a r j '' ball 0 1 ↔ 1 < ‖w‖ ∨ ∃ i, dist w (a i) < r i := by
  rw [mem_iUnion, Fin.exists_fin_succ', roundDisc_last, stereoPlane_mem_image_stereoUpper_ball,
    or_comm]
  simp only [image_roundDisc_ball hr, isOpenEmbedding_stereoPlane.injective.mem_set_image,
    mem_ball]

/-- The inverse stereographic projection sends exactly the outside of the open unit disc and
the closed round holes into the closed discs of the sphere. -/
theorem stereoPlane_mem_iUnion_closedBall_iff (hr : ∀ i, 0 < r i)
    (w : EuclideanSpace ℝ (Fin 2)) :
    stereoPlane w ∈ ⋃ j, roundDisc a r j '' closedBall 0 1 ↔
      1 ≤ ‖w‖ ∨ ∃ i, dist w (a i) ≤ r i := by
  rw [mem_iUnion, Fin.exists_fin_succ', roundDisc_last,
    stereoPlane_mem_image_stereoUpper_closedBall, or_comm]
  simp only [image_roundDisc_closedBall hr, isOpenEmbedding_stereoPlane.injective.mem_set_image,
    mem_closedBall]

/-- The closed discs of the sphere complementary to a round-holed disc are pairwise
disjoint. -/
theorem pairwise_disjoint_roundDisc (hr : ∀ i, 0 < r i) (hin : ∀ i, ‖a i‖ + r i < 1)
    (hdisj : Pairwise fun i j => r i + r j < dist (a i) (a j)) :
    Pairwise fun i j => Disjoint (roundDisc a r i '' closedBall 0 1)
      (roundDisc a r j '' closedBall 0 1) := by
  have hlow : ∀ i : Fin g,
      Disjoint (stereoUpper '' closedBall 0 1) (stereoPlane '' closedBall (a i) (r i)) := by
    intro i
    rw [Set.disjoint_left]
    rintro q hq ⟨x, hx, rfl⟩
    rw [stereoPlane_mem_image_stereoUpper_closedBall] at hq
    rw [mem_closedBall, dist_eq_norm] at hx
    have h1 : ‖x‖ ≤ ‖x - a i‖ + ‖a i‖ := by
      calc ‖x‖ = ‖x - a i + a i‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - a i‖ + ‖a i‖ := norm_add_le _ _
    have h2 := hin i
    linarith
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact (hij rfl).elim
    | cast j =>
      rw [roundDisc_last, image_roundDisc_closedBall hr]
      exact hlow j
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [roundDisc_last, image_roundDisc_closedBall hr]
      exact (hlow i).symm
    | cast j =>
      rw [image_roundDisc_closedBall hr, image_roundDisc_closedBall hr]
      exact disjoint_image_of_injective isOpenEmbedding_stereoPlane.injective
        (closedBall_disjoint_closedBall (hdisj fun h => hij (congrArg Fin.castSucc h)))

/-- The complement of the open discs of the sphere lies in the image of the plane. -/
theorem compl_iUnion_roundDisc_subset :
    (⋃ j, roundDisc a r j '' ball 0 1)ᶜ ⊆ range stereoPlane := by
  intro q hq
  have h1 : q ∉ roundDisc a r (Fin.last g) '' ball 0 1 := fun h => hq (mem_iUnion.2 ⟨_, h⟩)
  rw [roundDisc_last, image_stereoUpper_ball] at h1
  have h2 : ¬ 0 < (q : EuclideanSpace ℝ (Fin 3)) 2 := h1
  have h3 : (q : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := fun h => h2 (by rw [h]; exact one_pos)
  obtain ⟨x, hx, -⟩ := exists_stereo_eq (fun _ => mem_standard_zero) h3
  exact ⟨x, hx⟩

end Sphere

section Main

variable {g : ℕ} {a a' : Fin g → EuclideanSpace ℝ (Fin 2)} {r r' : Fin g → ℝ}

/-- A round-holed disc is, by the inverse stereographic projection, the complement of the open
discs of the sphere. -/
theorem exists_homeomorph_compl_roundDisc (hr : ∀ i, 0 < r i) (hin : ∀ i, ‖a i‖ + r i < 1)
    (hdisj : Pairwise fun i j => r i + r j < dist (a i) (a j)) :
    ∃ e : ↥{w | 0 ≤ roundProfile a r w} ≃ₜ ↥(⋃ j, roundDisc a r j '' ball 0 1)ᶜ,
      ∀ w, (e w : standard 0) = stereoPlane w := by
  have hemb : IsEmbedding fun w : ↥{w | 0 ≤ roundProfile a r w} => stereoPlane w :=
    isOpenEmbedding_stereoPlane.isEmbedding.comp IsEmbedding.subtypeVal
  have hrange : range (fun w : ↥{w | 0 ≤ roundProfile a r w} => stereoPlane w) =
      (⋃ j, roundDisc a r j '' ball 0 1)ᶜ := by
    ext q
    constructor
    · rintro ⟨w, rfl⟩
      rw [mem_compl_iff, stereoPlane_mem_iUnion_ball_iff hr, ← roundProfile_neg_iff hr hin hdisj,
        not_lt]
      exact w.2
    · intro hq
      obtain ⟨w, rfl⟩ := compl_iUnion_roundDisc_subset hq
      rw [mem_compl_iff, stereoPlane_mem_iUnion_ball_iff hr, ← roundProfile_neg_iff hr hin hdisj,
        not_lt] at hq
      exact ⟨⟨w, hq⟩, rfl⟩
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange), fun w => rfl⟩

/-- **Round-holed discs with the same number of holes are homeomorphic.**  Some homeomorphism
between two closed unit discs with `g` round holes each matches the boundary circles, the zeros
of the profiles. -/
theorem exists_homeomorph_roundProfile (hr : ∀ i, 0 < r i) (hin : ∀ i, ‖a i‖ + r i < 1)
    (hdisj : Pairwise fun i j => r i + r j < dist (a i) (a j)) (hr' : ∀ i, 0 < r' i)
    (hin' : ∀ i, ‖a' i‖ + r' i < 1)
    (hdisj' : Pairwise fun i j => r' i + r' j < dist (a' i) (a' j)) :
    ∃ e : ↥{w | 0 ≤ roundProfile a r w} ≃ₜ ↥{w | 0 ≤ roundProfile a' r' w},
      ∀ w : ↥{w | 0 ≤ roundProfile a r w},
        roundProfile a r w = 0 ↔ roundProfile a' r' (e w) = 0 := by
  have hM : ∀ x : standard 0, IsPlanarAt x := fun x => StandardModel.exists_chart 0 x
  have : ConnectedSpace (standard 0) :=
    isConnected_iff_connectedSpace.1 (StandardModel.isPathConnected_carrier 0).isConnected
  -- a homeomorphism of the sphere exchanging the discs
  obtain ⟨h, hh, -⟩ := exists_homeomorph_discs hM (isOpenEmbedding_roundDisc hr)
    (isOpenEmbedding_roundDisc hr') (pairwise_disjoint_roundDisc hr hin hdisj)
    (pairwise_disjoint_roundDisc hr' hin' hdisj') (P := ∅) (P' := ∅)
    (fun j => by rw [Finset.coe_empty]; exact disjoint_empty _)
    (fun j => by rw [Finset.coe_empty]; exact disjoint_empty _) rfl
  have hU : ∀ x, h x ∈ ⋃ j, roundDisc a' r' j '' ball 0 1 ↔
      x ∈ ⋃ j, roundDisc a r j '' ball 0 1 := by
    intro x
    rw [← iUnion_congr hh, ← image_iUnion, h.injective.mem_set_image]
  have hC : ∀ x, h x ∈ ⋃ j, roundDisc a' r' j '' closedBall 0 1 ↔
      x ∈ ⋃ j, roundDisc a r j '' closedBall 0 1 := by
    intro x
    have hcl : ∀ j, h '' (roundDisc a r j '' closedBall 0 1) =
        roundDisc a' r' j '' closedBall 0 1 := by
      intro j
      rw [image_closedBall_eq_closure (isOpenEmbedding_roundDisc hr j).continuous,
        h.image_closure, hh j,
        ← image_closedBall_eq_closure (isOpenEmbedding_roundDisc hr' j).continuous]
    rw [← iUnion_congr hcl, ← image_iUnion, h.injective.mem_set_image]
  -- the round-holed discs as complements of the open discs of the sphere
  obtain ⟨e₁, he₁⟩ := exists_homeomorph_compl_roundDisc hr hin hdisj
  obtain ⟨e₂, he₂⟩ := exists_homeomorph_compl_roundDisc hr' hin' hdisj'
  let f : ↥(⋃ j, roundDisc a r j '' ball 0 1)ᶜ ≃ₜ ↥(⋃ j, roundDisc a' r' j '' ball 0 1)ᶜ :=
    h.subtype fun x => by rw [mem_compl_iff, mem_compl_iff, hU]
  have hf : ∀ x, (f x : standard 0) = h x := fun x => rfl
  have key : ∀ w, stereoPlane ((e₁.trans (f.trans e₂.symm)) w : EuclideanSpace ℝ (Fin 2)) =
      h (stereoPlane w) := by
    intro w
    rw [← he₂, ← he₁, ← hf]
    simp
  refine ⟨e₁.trans (f.trans e₂.symm), fun w => ?_⟩
  have h1 : 0 ≤ roundProfile a r w := w.2
  have h2 : 0 ≤ roundProfile a' r' ((e₁.trans (f.trans e₂.symm)) w) :=
    ((e₁.trans (f.trans e₂.symm)) w).2
  rw [← h1.ge_iff_eq', ← h2.ge_iff_eq', roundProfile_nonpos_iff hr hin hdisj,
    roundProfile_nonpos_iff hr' hin' hdisj', ← stereoPlane_mem_iUnion_closedBall_iff hr,
    ← stereoPlane_mem_iUnion_closedBall_iff hr', key, hC]

/-- **Doubles of round-holed discs with the same number of holes are homeomorphic.** -/
theorem nonempty_homeomorph_doubleSet_roundProfile_roundProfile (hr : ∀ i, 0 < r i)
    (hin : ∀ i, ‖a i‖ + r i < 1) (hdisj : Pairwise fun i j => r i + r j < dist (a i) (a j))
    (hr' : ∀ i, 0 < r' i) (hin' : ∀ i, ‖a' i‖ + r' i < 1)
    (hdisj' : Pairwise fun i j => r' i + r' j < dist (a' i) (a' j)) :
    Nonempty (↥(doubleSet (roundProfile a r)) ≃ₜ ↥(doubleSet (roundProfile a' r'))) := by
  obtain ⟨e, he⟩ := exists_homeomorph_roundProfile hr hin hdisj hr' hin' hdisj'
  exact ⟨doubleHomeomorph (continuous_roundProfile a r) (continuous_roundProfile a' r') e he⟩

/-- The norm of a point of the first coordinate axis of the plane. -/
theorem norm_axis_point (c : ℝ) : ‖(!₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ = |c| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq_eq_abs]

/-- The standard closed surface of genus `g` is the double of the closed unit disc with the
open round discs of radius `1 / (3 g)` about the points `(-1 + (2 i + 1) / g, 0)` removed. -/
theorem standard_eq_doubleSet_roundProfile (g : ℕ) :
    standard g = doubleSet (roundProfile (fun i : Fin g => !₂[-1 + (2 * (i : ℝ) + 1) / g, 0])
      fun _ => 1 / (3 * (g : ℝ))) := by
  ext q
  simp only [standard, doubleSet, roundProfile, mem_ofPred_eq, norm_sq_fin_two]
  simp [sub_sub]

/-- **The double of a round-holed disc is the standard surface.**  Let `g` closed round discs
with centres `a i` and radii `r i` lie in the open unit disc, pairwise disjoint.  Then the
double of the closed unit disc with the open round discs removed is homeomorphic to the standard
closed surface of genus `g`. -/
theorem nonempty_homeomorph_doubleSet_roundProfile {g : ℕ}
    (a : Fin g → EuclideanSpace ℝ (Fin 2)) (r : Fin g → ℝ) (hr : ∀ i, 0 < r i)
    (hin : ∀ i, ‖a i‖ + r i < 1) (hdisj : Pairwise fun i j => r i + r j < dist (a i) (a j)) :
    Nonempty (↥(doubleSet (roundProfile a r)) ≃ₜ ↥(standard g)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_doubleSet_roundProfile_roundProfile hr hin hdisj
    (a' := fun i : Fin g => !₂[-1 + (2 * (i : ℝ) + 1) / g, 0]) (r' := fun _ => 1 / (3 * (g : ℝ)))
    (fun i => StandardModel.radius_pos i)
    (fun i => by
      have h := abs_standardCentre_add_standardRadius_lt i
      have hn : ‖(!₂[-1 + (2 * (i : ℝ) + 1) / g, 0] : EuclideanSpace ℝ (Fin 2))‖ =
          |standardCentre g i| := by
        rw [norm_axis_point, standardCentre]
      rw [hn]
      exact h)
    (fun i j hij => by
      have h := six_mul_standardRadius_le_abs_standardCentre_sub hij
      have hpos := standardRadius_pos i
      change _ < dist _ _
      rw [dist_axis_point]
      unfold standardCentre standardRadius at *
      linarith)
  exact ⟨e.trans (Homeomorph.setCongr (standard_eq_doubleSet_roundProfile g).symm)⟩

end Main

end Surface
