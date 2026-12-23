/-
Bands across a slab and across a column of `ℝ³` are transverse to the boundary.
-/
import Canon.Lemmas.Skein.Relative.TransverseToBoundary
import Canon.Lemmas.Skein.RelKauffman.ArcCrossing
import Canon.Lemmas.Skein.RelativeColumn
import Canon.Lemmas.Skein.SlabBand

/-!
# Transverse bands across a slab and across a column

The ends of a band across the slab `|x| ≤ 4` of `ℝ³` lie in the planes `x = ±4`, and the ends of a
band across the column `|x| ≤ 4`, `|y| ≤ 4` in one of the planes `x = ±4`, `y = ±4` each.  The band
is transverse to the boundary when the coordinate which is `±4` on an end has a nonzero derivative
along the band there.

## Main results

* `Skein.isTransverseToBoundary_of_coord`: the criterion, for every region of `ℝ³` which near the
  ends is one of the two sides of a coordinate plane.
* `Skein.SlabBand.isTransverseToBoundary_of_apply_zero`: bands whose first coordinate is
  `8 s - 4`, in the slab and in other regions inside it.
* `Skein.ColumnBand.isTransverseToBoundary_pair`: pairs of bands across the column.
* `Skein.ColumnBand.isRelLinkParam_turnBand`: the two bands of a smoothing of the crossing.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Skein

/-- **Bands which end in coordinate planes.**  Let every end of a family of smooth rectangles in
`ℝ³` lie in a plane on which the `i`-th coordinate is the constant `h`, and let the points near the
end at which `ε` times the `i`-th coordinate is less than `ε * h` be off the boundary of the region.
If the derivative of the `i`-th coordinate along the rectangle has the sign `-ε` when the rectangle
is left through this end inwards, the rectangles are transverse to the boundary. -/
theorem isTransverseToBoundary_of_coord {N : Set (EuclideanSpace ℝ (Fin 3))} {m : ℕ}
    {a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (a j)
      (Icc 0 1 ×ˢ Icc (-1) 1))
    (h : ∀ j, ∀ s ∈ ({0, 1} : Set ℝ), ∃ (i : Fin 3) (ε c₀ : ℝ),
      (∀ t ∈ Icc (-1 : ℝ) 1, a j (s, t) i = c₀) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, (∃ c : ℝ, (1 - 2 * s) * (ε * c) < 0 ∧
        HasDerivWithinAt (fun u => a j (u, t) i) c (Icc 0 1) s) ∧
        ∀ᶠ x in 𝓝 (a j (s, t)), ε * x i < ε * c₀ →
          x ∉ regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N) :
    IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N a := by
  refine .of_hasDerivWithinAt ha fun j s hs t ht => ?_
  obtain ⟨i, ε, c₀, hend, hall⟩ := h j s hs
  obtain ⟨⟨c, hc, hd⟩, hoff⟩ := hall t ht
  have hcoord : Differentiable ℝ fun q : EuclideanSpace ℝ (Fin 3) => q i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
  refine ⟨fun x => -(ε * x i), -(ε * c), by linarith,
    ((hcoord.const_mul ε).neg _).mdifferentiableAt, fun t' ht' => ?_, (hd.const_mul ε).fun_neg, ?_⟩
  · simp only [hend t' ht', hend t ht]
  · filter_upwards [hoff] with x hx hlt
    rw [hend t ht] at hlt
    exact hx (by linarith)

namespace SlabBand

/-- **Bands across the slab.**  Smooth rectangles whose first coordinate is `8 s - 4` are transverse
to the boundary of every region which contains, near their ends, all points of the open slab
`|x| < 4`. -/
theorem isTransverseToBoundary_of_apply_zero {N : Set (EuclideanSpace ℝ (Fin 3))} {m : ℕ}
    {a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (a j)
      (Icc 0 1 ×ˢ Icc (-1) 1))
    (h0 : ∀ j p, a j p 0 = 8 * p.1 - 4)
    (hN : ∀ j, ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (-1 : ℝ) 1,
      ∀ᶠ x in 𝓝 (a j (s, t)), |x 0| < 4 → x ∈ N) :
    IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N a := by
  refine isTransverseToBoundary_of_coord ha fun j s hs => ⟨0, 2 * s - 1, 8 * s - 4,
    fun t _ => h0 j (s, t), fun t ht => ⟨⟨8, ?_, ?_⟩, ?_⟩⟩
  · rcases hs with rfl | rfl <;> norm_num
  · have h : HasDerivAt (fun u : ℝ => 8 * u - 4) 8 s := by
      simpa using ((hasDerivAt_id' s).const_mul 8).sub_const 4
    exact h.hasDerivWithinAt.congr (fun u _ => h0 j (u, t)) (h0 j (s, t))
  · have hcoord : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
    have hsmall : ∀ᶠ x : EuclideanSpace ℝ (Fin 3) in 𝓝 (a j (s, t)), 0 < (2 * s - 1) * x 0 := by
      refine (hcoord.continuousAt.const_mul (2 * s - 1)).eventually_const_lt ?_
      show 0 < (2 * s - 1) * a j (s, t) 0
      rw [h0]
      rcases hs with rfl | rfl <;> norm_num
    have hopen : ∀ᶠ x in 𝓝 (a j (s, t)), ∀ᶠ y in 𝓝 x, |y 0| < 4 → y ∈ N :=
      eventually_eventually_nhds.2 (hN j s hs t ht)
    filter_upwards [hsmall, hopen] with x hx hxN hlt
    have habs : |x 0| < 4 := by
      rw [abs_lt]
      rcases hs with rfl | rfl <;> constructor <;> linarith
    have hint : x ∈ interior N := by
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [hxN, (hcoord.abs.continuousAt).eventually_lt_const habs] with y hy hy'
      exact hy hy'
    rintro (h | h)
    · exact h.2 hint
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
      exact h.2

/-- Smooth rectangles whose first coordinate is `8 s - 4` are transverse to the boundary of the
slab. -/
theorem isTransverseToBoundary_slab {m : ℕ} {a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (a j)
      (Icc 0 1 ×ˢ Icc (-1) 1))
    (h0 : ∀ j p, a j p 0 = 8 * p.1 - 4) :
    IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab a :=
  isTransverseToBoundary_of_apply_zero ha h0 fun _ _ _ _ _ => .of_forall fun _ hx => le_of_lt hx

end SlabBand

namespace ColumnBand

/-- The rectangle `a` *leaves the column* at its two ends: each end lies in one of the faces
`x = 4`, `x = -4`, `y = 4`, `y = -4`, off the edges, and the coordinate which is constant on the
face has a nonzero derivative along the rectangle, with the sign of a curve that leads into the
column. -/
def LeavesFaces (a : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ s ∈ ({0, 1} : Set ℝ), ∃ i i' : Fin 3, (i = 0 ∧ i' = 1 ∨ i = 1 ∧ i' = 0) ∧ ∃ ε : ℝ, |ε| = 1 ∧
    ∀ t ∈ Icc (-1 : ℝ) 1, a (s, t) i = 4 * ε ∧ |a (s, t) i'| < 4 ∧
      ∃ c : ℝ, (1 - 2 * s) * (ε * c) < 0 ∧ HasDerivWithinAt (fun u => a (u, t) i) c (Icc 0 1) s

/-- **Bands across the column.**  Smooth rectangles that leave the faces of the column are
transverse to its boundary. -/
theorem isTransverseToBoundary_of_leavesFaces {m : ℕ}
    {a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (a j)
      (Icc 0 1 ×ˢ Icc (-1) 1))
    (h : ∀ j, LeavesFaces (a j)) :
    IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column a := by
  refine isTransverseToBoundary_of_coord ha fun j s hs => ?_
  obtain ⟨i, i', hi, ε, hε, hend⟩ := h j s hs
  have hcoord : ∀ l : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 3) => x l := fun l =>
    (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have hε2 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  refine ⟨i, ε, 4 * ε, fun t ht => (hend t ht).1, fun t ht => ⟨(hend t ht).2.2, ?_⟩⟩
  have hpos : ∀ᶠ x : EuclideanSpace ℝ (Fin 3) in 𝓝 (a j (s, t)), 0 < ε * x i := by
    refine ((hcoord i).continuousAt.const_mul ε).eventually_const_lt ?_
    show 0 < ε * a j (s, t) i
    rw [(hend t ht).1]
    linarith
  filter_upwards [hpos, (hcoord i').abs.continuousAt.eventually_lt_const (hend t ht).2.1]
    with x hx hx' hlt
  have habs : |x i| < 4 := by
    rw [← one_mul |x i|, ← hε, ← abs_mul, abs_of_pos hx]
    linarith
  have hcol : |x 0| < 4 ∧ |x 1| < 4 := by
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨habs, hx'⟩
    · exact ⟨hx', habs⟩
  rintro (h | h)
  · exact notMem_frontier_column hcol.1 hcol.2 h
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
    exact h.2

/-- Two bands across the column which leave its faces are transverse to its boundary. -/
theorem isTransverseToBoundary_pair {a₀ a₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsm₀ : ContDiff ℝ ∞ a₀) (hsm₁ : ContDiff ℝ ∞ a₁) (h₀ : LeavesFaces a₀) (h₁ : LeavesFaces a₁) :
    IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column ![a₀, a₁] := by
  refine isTransverseToBoundary_of_leavesFaces (fun j => ?_) fun j => ?_
  · fin_cases j
    · exact hsm₀.contMDiff.contMDiffOn
    · exact hsm₁.contMDiff.contMDiffOn
  · fin_cases j
    · exact h₀
    · exact h₁

/-- A band on which one of the first two coordinates is `8 s - 4` and the other less than `4` in
absolute value leaves the faces of the column. -/
theorem leavesFaces_of_apply {a : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {i i' : Fin 3}
    (hi : i = 0 ∧ i' = 1 ∨ i = 1 ∧ i' = 0) (h : ∀ p, a p i = 8 * p.1 - 4)
    (h' : ∀ s, ∀ t ∈ Icc (-1 : ℝ) 1, |a (s, t) i'| < 4) : LeavesFaces a := by
  intro s hs
  refine ⟨i, i', hi, 2 * s - 1, ?_, fun t ht => ⟨?_, h' s t ht, 8, ?_, ?_⟩⟩
  · rcases hs with rfl | rfl <;> norm_num
  · rw [h]
    ring
  · rcases hs with rfl | rfl <;> norm_num
  · have hd : HasDerivAt (fun u : ℝ => 8 * u - 4) 8 s := by
      simpa using ((hasDerivAt_id' s).const_mul 8).sub_const 4
    exact hd.hasDerivWithinAt.congr (fun u _ => h (u, t)) (h (s, t))

/-- A number of absolute value at most `1` divided by `4`. -/
theorem abs_div_four_lt {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : |t / 4| < 4 ∧ |-t / 4| < 4 := by
  constructor <;> rw [abs_lt] <;> constructor <;> linarith [ht.1, ht.2]

/-- The upper band of the standard crossing leaves the faces of the column. -/
theorem leavesFaces_overBand : LeavesFaces overBand :=
  leavesFaces_of_apply (Or.inl ⟨rfl, rfl⟩) overBand_apply_zero fun s t ht => by
    rw [overBand_apply_one]
    exact (abs_div_four_lt ht).1

/-- The lower band of the standard crossing leaves the faces of the column. -/
theorem leavesFaces_underBand : LeavesFaces underBand :=
  leavesFaces_of_apply (Or.inr ⟨rfl, rfl⟩) underBand_apply_one fun s t ht => by
    rw [underBand_apply_zero]
    exact (abs_div_four_lt ht).2

/-- The lower band of the opposite crossing leaves the faces of the column. -/
theorem leavesFaces_oppositeUnderBand : LeavesFaces oppositeUnderBand :=
  leavesFaces_of_apply (Or.inl ⟨rfl, rfl⟩) oppositeUnderBand_apply_zero fun s t ht => by
    rw [oppositeUnderBand_apply_one]
    exact (abs_div_four_lt ht).1

/-- The upper band of the opposite crossing leaves the faces of the column. -/
theorem leavesFaces_oppositeOverBand : LeavesFaces oppositeOverBand :=
  leavesFaces_of_apply (Or.inr ⟨rfl, rfl⟩) oppositeOverBand_apply_one fun s t ht => by
    rw [oppositeOverBand_apply_zero]
    exact (abs_div_four_lt ht).2

/-- The bands of the smoothings leave the faces of the column. -/
theorem leavesFaces_turnBand {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) :
    LeavesFaces (turnBand α β) := by
  have hα2 : α * α = 1 := by rw [← abs_mul_abs_self, hα, mul_one]
  have hβ2 : β * β = 1 := by rw [← abs_mul_abs_self, hβ, mul_one]
  have hM : ∀ t ∈ Icc (-1 : ℝ) 1, 3 < 4 - turnW α β (0, t) / 2 := fun t ht => by
    linarith [(abs_le.1 (abs_turnW_le hα hβ (q := ((0 : ℝ), t)) (abs_le.2 ht))).2]
  have hU : ∀ t s : ℝ, HasDerivAt (fun u => (2 * u - 1) * (4 - turnW α β (0, t) / 2))
      (2 * (4 - turnW α β (0, t) / 2)) s := fun t s => by
    simpa using (((hasDerivAt_id' s).const_mul 2).sub_const 1).mul_const
      (4 - turnW α β (0, t) / 2)
  rintro s (rfl | rfl)
  · refine ⟨0, 1, Or.inl ⟨rfl, rfl⟩, α, hα, fun t ht => ⟨?_, ?_,
      -(α * (2 * (4 - turnW α β (0, t) / 2))), ?_, ?_⟩⟩
    · rw [(turnBand_ends hα hβ (abs_le.2 ht)).1, xPoint_apply_zero]
    · rw [(turnBand_ends hα hβ (abs_le.2 ht)).1, xPoint_apply_one, abs_lt]
      have h := abs_le.1 (show |α * -t| ≤ 1 by
        rw [abs_mul, hα, one_mul, abs_neg]
        exact abs_le.2 ht)
      constructor <;> linarith [h.1, h.2]
    · nlinarith [hM t ht]
    · have hd : HasDerivAt (fun u => α * (turnW α β (0, t) / 2 -
          (2 * u - 1) * (4 - turnW α β (0, t) / 2)))
          (-(α * (2 * (4 - turnW α β (0, t) / 2)))) 0 := by
        simpa using ((hU t 0).const_sub (turnW α β (0, t) / 2)).const_mul α
      have hev : ∀ u : ℝ, u < 1 / 8 → turnBand α β (u, t) 0 = α * (turnW α β (0, t) / 2 -
          (2 * u - 1) * (4 - turnW α β (0, t) / 2)) := fun u hu => by
        have hneg : turnU α β (u, t) ≤ -(3 / 2) := by
          show (2 * u - 1) * (4 - turnW α β (0, t) / 2) ≤ -(3 / 2)
          nlinarith [hM t ht]
        rw [turnBand_apply_zero,
          smoothAbs_eq_abs_of_le (by rw [abs_of_neg (by linarith)]; linarith),
          abs_of_neg (by linarith)]
        show α * ((-((2 * u - 1) * (4 - turnW α β (0, t) / 2)) + turnW α β (0, t) -
          (2 * u - 1) * (4 - turnW α β (0, t) / 2)) / 2) = _
        ring
      refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hev 0 (by norm_num))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))]
        with u hu
      exact hev u hu
  · refine ⟨1, 0, Or.inr ⟨rfl, rfl⟩, β, hβ, fun t ht => ⟨?_, ?_,
      β * (2 * (4 - turnW α β (0, t) / 2)), ?_, ?_⟩⟩
    · rw [(turnBand_ends hα hβ (abs_le.2 ht)).2, yPoint_apply_one]
    · rw [(turnBand_ends hα hβ (abs_le.2 ht)).2, yPoint_apply_zero, abs_lt]
      have h := abs_le.1 (show |β * t| ≤ 1 by
        rw [abs_mul, hβ, one_mul]
        exact abs_le.2 ht)
      constructor <;> linarith [h.1, h.2]
    · nlinarith [hM t ht]
    · have hd : HasDerivAt (fun u => β * ((2 * u - 1) * (4 - turnW α β (0, t) / 2) +
          turnW α β (0, t) / 2)) (β * (2 * (4 - turnW α β (0, t) / 2))) 1 :=
        ((hU t 1).add_const (turnW α β (0, t) / 2)).const_mul β
      have hev : ∀ u : ℝ, 7 / 8 < u → turnBand α β (u, t) 1 = β * ((2 * u - 1) *
          (4 - turnW α β (0, t) / 2) + turnW α β (0, t) / 2) := fun u hu => by
        have hpos : 3 / 2 ≤ turnU α β (u, t) := by
          show 3 / 2 ≤ (2 * u - 1) * (4 - turnW α β (0, t) / 2)
          nlinarith [hM t ht]
        rw [turnBand_apply_one,
          smoothAbs_eq_abs_of_le (by rw [abs_of_pos (by linarith)]; exact hpos),
          abs_of_pos (by linarith)]
        show β * (((2 * u - 1) * (4 - turnW α β (0, t) / 2) +
          (2 * u - 1) * (4 - turnW α β (0, t) / 2) + turnW α β (0, t)) / 2) = _
        ring
      refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hev 1 (by norm_num))
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (7 / 8 : ℝ) < 1 by norm_num))]
        with u hu
      exact hev u hu

/-- The two bands of a smoothing of the standard crossing, cut off by the column, parametrise a
relative framed link which respects the directions of the framed points, when the two faces where
the second band ends are not those of the first. -/
theorem isRelLinkParam_turnBand {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (i₀ i₀' i₁ i₁' : Fin 4)
    (h₀ : facePoints i₀ = xPoint α) (h₀' : facePoints i₀' = yPoint β)
    (h₁ : facePoints i₁ = xPoint (-α)) (h₁' : facePoints i₁' = yPoint (-β))
    (hall : ∀ i : Fin 4, i = i₀ ∨ i = i₀' ∨ i = i₁ ∨ i = i₁') :
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints
      (fun i : Fin 0 => i.elim0) ![turnBand α β, turnBand (-α) (-β)] := by
  have hα' : |-α| = 1 := by rw [abs_neg, hα]
  have hβ' : |-β| = 1 := by rw [abs_neg, hβ]
  refine isRelLinkParam_pair i₀ i₀' i₁ i₁' (contDiff_turnBand α β) (contDiff_turnBand (-α) (-β))
    (fun _ hp => injective_mfderivWithin_turnBand hα hβ hp)
    (fun _ hp => injective_mfderivWithin_turnBand hα' hβ' hp) (turnBand_injOn hα hβ)
    (turnBand_injOn hα' hβ') (fun p hp p' hp' h => ?_)
    (fun p hp => ⟨turnBand_mem_column hα hβ hp, turnBand_lt hα hβ hp⟩)
    (fun p hp => ⟨turnBand_mem_column hα' hβ' hp, turnBand_lt hα' hβ' hp⟩)
    (fun t ht => ?_) (fun t ht => ?_) hall
  · have h1 : turnBand α β p ∈ columnArc α β := by
      rw [← image_turnBand hα hβ]
      exact mem_image_of_mem _ hp
    have h2 : turnBand α β p ∈ columnArc (-α) (-β) := by
      rw [h, ← image_turnBand hα' hβ']
      exact mem_image_of_mem _ hp'
    exact Set.disjoint_left.1 (disjoint_columnArc α β) h1 h2
  · rw [h₀, h₀']
    exact turnBand_ends hα hβ (abs_le.2 ht)
  · rw [h₁, h₁']
    exact turnBand_ends hα' hβ' (abs_le.2 ht)

end ColumnBand

end Skein
