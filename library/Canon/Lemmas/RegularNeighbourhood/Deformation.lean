/-
The neighbourhoods of a full subpolyhedron deform onto it.
-/
import Canon.Lemmas.RegularNeighbourhood.JoinSlide
import Mathlib.Topology.Homotopy.Equiv

/-!
# Deformation onto a full subpolyhedron

The points with at least half their weight in a full subpolyhedron `X` slide along the join lines
into `X`.  So they form a space which deforms onto `X`.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.IsFullNeighbourhood.nonempty_homotopyEquiv`: the space is
  homotopy equivalent to `X`.
* `ComparisonTheorems.RegularNeighbourhood.IsFullNeighbourhood.connectedSpace`: it is connected if `X` is.
-/

open Geometry Geometry.SimplicialComplex Set Topology
open scoped unitInterval

namespace ComparisonTheorems.RegularNeighbourhood.IsFullNeighbourhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {X : Set E}

/-- **The deformation.**  The points with weight at least one half slide into `X`, at the time zero,
and the points of `X` do not move. -/
theorem exists_deformation (h : IsFullNeighbourhood K X) :
    ∃ H : I × {x | 1 / 2 ≤ weight K X x} → {x | 1 / 2 ≤ weight K X x}, Continuous H ∧
      (∀ x, H (1, x) = x) ∧ (∀ x, (H (0, x) : E) ∈ X) ∧
        ∀ (t : I) (x : {x | 1 / 2 ≤ weight K X x}), (x : E) ∈ X → H (t, x) = x := by
  have hpos : ∀ (t : I) (x : {x | 1 / 2 ≤ weight K X x}),
      0 < weight K X x + t * (1 - weight K X x) := fun t x =>
    add_pos_of_pos_of_nonneg (one_half_pos.trans_le x.2)
      (mul_nonneg t.2.1 (sub_nonneg.2 (weight_le_one K X x)))
  have hw : ∀ (t : I) (x : {x | 1 / 2 ≤ weight K X x}), weight K X (slide K X t x) =
      (weight K X x + t * (1 - weight K X x))⁻¹ * weight K X x := fun t x => by
    have hx : (x : E) ∈ K.space := by
      by_contra hx
      have h1 : 1 / 2 ≤ weight K X (x : E) := x.2
      rw [weight_of_notMem hx] at h1
      norm_num at h1
    have h1 := inv_pos.2 (hpos t x)
    rw [slide, smul_add, smul_smul]
    refine (weight_part_rescale hx h1.le (mul_nonneg h1.le t.2.1) ?_).1
    rw [mul_assoc, ← mul_add, inv_mul_cancel₀ (hpos t x).ne']
  refine ⟨fun p => ⟨slide K X p.1 p.2, ?_⟩, ?_, fun x => Subtype.ext (slide_one _), fun x => ?_,
    fun t x hx => Subtype.ext ?_⟩
  · show 1 / 2 ≤ weight K X _
    rw [hw]
    refine p.2.2.trans (le_mul_of_one_le_left (weight_nonneg K X _)
      ((one_le_inv₀ (hpos _ _)).2 ?_))
    nlinarith [mul_le_of_le_one_left (sub_nonneg.2 (weight_le_one K X (p.2 : E))) p.1.2.2]
  · have h1 := h.continuous_weight
    have h2 := h.continuous_part
    refine Continuous.subtype_mk ?_ _
    unfold slide
    exact Continuous.smul (Continuous.inv₀ (by fun_prop) fun p => (hpos p.1 p.2).ne')
      (by fun_prop)
  · rw [← h.weight_eq_one_iff, hw, Icc.coe_zero, zero_mul, add_zero,
      inv_mul_cancel₀ (one_half_pos.trans_le x.2).ne']
  · have h1 := h.weight_eq_one_iff.2 hx
    simp [slide, h1, part_eq_self h1]

/-- The points with weight at least one half form a space homotopy equivalent to `X`. -/
theorem nonempty_homotopyEquiv (h : IsFullNeighbourhood K X) :
    Nonempty (ContinuousMap.HomotopyEquiv {x | 1 / 2 ≤ weight K X x} X) := by
  obtain ⟨H, hH, hH1, hH0, hHX⟩ := h.exists_deformation
  have hX : ∀ x ∈ X, 1 / 2 ≤ weight K X x := fun x hx => by
    rw [h.weight_eq_one_iff.2 hx]
    norm_num
  refine ⟨⟨⟨fun x => ⟨H (0, x), hH0 x⟩, by fun_prop⟩, ⟨inclusion hX, continuous_inclusion hX⟩,
    ⟨⟨⟨H, hH⟩, fun x => rfl, hH1⟩⟩, ?_⟩⟩
  convert ContinuousMap.Homotopic.refl _
  exact ContinuousMap.ext fun x => Subtype.ext
    (congrArg Subtype.val (hHX 0 (inclusion hX x) x.2)).symm

/-- The points with weight at least one half form a connected space if `X` is connected. -/
theorem connectedSpace (h : IsFullNeighbourhood K X) [ConnectedSpace X] :
    ConnectedSpace {x | 1 / 2 ≤ weight K X x} := by
  obtain ⟨H, hH, hH1, hH0, -⟩ := h.exists_deformation
  have hX : ∀ x ∈ X, 1 / 2 ≤ weight K X x := fun x hx => by
    rw [h.weight_eq_one_iff.2 hx]
    norm_num
  obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
  have hc := isPreconnected_range (continuous_inclusion hX)
  refine { isPreconnected_univ := isPreconnected_of_forall (inclusion hX x) fun y _ => ?_
           toNonempty := ⟨inclusion hX x⟩ }
  exact ⟨range (inclusion hX) ∪ range fun t => H (t, y), subset_univ _, .inl ⟨x, rfl⟩,
    .inr ⟨1, hH1 y⟩, hc.union (H (0, y)) ⟨⟨_, hH0 y⟩, rfl⟩ ⟨0, rfl⟩
      (isPreconnected_range (hH.comp (by fun_prop)))⟩

end ComparisonTheorems.RegularNeighbourhood.IsFullNeighbourhood
