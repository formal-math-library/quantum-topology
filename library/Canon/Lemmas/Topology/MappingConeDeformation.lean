/-
A neighbourhood of the target in the reduced mapping cone and its deformation.
-/
import Canon.Lemmas.RelativeCohomology.CylinderBottom
import Canon.Lemmas.Topology.MappingCone
import Canon.Lemmas.Topology.WellPointed

/-!
# A neighbourhood of `Y` in the mapping cone

Let `g : X → Y` be a map of pointed spaces and `V` a neighbourhood of the base point `x₀` of
`X` which a deformation `h` of `X`, fixing `x₀` and mapping `V` into itself, contracts to
`x₀`.  In the reduced mapping cone of `g` the image of `Y` has the neighbourhood `W` of the
points of `Y` and of the points `[x, t]` with `x ∈ V`, `t < 1/3` or `t > 2/3`.  A deformation
of the cone, which fixes the points of `Y`, maps `W` into itself and ends at a map sending `W`
into `Y`; it sends the points `[x, t]` with `x = x₀`, or `t > 2/3`, or `x ∈ V` and `t > 1/3`,
to the base point.

## Main definitions

* `Topology.MappingCone.ends g x₀ y₀ V`: the neighbourhood `W`.
* `Topology.MappingCone.upper g x₀ y₀ V`: the part of `W` that is sent to the base point.

## Main results

* `Topology.MappingCone.exists_deformation`: the deformation of the cone.
-/

universe u

open unitInterval AlgebraicTopology

namespace Topology

namespace MappingCone

variable {X Y : Type u} {g : X → Y} {x₀ : X} {y₀ : Y} {V : Set X}

/-- The points of `Y`, and the points `[x, t]` of the mapping cone with `x ∈ V`, `t < 1/3` or
`t > 2/3`. -/
def ends (g : X → Y) (x₀ : X) (y₀ : Y) (V : Set X) : Set (MappingCone g x₀ y₀) :=
  cell g x₀ y₀ '' cylinderEnds V ∪ Set.range (incl g x₀ y₀)

/-- The points `[x, t]` of the mapping cone with `x = x₀`, or `t > 2/3`, or `x ∈ V` and
`t > 1/3`. -/
def upper (g : X → Y) (x₀ : X) (y₀ : Y) (V : Set X) : Set (MappingCone g x₀ y₀) :=
  cell g x₀ y₀ '' cylinderUpper V x₀

/-- The bottom, the top and the segment over the base point lie in the part of the cylinder
near the ends. -/
theorem boundary_subset_cylinderEnds (hV : x₀ ∈ V) : boundary x₀ ⊆ cylinderEnds V := by
  rintro p (h | h | h)
  · exact Or.inr (Or.inl (by rw [h]; norm_num))
  · exact Or.inr (Or.inr (by rw [h]; norm_num))
  · exact Or.inl (by rw [h]; exact hV)

/-- A point of the cylinder gives a point of the neighbourhood `ends g x₀ y₀ V` exactly when it
lies in the part of the cylinder near the ends. -/
theorem cell_mem_ends_iff (hg : g x₀ = y₀) (hV : x₀ ∈ V) (p : X × I) :
    cell g x₀ y₀ p ∈ ends g x₀ y₀ V ↔ p ∈ cylinderEnds V := by
  constructor
  · rintro (⟨q, hq, hqp⟩ | ⟨y, hy⟩)
    · rcases eq_or_mem_boundary_of_cell_eq_cell hqp with rfl | ⟨-, hb⟩
      · exact hq
      · exact boundary_subset_cylinderEnds hV hb
    · exact boundary_subset_cylinderEnds hV (mem_boundary_of_cell_eq_incl hg hy.symm)
  · exact fun hp => Or.inl ⟨p, hp, rfl⟩

/-- The points of `Y` lie in the neighbourhood `ends g x₀ y₀ V`. -/
theorem range_incl_subset_ends : Set.range (incl g x₀ y₀) ⊆ ends g x₀ y₀ V :=
  fun _ hz => Or.inr hz

/-- The base point lies in `upper g x₀ y₀ V`. -/
theorem base_mem_upper : base g x₀ y₀ ∈ upper g x₀ y₀ V :=
  ⟨(x₀, 0), Or.inl rfl, cell_pt 0⟩

/-- The set `upper g x₀ y₀ V` lies in the neighbourhood `ends g x₀ y₀ V`. -/
theorem upper_subset_ends (hV : x₀ ∈ V) : upper g x₀ y₀ V ⊆ ends g x₀ y₀ V := by
  rintro _ ⟨p, hp, rfl⟩
  exact Or.inl ⟨p, cylinderUpper_subset_cylinderEnds hV hp, rfl⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The neighbourhood `ends g x₀ y₀ V` is open when `V` is. -/
theorem isOpen_ends (hg : g x₀ = y₀) (hVo : IsOpen V) (hV : x₀ ∈ V) :
    IsOpen (ends g x₀ y₀ V) := by
  rw [isOpen_iff]
  constructor
  · have h : cell g x₀ y₀ ⁻¹' ends g x₀ y₀ V = cylinderEnds V :=
      Set.ext fun p => cell_mem_ends_iff hg hV p
    rw [h]
    exact isOpen_cylinderEnds hVo
  · have h : incl g x₀ y₀ ⁻¹' ends g x₀ y₀ V = Set.univ :=
      Set.eq_univ_of_forall fun y => Or.inr ⟨y, rfl⟩
    rw [h]
    exact isOpen_univ

/-- **The deformation of the mapping cone.**  Let `h` be a deformation of `X` which fixes the
base point `x₀`, maps the neighbourhood `V` of `x₀` into itself and ends at a map sending `V`
to `x₀`.  Then there is a deformation of the mapping cone of `g` which fixes the points of
`Y`, maps the neighbourhood `ends g x₀ y₀ V` of `Y` into itself, ends at a map sending this
neighbourhood into `Y`, and sends `upper g x₀ y₀ V` to the base point at the end. -/
theorem exists_deformation (h : C(I × X, X)) (h0 : ∀ x, h (0, x) = x)
    (hpt : ∀ t, h (t, x₀) = x₀) (hVV : ∀ t, ∀ x ∈ V, h (t, x) ∈ V)
    (h1 : ∀ x ∈ V, h (1, x) = x₀) :
    ∃ K : C(I × MappingCone g x₀ y₀, MappingCone g x₀ y₀),
      (∀ z, K (0, z) = z) ∧ (∀ s y, K (s, incl g x₀ y₀ y) = incl g x₀ y₀ y) ∧
      (∀ s, ∀ z ∈ ends g x₀ y₀ V, K (s, z) ∈ ends g x₀ y₀ V) ∧
      (∀ z ∈ ends g x₀ y₀ V, K (1, z) ∈ Set.range (incl g x₀ y₀)) ∧
      ∀ z ∈ upper g x₀ y₀ V, K (1, z) = base g x₀ y₀ := by
  obtain ⟨K, hKc, hKi⟩ := exists_lift (g := g) (x₀ := x₀) (y₀ := y₀)
    (⟨fun z => cell g x₀ y₀ (h (z.1 * tripleMin z.2.2, z.2.1), endsSqueeze (z.1, z.2.2)),
      continuous_cell.comp (by fun_prop)⟩ : C(I × (X × I), MappingCone g x₀ y₀))
    (⟨fun z => incl g x₀ y₀ z.2, continuous_incl.comp continuous_snd⟩ :
      C(I × Y, MappingCone g x₀ y₀))
    (fun s x => by
      change cell g x₀ y₀ (h (s * tripleMin 0, x), endsSqueeze (s, 0)) = incl g x₀ y₀ (g x)
      rw [tripleMin_zero, mul_zero, h0, endsSqueeze_zero_right, cell_zero])
    (fun s x => by
      change cell g x₀ y₀ (h (s * tripleMin 1, x), endsSqueeze (s, 1)) = incl g x₀ y₀ y₀
      rw [endsSqueeze_one_right, cell_one]
      rfl)
    (fun s t => by
      change cell g x₀ y₀ (h (s * tripleMin t, x₀), endsSqueeze (s, t)) = incl g x₀ y₀ y₀
      rw [hpt, cell_pt]
      rfl)
  have hK : ∀ (s : I) (x : X) (t : I), K (s, cell g x₀ y₀ (x, t)) =
      cell g x₀ y₀ (h (s * tripleMin t, x), endsSqueeze (s, t)) := fun s x t => hKc s (x, t)
  refine ⟨K, ?_, hKi, ?_, ?_, ?_⟩
  · intro z
    induction z using ind with
    | hcell p =>
      obtain ⟨x, t⟩ := p
      rw [hK, zero_mul, h0, endsSqueeze_zero_left]
    | hincl y => exact hKi 0 y
  · rintro s _ (⟨⟨x, t⟩, hp, rfl⟩ | ⟨y, rfl⟩)
    · rw [hK]
      refine Or.inl ⟨_, ?_, rfl⟩
      rcases hp with hx | ht | ht
      · exact Or.inl (hVV _ x hx)
      · exact Or.inr (Or.inl (coe_endsSqueeze_lt s ht))
      · exact Or.inr (Or.inr (lt_coe_endsSqueeze s ht))
    · rw [hKi]
      exact Or.inr ⟨y, rfl⟩
  · rintro _ (⟨⟨x, t⟩, hp, rfl⟩ | ⟨y, rfl⟩)
    · rw [hK]
      have hlow : ∀ ht : (t : ℝ) < 1 / 3,
          cell g x₀ y₀ (h (1 * tripleMin t, x), endsSqueeze (1, t)) ∈
            Set.range (incl g x₀ y₀) := fun ht => by
        rw [endsSqueeze_one_left_of_lt ht, cell_zero]
        exact ⟨_, rfl⟩
      rcases hp with hx | ht | ht
      · rcases lt_or_ge (t : ℝ) (1 / 3) with ht | ht
        · exact hlow ht
        · rw [tripleMin_of_le ht, one_mul, h1 x hx, cell_pt]
          exact ⟨y₀, rfl⟩
      · exact hlow ht
      · rw [endsSqueeze_one_left_of_gt ht, cell_one]
        exact ⟨y₀, rfl⟩
    · rw [hKi]
      exact ⟨y, rfl⟩
  · rintro _ ⟨⟨x, t⟩, hp, rfl⟩
    rw [hK]
    rcases hp with hx | ht | ⟨hx, ht⟩
    · rw [show x = x₀ from hx, hpt, cell_pt]
    · rw [endsSqueeze_one_left_of_gt ht, cell_one]
    · rw [tripleMin_of_le ht.le, one_mul, h1 x hx, cell_pt]

end MappingCone

end Topology
