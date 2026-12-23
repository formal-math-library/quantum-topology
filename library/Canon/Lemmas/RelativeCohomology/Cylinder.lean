/-
The relative cohomology of a cylinder relative to its two ends and a neighbourhood of a point.
-/
import Canon.Lemmas.RelativeCohomology.Collapse
import Canon.Lemmas.RelativeCohomology.Triple

/-!
# The cylinder relative to its ends

For an open subset `V` of a space `X`, let `N` be the subset of the cylinder `X × [0, 1]` of the
points `(x, t)` with `x ∈ V`, `t < 1/3` or `t > 2/3`, and `N₀` the subset of the points with
`x ∈ V` or `t < 1/3`.  The cohomology of the cylinder relative to `N₀` vanishes, so the
connecting homomorphism `H^n(N, N₀) → H^(n + 1)(X × [0, 1], N)` is bijective; and the inclusion
`x ↦ (x, 1)` of `(X, V)` in `(N, N₀)` induces a bijection of relative cohomology, by excision
and a deformation.  Together: `H^(n + 1)(X × [0, 1], N) ≅ H^n(X, V)`.

## Main definitions

* `AlgebraicTopology.cylinderEnds V`: the subset `N`.
* `AlgebraicTopology.cylinderLower V`: the subset `N₀`.
* `AlgebraicTopology.cylinderTop V`: the map `x ↦ (x, 1)` from `X` to the subspace `N`.

## Main results

* `AlgebraicTopology.relativeCohomology.bijective_connecting_cylinder`.
* `AlgebraicTopology.relativeCohomology.bijective_map_cylinderTop`.
-/

universe u v w

open unitInterval

namespace AlgebraicTopology

variable {X : Type u}

/-- The points `(x, t)` of the cylinder `X × [0, 1]` with `x ∈ V`, `t < 1/3` or `t > 2/3`. -/
def cylinderEnds (V : Set X) : Set (X × I) :=
  {p | p.1 ∈ V ∨ (p.2 : ℝ) < 1 / 3 ∨ 2 / 3 < (p.2 : ℝ)}

/-- The points `(x, t)` of the cylinder `X × [0, 1]` with `x ∈ V` or `t < 1/3`. -/
def cylinderLower (V : Set X) : Set (X × I) :=
  {p | p.1 ∈ V ∨ (p.2 : ℝ) < 1 / 3}

/-- The lower part of the cylinder lies in the part near the ends. -/
theorem cylinderLower_subset_cylinderEnds (V : Set X) : cylinderLower V ⊆ cylinderEnds V :=
  fun _ hp => hp.elim Or.inl fun h => Or.inr (Or.inl h)

variable [TopologicalSpace X]

/-- The lower part of the cylinder over an open set is open. -/
theorem isOpen_cylinderLower {V : Set X} (hV : IsOpen V) : IsOpen (cylinderLower V) :=
  (hV.preimage continuous_fst).union
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)

/-- The part of the cylinder near the ends, over an open set, is open. -/
theorem isOpen_cylinderEnds {V : Set X} (hV : IsOpen V) : IsOpen (cylinderEnds V) :=
  (hV.preimage continuous_fst).union
    ((isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).union
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)))

/-- The inclusion `x ↦ (x, 1)` of `X` in the part of the cylinder near the ends. -/
def cylinderTop (V : Set X) : C(X, ↥(cylinderEnds V)) :=
  ⟨fun x => ⟨(x, 1), Or.inr (Or.inr (by norm_num))⟩, by fun_prop⟩

/-- The inclusion `x ↦ (x, 1)` maps `V` into the lower part of the cylinder. -/
theorem mapsTo_cylinderTop (V : Set X) :
    Set.MapsTo (cylinderTop V) V (Subtype.val ⁻¹' cylinderLower V) :=
  fun _ hx => Or.inl hx

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- The cohomology of the cylinder relative to its lower part vanishes: the cylinder deforms
to its bottom. -/
theorem relativeCohomology.subsingleton_cylinderLower (V : Set X) (k : ℕ) :
    Subsingleton (relativeCohomology R (X × I) A (cylinderLower V) k) := by
  refine relativeCohomology.subsingleton_of_homotopy R A k
    ⟨fun z => (z.2.1, σ z.1 * z.2.2), by fun_prop⟩ ?_ ?_ ?_
  · rintro ⟨x, t⟩
    simp
  · rintro s ⟨x, t⟩ (h | h)
    · exact Or.inl h
    · refine Or.inr ?_
      have h1 : (((σ s * t : I)) : ℝ) ≤ t := by
        have := s.2.1
        have := s.2.2
        have := t.2.1
        simp only [Set.Icc.coe_mul, coe_symm_eq]
        nlinarith
      exact lt_of_le_of_lt h1 h
  · rintro ⟨x, t⟩
    refine Or.inr ?_
    simp

/-- **The connecting isomorphism of the cylinder.**  The connecting homomorphism from the
cohomology of the part `N` of the cylinder near the ends, relative to the lower part `N₀`, to the
cohomology of the cylinder relative to `N` is bijective. -/
theorem relativeCohomology.bijective_connecting_cylinder (V : Set X) (n : ℕ) :
    Function.Bijective (relativeCohomology.connecting R A (cylinderEnds V)
      (Subtype.val ⁻¹' cylinderLower V) n) :=
  relativeCohomology.bijective_connecting_of_subsingleton R A
    (cylinderLower_subset_cylinderEnds V)
    (relativeCohomology.subsingleton_cylinderLower R A V) n

/-- **The top of the cylinder.**  For an open subset `V` of `X`, the inclusion `x ↦ (x, 1)` of
`(X, V)` in the part `N` of the cylinder near the ends, relative to the lower part `N₀`, induces
a bijection `H^n(N, N₀; A) → H^n(X, V; A)`. -/
theorem relativeCohomology.bijective_map_cylinderTop {V : Set X} (hV : IsOpen V) (n : ℕ) :
    Function.Bijective (relativeCohomology.map R A n (cylinderTop V) (mapsTo_cylinderTop V)) := by
  -- the upper third of the cylinder
  let M : Set (X × I) := {p | 2 / 3 < (p.2 : ℝ)}
  have hM : IsOpen M := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  have hMN : M ⊆ cylinderEnds V := fun _ hp => Or.inr (Or.inr hp)
  let ι : C(↥M, ↥(cylinderEnds V)) := ⟨Set.inclusion hMN, continuous_inclusion hMN⟩
  have hι : Topology.IsEmbedding ι := Topology.IsEmbedding.inclusion hMN
  have hrange : Set.range ι = Subtype.val ⁻¹' M := by
    ext p
    constructor
    · rintro ⟨m, rfl⟩
      exact m.2
    · intro hp
      exact ⟨⟨p.1, hp⟩, rfl⟩
  -- excision of the lower two thirds
  have hUV : interior (Set.range ι) ∪
      interior (Subtype.val ⁻¹' cylinderLower V : Set ↥(cylinderEnds V)) = Set.univ := by
    rw [hrange, (hM.preimage continuous_subtype_val).interior_eq,
      ((isOpen_cylinderLower hV).preimage continuous_subtype_val).interior_eq,
      Set.eq_univ_iff_forall]
    rintro ⟨p, h | h | h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  have hmι : Set.MapsTo ι (ι ⁻¹' (Subtype.val ⁻¹' cylinderLower V))
      (Subtype.val ⁻¹' cylinderLower V) := fun _ hp => hp
  have hexc := relativeCohomology.bijective_map_excision R A ι hι
    (Subtype.val ⁻¹' cylinderLower V) hUV n hmι
  -- the upper third deforms to the top
  let a : C(X, ↥M) := ⟨fun x => ⟨(x, 1), show (2 / 3 : ℝ) < ((1 : I) : ℝ) by norm_num⟩,
    by fun_prop⟩
  let b : C(↥M, X) := ⟨fun p => p.1.1, by fun_prop⟩
  have hma : Set.MapsTo a V (ι ⁻¹' (Subtype.val ⁻¹' cylinderLower V)) := fun _ hx => Or.inl hx
  have hmb : Set.MapsTo b (ι ⁻¹' (Subtype.val ⁻¹' cylinderLower V)) V := by
    rintro ⟨⟨x, t⟩, ht⟩ (h | h)
    · exact h
    · exact absurd (lt_trans h (by norm_num : (1 / 3 : ℝ) < 2 / 3)) (not_lt.2 (le_of_lt ht))
  have hba : ContinuousMap.HomotopicOfPairs (b.comp a) (ContinuousMap.id X) V V :=
    ContinuousMap.HomotopicWith.refl _ fun _ hx => hx
  have hle : ∀ s t : I, (t : ℝ) ≤ ((σ (s * σ t) : I) : ℝ) := by
    intro s t
    have := s.2.1
    have := s.2.2
    have := t.2.2
    simp only [coe_symm_eq, Set.Icc.coe_mul]
    nlinarith
  have hab : ContinuousMap.HomotopicOfPairs (a.comp b) (ContinuousMap.id ↥M)
      (ι ⁻¹' (Subtype.val ⁻¹' cylinderLower V)) (ι ⁻¹' (Subtype.val ⁻¹' cylinderLower V)) := by
    refine ContinuousMap.homotopicOfPairs_of_map
      ⟨fun z => ⟨(z.2.1.1, σ (z.1 * σ z.2.1.2)), lt_of_lt_of_le z.2.2 (hle z.1 z.2.1.2)⟩,
        by fun_prop⟩ ?_ ?_ ?_
    · rintro ⟨⟨x, t⟩, ht⟩
      refine Subtype.ext (Prod.ext rfl ?_)
      change σ (0 * σ t) = 1
      simp
    · rintro ⟨⟨x, t⟩, ht⟩
      refine Subtype.ext (Prod.ext rfl ?_)
      change σ (1 * σ t) = t
      simp
    · rintro s ⟨⟨x, t⟩, ht⟩ (h | h)
      · exact Or.inl h
      · exact absurd (lt_trans h (by norm_num : (1 / 3 : ℝ) < 2 / 3)) (not_lt.2 (le_of_lt ht))
  have hdef := relativeCohomology.bijective_map_of_homotopyEquiv R A n a b hma hmb hba hab
  -- the inclusion of the top factors through the upper third
  have hm : Set.MapsTo (ι.comp a) V (Subtype.val ⁻¹' cylinderLower V) := hmι.comp hma
  have hfac : relativeCohomology.map R A n (cylinderTop V) (mapsTo_cylinderTop V) =
      (relativeCohomology.map R A n a hma).comp (relativeCohomology.map R A n ι hmι) := by
    rw [← relativeCohomology.map_comp R A n ι a hmι hma hm]
    exact relativeCohomology.map_congr R A n _ _ rfl
  rw [hfac]
  exact hdef.comp hexc

end AlgebraicTopology
