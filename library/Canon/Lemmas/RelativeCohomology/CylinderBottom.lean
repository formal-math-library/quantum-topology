/-
The relative cohomology of a cylinder relative to its ends and the segment over a point.
-/
import Canon.Lemmas.RelativeCohomology.Cylinder

/-!
# The cylinder relative to its ends, seen from the bottom

Let `V` be an open neighbourhood of a point `x₀` of a space `X` which a deformation of `X`,
fixing `x₀` and mapping `V` into itself, contracts to `x₀`.  Let `N` be the subset of the
cylinder `X × [0, 1]` of the points `(x, t)` with `x ∈ V`, `t < 1/3` or `t > 2/3`, and `N₁` the
subset of the points with `x = x₀`, or `t > 2/3`, or `x ∈ V` and `t > 1/3`.  The cohomology of
the cylinder relative to `N₁` vanishes, so the connecting homomorphism
`H^n(N, N₁) → H^(n + 1)(X × [0, 1], N)` is bijective; and the inclusion `x ↦ (x, 0)` of
`(X, x₀)` in `(N, N₁)` induces a bijection of relative cohomology, by excision and a
deformation.  Unlike the lower part `AlgebraicTopology.cylinderLower`, the subset `N₁` meets
the bottom of the cylinder in the one point `(x₀, 0)`; this is what the mapping cone needs.

## Main definitions

* `AlgebraicTopology.cylinderUpper V x₀`: the subset `N₁`.
* `AlgebraicTopology.cylinderBottom V`: the map `x ↦ (x, 0)` from `X` to the subspace `N`.

## Main results

* `AlgebraicTopology.relativeCohomology.bijective_connecting_cylinderUpper`.
* `AlgebraicTopology.relativeCohomology.bijective_map_cylinderBottom`.
-/

universe u v w

open unitInterval

namespace unitInterval

/-- The map `t ↦ min 1 (3 t)` of the unit interval. -/
noncomputable def tripleMin : C(I, I) :=
  ⟨fun t => Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (t : ℝ)), by fun_prop⟩

/-- The map `t ↦ min 1 (3 t)` takes `0` to `0`. -/
theorem tripleMin_zero : tripleMin 0 = 0 := by
  refine Subtype.ext ?_
  change ((Set.projIcc (0 : ℝ) 1 zero_le_one (3 * ((0 : I) : ℝ)) : I) : ℝ) = 0
  rw [Set.coe_projIcc]
  simp

/-- The map `t ↦ min 1 (3 t)` takes every `t ≥ 1/3` to `1`. -/
theorem tripleMin_of_le {t : I} (h : 1 / 3 ≤ (t : ℝ)) : tripleMin t = 1 := by
  refine Subtype.ext ?_
  change ((Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (t : ℝ)) : I) : ℝ) = 1
  rw [Set.coe_projIcc, min_eq_left (by linarith), max_eq_right zero_le_one]

end unitInterval

namespace AlgebraicTopology

variable {X : Type u}

/-- The points `(x, t)` of the cylinder `X × [0, 1]` with `x = x₀`, or `t > 2/3`, or `x ∈ V`
and `t > 1/3`. -/
def cylinderUpper (V : Set X) (x₀ : X) : Set (X × I) :=
  {p | p.1 = x₀ ∨ 2 / 3 < (p.2 : ℝ) ∨ (p.1 ∈ V ∧ 1 / 3 < (p.2 : ℝ))}

/-- The upper part of the cylinder lies in the part near the ends. -/
theorem cylinderUpper_subset_cylinderEnds {V : Set X} {x₀ : X} (hV : x₀ ∈ V) :
    cylinderUpper V x₀ ⊆ cylinderEnds V := by
  rintro p (h | h | h)
  · exact Or.inl (by rw [h]; exact hV)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h.1

variable [TopologicalSpace X]

/-- The inclusion `x ↦ (x, 0)` of `X` in the part of the cylinder near the ends. -/
def cylinderBottom (V : Set X) : C(X, ↥(cylinderEnds V)) :=
  ⟨fun x => ⟨(x, 0), Or.inr (Or.inl (by norm_num))⟩, by fun_prop⟩

/-- The inclusion `x ↦ (x, 0)` maps `x₀` into the upper part of the cylinder. -/
theorem mapsTo_cylinderBottom (V : Set X) (x₀ : X) :
    Set.MapsTo (cylinderBottom V) {x₀} (Subtype.val ⁻¹' cylinderUpper V x₀) :=
  fun _ hx => Or.inl hx

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- The cohomology of the cylinder relative to its upper part vanishes: the cylinder deforms
to its top. -/
theorem relativeCohomology.subsingleton_cylinderUpper (V : Set X) (x₀ : X) (k : ℕ) :
    Subsingleton (relativeCohomology R (X × I) A (cylinderUpper V x₀) k) := by
  have hle : ∀ s t : I, (t : ℝ) ≤ ((σ (σ s * σ t) : I) : ℝ) := by
    intro s t
    have := s.2.1
    have := s.2.2
    have := t.2.2
    simp only [coe_symm_eq, Set.Icc.coe_mul]
    nlinarith
  refine relativeCohomology.subsingleton_of_homotopy R A k
    ⟨fun z => (z.2.1, σ (σ z.1 * σ z.2.2)), by fun_prop⟩ ?_ ?_ ?_
  · rintro ⟨x, t⟩
    simp
  · rintro s ⟨x, t⟩ (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (lt_of_lt_of_le h (hle s t)))
    · exact Or.inr (Or.inr ⟨h.1, lt_of_lt_of_le h.2 (hle s t)⟩)
  · rintro ⟨x, t⟩
    refine Or.inr (Or.inl ?_)
    simp
    norm_num

/-- **The connecting isomorphism of the cylinder, for the upper part.**  The connecting
homomorphism from the cohomology of the part `N` of the cylinder near the ends, relative to the
upper part `N₁`, to the cohomology of the cylinder relative to `N` is bijective. -/
theorem relativeCohomology.bijective_connecting_cylinderUpper {V : Set X} {x₀ : X}
    (hV : x₀ ∈ V) (n : ℕ) :
    Function.Bijective (relativeCohomology.connecting R A (cylinderEnds V)
      (Subtype.val ⁻¹' cylinderUpper V x₀) n) :=
  relativeCohomology.bijective_connecting_of_subsingleton R A
    (cylinderUpper_subset_cylinderEnds hV)
    (relativeCohomology.subsingleton_cylinderUpper R A V x₀) n

/-- **The bottom of the cylinder.**  Let `V` be an open neighbourhood of `x₀` and `h` a
deformation of `X` which fixes `x₀`, maps `V` into itself and ends at a map sending `V` to
`x₀`.  Then the inclusion `x ↦ (x, 0)` of `(X, x₀)` in the part `N` of the cylinder near the
ends, relative to the upper part `N₁`, induces a bijection `H^n(N, N₁; A) → H^n(X, x₀; A)`. -/
theorem relativeCohomology.bijective_map_cylinderBottom {V : Set X} {x₀ : X} (hVo : IsOpen V)
    (h : C(I × X, X)) (h0 : ∀ x, h (0, x) = x) (hpt : ∀ t, h (t, x₀) = x₀)
    (hVV : ∀ t, ∀ x ∈ V, h (t, x) ∈ V) (h1 : ∀ x ∈ V, h (1, x) = x₀) (n : ℕ) :
    Function.Bijective (relativeCohomology.map R A n (cylinderBottom V)
      (mapsTo_cylinderBottom V x₀)) := by
  -- the lower part of the cylinder which is kept
  let M : Set (X × I) := {p | (p.2 : ℝ) < 1 / 3 ∨ (p.1 ∈ V ∧ (p.2 : ℝ) < 1 / 2)}
  have hM : IsOpen M :=
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).union
      ((hVo.preimage continuous_fst).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
  have hMN : M ⊆ cylinderEnds V := by
    rintro p (hp | hp)
    · exact Or.inr (Or.inl hp)
    · exact Or.inl hp.1
  let ι : C(↥M, ↥(cylinderEnds V)) := ⟨Set.inclusion hMN, continuous_inclusion hMN⟩
  have hι : Topology.IsEmbedding ι := Topology.IsEmbedding.inclusion hMN
  have hrange : Set.range ι = Subtype.val ⁻¹' M := by
    ext p
    constructor
    · rintro ⟨m, rfl⟩
      exact m.2
    · intro hp
      exact ⟨⟨p.1, hp⟩, rfl⟩
  -- the open part of the upper part
  let U : Set (X × I) := {p | 2 / 3 < (p.2 : ℝ) ∨ (p.1 ∈ V ∧ 1 / 3 < (p.2 : ℝ))}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).union
      ((hVo.preimage continuous_fst).inter
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)))
  have hUN : U ⊆ cylinderUpper V x₀ := fun _ hp => Or.inr hp
  -- excision of the upper half
  have hUV : interior (Set.range ι) ∪
      interior (Subtype.val ⁻¹' cylinderUpper V x₀ : Set ↥(cylinderEnds V)) = Set.univ := by
    rw [hrange, (hM.preimage continuous_subtype_val).interior_eq, Set.eq_univ_iff_forall]
    rintro ⟨⟨x, t⟩, hp⟩
    have hcases : (⟨x, t⟩ : X × I) ∈ M ∨ (⟨x, t⟩ : X × I) ∈ U := by
      rcases hp with hx | ht | ht
      · rcases lt_or_ge (t : ℝ) (1 / 2) with ht | ht
        · exact Or.inl (Or.inr ⟨hx, ht⟩)
        · exact Or.inr (Or.inr ⟨hx, lt_of_lt_of_le (by norm_num) ht⟩)
      · exact Or.inl (Or.inl ht)
      · exact Or.inr (Or.inl ht)
    rcases hcases with hm | hu
    · exact Or.inl hm
    · exact Or.inr (mem_interior.2 ⟨Subtype.val ⁻¹' U, fun _ hq => hUN hq,
        hU.preimage continuous_subtype_val, hu⟩)
  have hmι : Set.MapsTo ι (ι ⁻¹' (Subtype.val ⁻¹' cylinderUpper V x₀))
      (Subtype.val ⁻¹' cylinderUpper V x₀) := fun _ hp => hp
  have hexc := relativeCohomology.bijective_map_excision R A ι hι
    (Subtype.val ⁻¹' cylinderUpper V x₀) hUV n hmι
  -- the kept part deforms to the bottom
  let a : C(X, ↥M) := ⟨fun x => ⟨(x, 0), Or.inl (by norm_num)⟩, by fun_prop⟩
  let b : C(↥M, X) := ⟨fun p => h (tripleMin p.1.2, p.1.1), by fun_prop⟩
  have hma : Set.MapsTo a {x₀} (ι ⁻¹' (Subtype.val ⁻¹' cylinderUpper V x₀)) :=
    fun _ hx => Or.inl hx
  have hmb : Set.MapsTo b (ι ⁻¹' (Subtype.val ⁻¹' cylinderUpper V x₀)) {x₀} := by
    rintro ⟨⟨x, t⟩, hm⟩ (hx | ht | ⟨hx, ht⟩)
    · change h (tripleMin t, x) = x₀
      rw [show x = x₀ from hx, hpt]
    · rcases hm with hm | hm
      · exact absurd (lt_trans ht hm) (by norm_num)
      · exact absurd (lt_trans ht hm.2) (by norm_num)
    · have ht' : 1 / 3 ≤ (t : ℝ) := ht.le
      change h (tripleMin t, x) = x₀
      rw [tripleMin_of_le ht', h1 x hx]
  have hba : ContinuousMap.HomotopicOfPairs (b.comp a) (ContinuousMap.id X) {x₀} {x₀} := by
    have e : b.comp a = ContinuousMap.id X := by
      refine ContinuousMap.ext fun x => ?_
      change h (tripleMin 0, x) = x
      rw [tripleMin_zero, h0]
    rw [e]
    exact ContinuousMap.HomotopicWith.refl _ fun _ hx => hx
  -- first the deformation of `X`, slowed down near the bottom
  have hmem1 : ∀ (s : I) (p : ↥M), (h (s * tripleMin p.1.2, p.1.1), p.1.2) ∈ M := by
    rintro s ⟨⟨x, t⟩, hm | hm⟩
    · exact Or.inl hm
    · exact Or.inr ⟨hVV _ x hm.1, hm.2⟩
  let G₁ : C(I × ↥M, ↥M) :=
    ⟨fun z => ⟨(h (z.1 * tripleMin z.2.1.2, z.2.1.1), z.2.1.2), hmem1 z.1 z.2⟩, by fun_prop⟩
  let c : C(↥M, ↥M) := ⟨fun p => G₁ (1, p), by fun_prop⟩
  have hG₁ : ContinuousMap.HomotopicOfPairs (ContinuousMap.id ↥M) c
      (ι ⁻¹' (Subtype.val ⁻¹' cylinderUpper V x₀))
      (ι ⁻¹' (Subtype.val ⁻¹' cylinderUpper V x₀)) := by
    refine ContinuousMap.homotopicOfPairs_of_map G₁ ?_ (fun _ => rfl) ?_
    · rintro ⟨⟨x, t⟩, hm⟩
      refine Subtype.ext (Prod.ext ?_ rfl)
      change h (0 * tripleMin t, x) = x
      rw [zero_mul, h0]
    · rintro s ⟨⟨x, t⟩, hm⟩ (hx | ht | ⟨hx, ht⟩)
      · refine Or.inl ?_
        change h (s * tripleMin t, x) = x₀
        rw [show x = x₀ from hx, hpt]
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr ⟨hVV _ x hx, ht⟩)
  -- then the cylinder is pushed to the bottom
  have hle : ∀ s t : I, (((σ s * t : I)) : ℝ) ≤ t := by
    intro s t
    have := s.2.1
    have := s.2.2
    have := t.2.1
    simp only [Set.Icc.coe_mul, coe_symm_eq]
    nlinarith
  have hmem2 : ∀ (s : I) (p : ↥M), (h (tripleMin p.1.2, p.1.1), σ s * p.1.2) ∈ M := by
    rintro s ⟨⟨x, t⟩, hm | hm⟩
    · exact Or.inl (lt_of_le_of_lt (hle s t) hm)
    · exact Or.inr ⟨hVV _ x hm.1, lt_of_le_of_lt (hle s t) hm.2⟩
  let G₂ : C(I × ↥M, ↥M) :=
    ⟨fun z => ⟨(h (tripleMin z.2.1.2, z.2.1.1), σ z.1 * z.2.1.2), hmem2 z.1 z.2⟩, by fun_prop⟩
  have hG₂ : ContinuousMap.HomotopicOfPairs c (a.comp b)
      (ι ⁻¹' (Subtype.val ⁻¹' cylinderUpper V x₀))
      (ι ⁻¹' (Subtype.val ⁻¹' cylinderUpper V x₀)) := by
    refine ContinuousMap.homotopicOfPairs_of_map G₂ ?_ ?_ ?_
    · rintro ⟨⟨x, t⟩, hm⟩
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change h (tripleMin t, x) = h (1 * tripleMin t, x)
        rw [one_mul]
      · change σ 0 * t = t
        simp
    · rintro ⟨⟨x, t⟩, hm⟩
      refine Subtype.ext (Prod.ext rfl ?_)
      change σ 1 * t = 0
      simp
    · rintro s ⟨⟨x, t⟩, hm⟩ (hx | ht | ⟨hx, ht⟩)
      · refine Or.inl ?_
        change h (tripleMin t, x) = x₀
        rw [show x = x₀ from hx, hpt]
      · rcases hm with hm | hm
        · exact absurd (lt_trans ht hm) (by norm_num)
        · exact absurd (lt_trans ht hm.2) (by norm_num)
      · have ht' : 1 / 3 ≤ (t : ℝ) := ht.le
        refine Or.inl ?_
        change h (tripleMin t, x) = x₀
        rw [tripleMin_of_le ht', h1 x hx]
  have hab : ContinuousMap.HomotopicOfPairs (a.comp b) (ContinuousMap.id ↥M)
      (ι ⁻¹' (Subtype.val ⁻¹' cylinderUpper V x₀))
      (ι ⁻¹' (Subtype.val ⁻¹' cylinderUpper V x₀)) := (hG₁.trans hG₂).symm
  have hdef := relativeCohomology.bijective_map_of_homotopyEquiv R A n a b hma hmb hba hab
  -- the inclusion of the bottom factors through the kept part
  have hm : Set.MapsTo (ι.comp a) {x₀} (Subtype.val ⁻¹' cylinderUpper V x₀) := hmι.comp hma
  have hfac : relativeCohomology.map R A n (cylinderBottom V) (mapsTo_cylinderBottom V x₀) =
      (relativeCohomology.map R A n a hma).comp (relativeCohomology.map R A n ι hmι) := by
    rw [← relativeCohomology.map_comp R A n ι a hmι hma hm]
    exact relativeCohomology.map_congr R A n _ _ rfl
  rw [hfac]
  exact hdef.comp hexc

end AlgebraicTopology
