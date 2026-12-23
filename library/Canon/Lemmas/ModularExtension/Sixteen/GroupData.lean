/-
Pointed fusion data: the F-symbols and R-symbols of an abelian group with associativity scalars
`ω` and braiding scalars `c` satisfy the pentagon and hexagon systems when `(ω, c)` satisfies
the equations of an abelian 3-cocycle.
-/
import Canon.FusionMat.Monoidal
import Canon.Lemmas.FusionMat.Braiding
import Canon.Lemmas.ModularExtension.Sixteen.Data

/-!
# Pointed fusion data

For an additive abelian group `G`, scalars `ω : G → G → G → ℂ` and `c : G → G → ℂ`, the
F-symbols `TensorCat.Sixteen.groupF ω` and R-symbols `TensorCat.Sixteen.groupR c` for the fusion
rules `TensorCat.Sixteen.groupFusion G`:

* `groupF_coherent`: when `ω` is a normalised 3-cocycle without zeros, the data satisfy the laws
  `FusionMat.Coherent` of a monoidal structure on the matrix model, with the inverse F-symbols
  `groupFInv ω` and the unit label `0`;
* `groupR_hexagon`, `groupRInv_hexagon`: the two hexagon equations of an abelian 3-cocycle give
  the hexagon system for `groupR c` and for the R-symbols `groupRInv c` of the inverse braiding;
* `groupFInv_eq_conj`, `groupRInv_eq_conj`: for scalars of absolute value one the inverse
  symbols are the conjugates.
-/

namespace TensorCat.Sixteen

open FSymbol

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The inverse F-symbols of pointed fusion data with associativity scalars `ω`: the coefficient
from the channel `y` of `t ⊗ u` to the channel `x` of `s ⊗ t` is `(ω s t u)⁻¹` on the admissible
labels, and zero elsewhere. -/
noncomputable def groupFInv (ω : G → G → G → ℂ) (s t u v y x : G) : ℂ :=
  if s + t = x ∧ t + u = y ∧ x + u = v then (ω s t u)⁻¹ else 0

/-- The R-symbols of the inverse braiding of pointed fusion data with braiding scalars `c`:
`(c t s)⁻¹` on the channel `s + t` of `s ⊗ t`. -/
noncomputable def groupRInv (c : G → G → ℂ) : G → G → G → ℂ :=
  groupR fun s t => (c t s)⁻¹

omit [DecidableEq G] in
/-- The label `0` is a left unit for the fusion rules of a group. -/
theorem groupFusion_zero_left (s u : G) : groupFusion G 0 s u ↔ s = u := by
  simp [groupFusion]

omit [DecidableEq G] in
/-- The label `0` is a right unit for the fusion rules of a group. -/
theorem groupFusion_zero_right (s u : G) : groupFusion G s 0 u ↔ s = u := by
  simp [groupFusion]

omit [DecidableEq G] in
/-- The fusion rules of an abelian group are symmetric. -/
theorem groupFusion_symm : FusionMat.SymmFusion (groupFusion G) := by
  intro s t u h
  simpa [groupFusion, add_comm] using h

omit [AddCommGroup G] in
/-- The value of a pointed F-symbol on admissible labels. -/
theorem groupF_of_eq [Add G] (ω : G → G → G → ℂ) {s t u v x y : G}
    (h : s + t = x ∧ t + u = y ∧ x + u = v) : groupF ω s t u v x y = ω s t u :=
  if_pos h

omit [AddCommGroup G] in
/-- A pointed F-symbol that does not vanish has admissible labels. -/
theorem groupF_ne_zero [Add G] {ω : G → G → G → ℂ} {s t u v x y : G}
    (h : groupF ω s t u v x y ≠ 0) : s + t = x ∧ t + u = y ∧ x + u = v := by
  by_contra hc
  exact h (if_neg hc)

omit [AddCommGroup G] in
/-- The value of a pointed R-symbol on an admissible channel. -/
theorem groupR_of_eq [Add G] (c : G → G → ℂ) {s t u : G} (h : s + t = u) :
    groupR c s t u = c s t :=
  if_pos h

omit [AddCommGroup G] in
/-- A pointed R-symbol that does not vanish has an admissible channel. -/
theorem groupR_ne_zero [Add G] {c : G → G → ℂ} {s t u : G} (h : groupR c s t u ≠ 0) :
    s + t = u := by
  by_contra hc
  exact h (if_neg hc)

/-- The value of an inverse pointed F-symbol on admissible labels. -/
theorem groupFInv_of_eq (ω : G → G → G → ℂ) {s t u v y x : G}
    (h : s + t = x ∧ t + u = y ∧ x + u = v) : groupFInv ω s t u v y x = (ω s t u)⁻¹ :=
  if_pos h

/-- An inverse pointed F-symbol that does not vanish has admissible labels. -/
theorem groupFInv_ne_zero {ω : G → G → G → ℂ} {s t u v y x : G}
    (h : groupFInv ω s t u v y x ≠ 0) : s + t = x ∧ t + u = y ∧ x + u = v := by
  by_contra hc
  exact h (if_neg hc)

/-- The pointed F-symbols vanish outside the admissible labels. -/
theorem groupF_supported (ω : G → G → G → ℂ) : Supported (groupFusion G) (groupF ω) := by
  intro s t u v x y h
  obtain ⟨rfl, rfl, rfl⟩ := groupF_ne_zero h
  exact ⟨rfl, rfl, rfl, (add_assoc s t u).symm⟩

/-- The pointed F-symbols of a normalised family of scalars are normalised at the unit. -/
theorem groupF_normalized (ω : G → G → G → ℂ) (h : ∀ s t, ω s 0 t = 1) :
    Normalized (groupFusion G) 0 (groupF ω) := by
  intro s t v hN
  rw [groupF_of_eq ω ⟨add_zero s, zero_add t, hN⟩, h]

variable [Fintype G]

/-- The pointed F-symbols of a 3-cocycle satisfy the pentagon equation. -/
theorem groupF_pentagon (ω : G → G → G → ℂ)
    (h : ∀ s t u w, ω (s + t) u w * ω s t (u + w) = ω s t u * ω s (t + u) w * ω t u w) :
    Pentagon (groupF ω) := by
  intro s t u w v x y q p
  rw [Finset.sum_eq_single (t + u)]
  · by_cases hA : s + t = x ∧ x + u = y ∧ u + w = q ∧ y + w = v ∧ t + q = p
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hA
      rw [groupF_of_eq ω ⟨rfl, rfl, rfl⟩, groupF_of_eq ω ⟨rfl, rfl, by abel⟩,
        groupF_of_eq ω ⟨rfl, rfl, rfl⟩, groupF_of_eq ω ⟨by abel, by abel, rfl⟩,
        groupF_of_eq ω ⟨rfl, rfl, by abel⟩]
      exact h s t u w
    · have hL : groupF ω x u w v y q * groupF ω s t q v x p = 0 := by
        by_contra hne
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
        obtain ⟨a1, a2, a3⟩ := groupF_ne_zero h1
        obtain ⟨b1, b2, -⟩ := groupF_ne_zero h2
        exact hA ⟨b1, a1, a2, a3, b2⟩
      have hR : groupF ω s t u y x (t + u) * groupF ω s (t + u) w v y p *
          groupF ω t u w p (t + u) q = 0 := by
        by_contra hne
        obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 hne
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
        obtain ⟨a1, -, a3⟩ := groupF_ne_zero h1
        obtain ⟨-, b2, b3⟩ := groupF_ne_zero h2
        obtain ⟨-, c2, -⟩ := groupF_ne_zero h3
        exact hA ⟨a1, a3, c2, b3, by rw [← c2, ← b2]; abel⟩
      rw [hL, hR]
  · intro r _ hr
    have h0 : groupF ω s t u y x r = 0 := by
      by_contra hne
      exact hr (groupF_ne_zero hne).2.1.symm
    rw [h0, zero_mul, zero_mul]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- The inverse pointed F-symbols are blockwise inverse to the pointed F-symbols, when the
scalars do not vanish. -/
theorem groupF_isInverse (ω : G → G → G → ℂ) (h0 : ∀ s t u, ω s t u ≠ 0) :
    IsInverse (groupFusion G) (groupF ω) (groupFInv ω) := by
  constructor
  · intro s t u v x x'
    rw [Finset.sum_eq_single (t + u)]
    · by_cases hA : x = x' ∧ groupFusion G s t x ∧ groupFusion G x u v
      · obtain ⟨rfl, h1, h2⟩ := hA
        rw [if_pos ⟨rfl, h1, h2⟩, groupF_of_eq ω ⟨h1, rfl, h2⟩, groupFInv_of_eq ω ⟨h1, rfl, h2⟩,
          mul_inv_cancel₀ (h0 s t u)]
      · rw [if_neg hA]
        by_contra hne
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
        obtain ⟨a1, -, a3⟩ := groupF_ne_zero h1
        obtain ⟨b1, -, -⟩ := groupFInv_ne_zero h2
        exact hA ⟨a1.symm.trans b1, a1, a3⟩
    · intro y _ hy
      have hz : groupF ω s t u v x y = 0 := by
        by_contra hne
        exact hy (groupF_ne_zero hne).2.1.symm
      rw [hz, zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · intro s t u v y y'
    rw [Finset.sum_eq_single (s + t)]
    · by_cases hA : y = y' ∧ groupFusion G t u y ∧ groupFusion G s y v
      · obtain ⟨rfl, h1, h2⟩ := hA
        have h3 : s + t + u = v := by
          have h1' : t + u = y := h1
          have h2' : s + y = v := h2
          rw [← h2', ← h1', add_assoc]
        rw [if_pos ⟨rfl, h1, h2⟩, groupF_of_eq ω ⟨rfl, h1, h3⟩, groupFInv_of_eq ω ⟨rfl, h1, h3⟩,
          inv_mul_cancel₀ (h0 s t u)]
      · rw [if_neg hA]
        by_contra hne
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
        obtain ⟨-, a2, a3⟩ := groupFInv_ne_zero h1
        obtain ⟨-, b2, -⟩ := groupF_ne_zero h2
        exact hA ⟨a2.symm.trans b2, a2, by
          change s + y = v
          rw [← a3, ← a2, add_assoc]⟩
    · intro x _ hx
      have hz : groupFInv ω s t u v y x = 0 := by
        by_contra hne
        exact hx (groupFInv_ne_zero hne).1.symm
      rw [hz, zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ _) hn

/-- The pointed fusion data of a normalised 3-cocycle without zeros satisfy the laws of a
monoidal structure on the matrix model, with the unit label `0`. -/
theorem groupF_coherent (ω : G → G → G → ℂ)
    (h : ∀ s t u w, ω (s + t) u w * ω s t (u + w) = ω s t u * ω s (t + u) w * ω t u w)
    (h0 : ∀ s t u, ω s t u ≠ 0) (h1 : ∀ s t, ω s 0 t = 1) :
    FusionMat.Coherent (groupFusion G) (groupF ω) (groupFInv ω) 0 :=
  ⟨groupF_supported ω, groupF_pentagon ω h, groupF_isInverse ω h0, groupF_normalized ω h1,
    groupFusion_zero_left, groupFusion_zero_right⟩

/-- The pointed R-symbols satisfy the hexagon equation for the pointed F-symbols when the
scalars satisfy the first hexagon equation of an abelian 3-cocycle. -/
theorem groupR_hexagon (ω : G → G → G → ℂ) (c : G → G → ℂ)
    (h : ∀ s t u, ω s t u * c s (t + u) * ω t u s = c s t * ω t s u * c s u) :
    HexagonForward (groupF ω) (groupR c) := by
  intro s t u v x z
  rw [Finset.sum_eq_single (t + u)]
  · by_cases hA : s + t = x ∧ x + u = v ∧ s + u = z
    · obtain ⟨rfl, rfl, rfl⟩ := hA
      rw [groupF_of_eq ω ⟨rfl, rfl, rfl⟩, groupR_of_eq c (by abel),
        groupF_of_eq ω ⟨rfl, add_comm u s, by abel⟩, groupR_of_eq c rfl,
        groupF_of_eq ω ⟨add_comm t s, rfl, rfl⟩, groupR_of_eq c rfl]
      exact h s t u
    · have hL : groupF ω s t u v x (t + u) * groupR c s (t + u) v *
          groupF ω t u s v (t + u) z = 0 := by
        by_contra hne
        obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 hne
        obtain ⟨h1, -⟩ := mul_ne_zero_iff.1 h12
        obtain ⟨a1, -, a3⟩ := groupF_ne_zero h1
        obtain ⟨-, c2, -⟩ := groupF_ne_zero h3
        exact hA ⟨a1, a3, (add_comm s u).trans c2⟩
      have hR : groupR c s t x * groupF ω t s u v x z * groupR c s u z = 0 := by
        by_contra hne
        obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 hne
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
        exact hA ⟨groupR_ne_zero h1, (groupF_ne_zero h2).2.2, groupR_ne_zero h3⟩
      rw [hL, hR]
  · intro y _ hy
    have hz : groupF ω s t u v x y = 0 := by
      by_contra hne
      exact hy (groupF_ne_zero hne).2.1.symm
    rw [hz, zero_mul, zero_mul]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- The R-symbols of the inverse braiding of pointed fusion data satisfy the hexagon equation
when the scalars satisfy the second hexagon equation of an abelian 3-cocycle. -/
theorem groupRInv_hexagon (ω : G → G → G → ℂ) (c : G → G → ℂ)
    (h : ∀ s t u, ω s t u * (c (t + u) s)⁻¹ * ω t u s = (c t s)⁻¹ * ω t s u * (c u s)⁻¹) :
    HexagonForward (groupF ω) (groupRInv c) :=
  groupR_hexagon ω _ h

omit [Fintype G] in
/-- The pointed R-symbols and the R-symbols of the inverse braiding are inverse to each
other. -/
theorem groupR_isInverseBraiding (c : G → G → ℂ) (h0 : ∀ s t, c s t ≠ 0) :
    IsInverseBraiding (groupFusion G) (groupR c) (groupRInv c) := by
  intro s t u
  by_cases h : groupFusion G s t u
  · have h' : s + t = u := h
    rw [if_pos h, groupR_of_eq c h', groupRInv, groupR_of_eq _ ((add_comm t s).trans h'),
      mul_inv_cancel₀ (h0 s t)]
  · rw [if_neg h]
    have hz : groupR c s t u = 0 := by
      by_contra hne
      exact h (groupR_ne_zero hne)
    rw [hz, zero_mul]

omit [Fintype G] in
/-- For associativity scalars of absolute value one, the inverse pointed F-symbols are the
conjugates of the pointed F-symbols. -/
theorem groupFInv_eq_conj (ω : G → G → G → ℂ) (h : ∀ s t u, ‖ω s t u‖ = 1)
    (s t u v x y : G) : groupFInv ω s t u v y x = starRingEnd ℂ (groupF ω s t u v x y) := by
  unfold groupFInv groupF
  split_ifs
  · exact Complex.inv_eq_conj (h s t u)
  · rw [map_zero]

omit [Fintype G] in
/-- For braiding scalars of absolute value one, the R-symbols of the inverse braiding are the
conjugates of the pointed R-symbols, with the two labels exchanged. -/
theorem groupRInv_eq_conj (c : G → G → ℂ) (h : ∀ s t, ‖c s t‖ = 1) (s t u : G) :
    groupRInv c t s u = starRingEnd ℂ (groupR c s t u) := by
  by_cases hu : s + t = u
  · rw [groupRInv, groupR_of_eq _ ((add_comm t s).trans hu), groupR_of_eq c hu]
    exact Complex.inv_eq_conj (h s t)
  · have h1 : groupRInv c t s u = 0 := by
      by_contra hne
      exact hu ((add_comm s t).trans (groupR_ne_zero hne))
    have h2 : groupR c s t u = 0 := by
      by_contra hne
      exact hu (groupR_ne_zero hne)
    rw [h1, h2, map_zero]

end TensorCat.Sixteen
