/-
A handleslide and the winding numbers of maps to the circle along the circles.
-/
import Canon.Lemmas.Manifold3.PantsDegree
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Manifold3.HeegaardMove

/-!
# Handleslides and winding numbers

Let a family of circles be obtained from another one by a handleslide in a surface without some
points, and let `φ` be a continuous map from the surface without these points to the circle.
The three boundary circles of the pair of pants of the handleslide are the circle over which
one slides, the old circle and the new circle, so the degrees of `φ` along these three circles
add up to zero for suitable signs: in the surface without the points the new circle is
homologous, up to orientations, to the sum or the difference of the other two.

## Main results

* `Manifold3.exists_unit_degree_of_range_eq`: along two simple closed curves with the same image
  the degrees of `φ` agree up to sign.
* `Manifold3.IsCircleHandleslide.exists_units_degree`: the relation between the three degrees.
-/

open Set Topology

namespace Manifold3

open Circle

variable {M : Type*} [TopologicalSpace M]

/-- Along two simple closed curves with the same image, the degrees of a map to the circle agree
up to sign. -/
theorem exists_unit_degree_of_range_eq {e e' : Circle → M} (he : IsEmbedding e)
    (he' : IsEmbedding e') (hr : range e = range e') {φ : M → Circle} {a a' : C(Circle, Circle)}
    (ha : ∀ u, a u = φ (e u)) (ha' : ∀ u, a' u = φ (e' u)) :
    ∃ ε : ℤˣ, degree a = ε * degree a' := by
  obtain ⟨ρ, hρ⟩ := exists_circle_reparametrisation he he' hr
  have h : a = a'.comp (ρ : C(Circle, Circle)) := by
    ext u
    change (a u : ℂ) = a' (ρ u)
    rw [ha, ha', hρ]
  rw [h, degree_comp]
  rcases degree_homeomorph ρ with h1 | h1
  · exact ⟨1, by rw [h1, mul_one, Units.val_one, one_mul]⟩
  · exact ⟨-1, by rw [h1]; simp⟩

/-- The outer boundary circle of the disc with two holes is a simple closed curve. -/
theorem isEmbedding_pantsOuter : IsEmbedding pantsOuter :=
  (pantsOuter.continuous.isClosedEmbedding fun u v h => by
    have h1 : ((3 : ℝ) : ℂ) * (u : ℂ) = ((3 : ℝ) : ℂ) * (v : ℂ) := congrArg Subtype.val h
    exact Circle.ext (mul_left_cancel₀ (by norm_num) h1)).isEmbedding

/-- The boundary circle of the hole about `0` is a simple closed curve. -/
theorem isEmbedding_pantsInner₀ : IsEmbedding pantsInner₀ :=
  (pantsInner₀.continuous.isClosedEmbedding fun u v h => by
    have h1 : ((1 / 4 : ℝ) : ℂ) * (u : ℂ) = ((1 / 4 : ℝ) : ℂ) * (v : ℂ) :=
      congrArg Subtype.val h
    exact Circle.ext (mul_left_cancel₀ (by norm_num) h1)).isEmbedding

/-- The boundary circle of the hole about `1` is a simple closed curve. -/
theorem isEmbedding_pantsInner₁ : IsEmbedding pantsInner₁ :=
  (pantsInner₁.continuous.isClosedEmbedding fun u v h => by
    have h1 : 1 + ((1 / 4 : ℝ) : ℂ) * (u : ℂ) = 1 + ((1 / 4 : ℝ) : ℂ) * (v : ℂ) :=
      congrArg Subtype.val h
    exact Circle.ext (mul_left_cancel₀ (by norm_num) (add_left_cancel h1))).isEmbedding

/-- The points of the outer boundary circle are the points of norm `3`. -/
theorem range_pantsOuter : range pantsOuter = {z : discWithHoles 2 | ‖(z : ℂ)‖ = 3} := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    change ‖((3 : ℝ) : ℂ) * (u : ℂ)‖ = 3
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
    norm_num
  · intro hz
    have hz' : ‖(z : ℂ)‖ = 3 := hz
    have h0 : (z : ℂ) ≠ 0 := ne_zero_of_mem_discWithHoles_two z
    refine ⟨direction (z : ℂ) h0, Subtype.ext ?_⟩
    change ((3 : ℝ) : ℂ) * (direction (z : ℂ) h0 : ℂ) = z
    rw [coe_direction, hz']
    field_simp

/-- The points of the boundary circle of the hole about `0` are the points of norm `1 / 4`. -/
theorem range_pantsInner₀ :
    range pantsInner₀ = {z : discWithHoles 2 | ‖(z : ℂ)‖ = 1 / 4} := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    change ‖((1 / 4 : ℝ) : ℂ) * (u : ℂ)‖ = 1 / 4
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
    norm_num
  · intro hz
    have hz' : ‖(z : ℂ)‖ = 1 / 4 := hz
    have h0 : (z : ℂ) ≠ 0 := ne_zero_of_mem_discWithHoles_two z
    refine ⟨direction (z : ℂ) h0, Subtype.ext ?_⟩
    change ((1 / 4 : ℝ) : ℂ) * (direction (z : ℂ) h0 : ℂ) = z
    rw [coe_direction, hz']
    push_cast
    field_simp

/-- The points of the boundary circle of the hole about `1` are the points at distance `1 / 4`
from `1`. -/
theorem range_pantsInner₁ :
    range pantsInner₁ = {z : discWithHoles 2 | ‖(z : ℂ) - 1‖ = 1 / 4} := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    change ‖1 + ((1 / 4 : ℝ) : ℂ) * (u : ℂ) - 1‖ = 1 / 4
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
    norm_num
  · intro hz
    have hz' : ‖(z : ℂ) - 1‖ = 1 / 4 := hz
    have h0 : (z : ℂ) - 1 ≠ 0 := sub_one_ne_zero_of_mem_discWithHoles_two z
    refine ⟨direction ((z : ℂ) - 1) h0, Subtype.ext ?_⟩
    change 1 + ((1 / 4 : ℝ) : ℂ) * (direction ((z : ℂ) - 1) h0 : ℂ) = z
    rw [coe_direction, hz']
    push_cast
    field_simp
    ring

/-- **A handleslide and winding numbers.**  Let the family `γ'` be obtained from the family `γ`
of simple closed curves by a handleslide in the surface `S` without the points of `b`, and let
`φ` be a map to the circle that is continuous on `S` without `b`.  Then there are two different
indices `i` and `j` such that the families agree off `j` and the degrees of `φ` along the
circles `γ i`, `γ j` and `γ' j` add up to zero for suitable signs. -/
theorem IsCircleHandleslide.exists_units_degree {S b : Set M} {n : ℕ}
    {γ γ' : Fin n → Circle → M} (h : IsCircleHandleslide S b γ γ')
    (hγ : ∀ l, IsEmbedding (γ l)) (hγ' : ∀ l, IsEmbedding (γ' l)) {φ : M → Circle}
    (hφ : ContinuousOn φ (S \ b)) :
    ∃ i j : Fin n, i ≠ j ∧ (∀ l, l ≠ j → range (γ' l) = range (γ l)) ∧
      ∀ a₁ a₂ a₃ : C(Circle, Circle), (∀ u, a₁ u = φ (γ i u)) → (∀ u, a₂ u = φ (γ j u)) →
        (∀ u, a₃ u = φ (γ' j u)) →
        ∃ ε₁ ε₂ ε₃ : ℤˣ, ε₁ * degree a₁ + ε₂ * degree a₂ + ε₃ * degree a₃ = 0 := by
  obtain ⟨i, j, hij, hl, P, hP, hPS, -, hset⟩ := h
  refine ⟨i, j, hij, hl, fun a₁ a₂ a₃ h₁ h₂ h₃ => ?_⟩
  -- the map on the pair of pants
  let F : C(discWithHoles 2, Circle) :=
    ⟨fun z => φ (P z), hφ.comp_continuous P.continuous fun z => hPS (mem_range_self z)⟩
  have hrel := degree_comp_pantsOuter F
  -- the three boundary circles of the pair of pants, as parametrised curves
  let q : Fin 3 → C(Circle, discWithHoles 2) := ![pantsOuter, pantsInner₀, pantsInner₁]
  have hq : ∀ m, IsEmbedding (q m) := fun m => by
    fin_cases m
    exacts [isEmbedding_pantsOuter, isEmbedding_pantsInner₀, isEmbedding_pantsInner₁]
  let X : Fin 3 → Set M := fun m => range fun u => P (q m u)
  have hX0 : X 0 = P '' {z | ‖(z : ℂ)‖ = 3} := by
    rw [← range_pantsOuter, ← range_comp]
    rfl
  have hX1 : X 1 = P '' {z | ‖(z : ℂ)‖ = 1 / 4} := by
    rw [← range_pantsInner₀, ← range_comp]
    rfl
  have hX2 : X 2 = P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} := by
    rw [← range_pantsInner₁, ← range_comp]
    rfl
  -- the three circles of the families
  let c : Fin 3 → Circle → M := ![γ i, γ j, γ' j]
  have hc : ∀ m, IsEmbedding (c m) := fun m => by
    fin_cases m
    exacts [hγ i, hγ j, hγ' j]
  let a : Fin 3 → C(Circle, Circle) := ![a₁, a₂, a₃]
  have hac : ∀ m u, a m u = φ (c m u) := fun m => by
    fin_cases m
    exacts [h₁, h₂, h₃]
  -- the boundary circles are pairwise different
  have hXinj : Function.Injective X := by
    have key : ∀ m m' : Fin 3, X m = X m' → ∀ u, ∃ v, q m u = q m' v := fun m m' hm u => by
      have h1 : P (q m u) ∈ X m' := hm ▸ mem_range_self u
      obtain ⟨v, hv⟩ := h1
      exact ⟨v, (hP.injective hv).symm⟩
    have n3 : ∀ u : Circle, ‖((3 : ℝ) : ℂ) * (u : ℂ)‖ = 3 := fun u => by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
      norm_num
    have n4 : ∀ u : Circle, ‖((1 / 4 : ℝ) : ℂ) * (u : ℂ)‖ = 1 / 4 := fun u => by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
      norm_num
    -- the points `3`, `1 / 4` and `5 / 4` lie on one boundary circle each
    have e01 : ∀ u v : Circle, (pantsOuter u : discWithHoles 2) ≠ pantsInner₀ v :=
      fun u v huv => by
        have h1 : ((3 : ℝ) : ℂ) * (u : ℂ) = ((1 / 4 : ℝ) : ℂ) * (v : ℂ) :=
          congrArg Subtype.val huv
        have h2 := congrArg norm h1
        rw [n3, n4] at h2
        norm_num at h2
    have e02 : ∀ u v : Circle, (pantsOuter u : discWithHoles 2) ≠ pantsInner₁ v :=
      fun u v huv => by
        have h1 : ((3 : ℝ) : ℂ) * (u : ℂ) = 1 + ((1 / 4 : ℝ) : ℂ) * (v : ℂ) :=
          congrArg Subtype.val huv
        have h2 := congrArg norm h1
        have h3 := norm_add_le (1 : ℂ) (((1 / 4 : ℝ) : ℂ) * (v : ℂ))
        rw [n3] at h2
        rw [← h2, norm_one, n4] at h3
        norm_num at h3
    have e12 : ∀ v : Circle, (pantsInner₀ 1 : discWithHoles 2) ≠ pantsInner₁ v :=
      fun v huv => by
        have h1 : ((1 / 4 : ℝ) : ℂ) * ((1 : Circle) : ℂ) = 1 + ((1 / 4 : ℝ) : ℂ) * (v : ℂ) :=
          congrArg Subtype.val huv
        have h2 : ((1 / 4 : ℝ) : ℂ) * (v : ℂ) = -(3 / 4 : ℂ) := by
          rw [Circle.coe_one, mul_one] at h1
          push_cast at h1 ⊢
          linear_combination -h1
        have h3 := congrArg norm h2
        rw [n4, norm_neg] at h3
        norm_num at h3
    intro m m' hm
    fin_cases m <;> fin_cases m'
    · rfl
    · obtain ⟨v, hv⟩ := key 0 1 hm 1
      exact absurd hv (e01 1 v)
    · obtain ⟨v, hv⟩ := key 0 2 hm 1
      exact absurd hv (e02 1 v)
    · obtain ⟨v, hv⟩ := key 0 1 hm.symm 1
      exact absurd hv (e01 1 v)
    · rfl
    · obtain ⟨v, hv⟩ := key 1 2 hm 1
      exact absurd hv (e12 v)
    · obtain ⟨v, hv⟩ := key 0 2 hm.symm 1
      exact absurd hv (e02 1 v)
    · obtain ⟨v, hv⟩ := key 1 2 hm.symm 1
      exact absurd hv (e12 v)
    · rfl
  -- every circle of the families is one of the boundary circles, and conversely
  have hset' : ({X 0, X 1, X 2} : Set (Set M)) = {range (c 0), range (c 1), range (c 2)} := by
    rw [hX0, hX1, hX2]
    exact hset
  have hcX : ∀ m, ∃ p, X p = range (c m) := fun m => by
    have h1 : range (c m) ∈ ({X 0, X 1, X 2} : Set (Set M)) := by
      rw [hset']
      fin_cases m <;> simp
    rcases h1 with h1 | h1 | h1
    exacts [⟨0, h1.symm⟩, ⟨1, h1.symm⟩, ⟨2, h1.symm⟩]
  have hXc : ∀ p, ∃ m, X p = range (c m) := fun p => by
    have h1 : X p ∈ ({range (c 0), range (c 1), range (c 2)} : Set (Set M)) := by
      rw [← hset']
      fin_cases p <;> simp
    rcases h1 with h1 | h1 | h1
    exacts [⟨0, h1⟩, ⟨1, h1⟩, ⟨2, h1⟩]
  choose σ hσ using hcX
  have hσsurj : Function.Surjective σ := fun p => by
    obtain ⟨m, hm⟩ := hXc p
    exact ⟨m, hXinj ((hσ m).trans hm.symm)⟩
  have hσbij : Function.Bijective σ := ⟨Finite.injective_iff_surjective.2 hσsurj, hσsurj⟩
  -- the degrees along the boundary circles
  let D : Fin 3 → ℤ := fun p => degree (F.comp (q p))
  have hD : D 0 - D 1 - D 2 = 0 := by
    change degree (F.comp pantsOuter) - degree (F.comp pantsInner₀) -
      degree (F.comp pantsInner₁) = 0
    rw [hrel]
    ring
  have hdeg : ∀ m, ∃ ε : ℤˣ, degree (a m) = ε * D (σ m) := fun m =>
    exists_unit_degree_of_range_eq (hc m) (hP.comp (hq (σ m))) (hσ m).symm (hac m)
      fun u => rfl
  choose ε hε using hdeg
  let s : Fin 3 → ℤˣ := ![1, -1, -1]
  have hsum : ∑ m, ((ε m * s (σ m) : ℤˣ) : ℤ) * degree (a m) = 0 := by
    have h1 : ∀ m, ((ε m * s (σ m) : ℤˣ) : ℤ) * degree (a m) =
        (fun p => ((s p : ℤˣ) : ℤ) * D p) (σ m) := fun m => by
      rw [hε m, Units.val_mul]
      have h2 : ((ε m : ℤˣ) : ℤ) * (ε m : ℤˣ) = 1 := Int.units_coe_mul_self (ε m)
      calc ((ε m : ℤˣ) : ℤ) * ((s (σ m) : ℤˣ) : ℤ) * (((ε m : ℤˣ) : ℤ) * D (σ m))
          = ((ε m : ℤˣ) : ℤ) * (ε m : ℤˣ) * (((s (σ m) : ℤˣ) : ℤ) * D (σ m)) := by ring
        _ = ((s (σ m) : ℤˣ) : ℤ) * D (σ m) := by rw [h2, one_mul]
    rw [Finset.sum_congr rfl fun m _ => h1 m,
      Function.Bijective.sum_comp hσbij fun p => ((s p : ℤˣ) : ℤ) * D p, Fin.sum_univ_three]
    have hs0 : s 0 = 1 := rfl
    have hs1 : s 1 = -1 := rfl
    have hs2 : s 2 = -1 := rfl
    rw [hs0, hs1, hs2, Units.val_one, Units.val_neg, Units.val_one]
    linarith
  rw [Fin.sum_univ_three] at hsum
  exact ⟨ε 0 * s (σ 0), ε 1 * s (σ 1), ε 2 * s (σ 2), hsum⟩

end Manifold3
