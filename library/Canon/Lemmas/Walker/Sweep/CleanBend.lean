/-
Normal vectors of the bent handlebody at the end of the sweep.
-/
import Canon.Lemmas.Walker.Sweep.Corner
import Canon.Lemmas.Walker.Sweep.Sum

/-!
# Clean meetings with the bent side

At the end of the sweep the bent handlebody agrees with the handlebodies of two other slopes, except
near the corner.  So it meets another set of representations cleanly at an abelian representation
that is not near the corner, if the two others do.  Its normal vectors near the corner have opposed
values on the handle.

## Main results

* `ComparisonTheorems.Walker.Sweep.meetCleanly_bend_of_lt`: clean meetings away from the corner.
* `ComparisonTheorems.Walker.Sweep.re_mul_conj_nonpos_of_isNearCorner`: normal vectors near the corner.
-/

open Filter Function Matrix Set SU2Rep Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {Γ : Type*} [Group Γ] {χ : Γ →* Circle} {Q : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- A curve that is in the set near the time `0` gives a normal vector. -/
theorem mem_normalVectors_of_eventually {ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {X : Γ → Matrix (Fin 2) (Fin 2) ℂ} (h0 : ρ 0 = abelianRep χ) (hX : HasVelocity ρ X)
    (hρ : ∀ᶠ t in 𝓝 0, ρ t ∈ Q) : (fun γ => X γ 0 1) ∈ normalVectors Q χ := by
  classical
  refine ⟨fun t => if ρ t ∈ Q then ρ t else ρ 0, X, fun t => ?_, ?_, fun γ i j => ?_, fun γ => rfl⟩
  · by_cases h : ρ t ∈ Q
    · simp [h]
    · simpa [h] using hρ.self_of_nhds
  · simp [h0]
  · refine (hX γ i j).congr_of_eventuallyEq ?_
    filter_upwards [hρ] with t ht
    simp [ht]

/-- Normal vectors of a set that is closed under conjugation stay normal if a velocity of
conjugation is added. -/
theorem add_coboundary_mem_normalVectors (hQ : ∀ k, ∀ ρ ∈ Q, SU2Rep.conj k ρ ∈ Q) {z : Γ → ℂ}
    (hz : z ∈ normalVectors Q χ) (c : ℂ) :
    (fun γ => z γ + c * ((χ γ : ℂ) ^ 2 - 1)) ∈ normalVectors Q χ := by
  obtain ⟨ρ, X, hρ, h0, hX, hz⟩ := hz
  have hX : HasVelocity ρ X := hX
  set C := su2Mat 0 c.re c.im with hC
  have hC' : -C ∈ su2 := su2.neg_mem (su2Mat_mem 0 c.re c.im)
  have h1 : ∀ i j, HasDerivAt (fun t => (su2Curve (su2Coord (-C)) t).1 i j) ((-C) i j) 0 := by
    intro i j
    have := hasDerivAt_su2Curve (su2Coord (-C)) i j
    rwa [su2Mat_su2Coord hC'] at this
  have h2 : HasVelocity (fun t => SU2Rep.conj (su2Curve (su2Coord (-C)) t) (ρ t)) _ :=
    hasVelocity_of_hasDerivAt fun γ i j => hasDerivAt_mul_apply (hasDerivAt_mul_apply h1
      (hX.hasDerivAt γ)) (hasDerivAt_inv_apply h1) i j
  refine ⟨_, _, fun t => hQ _ _ (hρ t), ?_, h2, fun γ => ?_⟩
  · ext1 γ
    simp [su2Curve_zero, SU2Rep.conj, h0]
  · have h3 : star (-C) = C := hC'.1.trans (neg_neg C)
    have h4 : SU2Rep.conj 1 (ρ 0) γ = ρ 0 γ := by simp [SU2Rep.conj]
    have h5 : (ρ 0 γ).1 * (ρ 0 γ)⁻¹.1 = 1 := coe_mul_coe_inv _
    have h6 : su2Mat 0 c.re c.im 0 1 = c := by simp [su2Mat, Complex.re_add_im]
    simp only [su2Curve_zero, h3, h4, inv_one, one_mul, OneMemClass.coe_one, mul_one]
    rw [add_mul, add_mul, mul_assoc (-C), mul_assoc (X γ), h5, mul_one, mul_one, h0, hz,
      Matrix.add_apply, Matrix.add_apply, abelianRep_mul_mul_inv_apply, hC, Matrix.neg_apply, h6]
    ring

/-- The velocities of conjugation are normal vectors of every set that is closed under
conjugation. -/
theorem coboundary_mem_normalVectors (hQ : ∀ k, ∀ ρ ∈ Q, SU2Rep.conj k ρ ∈ Q)
    (hχ : abelianRep χ ∈ Q) (c : ℂ) :
    (fun γ => c * ((χ γ : ℂ) ^ 2 - 1)) ∈ normalVectors Q χ := by
  have h0 : (0 : Γ → ℂ) ∈ normalVectors Q χ :=
    ⟨fun _ => abelianRep χ, 0, fun _ => hχ, rfl, fun _ _ _ => hasDerivAt_const _ _, fun _ => rfl⟩
  simpa using add_coboundary_mem_normalVectors hQ h0 c

/-- The upper right entry of a product with an abelian representation. -/
theorem mul_abelianRep_apply (X : Matrix (Fin 2) (Fin 2) ℂ) (γ : Γ) :
    (X * (abelianRep χ γ).1) 0 1 = X 0 1 * conj (χ γ : ℂ) := by
  obtain ⟨h1, -, -⟩ := su2_normal_form (abelianRep χ γ)
  have h2 : (abelianRep χ γ).1 0 1 = 0 ∧ (abelianRep χ γ).1 0 0 = χ γ := by
    simp [abelianRep, Gauge.coe_torusSU2]
  rw [Matrix.mul_apply, Fin.sum_univ_two, h1, h2.1, h2.2, mul_zero, zero_add]
  rfl

namespace Sweep

variable {g : ℕ} {a b : Fin g → Γ} {i : Fin g} {e δ : ℝ}
  {P P' : specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ}

/-! ### The sides of the sweep -/

/-- The representations of a side are given by the representations of a free group. -/
theorem range_sideRep_comp {G : Type*} [Group G] (hab : IsStandardGenerators a b)
    (x : FreeGroupBasis (Fin g) G) :
    (range fun τ : G →* specialUnitaryGroup (Fin 2) ℂ => sideRep hab i P P' (τ ∘ x)) =
      range (sideRep hab i P P') :=
  x.lift.symm.surjective.range_comp (sideRep hab i P P')

/-- A side is closed under conjugation. -/
theorem conj_mem_range_sideRep (hab : IsStandardGenerators a b) (hP : IsCommutingPair P P')
    (k : specialUnitaryGroup (Fin 2) ℂ) :
    ∀ ρ ∈ range (sideRep hab i P P'), SU2Rep.conj k ρ ∈ range (sideRep hab i P P') := by
  rintro _ ⟨y, rfl⟩
  exact ⟨_, sideRep_conj hab hP k y⟩

/-- The first of the two other sides has the value `e` at `b i`. -/
theorem one_sub_halfTrace_sideRep_fst (hab : IsStandardGenerators a b) (he : |e| = 1)
    (y : Fin g → specialUnitaryGroup (Fin 2) ℂ) :
    1 - e * halfTrace (sideRep hab i id (slide e) y (b i)) = 0 := by
  rw [sideRep_snd hab (commute_slide (Commute.refl _) e), update_self, mul_halfTrace_slide he,
    sub_self]

/-- The second of the two other sides has the value `-e` at `a i`. -/
theorem one_add_halfTrace_sideRep_snd (hab : IsStandardGenerators a b) (he : |e| = 1)
    (y : Fin g → specialUnitaryGroup (Fin 2) ℂ) :
    1 + e * halfTrace (sideRep hab i (slide (-e)) (fun A => A⁻¹) y (a i)) = 0 := by
  have h := mul_halfTrace_slide (e := -e) (by rwa [abs_neg]) (y i)
  rw [sideRep_fst hab (commute_slide (Commute.refl _) _).symm.inv_right, update_self]
  linarith

/-- Every representation of the bent side at the end is one of the two others or near the
corner. -/
theorem mem_or_isNearCorner (hab : IsStandardGenerators a b) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : |e| = 1) {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ρ ∈ range (sideRep hab i (bendBy δ e 1) fun A => (bendBy δ (-e) 1 A)⁻¹)) :
    ρ ∈ range (sideRep hab i id (slide e)) ∨ ρ ∈ range (sideRep hab i (slide (-e)) fun A => A⁻¹) ∨
      IsNearCorner a b i e (2 * δ ^ 2) ρ := by
  obtain ⟨y, rfl⟩ := hρ
  rcases le_or_gt (1 / 2) (e * halfTrace (y i)) with h | h
  · exact Or.inl ⟨_, (sideRep_bend_of_ge hab he h).symm⟩
  · rcases le_or_gt (e * halfTrace (y i)) (-1 / 2) with h' | h'
    · exact Or.inr (Or.inl ⟨_, (sideRep_bend_of_le hab he h').symm⟩)
    · exact Or.inr (Or.inr (isNearCorner_bend hab hδ hδ' he h'.le h.le))

/-- **Away from the corner** the bent side meets a set cleanly if the two other sides do. -/
theorem meetCleanly_bend_of_lt (hab : IsStandardGenerators a b) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : |e| = 1) (hQ : ∀ c : ℂ, (fun γ => c * ((χ γ : ℂ) ^ 2 - 1)) ∈ normalVectors Q χ)
    (h₁ : abelianRep χ ∈ range (sideRep hab i id (slide e)) →
      MeetCleanly Q (range (sideRep hab i id (slide e))) χ)
    (h₂ : abelianRep χ ∈ range (sideRep hab i (slide (-e)) fun A => A⁻¹) →
      MeetCleanly Q (range (sideRep hab i (slide (-e)) fun A => A⁻¹)) χ)
    (hχ : abelianRep χ ∈ range (sideRep hab i (bendBy δ e 1) fun A => (bendBy δ (-e) 1 A)⁻¹))
    (h : 2 * δ ^ 2 < 1 + e * halfTrace (abelianRep χ (a i)) ∨
      2 * δ ^ 2 < 1 - e * halfTrace (abelianRep χ (b i))) :
    MeetCleanly Q (range (sideRep hab i (bendBy δ e 1) fun A => (bendBy δ (-e) 1 A)⁻¹)) χ := by
  refine Subset.antisymm ?_ ?_
  swap
  · rintro _ ⟨c, rfl⟩
    exact ⟨hQ c, coboundary_mem_normalVectors
      (conj_mem_range_sideRep hab (isCommutingPair_bendBy hδ hδ' he 1)) hχ c⟩
  rintro z ⟨hzQ, ρ, X, hρ, h0, hX, hz⟩
  obtain rfl : z = fun γ => X γ 0 1 := funext hz
  have hX : HasVelocity ρ X := hX
  have hcont : ∀ γ, ContinuousAt (fun t => halfTrace (ρ t γ)) 0 := fun γ =>
    Complex.continuous_re.continuousAt.comp (hX.hasDerivAt γ 0 0).continuousAt
  have key : ∀ {V : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)},
      (abelianRep χ ∈ V → MeetCleanly Q V χ) → (∀ᶠ t in 𝓝 0, ρ t ∈ V) →
        (fun γ => X γ 0 1) ∈ range fun (c : ℂ) γ => c * ((χ γ : ℂ) ^ 2 - 1) := fun h1 h2 =>
    (h1 (h0 ▸ h2.self_of_nhds)).subset ⟨hzQ, mem_normalVectors_of_eventually h0 hX h2⟩
  have hmem := fun t => mem_or_isNearCorner hab hδ hδ' he (hρ t)
  rcases h with h | h
  · have hc := ((hcont (a i)).const_mul e).const_add 1
    refine key h₁ ?_
    filter_upwards [hc.eventually_const_lt (h0 ▸ h)] with t ht
    rcases hmem t with h2 | ⟨y, h2⟩ | ⟨-, A, s, -, s', -, -, -, h2, -⟩
    · exact h2
    · rw [← h2, one_add_halfTrace_sideRep_snd hab he] at ht
      nlinarith
    · exact absurd h2 ht.not_ge
  · have hc := ((hcont (b i)).const_mul e).const_sub 1
    refine key h₂ ?_
    filter_upwards [hc.eventually_const_lt (h0 ▸ h)] with t ht
    rcases hmem t with ⟨y, h2⟩ | h2 | ⟨-, A, s, -, s', -, -, -, -, h2⟩
    · rw [← h2, one_sub_halfTrace_sideRep_fst hab he] at ht
      nlinarith
    · exact h2
    · exact absurd h2 ht.not_ge

/-! ### Normal vectors near the corner -/

/-- The normal vectors at an abelian representation of a set with opposed values on the
handle `i`. -/
theorem re_mul_conj_nonpos_of_isNearCorner (he : |e| = 1) {ε : ℝ}
    (hQ : ∀ ρ ∈ Q, IsNearCorner a b i e ε ρ) {z : Γ → ℂ} (hz : z ∈ normalVectors Q χ) :
    (∀ k ≠ i, z (b k) = 0) ∧
      (z (a i) * conj (χ (a i) : ℂ) * conj (z (b i) * conj (χ (b i) : ℂ))).re ≤ 0 := by
  obtain ⟨ρ, X, hρ, h0, hX, hz⟩ := hz
  have hX : HasVelocity ρ X := hX
  have h1 : ∀ γ, HasDerivAt (fun t => (ρ t γ).1 0 1) (z γ * conj (χ γ : ℂ)) 0 := fun γ => by
    have := hX.hasDerivAt γ 0 1
    rwa [h0, mul_abelianRep_apply, ← hz] at this
  refine ⟨fun k hk => ?_, ?_⟩
  · have h2 := h1 (b k)
    simp only [(hQ _ (hρ _)).1 k hk, OneMemClass.coe_one] at h2
    have h3 := h2.unique (hasDerivAt_const _ _)
    exact (mul_eq_zero.1 h3).resolve_right ((map_ne_zero _).2 (Circle.coe_ne_zero _))
  · have h2 : ∀ γ, Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * (ρ t γ).1 0 1) (𝓝[≠] 0)
        (𝓝 (z γ * conj (χ γ : ℂ))) := fun γ => by
      have h3 := hasDerivAt_iff_tendsto_slope_zero.1 (h1 γ)
      have h4 : (ρ 0 γ).1 0 1 = 0 := by simp [h0, abelianRep, Gauge.coe_torusSU2]
      simpa [h4] using h3
    refine le_of_tendsto ((Complex.continuous_re.tendsto _).comp ((h2 (a i)).mul
      ((Complex.continuous_conj.tendsto _).comp (h2 (b i))))) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨-, A, s, hs, s', hs', h5, h6, -⟩ := hQ _ (hρ t)
    have hs2 : ∀ r ∈ Icc (0 : ℝ) 1, |e * r| ≤ 1 := fun r hr => by
      rw [abs_mul, he, one_mul, abs_of_nonneg hr.1]
      exact hr.2
    have h7 := re_slide_mul_conj_nonpos (t := -(e * s)) (by rw [abs_neg]; exact hs2 s hs)
      (hs2 s' hs') A
    have h8 : ((t : ℂ)⁻¹ * (ρ t (a i)).1 0 1 * conj ((t : ℂ)⁻¹ * (ρ t (b i)).1 0 1)) =
        ((t⁻¹ ^ 2 : ℝ) : ℂ) * ((ρ t (a i)).1 0 1 * conj ((ρ t (b i)).1 0 1)) := by
      rw [map_mul, map_inv₀, Complex.conj_ofReal]
      push_cast
      ring
    change ((t : ℂ)⁻¹ * (ρ t (a i)).1 0 1 * conj ((t : ℂ)⁻¹ * (ρ t (b i)).1 0 1)).re ≤ 0
    rw [h8, Complex.re_ofReal_mul, h5, h6]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h7

end Sweep

end ComparisonTheorems.Walker
