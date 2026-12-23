/-
The number of irreducible meetings of two moving families, corrected by the abelian ones.
-/
import Canon.Lemmas.Walker.Assembly.CorrectionTransport
import Canon.Lemmas.Walker.Exchange.Index
import Canon.Lemmas.Walker.Turning.Angle
import Canon.Lemmas.Walker.Turning.MeetMatrix

/-!
# The exchange for two moving families

Two sets `Q₁ t` and `Q₂ t` of representations of a surface group move with the time `t`, and the
first one is moved, in addition, by twists along finitely many curves.  They have finitely many
abelian representations in common, with the characters `χ k t`.  At each of them the normal vectors
of the two sets have continuous arguments.  The number of common irreducible classes, corrected by
the arguments and by the angle between the two sets at the common abelian representations, is the
same at all times and for all twists for which the sets meet cleanly.

## Main result

* `ComparisonTheorems.Walker.sub_sum_argument_eq`
-/

open Matrix Function Filter Set
open scoped ComplexOrder Topology Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g m : ℕ} {F Γ : Type*} [Group F] [Group Γ] {a b : Fin g → F} {p : F →* Γ}

/-- The velocities of conjugation are normal vectors of a set that is pulled back along a
surjection. -/
theorem IsRegularAt.sq_sub_one_mem_comp (hp : Surjective p)
    {Q : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {χ : Γ →* Circle} (h : IsRegularAt Q χ) :
    (fun γ => (χ.comp p γ : ℂ) ^ 2 - 1) ∈
      normalVectors ((fun ρ => ρ.comp p) '' Q) (χ.comp p) := by
  rw [normalVectors_image_comp hp]
  refine ⟨_, h.coboundary_mem 1, funext fun γ => ?_⟩
  simp

/-- The projection to the multiples of a vector that is not zero depends continuously on it. -/
theorem continuous_lineProjection {X n : Type*} [TopologicalSpace X] [Fintype n] {u : X → n → ℂ}
    (hu : Continuous u) (h : ∀ x, u x ≠ 0) : Continuous fun x => lineProjection (u x) := by
  have h1 : Continuous fun x => star (u x) ⬝ᵥ u x := hu.star.dotProduct hu
  have h2 : Continuous fun x => vecMulVec (u x) (star (u x)) := hu.matrix_vecMulVec hu.star
  exact (h1.inv₀ fun x hx => h x (dotProduct_star_self_eq_zero.1 hx)).smul h2

/-- **The exchange for two moving families.**  Let `χ k t`, with the logarithms `v k t`, be common
abelian representations of `Q₁ t` and `Q₂ t`, let `A k (t, s)` be an argument of the normal vectors
of `Q₁ t` after the twists at the times `s`, and `D k t` one of those of `Q₂ t`.  The number `N`,
corrected by the sum of the indices of these representations, is the same in all positions in which
the sets meet cleanly. -/
theorem sub_sum_argument_eq {B : FreeGroupBasis (Fin g ⊕ Fin g) F} (ha : a = fun i => B (.inl i))
    (hb : b = fun i => B (.inr i)) (hp : Surjective p) {T : Fin m → HandleCurve Γ g}
    (hT : ∀ j χ z w, IsCrossed χ z → IsCrossed χ w →
      hermitianForm (T j).a (T j).b χ z w = hermitianForm (p ∘ a) (p ∘ b) χ z w)
    {X κ : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Fintype κ]
    {Q₁ Q₂ : X → Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {χ : κ → X → Γ →* Circle}
    {v : κ → X → Additive F →+ ℝ} (hχ : ∀ k t, (χ k t).comp p = character (v k t))
    (hv : ∀ k γ, Continuous fun t => v k t γ) (h₁ : ∀ k t, IsRegularAt (Q₁ t) (χ k t))
    (h₂ : ∀ k t, IsRegularAt (Q₂ t) (χ k t))
    (hcentral : ∀ k, (∀ t γ, (χ k t γ : ℂ) ^ 2 = 1) ∨ ∀ t, ∃ γ, (χ k t γ : ℂ) ^ 2 ≠ 1)
    {V : κ → C(X × (Fin m → ℝ), unitaryGroup (Fin g) ℂ)} {W : κ → C(X, unitaryGroup (Fin g) ℂ)}
    (hV : ∀ k q, HasMatrix a b (v k q.1) (V k q).1
      (normalVectors ((fun ρ => ρ.comp p) '' (twistProd T q.2 '' Q₁ q.1)) (character (v k q.1))))
    (hW : ∀ k t, HasMatrix a b (v k t) (W k t).1
      (normalVectors ((fun ρ => ρ.comp p) '' Q₂ t) (character (v k t))))
    {A : κ → C(X × (Fin m → ℝ), ℝ)} {D : κ → C(X, ℝ)}
    (hA : ∀ k q, unitaryDet (V k q) = Circle.exp (2 * π * A k q))
    (hD : ∀ k t, unitaryDet (W k t) = Circle.exp (2 * π * D k t))
    {N : X × (Fin m → ℝ) → ℝ} {w : κ → ℝ}
    (hN : ∀ t s, (∀ᶠ t' in 𝓝 t, ∀ k, MeetCleanly (twistProd T s '' Q₁ t') (Q₂ t') (χ k t')) →
      ∀ᶠ t' in 𝓝 t, N (t', s) = N (t, s))
    (hjump : ∀ t s i r₁ r₂, r₁ ≤ r₂ →
      (∀ k, MeetCleanly (twistProd T (update s i r₁) '' Q₁ t) (Q₂ t) (χ k t)) →
      (∀ k, MeetCleanly (twistProd T (update s i r₂) '' Q₁ t) (Q₂ t) (χ k t)) →
        N (t, update s i r₁) = N (t, update s i r₂) + ∑ k, w k * {r ∈ Ioo r₁ r₂ |
          ¬MeetCleanly (twistProd T (update s i r) '' Q₁ t) (Q₂ t) (χ k t)}.ncard)
    (hex : ∀ t, ∃ s, ∀ k, MeetCleanly (twistProd T s '' Q₁ t) (Q₂ t) (χ k t))
    {q q' : X × (Fin m → ℝ)}
    (hq : ∀ k, MeetCleanly (twistProd T q.2 '' Q₁ q.1) (Q₂ q.1) (χ k q.1))
    (hq' : ∀ k, MeetCleanly (twistProd T q'.2 '' Q₁ q'.1) (Q₂ q'.1) (χ k q'.1)) :
    N q - ∑ k, w k * (A k q - D k q.1 - phase (1 - ((W k q.1)⁻¹ * V k q).1) / π) =
      N q' - ∑ k, w k * (A k q' - D k q'.1 - phase (1 - ((W k q'.1)⁻¹ * V k q').1) / π) := by
  -- the velocity of conjugation
  let c : κ → X → F → ℂ := fun k t γ => (character (v k t) γ : ℂ) ^ 2 - 1
  let P : κ → X → Matrix (Fin g) (Fin g) ℂ := fun k t =>
    lineProjection (coordinate a b (v k t) 1 (c k t))
  have hcQ : ∀ k t {Q}, IsRegularAt Q (χ k t) →
      c k t ∈ normalVectors ((fun ρ => ρ.comp p) '' Q) (character (v k t)) := fun k t Q h => by
    have h1 := h.sq_sub_one_mem_comp hp
    rwa [hχ] at h1
  have hP : ∀ k, Continuous (P k) := fun k => by
    rcases hcentral k with h | h
    · have h1 : ∀ t, c k t = 0 := fun t => funext fun γ => by
        simp only [c, ← hχ, MonoidHom.comp_apply, h, sub_self, Pi.zero_apply]
      have h2 : P k = fun _ => lineProjection 0 := funext fun t => by
        simp only [P, h1, map_zero]
      rw [h2]
      exact continuous_const
    · refine continuous_lineProjection (continuous_coordinate (fun i => hv k _) (fun i => hv k _) ?_
        (Or.inl rfl)) fun t h0 => ?_
      · refine continuous_pi fun γ => ?_
        have h1 : Continuous fun t => Circle.exp (2 * π * v k t γ) :=
          Circle.exp.continuous.comp (continuous_const.mul (hv k γ))
        exact ((continuous_subtype_val.comp h1).pow 2).sub continuous_const
      · obtain ⟨γ, hγ⟩ := h t
        obtain ⟨f, rfl⟩ := hp γ
        refine hγ (sub_eq_zero.1 ?_)
        have h1 : c k t = 0 := eq_of_coordinate_eq ha hb (isCrossed_sq_sub_one _)
          (fun _ _ => by simp) (by rw [h0, map_zero]) (by
            rw [(hW k t).2 _ (hcQ k t (h₂ k t)), h0, mulVec_zero, map_zero])
        have h2 := congrFun h1 f
        simp only [c, ← hχ] at h2
        exact h2
  have hclean : ∀ k q, MeetCleanly (twistProd T q.2 '' Q₁ q.1) (Q₂ q.1) (χ k q.1) ↔
      IsFixedProjection ((W k q.1)⁻¹ * V k q).1 (P k q.1) := fun k q => by
    rw [← meetCleanly_comp_iff hp, hχ]
    exact HasMatrix.meetCleanly_iff ha hb (hV k q) (hW k q.1)
      (hcQ k q.1 ((h₁ k q.1).twistProd T q.2)) (hcQ k q.1 (h₂ k q.1))
  have hfix : ∀ k q, ((W k q.1)⁻¹ * V k q).1 *ᵥ coordinate a b (v k q.1) 1 (c k q.1) =
      coordinate a b (v k q.1) 1 (c k q.1) := fun k q => by
    have h1 : (W k q.1)⁻¹.1 * (W k q.1).1 = 1 := congrArg Subtype.val (inv_mul_cancel (W k q.1))
    have h2 := (hV k q).2 _ (hcQ k q.1 ((h₁ k q.1).twistProd T q.2))
    have h3 := (hW k q.1).2 _ (hcQ k q.1 (h₂ k q.1))
    change ((W k q.1)⁻¹.1 * (V k q).1) *ᵥ _ = _
    rw [← mulVec_mulVec, ← h2, h3, mulVec_mulVec, h1, one_mulVec]
  have hclean' : ∀ k t s, MeetCleanly (twistProd T s '' Q₁ t) (Q₂ t) (χ k t) ↔
      IsFixedProjection ((W k t)⁻¹ * V k (t, s)).1 (P k t) := fun k t s => hclean k (t, s)
  simp only [hclean'] at hN hjump hex
  simp only [hclean] at hq hq'
  have key := sub_sum_index_eq (M := fun k => (⟨fun q => (W k q.1)⁻¹ * V k q, by fun_prop⟩ :
      C(X × (Fin m → ℝ), unitaryGroup (Fin g) ℂ))) (P := fun k => ⟨P k, hP k⟩)
    (θ := fun k => ⟨fun q => A k q - D k q.1, by fun_prop⟩) (N := N) (w := w) (fun k q => ?_)
    (fun k t => ⟨isHermitian_lineProjection _, lineProjection_mul_self _⟩) (fun k q => ?_)
    (fun k t s i => ?_) hN hjump hex hq hq'
  · simpa only [ContinuousMap.coe_mk, cornerAngle_eq (hq _), cornerAngle_eq (hq' _), neg_div,
      ← sub_eq_add_neg] using key
  · have h1 : ∀ U U' : unitaryGroup (Fin g) ℂ, unitaryDet (U * U') = unitaryDet U * unitaryDet U' :=
      fun U U' => Subtype.ext (det_mul U.1 U'.1)
    have h2 : unitaryDet (W k q.1) * unitaryDet ((W k q.1)⁻¹ * V k q) = unitaryDet (V k q) := by
      rw [← h1, mul_inv_cancel_left]
    change unitaryDet ((W k q.1)⁻¹ * V k q) = Circle.exp (2 * π * (A k q - D k q.1))
    rw [mul_sub, Circle.exp_sub, ← hA, ← hD, ← h2, mul_div_cancel_left]
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec]
    change ((W k q.1)⁻¹ * V k q).1 *ᵥ (lineProjection _ *ᵥ _) = lineProjection _ *ᵥ _
    rw [lineProjection_mulVec, mulVec_smul, hfix]
  · obtain ⟨e, he, h⟩ := exists_normalVectors_twistProd_update (hT · (χ k t)) s i
    have hform : ∀ z w : Γ → ℂ, hermitianForm a b (character (v k t)) (z ∘ p) (w ∘ p) =
        hermitianForm (p ∘ a) (p ∘ b) (χ k t) z w := fun z w => by
      rw [hermitianForm_map, hχ]
    have hcr : ∀ {z : Γ → ℂ}, IsCrossed (χ k t) z → IsCrossed (character (v k t)) (z ∘ p) :=
      fun {z} hz γ δ => by
        rw [← hχ]
        exact (congrArg z (map_mul p γ δ)).trans (hz (p γ) (p δ))
    have hself : hermitianForm a b (character (v k t)) (e ∘ p) (e ∘ p) = 0 := by
      rw [hform, he.self]
    have hcob : hermitianForm a b (character (v k t)) (c k t) (e ∘ p) = 0 := by
      have h1 : c k t = (fun γ => (χ k t γ : ℂ) ^ 2 - 1) ∘ p := funext fun γ => by
        simp only [c, ← hχ]
        rfl
      rw [h1, hform, he.coboundary]
    have hcc : IsCrossed (character (v k t)) (c k t) := isCrossed_sq_sub_one _
    rw [hermitianForm_eq_coordinate (hcr he.isCrossed) (hcr he.isCrossed), sub_eq_zero] at hself
    rw [hermitianForm_eq_coordinate hcc (hcr he.isCrossed), sub_eq_zero] at hcob
    refine ⟨coordinate a b (v k t) 1 (e ∘ p), (W k t)⁻¹.1 *ᵥ coordinate a b (v k t) (-1) (e ∘ p),
      ?_, ?_, fun r x => ?_⟩
    · rw [star_mulVec_dotProduct_mulVec, hself]
    · have h1 := (hW k t).2 _ (hcQ k t (h₂ k t))
      have h2 : star (coordinate a b (v k t) 1 (c k t)) ⬝ᵥ coordinate a b (v k t) 1 (e ∘ p) =
          star (coordinate a b (v k t) 1 (c k t)) ⬝ᵥ
            ((W k t)⁻¹.1 *ᵥ coordinate a b (v k t) (-1) (e ∘ p)) := by
        have h3 : (W k t)⁻¹.1 *ᵥ coordinate a b (v k t) (-1) (c k t) =
            coordinate a b (v k t) 1 (c k t) := by
          have h4 : (W k t)⁻¹.1 * (W k t).1 = 1 := congrArg Subtype.val (inv_mul_cancel (W k t))
          rw [h1, mulVec_mulVec, h4, one_mulVec]
        nth_rw 2 [← h3]
        rw [star_mulVec_dotProduct_mulVec]
        exact (star_dotProduct _ _).trans ((congrArg star hcob).trans (star_dotProduct _ _).symm)
      change lineProjection _ *ᵥ _ = lineProjection _ *ᵥ _
      rw [lineProjection_mulVec, lineProjection_mulVec, h2]
    · refine HasMatrix.mulVec_transvection (hV k (t, update s i 0)) (hV k (t, update s i r))
        (fun z hz => isCrossed_of_mem_normalVectors hz) (hcr he.isCrossed) (fun z hz => ?_) (W k t)
        rfl rfl x
      rw [← hχ, normalVectors_image_comp hp] at hz ⊢
      obtain ⟨z, hz, rfl⟩ := hz
      rw [h r]
      refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
      rw [twistMap, ← hform, hχ]
      rfl

end ComparisonTheorems.Walker

end
