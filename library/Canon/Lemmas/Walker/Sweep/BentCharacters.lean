/-
The abelian representations of the bent side.
-/
import Canon.Lemmas.Walker.Sweep.Angle
import Canon.Lemmas.Walker.Sweep.BentNormal

/-!
# The abelian representations of the bent side

The abelian representations of the bent side are those of the characters of the surface group that
are trivial on one generator of every handle but one, and lie over the arc
`ComparisonTheorems.Walker.Sweep.movingArc_bend` on this one.

## Main results

* `ComparisonTheorems.Walker.Sweep.bentSide_abelianRep`
* `ComparisonTheorems.Walker.Sweep.abelianRep_mem_range_bentSide_iff`
-/

open Matrix SU2Rep Set Function Real

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

variable {Γ G : Type*} [Group Γ] [Group G] {g : ℕ} {a b : Fin g → Γ} {i : Fin g} {δ e s θ : ℝ}

/-- A diagonal matrix of `SU(2)` has an angle. -/
theorem exists_eq_torusSU2 {A : specialUnitaryGroup (Fin 2) ℂ} (h : A.1 0 1 = 0) :
    ∃ θ ∈ Icc (-π) π, A = Gauge.torusSU2 (Circle.exp θ) := by
  have h1 := (su2_normal_form A).2.2
  rw [h, map_zero, add_zero, Complex.normSq_eq_norm_sq] at h1
  have h2 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have h3 := Complex.norm_mul_exp_arg_mul_I (A.1 0 0)
  rw [h2, Complex.ofReal_one, one_mul] at h3
  refine ⟨Complex.arg (A.1 0 0), ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩,
    su2_ext ?_ ?_⟩
  · rw [Gauge.coe_torusSU2, diagonal_apply_eq, cons_val_zero, Circle.coe_exp, h3]
  · rw [h, Gauge.coe_torusSU2, diagonal_apply_ne _ (by decide)]

section

variable (hab : IsStandardGenerators a b) (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1)
  (x : FreeGroupBasis (Fin g) G)
include hδ hδ' he

/-- The bent side sends the abelian representation of a character of the free group, which has the
angle `θ` on the bent handle, to that of a character of the surface group. -/
theorem bentSide_abelianRep {χ : Γ →* Circle} (hb : ∀ k ≠ i, χ (b k) = 1)
    (h₁ : χ (a i) = Circle.exp (bendAngle δ e s θ))
    (h₂ : χ (b i) = Circle.exp (-bendAngle δ (-e) s θ)) :
    sideRep hab i (bendBy δ e s) (fun A => (bendBy δ (-e) s A)⁻¹)
      (abelianRep (x.lift (update (χ ∘ a) i (Circle.exp θ))) ∘ x) = abelianRep χ := by
  have he' : |(-e)| = 1 := by rwa [abs_neg]
  have hc := (isCommutingPair_bendBy hδ hδ' he s).commute
    ((abelianRep (x.lift (update (χ ∘ a) i (Circle.exp θ))) ∘ x) i)
  refine hab.hom_ext_tuple ((sideRep_comp (P := bendBy δ e s) (Q := fun A => (bendBy δ (-e) s A)⁻¹)
    (y := abelianRep (x.lift (update (χ ∘ a) i (Circle.exp θ))) ∘ x) hab hc).trans
      (funext fun ⟨k, l⟩ => ?_))
  rcases eq_or_ne k i with rfl | hk
  · fin_cases l
    · simp [sideTuple, abelianRep, bendBy_torusSU2 hδ hδ' he, h₁]
    · simp [sideTuple, abelianRep, bendBy_torusSU2 hδ hδ' he', h₂, ← map_inv, Circle.exp_neg]
  · fin_cases l <;> simp [sideTuple, abelianRep, hk, hb]

/-- **The characters of the bent side** are trivial on `b k` for the handles `k` other than `i`, and
lie over the arc of `movingArc_bend` on the handle `i`. -/
theorem abelianRep_mem_range_bentSide_iff {χ : Γ →* Circle} :
    (abelianRep χ ∈ range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ =>
      sideRep hab i (bendBy δ e s) (fun A => (bendBy δ (-e) s A)⁻¹) (σ ∘ x)) ↔
      (∀ k ≠ i, χ (b k) = 1) ∧ ∃ θ ∈ Icc (-(1 / 2)) (1 / 2),
        χ (a i) = Circle.exp (2 * π * (bendAngle δ e s (2 * π * θ) / (2 * π))) ∧
          χ (b i) = Circle.exp (2 * π * -(bendAngle δ (-e) s (2 * π * θ) / (2 * π))) := by
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have he' : |(-e)| = 1 := by rwa [abs_neg]
  have hinj : ∀ {u v : Circle}, Gauge.torusSU2 u = Gauge.torusSU2 v → u = v := fun h =>
    Subtype.ext (by simpa [Gauge.coe_torusSU2] using congrArg (fun A => A.1 0 0) h)
  simp only [mul_neg, mul_div_cancel₀ _ hπ]
  constructor
  · rintro ⟨σ, hσ⟩
    have hc := (isCommutingPair_bendBy hδ hδ' he s).commute ((σ ∘ x) i)
    have h1 : ∀ k, update (σ ∘ x) i (bendBy δ e s (σ (x i))) k = Gauge.torusSU2 (χ (a k)) :=
      fun k => (sideRep_fst (P := bendBy δ e s) (Q := fun A => (bendBy δ (-e) s A)⁻¹) (y := σ ∘ x)
        hab hc k).symm.trans (DFunLike.congr_fun hσ (a k))
    have h2 : ∀ k, update (1 : Fin g → specialUnitaryGroup (Fin 2) ℂ) i
        (bendBy δ (-e) s (σ (x i)))⁻¹ k = Gauge.torusSU2 (χ (b k)) :=
      fun k => (sideRep_snd (P := bendBy δ e s) (Q := fun A => (bendBy δ (-e) s A)⁻¹) (y := σ ∘ x)
        hab hc k).symm.trans (DFunLike.congr_fun hσ (b k))
    have h3 := h1 i
    have h4 := h2 i
    rw [update_self] at h3 h4
    rw [inv_eq_iff_eq_inv, ← map_inv] at h4
    have h5 : (σ (x i)).1 0 1 = 0 := by
      have hdiag : ∀ u : Circle, (Gauge.torusSU2 u).1 0 1 = 0 := fun u => by
        simp [Gauge.coe_torusSU2]
      have h6 := (hasCoefficient_bendBy hδ hδ' he s).apply_zero_one (σ (x i))
      have h7 := (hasCoefficient_bendBy hδ hδ' he' s).apply_zero_one (σ (x i))
      rw [h3, hdiag] at h6
      rw [h4, hdiag] at h7
      rcases lt_or_ge (-1 / 2) (e * halfTrace (σ (x i))) with h | h
      · exact (mul_eq_zero.1 h6.symm).resolve_left
          (Complex.ofReal_ne_zero.2 (bendCoefficient_pos hδ hδ' he s h).ne')
      · exact (mul_eq_zero.1 h7.symm).resolve_left
          (Complex.ofReal_ne_zero.2 (bendCoefficient_pos hδ hδ' he' s (by linarith)).ne')
    obtain ⟨θ, hθ, hA⟩ : ∃ θ ∈ Icc (-π) π, σ (x i) = Gauge.torusSU2 (Circle.exp θ) :=
      exists_eq_torusSU2 h5
    refine ⟨fun k hk => hinj ?_, θ / (2 * π), ⟨?_, ?_⟩, ?_⟩
    · rw [← h2 k, update_of_ne hk, map_one]
      rfl
    · rw [le_div_iff₀ (by positivity)]
      linarith [hθ.1]
    · rw [div_le_iff₀ (by positivity)]
      linarith [hθ.2]
    · rw [mul_div_cancel₀ _ hπ]
      rw [hA, bendBy_torusSU2 hδ hδ' he] at h3
      rw [hA, bendBy_torusSU2 hδ hδ' he'] at h4
      refine ⟨(hinj h3).symm, ?_⟩
      rw [Circle.exp_neg, hinj h4, inv_inv]
  · rintro ⟨hb, θ, -, h₁, h₂⟩
    exact ⟨_, bentSide_abelianRep hab hδ hδ' he x hb h₁ h₂⟩

end

end ComparisonTheorems.Walker.Sweep
