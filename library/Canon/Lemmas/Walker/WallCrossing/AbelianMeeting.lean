/-
Reducible meetings of two maps of representations are conjugate to abelian ones.
-/
import Canon.Lemmas.Walker.Frames.Normal
import Canon.Lemmas.Walker.Passage.Compact
import Canon.Lemmas.Walker.WallCrossing.Normalise

/-!
# Reducible meetings

Let `f` and `h` be injective maps from the representations of two groups in `SU(2)` to those of a
third one, which commute with conjugation.  Where they have the same value at reducible
representations, one conjugation makes both of them, and the value, diagonal.

## Main result

* `ComparisonTheorems.Walker.exists_abelianRep_of_meeting`
-/

open Matrix SU2Rep Function

namespace ComparisonTheorems.Walker

variable {Γ G G₁ G₂ : Type*} [Group Γ] [Group G] [Group G₁] [Group G₂]

/-- A representation that is fixed by conjugation with diagonal matrices is diagonal. -/
theorem exists_eq_abelianRep_of_conj {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (h : ∀ z : Circle, SU2Rep.conj (Gauge.torusSU2 z) ρ = ρ) :
    ∃ χ : Γ →* Circle, ρ = abelianRep χ := by
  refine exists_eq_abelianRep fun γ => ?_
  obtain ⟨v, hv⟩ := exists_circle_sq (Circle.exp Real.pi)
  have h1 := abelianRep_mul_mul_inv_apply (MonoidHom.id Circle) v (ρ γ).1
  have h2 : (ρ γ).1 0 1 = _ := Eq.trans (congrArg (fun ρ => (ρ γ).1 0 1) (h v).symm) h1
  have h3 : ((MonoidHom.id Circle v : Circle) : ℂ) ^ 2 = -1 := by
    rw [MonoidHom.id_apply, ← Circle.coe_pow, hv]
    simp
  rw [h3, neg_one_mul] at h2
  exact self_eq_neg.1 h2

/-- Maps of representations that commute with conjugation keep diagonal representations. -/
theorem exists_map_abelianRep_eq
    {f : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hfc : ∀ k σ, f (SU2Rep.conj k σ) = SU2Rep.conj k (f σ)) (α : G →* Circle) :
    ∃ χ : Γ →* Circle, f (abelianRep α) = abelianRep χ :=
  exists_eq_abelianRep_of_conj fun z => by
    rw [← hfc, conj_torusSU2_eq fun γ => by simp [abelianRep, Gauge.coe_torusSU2]]

variable {f : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {h : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {τ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}

/-- **Reducible meetings are conjugate to meetings at diagonal representations.** -/
theorem exists_abelianRep_of_meeting (hfc : ∀ k σ, f (SU2Rep.conj k σ) = SU2Rep.conj k (f σ))
    (hhc : ∀ k τ, h (SU2Rep.conj k τ) = SU2Rep.conj k (h τ)) (hhi : Injective h) (hm : f σ = h τ)
    (hσ : ¬SU2Rep.IsIrreducible σ) :
    ∃ (k : specialUnitaryGroup (Fin 2) ℂ) (α : G₁ →* Circle) (β : G₂ →* Circle) (χ : Γ →* Circle),
      SU2Rep.conj k σ = abelianRep α ∧ SU2Rep.conj k τ = abelianRep β ∧
        f (abelianRep α) = abelianRep χ ∧ h (abelianRep β) = abelianRep χ := by
  obtain ⟨k, hk⟩ := exists_conj_diagonal_of_commute σ (commute_of_not_isIrreducible hσ)
  obtain ⟨α, hα⟩ := exists_eq_abelianRep (ρ := SU2Rep.conj k σ) hk
  obtain ⟨χ, hχ⟩ := exists_map_abelianRep_eq hfc α
  have h1 : h (SU2Rep.conj k τ) = abelianRep χ := by rw [hhc, ← hm, ← hfc, hα, hχ]
  obtain ⟨β, hβ⟩ : ∃ β : G₂ →* Circle, SU2Rep.conj k τ = abelianRep β :=
    exists_eq_abelianRep_of_conj fun z => hhi (by
      rw [hhc, h1, conj_torusSU2_eq fun γ => by simp [abelianRep, Gauge.coe_torusSU2]])
  exact ⟨k, α, β, χ, hα, hβ, hχ, hβ ▸ h1⟩

end ComparisonTheorems.Walker
