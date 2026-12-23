/-
Existence of Walker's correction term.
-/
import Canon.Lemmas.Walker.Frames.Basis
import Canon.Lemmas.Walker.Frames.ChernNumber
import Canon.Lemmas.Walker.Frames.Normal

/-!
# Existence of Walker's correction term

Let the representations of two free groups be restricted to a surface group `Γ` and let the first
ones be moved by an isotopy compatible with the stratification.  At every abelian representation
that comes from both groups Walker's correction term exists.

## Main statements

* `ComparisonTheorems.Walker.exists_isCorrectionTerm`
-/

open Matrix
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

variable {g : ℕ} {F Γ G : Type*} [Group F] [Group Γ] [Group G]

/-- An abelian representation that comes from a free group `G`, also after an isotopy, is that of a
character of `G` with a logarithm. -/
theorem exists_logarithm {ι : Type*} {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hΦ : IsStratifiedIsotopy Φ) {p : F →* Γ} (hp : Function.Surjective p) {j : Γ →* G}
    (hj : Function.Surjective j) (x : FreeGroupBasis ι G) {s : ℝ} {χ : F →* Circle}
    (hχ : abelianRep χ ∈ movedRestrictions p j (Φ s)) :
    ∃ w : Additive G →+ ℝ, χ = (character w).comp (j.comp p) := by
  obtain ⟨σ, hσ⟩ := hχ
  have h1 : ∀ f, Φ s (σ.comp j) (p f) = Gauge.torusSU2 (χ f) := fun f => DFunLike.congr_fun hσ f
  have h2 : Φ s (σ.comp j) = σ.comp j := by
    refine (Φ s).injective (hΦ.map_reducible s (not_isIrreducible_of_diag ?_))
    exact hp.forall.2 fun f => by simp [h1, Gauge.coe_torusSU2]
  have h3 : ∀ f, σ (j (p f)) = Gauge.torusSU2 (χ f) := fun f => by
    rw [← h1, h2]
    rfl
  choose γ hγ using fun i => (hj.comp hp) (x i)
  choose r hr using fun i => Circle.exp_surjective (χ (γ i))
  let w : Additive G →+ ℝ := MonoidHom.toAdditiveLeft
    (x.lift fun i => Multiplicative.ofAdd (r i / (2 * π)))
  have hw : ∀ i, character w (x i) = χ (γ i) := fun i => by
    rw [← hr]
    have h4 : x.lift (fun i => Multiplicative.ofAdd (r i / (2 * π))) (x i) =
        Multiplicative.ofAdd (r i / (2 * π)) := by simp
    change Circle.exp (2 * π * (x.lift (fun i => Multiplicative.ofAdd (r i / (2 * π)))
      (x i)).toAdd) = _
    rw [h4, toAdd_ofAdd]
    congr 1
    field_simp
  have h4 : σ = Gauge.torusSU2.comp (character w) := x.ext_hom _ _ fun i => by
    rw [MonoidHom.comp_apply, hw, ← h3]
    exact congrArg σ (hγ i).symm
  refine ⟨w, MonoidHom.ext fun f => ?_⟩
  have h5 := h3 f
  rw [h4] at h5
  have h6 : Function.Injective Gauge.torusSU2 := fun u v huv => by
    have := congrFun (congrFun (congrArg Subtype.val huv) 0) 0
    rw [Gauge.coe_torusSU2, Gauge.coe_torusSU2] at this
    exact Circle.ext (by simpa using this)
  exact (h6 h5).symm

/-- The one-parameter group of characters with the logarithm `w` is continuous. -/
theorem continuous_character_smul (w : Additive G →+ ℝ) (γ : G) :
    Continuous fun r : ℝ => character (r • w) γ := by
  simp only [character, MonoidHom.coe_mk, OneHom.coe_mk, AddMonoidHom.smul_apply]
  fun_prop

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- **Walker's correction term exists** at every abelian representation that comes from both free
groups. -/
theorem exists_isCorrectionTerm {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hΦ : IsStratifiedIsotopy Φ) (c : FreeGroupBasis (Fin (2 * g)) F) {p : F →* Γ}
    (hp : Function.Surjective p)
    (hR : p (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1) {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
    (hj₁ : Function.Surjective j₁) (hj₂ : Function.Surjective j₂) (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂) {s : ℝ} {χ : F →* Circle}
    (hχ : abelianRep χ ∈ movedRestrictions p j₁ (Φ s) ∩ movedRestrictions p j₂ id) :
    ∃ r, IsCorrectionTerm c (fun s => movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) χ
      r := by
  obtain ⟨w₁, hw₁⟩ := exists_logarithm hΦ hp hj₁ x₁ hχ.1
  obtain ⟨w₂, hw₂⟩ := exists_logarithm (Φ := fun _ => 1) (s := 0) .one hp hj₂ x₂ hχ.2
  obtain ⟨N₁, hi₁, h₁, hc₁⟩ := exists_normalMap hΦ hp hj₁ x₁
  obtain ⟨N₂, hi₂, h₂, hc₂⟩ := exists_normalMap (Φ := fun _ => 1) .one hp hj₂ x₂
  obtain ⟨B, ha, hb⟩ := exists_basis_evenTerms_oddTerms c
  let v₁ : Additive F →+ ℝ := w₁.comp (j₁.comp p).toAdditive
  let v₂ : Additive F →+ ℝ := w₂.comp (j₂.comp p).toAdditive
  have hv₁ : ∀ r : ℝ, character (r • v₁) = (character (r • w₁)).comp (j₁.comp p) := fun r => rfl
  have hv₂ : ∀ r : ℝ, character (r • v₂) = (character (r • w₂)).comp (j₂.comp p) := fun r => rfl
  have hv : character v₁ = χ ∧ character v₂ = χ := by
    have h3 := hv₁ 1
    have h4 := hv₂ 1
    rw [one_smul, one_smul] at h3 h4
    exact ⟨h3.trans hw₁.symm, h4.trans hw₂.symm⟩
  have hR' : p (SU2Rep.commutatorProd (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) g) = 1 := by
    rw [← ha, ← hb, hR]
  obtain ⟨N, hN⟩ := exists_isChernNumber (B := B) (Q₁ := fun s => movedRestrictions p j₁ (Φ s))
    (Q₂ := movedRestrictions p j₂ id) (v₁ := v₁) (v₂ := v₂) (hv.1.trans hv.2.symm)
    (N₁ := fun s r => N₁ s (character (r • w₁))) (N₂ := fun r => N₂ 0 (character (r • w₂)))
    (fun s r => by rw [hv₁, h₁]) (fun r => by rw [hv₂]; exact h₂ 0 _) (fun s r => hi₁ _ _)
    (fun r => hi₂ _ _)
    (fun z f => continuous_comp_character x₁ (h := fun s χ => N₁ s χ z f) (hc₁ z f) continuous_fst
      fun i => (continuous_character_smul w₁ (x₁ i)).comp continuous_snd)
    (fun z f => continuous_comp_character x₂ (h := fun s χ => N₂ s χ z f) (hc₂ z f)
      continuous_const fun i => continuous_character_smul w₂ (x₂ i))
    (by
      rintro s _ ⟨σ, rfl⟩
      change Φ s (σ.comp j₁) (p _) = 1
      rw [hR', map_one])
    (by
      rintro _ ⟨σ, rfl⟩
      change σ (j₂ (p _)) = 1
      rw [hR', map_one, map_one])
    (by
      rintro s k _ ⟨σ, rfl⟩
      refine ⟨SU2Rep.conj k σ, ?_⟩
      change (Φ s (SU2Rep.conj k (σ.comp j₁))).comp p = _
      rw [hΦ.map_conj]
      rfl)
    (by
      rintro k _ ⟨σ, rfl⟩
      exact ⟨SU2Rep.conj k σ, rfl⟩)
  rw [← ha, ← hb] at hN
  refine ⟨_, v₁, v₂, N, fun r => ⟨abelianRep (character (r • w₁)), ?_⟩, hv.1,
    fun r => ⟨abelianRep (character (r • w₂)), rfl⟩, hv.2, hN, rfl⟩
  change (Φ 0 _).comp p = _
  rw [hΦ.zero]
  rfl

end ComparisonTheorems.Walker

end
