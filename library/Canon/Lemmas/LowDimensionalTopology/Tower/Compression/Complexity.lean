/-
The complexity of a surface given by flags.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent
import Canon.Lemmas.NormalSurfaces.Pattern.Birth

/-!
# The complexity of a surface

The complexity is the sum over the components of one less the Euler characteristic, where this is
positive: spheres and discs count nothing. It falls when a surface is compressed along a disc
whose rim is not null in it, also when a closed component splits off.

## Main definitions

* `NormalSurfaces.Knottedness.flagComplexity`, `PatternedComplex.Pattern.complexity`.

## Main results

* `NormalSurfaces.Knottedness.flagComplexity_congr`, `flagComplexity_eq_add`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface FlagMove

variable {Φ Ψ : Type*}

/-- The Euler characteristic of the component of a flag. -/
noncomputable def classEuler (r₀ r₁ r₂ : Perm Φ) (x : Φ) : ℤ :=
  eulerChar (componentPerm₀ r₀ r₁ r₂ x) (componentPerm₁ r₀ r₁ r₂ x) (componentPerm₂ r₀ r₁ r₂ x)

/-- The sum over the components of one less the Euler characteristic, where this is positive. -/
noncomputable def flagComplexity (r₀ r₁ r₂ : Perm Φ) : ℕ :=
  ∑ᶠ q : Quotient (flagSetoid r₀ r₁ r₂), (1 - classEuler r₀ r₁ r₂ q.out).toNat

variable {r₀ r₁ r₂ : Perm Φ} {t₀ t₁ t₂ : Perm Ψ}

/-- A bijection that commutes with the involutions keeps the classes. -/
theorem flagSetoid_congr (e : Φ ≃ Ψ) (h₀ : ∀ x, e (r₀ x) = t₀ (e x))
    (h₁ : ∀ x, e (r₁ x) = t₁ (e x)) (h₂ : ∀ x, e (r₂ x) = t₂ (e x)) (x y : Φ) :
    flagSetoid r₀ r₁ r₂ x y ↔ flagSetoid t₀ t₁ t₂ (e x) (e y) := by
  refine ⟨fun h => (flagSetoid_le (r := Setoid.comap e (flagSetoid t₀ t₁ t₂)) (fun z => ?_)
    (fun z => ?_) fun z => ?_) h, fun h => ?_⟩
  rotate_left 3
  · have := (flagSetoid_le (r := Setoid.comap e.symm (flagSetoid r₀ r₁ r₂)) (fun z => ?_)
      (fun z => ?_) fun z => ?_) h
    rotate_left
    · rw [Setoid.comap_rel, show e.symm (t₀ z) = r₀ (e.symm z) from e.injective (by simp [h₀])]
      exact flagSetoid_apply₀ _ _ _ _
    · rw [Setoid.comap_rel, show e.symm (t₁ z) = r₁ (e.symm z) from e.injective (by simp [h₁])]
      exact flagSetoid_apply₁ _ _ _ _
    · rw [Setoid.comap_rel, show e.symm (t₂ z) = r₂ (e.symm z) from e.injective (by simp [h₂])]
      exact flagSetoid_apply₂ _ _ _ _
    rw [Setoid.comap_rel, e.symm_apply_apply, e.symm_apply_apply] at this
    exact this
  all_goals rw [Setoid.comap_rel]
  · exact h₀ z ▸ flagSetoid_apply₀ _ _ _ _
  · exact h₁ z ▸ flagSetoid_apply₁ _ _ _ _
  · exact h₂ z ▸ flagSetoid_apply₂ _ _ _ _

/-- A bijection that commutes with the involutions keeps the Euler characteristic of a class. -/
theorem classEuler_congr (e : Φ ≃ Ψ) (h₀ : ∀ x, e (r₀ x) = t₀ (e x))
    (h₁ : ∀ x, e (r₁ x) = t₁ (e x)) (h₂ : ∀ x, e (r₂ x) = t₂ (e x)) {x : Φ} {y : Ψ}
    (h : flagSetoid t₀ t₁ t₂ (e x) y) :
    classEuler r₀ r₁ r₂ x = classEuler t₀ t₁ t₂ y := by
  have hiff : ∀ z, z ∈ Component r₀ r₁ r₂ x ↔ e z ∈ Component t₀ t₁ t₂ y := fun z =>
    (flagSetoid_congr e h₀ h₁ h₂ x z).trans ⟨fun h' => Setoid.trans' _ (Setoid.symm' _ h) h',
      fun h' => Setoid.trans' _ h h'⟩
  let E : Component r₀ r₁ r₂ x ≃ Component t₀ t₁ t₂ y := e.subtypeEquiv hiff
  have k₀ : ∀ u, E (componentPerm₀ r₀ r₁ r₂ x u) = componentPerm₀ t₀ t₁ t₂ y (E u) :=
    fun u => Subtype.ext (h₀ u.1)
  have k₁ : ∀ u, E (componentPerm₁ r₀ r₁ r₂ x u) = componentPerm₁ t₀ t₁ t₂ y (E u) :=
    fun u => Subtype.ext (h₁ u.1)
  have k₂ : ∀ u, E (componentPerm₂ r₀ r₁ r₂ x u) = componentPerm₂ t₀ t₁ t₂ y (E u) :=
    fun u => Subtype.ext (h₂ u.1)
  simp only [classEuler, FlagSurface.eulerChar, NormalSurfaces.numCircles_congr E k₁ k₂,
    NormalSurfaces.numCircles_congr E k₀ k₂, NormalSurfaces.numCircles_congr E k₀ k₁]

/-- A component has one Euler characteristic. -/
theorem classEuler_eq {x y : Φ} (h : flagSetoid r₀ r₁ r₂ x y) :
    classEuler r₀ r₁ r₂ x = classEuler r₀ r₁ r₂ y :=
  classEuler_congr (r₀ := r₀) (r₁ := r₁) (r₂ := r₂) (t₀ := r₀) (t₁ := r₁) (t₂ := r₂) (x := x)
    (y := y) (Equiv.refl Φ) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h

/-- A bijection that commutes with the involutions keeps the complexity. -/
theorem flagComplexity_congr (e : Φ ≃ Ψ) (h₀ : ∀ x, e (r₀ x) = t₀ (e x))
    (h₁ : ∀ x, e (r₁ x) = t₁ (e x)) (h₂ : ∀ x, e (r₂ x) = t₂ (e x)) :
    flagComplexity r₀ r₁ r₂ = flagComplexity t₀ t₁ t₂ := by
  let Q : Quotient (flagSetoid r₀ r₁ r₂) ≃ Quotient (flagSetoid t₀ t₁ t₂) :=
    Quotient.congr e (flagSetoid_congr e h₀ h₁ h₂)
  refine finsum_eq_of_bijective Q Q.bijective fun q => congrArg (fun z : ℤ => (1 - z).toNat) ?_
  refine classEuler_congr e h₀ h₁ h₂ (Quotient.exact ?_)
  rw [Quotient.out_eq]
  conv_rhs => rw [← Quotient.out_eq q]
  rfl

section Closed

variable [Finite Φ] {K : Set Φ} (h₀ : ∀ x, r₀ x ∈ K ↔ x ∈ K) (h₁ : ∀ x, r₁ x ∈ K ↔ x ∈ K)
  (h₂ : ∀ x, r₂ x ∈ K ↔ x ∈ K)

omit [Finite Φ] in
/-- A component inside a closed set is that of the closed set. -/
theorem classEuler_subtypePerm (x : K) :
    classEuler (r₀.subtypePerm h₀) (r₁.subtypePerm h₁) (r₂.subtypePerm h₂) x =
      classEuler r₀ r₁ r₂ x.1 := by
  have hle : flagSetoid r₀ r₁ r₂ ≤ Setoid.ker fun z => z ∈ K :=
    flagSetoid_le (fun z => propext (h₀ z).symm) (fun z => propext (h₁ z).symm)
      fun z => propext (h₂ z).symm
  have hsub := flagSetoid_subtypePerm h₀ h₁ h₂
  let E : Component (r₀.subtypePerm h₀) (r₁.subtypePerm h₁) (r₂.subtypePerm h₂) x ≃
      Component r₀ r₁ r₂ x.1 :=
    { toFun := fun u => ⟨u.1.1, by
        have hu : flagSetoid _ _ _ x u.1 := u.2
        rw [hsub] at hu
        exact hu⟩
      invFun := fun u => ⟨⟨u.1, cast (hle u.2) x.2⟩, by
        show flagSetoid _ _ _ x _
        rw [hsub]
        exact u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have k₀ : ∀ u, E (componentPerm₀ _ _ _ x u) = componentPerm₀ r₀ r₁ r₂ x.1 (E u) := fun _ => rfl
  have k₁ : ∀ u, E (componentPerm₁ _ _ _ x u) = componentPerm₁ r₀ r₁ r₂ x.1 (E u) := fun _ => rfl
  have k₂ : ∀ u, E (componentPerm₂ _ _ _ x u) = componentPerm₂ r₀ r₁ r₂ x.1 (E u) := fun _ => rfl
  simp only [classEuler, FlagSurface.eulerChar, NormalSurfaces.numCircles_congr E k₁ k₂,
    NormalSurfaces.numCircles_congr E k₀ k₂, NormalSurfaces.numCircles_congr E k₀ k₁]

/-- **Complexities on a closed set of flags and off it add up.** -/
theorem flagComplexity_eq_add :
    flagComplexity r₀ r₁ r₂ =
      flagComplexity (r₀.subtypePerm h₀) (r₁.subtypePerm h₁) (r₂.subtypePerm h₂) +
        flagComplexity (r₀.subtypePerm (apply_mem_compl_iff h₀))
          (r₁.subtypePerm (apply_mem_compl_iff h₁)) (r₂.subtypePerm (apply_mem_compl_iff h₂)) := by
  classical
  let S := flagSetoid r₀ r₁ r₂
  have := Fintype.ofFinite (Quotient S)
  let w : Quotient S → ℕ := fun q => (1 - classEuler r₀ r₁ r₂ q.out).toNat
  have hle : S ≤ Setoid.ker fun z => z ∈ K :=
    flagSetoid_le (fun z => propext (h₀ z).symm) (fun z => propext (h₁ z).symm)
      fun z => propext (h₂ z).symm
  have hout : ∀ z, (Quotient.mk S z).out ∈ K ↔ z ∈ K := fun z =>
    iff_of_eq (hle (Quotient.mk_out (s := S) z))
  have part : ∀ (M : Set Φ) (g₀ : ∀ x, r₀ x ∈ M ↔ x ∈ M) (g₁ : ∀ x, r₁ x ∈ M ↔ x ∈ M)
      (g₂ : ∀ x, r₂ x ∈ M ↔ x ∈ M), (∀ z, (Quotient.mk S z).out ∈ M ↔ z ∈ M) →
      flagComplexity (r₀.subtypePerm g₀) (r₁.subtypePerm g₁) (r₂.subtypePerm g₂) =
        ∑ q with q.out ∈ M, w q := fun M g₀ g₁ g₂ hM => by
    have := Fintype.ofFinite (Quotient (flagSetoid (r₀.subtypePerm g₀) (r₁.subtypePerm g₁)
      (r₂.subtypePerm g₂)))
    have hsub := flagSetoid_subtypePerm g₀ g₁ g₂
    have hcast : ∀ {a b : M}, flagSetoid (r₀.subtypePerm g₀) (r₁.subtypePerm g₁)
        (r₂.subtypePerm g₂) a b ↔ S a.1 b.1 := fun {a b} => by
      rw [hsub]
      exact Iff.rfl
    rw [flagComplexity, finsum_eq_sum_of_fintype]
    refine Finset.sum_bij (fun q _ => Quotient.map Subtype.val (fun _ _ h => hcast.1 h) q)
      (fun q _ => ?_) (fun q _ q' _ => ?_) (fun q hq => ?_) fun q _ => ?_
    · induction q using Quotient.inductionOn with | _ x => ?_
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hM x.1).2 x.2⟩
    · induction q using Quotient.inductionOn with | _ x => ?_
      induction q' using Quotient.inductionOn with | _ y => ?_
      exact fun e => Quotient.sound (hcast.2 (Quotient.exact e))
    · exact ⟨Quotient.mk _ ⟨q.out, (Finset.mem_filter.1 hq).2⟩, Finset.mem_univ _,
        Quotient.out_eq q⟩
    · induction q using Quotient.inductionOn with | _ x => ?_
      simp only [w]
      rw [classEuler_subtypePerm g₀ g₁ g₂, Quotient.map_mk]
      refine congrArg (fun z : ℤ => (1 - z).toNat) (classEuler_eq ?_)
      exact Setoid.trans' _ (hcast.1 (Quotient.mk_out (s := flagSetoid _ _ _) x))
        (Setoid.symm' _ (Quotient.mk_out (s := S) x.1))
  rw [part K h₀ h₁ h₂ hout, part Kᶜ _ _ _ fun z => not_congr (hout z), flagComplexity,
    finsum_eq_sum_of_fintype]
  convert (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  exact fun _ => inferInstance

end Closed

namespace PatternedComplex.Pattern

variable {C : PatternedComplex}

/-- The complexity of a surface. -/
noncomputable def complexity (P : C.Pattern) : ℕ :=
  flagComplexity P.arc P.flipPoint P.gluePoint

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
