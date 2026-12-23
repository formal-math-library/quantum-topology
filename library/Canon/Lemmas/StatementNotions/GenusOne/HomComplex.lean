/-
The homology of the endomorphisms of a projective resolution.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Retract
import Canon.Lemmas.StatementNotions.GenusOne.Split

/-!
# Endomorphisms of a resolution

Lemmas only: a finite projective resolution is given as one module `P` with a grading operator `γ`,
a differential `d` and an augmentation `ε : P → Y`.

## Main definitions

* `StatementNotions.GenusOne.IsTotalResolution`: finite resolutions.

## Main results

* `StatementNotions.GenusOne.IsTotalResolution.exists_contraction`: **the endomorphisms of the
  resolution of `Y` contract to the endomorphisms of `Y`**, if `Y` has no higher extensions by
  itself.
-/

namespace StatementNotions.GenusOne

open MulOpposite LinearMap

variable {B : Type*} [Ring B] {P Y : Type*} [AddCommGroup P] [Module B P] [AddCommGroup Y]
  [Module B Y]

/-- A finite resolution of a module `Y`, as one module with a grading operator `γ`, a differential
`d`, projections `π k` to its terms and an augmentation `ε`. -/
structure IsTotalResolution (γ d : P →ₗ[B] P) (ε : P →ₗ[B] Y) (π : ℕ → P →ₗ[B] P) (m : ℕ) :
    Prop where
  grading_grading (p) : γ (γ p) = p
  grading_differential (p) : γ (d p) = -d (γ p)
  grading_proj (k p) : γ (π k p) = π k (γ p)
  differential_differential (p) : d (d p) = 0
  augmentation_grading (p) : ε (γ p) = ε p
  augmentation_differential (p) : ε (d p) = 0
  exact (p) : d p = 0 → ε p = 0 → ∃ q, ε q = 0 ∧ d q = p
  surjective (y) : ∃ p, d p = 0 ∧ ε p = y
  sum_proj (p) : ∑ k ∈ Finset.range m, π k p = p
  proj_proj (k p) : π k (π k p) = π k p
  proj_proj_of_ne (j k p) : j ≠ k → π j (π k p) = 0
  proj_differential_proj (j k p) : k ≤ j → π j (d (π k p)) = 0

namespace IsTotalResolution

variable {γ d : P →ₗ[B] P} {ε : P →ₗ[B] Y} {π : ℕ → P →ₗ[B] P} {m : ℕ}
  (H : IsTotalResolution γ d ε π m) [Module.Projective B P]
include H

/-- A map into the cycles of the augmented complex lifts along the differential. -/
theorem exists_lift (f : P →ₗ[B] P) (hd : ∀ p, d (f p) = 0) (hε : ∀ p, ε (f p) = 0) :
    ∃ g : P →ₗ[B] P, (∀ p, ε (g p) = 0) ∧ ∀ p, d (g p) = f p := by
  let c : ker ε →ₗ[B] (ker d ⊓ ker ε : Submodule B P) :=
    (d ∘ₗ (ker ε).subtype).codRestrict _ fun q =>
      ⟨H.differential_differential q, H.augmentation_differential q⟩
  obtain ⟨g, hg⟩ := Module.projective_lifting_property c
    (f.codRestrict (ker d ⊓ ker ε) fun p => ⟨hd p, hε p⟩) fun p => by
      obtain ⟨q, hq, hqp⟩ := H.exact p p.2.1 p.2.2
      exact ⟨⟨q, hq⟩, Subtype.ext hqp⟩
  exact ⟨(ker ε).subtype ∘ₗ g, fun p => (g p).2,
    fun p => congrArg Subtype.val (LinearMap.congr_fun hg p)⟩

/-- A closed endomorphism with values in the kernel of the augmentation is exact. -/
theorem exists_homotopy (X : P →ₗ[B] P) (hX : ∀ p, d (X p) = γ (X (γ (d p))))
    (hε : ∀ p, ε (X p) = 0) :
    ∃ h : P →ₗ[B] P, ∀ p, X p = d (h p) - γ (h (γ (d p))) := by
  suffices ∀ k, ∃ h : P →ₗ[B] P, (∀ p, ε (h p) = 0) ∧
      ∀ j < k, ∀ p, X (π j p) = d (h (π j p)) - γ (h (γ (d (π j p)))) by
    obtain ⟨h, -, hh⟩ := this m
    refine ⟨h, fun p => ?_⟩
    rw [← H.sum_proj p]
    simp only [map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk => hh k (Finset.mem_range.mp hk) p
  intro k
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨h, hhε, hh⟩ := ih
    have h₁ : ∀ p, X (γ (d (π k p))) = d (h (γ (d (π k p)))) := fun p => by
      have h₂ : ∀ j, k ≤ j → π j (γ (d (π k p))) = 0 := fun j hj => by
        rw [← H.grading_proj, H.proj_differential_proj j k p hj, map_zero]
      have h₃ : d (γ (d (π k p))) = 0 := by
        rw [← neg_eq_zero, ← H.grading_differential, H.differential_differential, map_zero]
      have h₄ := H.sum_proj (γ (d (π k p)))
      have h₅ : ∑ j ∈ Finset.range m, (X (π j (γ (d (π k p)))) - d (h (π j (γ (d (π k p))))) +
          γ (h (γ (d (π j (γ (d (π k p)))))))) = 0 := Finset.sum_eq_zero fun j _ => by
        obtain hj | hj := lt_or_ge j k
        · rw [hh j hj]
          abel
        · simp [h₂ j hj]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h₅
      simp only [← map_sum, h₄, h₃, map_zero, add_zero] at h₅
      exact sub_eq_zero.mp h₅
    obtain ⟨g, hgε, hg⟩ := H.exists_lift ((X - d ∘ₗ h + γ ∘ₗ h ∘ₗ γ ∘ₗ d) ∘ₗ π k)
      (fun p => by
        have h₂ := H.grading_differential (h (γ (d (π k p))))
        simp [hX, h₁, H.differential_differential, h₂]) fun p => by
        simp [hε, hhε, H.augmentation_differential, H.augmentation_grading]
    refine ⟨h + g ∘ₗ π k, fun p => by simp [hhε, hgε], fun j hj p => ?_⟩
    have h₂ : π k (γ (d (π j p))) = 0 := by
      rw [← H.grading_proj, H.proj_differential_proj k j p (Nat.le_of_lt_succ hj), map_zero]
    obtain hj | rfl := (Nat.le_of_lt_succ hj).lt_or_eq
    · simp [hh j hj, h₂, H.proj_proj_of_ne k j p hj.ne']
    · have h₃ := hg (π j p)
      simp only [comp_apply, add_apply, sub_apply, H.proj_proj] at h₃
      simp only [add_apply, comp_apply, H.proj_proj, map_add, h₃, h₂, map_zero, add_zero]
      abel

/-- A closed endomorphism is homotopic to a combination of lifts of endomorphisms of `Y`, if the
higher extensions of `Y` by itself vanish. -/
theorem exists_eq_comp_add (hY : ∀ f : P →ₗ[B] Y, (∀ p, f (d p) = 0) →
      ∃ (v : Y →ₗ[B] Y) (g : P →ₗ[B] Y), ∀ p, f p = v (ε p) + g (d p))
    (X : P →ₗ[B] P) (hX : ∀ p, d (X p) = γ (X (γ (d p)))) :
    ∃ v : Y →ₗ[B] Y, ∀ V : P →ₗ[B] P, (∀ p, d (V p) = γ (V (γ (d p)))) →
      (∀ p, ε (V p) = v (ε p)) → ∃ h : P →ₗ[B] P, ∀ p, X p = V p + (d (h p) - γ (h (γ (d p)))) := by
  obtain ⟨v, g, hg⟩ := hY (ε ∘ₗ X ∘ₗ γ) fun p => by
    have := congrArg ε (hX p)
    simpa [H.augmentation_differential, H.augmentation_grading] using this.symm
  refine ⟨v, fun V hV hVε => ?_⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property ε g fun y =>
    (H.surjective y).imp fun p hp => hp.2
  replace hh : ∀ p, ε (h p) = g p := fun p => LinearMap.congr_fun hh p
  have h₁ : ∀ p, d (γ (d p)) = 0 := fun p => by
    rw [← neg_eq_zero, ← H.grading_differential, H.differential_differential, map_zero]
  obtain ⟨h', hh'⟩ := H.exists_homotopy (X - V - (d ∘ₗ h - γ ∘ₗ h ∘ₗ γ ∘ₗ d)) (fun p => by
    have h₂ := H.grading_differential (h (γ (d p)))
    simp [hX, hV, H.differential_differential, h₁, h₂]) fun p => by
    have h₂ := hg (γ p)
    have h₃ := H.grading_differential p
    simp only [comp_apply, H.grading_grading, H.augmentation_grading] at h₂
    simp [h₂, h₃, hVε, hh, H.augmentation_differential, H.augmentation_grading]
  refine ⟨h + h', fun p => ?_⟩
  have := hh' p
  simp only [sub_apply, comp_apply, sub_eq_iff_eq_add] at this
  rw [this]
  simp only [add_apply, map_add]
  abel

end IsTotalResolution

section Bimodule

universe u v

open CategoryTheory

variable {A : Type u} {B : Type*} [Ring A] [Ring B] {P Y : Type v} [AddCommGroup P] [Module B P]
  [Module Aᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ P] [AddCommGroup Y] [Module B Y] [Module Aᵐᵒᵖ Y]
  [SMulCommClass B Aᵐᵒᵖ Y] {γ d : P →ₗ[B] P} {ε : P →ₗ[B] Y} {π : ℕ → P →ₗ[B] P} {m : ℕ}

/-- **The endomorphisms of a resolution contract to the endomorphisms of the module**, if the module
has no higher extensions by itself and if its endomorphisms are free over `A`. -/
theorem IsTotalResolution.exists_contraction [Small.{v} A] [Module.Projective B P]
    [Module.Projective A (HomLeft A B P P)] (H : IsTotalResolution γ d ε π m)
    (hγ : ∀ (a : A) p, γ (op a • p) = op a • γ p) (hd : ∀ (a : A) p, d (op a • p) = op a • d p)
    (hε : ∀ (a : A) p, ε (op a • p) = op a • ε p)
    (hY : ∀ f : P →ₗ[B] Y, (∀ p, f (d p) = 0) →
      ∃ (v : Y →ₗ[B] Y) (g : P →ₗ[B] Y), ∀ p, f p = v (ε p) + g (d p))
    {n : ℕ} (w : Fin n → HomLeft A B Y Y) (hw : ∀ v : HomLeft A B Y Y, ∃ a : Fin n → A,
      v = ∑ j, a j • w j) (hw' : ∀ a : Fin n → A, ∑ j, a j • w j = 0 → a = 0)
    (u : Fin n → HomLeft A B P P) (hu : ∀ j p, d (u j p) = γ (u j (γ (d p))))
    (huw : ∀ j p, ε (u j p) = w j (ε p)) {k : ℕ} (hk : HasProjectiveDimensionLT
      (ModuleCat.of A (range (homDifferential γ d hγ hd))) (k + 1)) :
    ∃ (r : HomLeft A B P P →ₗ[A] Fin n → A) (h : HomLeft A B P P →ₗ[A] HomLeft A B P P),
      (∀ X, X = ∑ j, r X j • u j + homDifferential γ d hγ hd (h X) +
        h (homDifferential γ d hγ hd X)) ∧
      (∀ X, r (homDifferential γ d hγ hd X) = 0) ∧ ∀ j, r (u j) = Pi.single j 1 := by
  have h₁ : ∀ p, d (γ (d p)) = 0 := fun p => by
    rw [← neg_eq_zero, ← H.grading_differential, H.differential_differential, map_zero]
  refine exists_homotopy_of_free_homology (fun X => HomLeft.ext fun p => ?_)
    (fun j => HomLeft.ext fun p => ?_) (fun X hX => ?_)
    (fun a X hX => hw' a (HomLeft.ext fun y => ?_)) hk
  · have h₂ := H.grading_differential (X (γ (d p)))
    simp [homDifferential_apply, H.differential_differential, h₁, h₂]
  · simp [homDifferential_apply, hu]
  · obtain ⟨v, hv⟩ := H.exists_eq_comp_add hY X fun p => sub_eq_zero.mp (DFunLike.congr_fun hX p)
    obtain ⟨a, rfl⟩ := hw v
    have h₂ : ∀ p, d ((∑ j, a j • u j : HomLeft A B P P) p) =
        γ ((∑ j, a j • u j : HomLeft A B P P) (γ (d p))) := fun p => by simp [hu, hd, hγ]
    have h₃ : ∀ p, ε ((∑ j, a j • u j : HomLeft A B P P) p) =
        (∑ j, a j • w j : HomLeft A B Y Y) (ε p) := fun p => by simp [huw, hε]
    obtain ⟨h, hh⟩ := hv _ h₂ h₃
    exact ⟨a, h, HomLeft.ext hh⟩
  · obtain ⟨p, hp, rfl⟩ := H.surjective y
    have := congrArg ε (DFunLike.congr_fun hX p)
    simpa [homDifferential_apply, huw, hε, hp, H.augmentation_differential,
      H.augmentation_grading] using this

end Bimodule

end StatementNotions.GenusOne
