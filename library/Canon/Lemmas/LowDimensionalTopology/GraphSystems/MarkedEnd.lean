/-
Ends of vertex groups marked by one of the two models.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Ends

/-!
# Marked ends of both kinds

An end of a vertex group is marked by a homomorphism from the toral or from the annular model.  A
homomorphism of vertex groups acts on a pair of marked ends of one kind by one of the matrices of
that kind.  Composing with an inner automorphism changes nothing, and the matrix is unique at an
end that is its own normaliser.

## Main definitions

* `LowDimensionalTopology.GraphSystems.MarkedEnd`, with `range`, `Injective` and `ActsBy`.

## Main results

* `LowDimensionalTopology.GraphSystems.MarkedEnd.ActsBy.unique`.
* `LowDimensionalTopology.GraphSystems.MarkedEnd.exists_actsBy`: the kinds are told apart by the groups.

This file contains lemmas and auxiliary definitions only.
-/

open DihedralGroup

namespace LowDimensionalTopology.GraphSystems

variable {G G' : Type*} [Group G] [Group G']

/-- An end marked by one of the two models. -/
abbrev MarkedEnd (G : Type*) [Group G] : Type _ := (TorusEnd →* G) ⊕ (AnnulusEnd →* G)

namespace MarkedEnd

/-- The group of a marked end. -/
def range : MarkedEnd G → Subgroup G
  | .inl m => m.range
  | .inr m => m.range

/-- The marking is injective. -/
def Injective : MarkedEnd G → Prop
  | .inl m => Function.Injective m
  | .inr m => Function.Injective m

/-- The homomorphism carries the end to a conjugate of one of the same kind by the matrix. -/
def ActsBy (ψ : G →* G') : MarkedEnd G → MarkedEnd G' → Matrix (Fin 2) (Fin 2) ℤ → Prop
  | .inl m, .inl m', M => IsUnit M.det ∧ GraphSystems.ActsBy torusMap ψ m m' M
  | .inr m, .inr m', M => (∃ s d, M = signMatrix s d) ∧
      GraphSystems.ActsBy annulusMatrixMap ψ m m' M
  | _, _, _ => False

variable {ψ φ : G →* G'} {m : MarkedEnd G} {m' : MarkedEnd G'}
  {M N : Matrix (Fin 2) (Fin 2) ℤ}

/-- An inner automorphism does not change the action. -/
theorem ActsBy.conj (h : ActsBy ψ m m' M) {x : G'} (hφ : ∀ g, φ g = x * ψ g * x⁻¹) :
    ActsBy φ m m' M := by
  have key : ∀ {A : Type} [Group A] {f : Matrix (Fin 2) (Fin 2) ℤ → A →* A} {a : A →* G}
      {a' : A →* G'}, GraphSystems.ActsBy f ψ a a' M → GraphSystems.ActsBy f φ a a' M := by
    rintro A _ f a a' ⟨y, hy⟩
    exact ⟨x * y, fun z => by rw [hφ, hy]; group⟩
  rcases m with m | m <;> rcases m' with m' | m'
  · exact ⟨h.1, key h.2⟩
  · exact h.elim
  · exact h.elim
  · exact ⟨h.1, key h.2⟩

/-- The group of the first end goes onto a conjugate of the group of the second. -/
theorem ActsBy.exists_map_range (h : ActsBy ψ m m' M) :
    ∃ x, ∀ z, z ∈ (range m).map ψ ↔ x⁻¹ * z * x ∈ range m' := by
  have key : ∀ {A : Type} [Group A] {S : Matrix (Fin 2) (Fin 2) ℤ → Prop}
      {f : Matrix (Fin 2) (Fin 2) ℤ → A →* A} {a : A →* G} {a' : A →* G'},
      IsEndModel A S f → S M → GraphSystems.ActsBy f ψ a a' M →
        ∃ x, ∀ z, z ∈ a.range.map ψ ↔ x⁻¹ * z * x ∈ a'.range := by
    rintro A _ S f a a' hA hM ⟨x, hx⟩
    refine ⟨x, fun z => ⟨?_, fun ⟨y, hy⟩ => ?_⟩⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨f M y, by rw [hx]; group⟩
    · obtain ⟨y, rfl⟩ := (hA.bijective hM).2 y
      exact ⟨a y, ⟨y, rfl⟩, by rw [hx, hy]; group⟩
  rcases m with m | m <;> rcases m' with m' | m'
  · exact key isEndModel_torus h.1 h.2
  · exact h.elim
  · exact h.elim
  · exact key isEndModel_annulus h.1 h.2

/-- **The matrix is unique at an end that is its own normaliser.** -/
theorem ActsBy.unique (hm' : Injective m')
    (hnorm : ∀ x, (∀ z, z ∈ range m' ↔ x * z * x⁻¹ ∈ range m') → x ∈ range m')
    (h : ActsBy ψ m m' M) (h' : ActsBy ψ m m' N) : M = N := by
  rcases m with m | m <;> rcases m' with m' | m'
  · exact isEndModel_torus.actsBy_unique hm' hnorm h.1 h'.1 h.2 h'.2
  · exact h.elim
  · exact h.elim
  · exact isEndModel_annulus.actsBy_unique hm' hnorm h.1 h'.1 h.2 h'.2

/-- The toral and the annular model are different groups. -/
theorem not_injective (θ : AnnulusEnd →* TorusEnd) : ¬ Function.Injective θ := fun hθ => by
  have h : (sr 0 : DihedralGroup 0) * sr 1 = sr 1 * sr 0 := congrArg Prod.snd
    (hθ ((map_mul θ _ _).trans ((mul_comm _ _).trans (map_mul θ _ _).symm)) :
      ((1, sr 0) : AnnulusEnd) * (1, sr 1) = (1, sr 1) * (1, sr 0))
  simp only [sr_mul_sr, DihedralGroup.r.injEq, sub_zero, zero_sub] at h
  simp only [ZMod] at h
  omega

/-- **An end that goes onto a conjugate of an end has a matrix there.** -/
theorem exists_actsBy (hψ : Function.Injective ψ) (hm : Injective m) (hm' : Injective m') (x : G')
    (h : ∀ z, z ∈ (range m).map ψ ↔ x⁻¹ * z * x ∈ range m') : ∃ M, ActsBy ψ m m' M := by
  have key : ∀ {A B : Type} [Group A] [Group B] {a : A →* G} {b : B →* G'},
      Function.Injective b → (∀ z, z ∈ a.range.map ψ ↔ x⁻¹ * z * x ∈ b.range) →
      Function.Injective a → ∃ θ : A →* B, Function.Bijective θ := by
    intro A B _ _ a b hb hab ha
    have hto : ∀ y, ∃ y', b y' = x⁻¹ * ψ (a y) * x := fun y =>
      (hab _).1 (Subgroup.mem_map_of_mem _ ⟨y, rfl⟩)
    choose t ht using hto
    refine ⟨MonoidHom.mk' t fun u v => hb (by rw [map_mul, ht, ht, ht, map_mul, map_mul]; group),
      fun u v huv => ha (hψ ?_), fun y => ?_⟩
    · have he : b (t u) = b (t v) := congrArg b huv
      rw [ht, ht] at he
      exact mul_left_cancel (mul_right_cancel he)
    · obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (hab (x * b y * x⁻¹)).2 ⟨y, by group⟩
      exact ⟨u, hb (by show b (t u) = b y; rw [ht, hu]; group)⟩
  rcases m with m | m <;> rcases m' with m' | m'
  · obtain ⟨M, hM, hact⟩ := isEndModel_torus.exists_actsBy hψ hm hm' x
      (fun z => by rw [MonoidHom.range_comp]; exact h z)
    exact ⟨M, hM, hact⟩
  · obtain ⟨θ, hθ⟩ := key (a := m) (b := m') hm' h hm
    exact absurd (MulEquiv.ofBijective θ hθ).symm.injective
      (not_injective (MulEquiv.ofBijective θ hθ).symm.toMonoidHom)
  · obtain ⟨θ, hθ⟩ := key (a := m) (b := m') hm' h hm
    exact absurd hθ.1 (not_injective θ)
  · obtain ⟨M, hM, hact⟩ := isEndModel_annulus.exists_actsBy hψ hm hm' x
      (fun z => by rw [MonoidHom.range_comp]; exact h z)
    exact ⟨M, hM, hact⟩

end MarkedEnd

end LowDimensionalTopology.GraphSystems
