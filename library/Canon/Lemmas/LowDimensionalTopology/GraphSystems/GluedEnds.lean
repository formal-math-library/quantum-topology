/-
Isomorphisms of the two sides of a glued pair of marked ends.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.MarkedEnd

/-!
# Glued pairs of marked ends

A glued pair of ends is a pair of markings of one kind and a map that is the map of a matrix in
the markings.  Isomorphisms of the two sides with given conjugators carry a glued pair to a glued
pair and commute with the gluings only if their matrices satisfy the equation of the gluing.
Conversely, when the matrices satisfy it, the conjugators with which the isomorphisms act exactly
by the matrices commute with the gluings.

## Main definitions

* `LowDimensionalTopology.GraphSystems.MarkedEnd.map`, `LowDimensionalTopology.GraphSystems.MarkedEnd.IsGlued`.
* `LowDimensionalTopology.GraphSystems.MarkedEnd.ActsAt`, with a conjugator and up to an inner automorphism
  of the model, and `LowDimensionalTopology.GraphSystems.MarkedEnd.ActsExactly`.

## Main results

* `LowDimensionalTopology.GraphSystems.MarkedEnd.glue_eq`, `LowDimensionalTopology.GraphSystems.MarkedEnd.transport`.

This file contains lemmas and auxiliary definitions only.
-/

namespace LowDimensionalTopology.GraphSystems.MarkedEnd

variable {G G' K : Type*} [Group G] [Group G'] [Group K]

/-- An end marked in a subgroup or an image. -/
def map (φ : G →* K) : MarkedEnd G → MarkedEnd K
  | .inl m => .inl (φ.comp m)
  | .inr m => .inr (φ.comp m)

/-- The group of the image of an end is the image of its group. -/
theorem range_map (φ : G →* K) (m : MarkedEnd G) : range (map φ m) = (range m).map φ := by
  rcases m with m | m <;> exact MonoidHom.range_comp φ m

/-- The map takes the first end to the second as the matrix does in the models. -/
def IsGlued (t : K → K) : MarkedEnd K → MarkedEnd K → Matrix (Fin 2) (Fin 2) ℤ → Prop
  | .inl m, .inl m', g => IsUnit g.det ∧ ∀ y, t (m y) = m' (torusMap g y)
  | .inr m, .inr m', g => (∃ s d, g = signMatrix s d) ∧ ∀ y, t (m y) = m' (annulusMatrixMap g y)
  | _, _, _ => False

/-- Conjugated back by `c`, the homomorphism is there the map of the matrix followed by an inner
automorphism of the model. -/
def ActsAt (ψ : G →* G') (c : G') : MarkedEnd G → MarkedEnd G' → Matrix (Fin 2) (Fin 2) ℤ → Prop
  | .inl m, .inl m', M => IsUnit M.det ∧
      ∃ a, ∀ y, c⁻¹ * ψ (m y) * c = m' (a * torusMap M y * a⁻¹)
  | .inr m, .inr m', M => (∃ s d, M = signMatrix s d) ∧
      ∃ a, ∀ y, c⁻¹ * ψ (m y) * c = m' (a * annulusMatrixMap M y * a⁻¹)
  | _, _, _ => False

/-- Conjugated back by `c`, the homomorphism is there the map of the matrix. -/
def ActsExactly (ψ : G →* G') (c : G') :
    MarkedEnd G → MarkedEnd G' → Matrix (Fin 2) (Fin 2) ℤ → Prop
  | .inl m, .inl m', M => IsUnit M.det ∧ ∀ y, c⁻¹ * ψ (m y) * c = m' (torusMap M y)
  | .inr m, .inr m', M => (∃ s d, M = signMatrix s d) ∧
      ∀ y, c⁻¹ * ψ (m y) * c = m' (annulusMatrixMap M y)
  | _, _, _ => False

variable {ψ : G →* G'} {c : G'} {m : MarkedEnd G} {m' : MarkedEnd G'}
  {M : Matrix (Fin 2) (Fin 2) ℤ}

/-- An exact action is an action. -/
theorem ActsExactly.actsAt (h : ActsExactly ψ c m m' M) : ActsAt ψ c m m' M := by
  rcases m with m | m <;> rcases m' with m' | m' <;>
    first | exact h.elim | exact ⟨h.1, 1, fun y => by rw [h.2, one_mul, inv_one, mul_one]⟩

/-- An action by a conjugator is an action. -/
theorem ActsAt.actsBy (h : ActsAt ψ c m m' M) : ActsBy ψ m m' M := by
  have key : ∀ {A : Type} [Group A] {f : Matrix (Fin 2) (Fin 2) ℤ → A →* A} {m : A →* G}
      {m' : A →* G'}, (∃ a, ∀ y, c⁻¹ * ψ (m y) * c = m' (a * f M y * a⁻¹)) →
      GraphSystems.ActsBy f ψ m m' M := by
    rintro A _ f m m' ⟨a, ha⟩
    refine ⟨c * m' a, fun y => ?_⟩
    calc ψ (m y) = c * (c⁻¹ * ψ (m y) * c) * c⁻¹ := by group
      _ = c * m' a * m' (f M y) * (c * m' a)⁻¹ := by rw [ha, map_mul, map_mul, map_inv]; group
  rcases m with m | m <;> rcases m' with m' | m' <;> first | exact h.elim | exact ⟨h.1, key h.2⟩

/-- The matrix of an action has unit determinant. -/
theorem ActsBy.isUnit_det (h : ActsBy ψ m m' M) : IsUnit M.det := by
  rcases m with m | m <;> rcases m' with m' | m'
  · exact h.1
  · exact h.elim
  · exact h.elim
  · obtain ⟨⟨s, d, rfl⟩, -⟩ := h
    simp [signMatrix, Matrix.det_fin_two_of, s.isUnit, d.isUnit, -Units.isUnit_units_mul]

/-- An action has a conjugator that makes it exact. -/
theorem ActsBy.exists_actsExactly (h : ActsBy ψ m m' M) : ∃ x, ActsExactly ψ x m m' M := by
  rcases m with m | m <;> rcases m' with m' | m' <;>
    first | exact h.elim |
      (obtain ⟨hM, x, hx⟩ := h; exact ⟨x, hM, fun y => by rw [hx]; group⟩)

/-- A homomorphism that carries an end onto the conjugate of an end by `c` acts there with the
conjugator `c`. -/
theorem exists_actsAt (hψ : Function.Injective ψ) (hm : Injective m) (hm' : Injective m') (c : G')
    (h : ∀ z, z ∈ (range m).map ψ ↔ c⁻¹ * z * c ∈ range m') : ∃ M, ActsAt ψ c m m' M := by
  obtain ⟨N, hN⟩ := exists_actsBy hψ hm hm' c h
  rcases m with m | m <;> rcases m' with m' | m' <;> first | exact hN.elim | skip
  · obtain ⟨M, hM, a, ha⟩ := isEndModel_torus.exists_conj_matrix hψ hm hm' c
      (fun z => by rw [MonoidHom.range_comp]; exact h z)
    exact ⟨M, hM, a, ha⟩
  · obtain ⟨M, hM, a, ha⟩ := isEndModel_annulus.exists_conj_matrix hψ hm hm' c
      (fun z => by rw [MonoidHom.range_comp]; exact h z)
    exact ⟨M, hM, a, ha⟩

/-- An action carries exactly the first end to the conjugate of the second. -/
theorem ActsAt.mem_iff (hψ : Function.Injective ψ) (h : ActsAt ψ c m m' M) (z : G) :
    z ∈ range m ↔ c⁻¹ * ψ z * c ∈ range m' := by
  have key : ∀ {A : Type} [Group A] {S : Matrix (Fin 2) (Fin 2) ℤ → Prop}
      {f : Matrix (Fin 2) (Fin 2) ℤ → A →* A} {m : A →* G} {m' : A →* G'},
      IsEndModel A S f → S M → (∃ a, ∀ y, c⁻¹ * ψ (m y) * c = m' (a * f M y * a⁻¹)) →
      (z ∈ m.range ↔ c⁻¹ * ψ z * c ∈ m'.range) := by
    rintro A _ S f m m' hA hM ⟨a, ha⟩
    refine ⟨?_, fun ⟨w, hw⟩ => ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, (ha y).symm⟩
    · obtain ⟨y, hy⟩ := (hA.bijective hM).2 (a⁻¹ * w * a)
      refine ⟨y, hψ ?_⟩
      have h' := ha y
      rw [hy, show a * (a⁻¹ * w * a) * a⁻¹ = w by group, hw] at h'
      exact mul_left_cancel (mul_right_cancel h')
  rcases m with m | m <;> rcases m' with m' | m'
  · exact key isEndModel_torus h.1 h.2
  · exact h.elim
  · exact h.elim
  · exact key isEndModel_annulus h.1 h.2

variable {G₁ G₂ G₁' G₂' K' : Type*} [Group G₁] [Group G₂] [Group G₁'] [Group G₂'] [Group K']
  {ψ₁ : G₁ →* G₁'} {ψ₂ : G₂ →* G₂'} {c₁ : G₁'} {c₂ : G₂'}
  {ι₁ : G₁ →* K} {ι₂ : G₂ →* K} {ι₁' : G₁' →* K'} {ι₂' : G₂' →* K'} {t : K → K} {t' : K' → K'}
  {m₁ : MarkedEnd G₁} {m₂ : MarkedEnd G₂} {m₁' : MarkedEnd G₁'} {m₂' : MarkedEnd G₂'}
  {M₁ M₂ g g' : Matrix (Fin 2) (Fin 2) ℤ}

/-- **Isomorphisms that commute with the gluings satisfy the equation of the gluing.** -/
theorem glue_eq (h₁ : ActsAt ψ₁ c₁ m₁ m₁' M₁) (h₂ : ActsAt ψ₂ c₂ m₂ m₂' M₂)
    (hg : IsGlued t (map ι₁ m₁) (map ι₂ m₂) g) (hg' : IsGlued t' (map ι₁' m₁') (map ι₂' m₂') g')
    (hι₂' : Function.Injective ι₂') (hm₂' : Injective m₂')
    (htr : ∀ z ∈ range m₁, ∀ z₂, t (ι₁ z) = ι₂ z₂ →
      ι₂' (ψ₂ z₂) = ι₂' c₂ * t' (ι₁' (c₁⁻¹ * ψ₁ z * c₁)) * (ι₂' c₂)⁻¹) :
    g' * M₁ = M₂ * g := by
  have key : ∀ {A : Type} [Group A] {S : Matrix (Fin 2) (Fin 2) ℤ → Prop}
      {f : Matrix (Fin 2) (Fin 2) ℤ → A →* A} {n₁ : A →* G₁} {n₂ : A →* G₂} {n₁' : A →* G₁'}
      {n₂' : A →* G₂'}, IsEndModel A S f → S M₁ → S M₂ → S g → S g' →
      Function.Injective n₂' →
      (∃ a, ∀ y, c₁⁻¹ * ψ₁ (n₁ y) * c₁ = n₁' (a * f M₁ y * a⁻¹)) →
      (∃ b, ∀ y, c₂⁻¹ * ψ₂ (n₂ y) * c₂ = n₂' (b * f M₂ y * b⁻¹)) →
      (∀ y, t (ι₁ (n₁ y)) = ι₂ (n₂ (f g y))) → (∀ y, t' (ι₁' (n₁' y)) = ι₂' (n₂' (f g' y))) →
      (∀ y, ι₂' (ψ₂ (n₂ (f g y))) =
        ι₂' c₂ * t' (ι₁' (c₁⁻¹ * ψ₁ (n₁ y) * c₁)) * (ι₂' c₂)⁻¹) → g' * M₁ = M₂ * g := by
    rintro A _ S f n₁ n₂ n₁' n₂' hA hS₁ hS₂ hSg hSg' hn ⟨a, ha⟩ ⟨b, hb⟩ ht ht' hc
    refine hA.glue_eq_of_comm hS₁ hS₂ hSg hSg' a b fun y => hn (hι₂' ?_)
    rw [← hb, ← ht', ← ha, map_mul ι₂', map_mul ι₂', map_inv ι₂', hc]
    group
  rcases m₁ with m₁ | m₁ <;> rcases m₂ with m₂ | m₂ <;> (try exact hg.elim) <;>
    rcases m₁' with m₁' | m₁' <;> rcases m₂' with m₂' | m₂' <;>
    (try exact hg'.elim) <;> (try exact h₁.elim)
  · exact key isEndModel_torus h₁.1 h₂.1 hg.1 hg'.1 hm₂' h₁.2 h₂.2 hg.2 hg'.2
      fun y => htr _ ⟨y, rfl⟩ _ (hg.2 y)
  · exact key isEndModel_annulus h₁.1 h₂.1 hg.1 hg'.1 hm₂' h₁.2 h₂.2 hg.2 hg'.2
      fun y => htr _ ⟨y, rfl⟩ _ (hg.2 y)

/-- **The equation of the gluing makes exact actions commute with the gluings.** -/
theorem transport (h₁ : ActsExactly ψ₁ c₁ m₁ m₁' M₁) (h₂ : ActsExactly ψ₂ c₂ m₂ m₂' M₂)
    (hg : IsGlued t (map ι₁ m₁) (map ι₂ m₂) g) (hg' : IsGlued t' (map ι₁' m₁') (map ι₂' m₂') g')
    (hι₂ : Function.Injective ι₂) (heq : g' * M₁ = M₂ * g) {z : G₁} (hz : z ∈ range m₁) {z₂ : G₂}
    (hz₂ : t (ι₁ z) = ι₂ z₂) :
    ι₂' (ψ₂ z₂) = ι₂' c₂ * t' (ι₁' (c₁⁻¹ * ψ₁ z * c₁)) * (ι₂' c₂)⁻¹ := by
  have key : ∀ {A : Type} [Group A] {S : Matrix (Fin 2) (Fin 2) ℤ → Prop}
      {f : Matrix (Fin 2) (Fin 2) ℤ → A →* A} {n₁ : A →* G₁} {n₂ : A →* G₂} {n₁' : A →* G₁'}
      {n₂' : A →* G₂'}, IsEndModel A S f → S M₁ → S M₂ → S g → S g' →
      (∀ y, c₁⁻¹ * ψ₁ (n₁ y) * c₁ = n₁' (f M₁ y)) →
      (∀ y, c₂⁻¹ * ψ₂ (n₂ y) * c₂ = n₂' (f M₂ y)) →
      (∀ y, t (ι₁ (n₁ y)) = ι₂ (n₂ (f g y))) → (∀ y, t' (ι₁' (n₁' y)) = ι₂' (n₂' (f g' y))) →
      z ∈ n₁.range → ι₂' (ψ₂ z₂) = ι₂' c₂ * t' (ι₁' (c₁⁻¹ * ψ₁ z * c₁)) * (ι₂' c₂)⁻¹ := by
    rintro A _ S f n₁ n₂ n₁' n₂' hA hS₁ hS₂ hSg hSg' ha hb ht ht' ⟨y, rfl⟩
    rw [ht] at hz₂
    rw [← hι₂ hz₂, ha, ht', hA.comm_of_glue_eq hS₁ hS₂ hSg hSg' heq y, ← hb, map_mul, map_mul,
      map_inv]
    group
  rcases m₁ with m₁ | m₁ <;> rcases m₂ with m₂ | m₂ <;> (try exact hg.elim) <;>
    rcases m₁' with m₁' | m₁' <;> rcases m₂' with m₂' | m₂' <;>
    (try exact hg'.elim) <;> (try exact h₁.elim)
  · exact key isEndModel_torus h₁.1 h₂.1 hg.1 hg'.1 h₁.2 h₂.2 hg.2 hg'.2 hz
  · exact key isEndModel_annulus h₁.1 h₂.1 hg.1 hg'.1 h₁.2 h₂.2 hg.2 hg'.2 hz

/-- **Gluings that undo each other have inverse matrices.** -/
theorem IsGlued.mul_eq_one {m n : MarkedEnd K} {t u : K → K} (hm : Injective m)
    (h : IsGlued t m n g) (h' : IsGlued u n m g') (hut : ∀ z ∈ range m, u (t z) = z) :
    g' * g = 1 := by
  have key : ∀ {A : Type} [Group A] {S : Matrix (Fin 2) (Fin 2) ℤ → Prop}
      {f : Matrix (Fin 2) (Fin 2) ℤ → A →* A} {a b : A →* K}, IsEndModel A S f → S 1 → S g → S g' →
      Function.Injective a → (∀ y, t (a y) = b (f g y)) → (∀ y, u (b y) = a (f g' y)) →
      (∀ z ∈ a.range, u (t z) = z) → g' * g = 1 := by
    intro A _ S f a b hA h1 hg hg' ha ht hu hid
    have hone : ∀ y, f 1 y = y := fun y => (hA.bijective h1).injective (by
      rw [← MonoidHom.comp_apply, ← hA.map_matrix_mul h1 h1, mul_one])
    refine hA.unique (hA.mul_mem hg' hg) h1 1 fun y => ha ?_
    rw [one_mul, inv_one, mul_one, hA.map_matrix_mul hg' hg, MonoidHom.comp_apply, ← hu, ← ht,
      hid _ ⟨y, rfl⟩, hone]
  rcases m with m | m <;> rcases n with n | n
  · exact key isEndModel_torus (by simp) h.1 h'.1 hm h.2 h'.2 hut
  · exact h.elim
  · exact h.elim
  · refine key isEndModel_annulus ⟨1, 1, ?_⟩ h.1 h'.1 hm h.2 h'.2 hut
    ext i j
    fin_cases i <;> fin_cases j <;> simp [signMatrix]

end LowDimensionalTopology.GraphSystems.MarkedEnd
