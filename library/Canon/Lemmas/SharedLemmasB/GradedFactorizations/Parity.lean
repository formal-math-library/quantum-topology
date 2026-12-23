/-
The parity of linear maps between sums of two free modules.
-/
import Canon.Lemmas.SharedLemmasB.GradedFactorizations.Grading

/-!
# Even and odd linear maps

A linear map between sums of two free modules over an algebra of functions has even matrices when
it is a pair of maps of the summands, and odd ones when it exchanges them.

## Main results

* `even_iff`, `odd_iff`: the even and the odd maps.
* `prodMap_isHomogeneous_iff`, `oddMap_isHomogeneous_iff`: their degrees.
-/

namespace SharedLemmasB.GradedFactorizations

open MatrixFactorization

noncomputable section

variable {Z : Type*} {A : Subalgebra ℂ (Z → ℂ)} {X₀ X₁ Y₀ Y₁ : Type*}
  [AddCommGroup X₀] [Module A X₀] [AddCommGroup X₁] [Module A X₁]
  [AddCommGroup Y₀] [Module A Y₀] [AddCommGroup Y₁] [Module A Y₁] {I₀ I₁ J₀ J₁ : Type*}

/-- The parity of which the first summand is the even one. -/
def parity (I₀ I₁ : Type*) : (I₀ ⊕ I₁ →₀ ℂ) →ₗ[ℂ] I₀ ⊕ I₁ →₀ ℂ :=
  diagonal (Sum.elim (fun _ => 1) fun _ => -1)

/-- The parity is an involution. -/
theorem parity_parity (v : I₀ ⊕ I₁ →₀ ℂ) : parity I₀ I₁ (parity I₀ I₁ v) = v := by
  ext (i | i) <;> simp [parity]

/-- The odd map given by two maps that exchange the summands. -/
def oddMap (f : X₀ →ₗ[A] Y₁) (g : X₁ →ₗ[A] Y₀) : X₀ × X₁ →ₗ[A] Y₀ × Y₁ :=
  LinearMap.prod (g ∘ₗ LinearMap.snd A X₀ X₁) (f ∘ₗ LinearMap.fst A X₀ X₁)

variable {b₀ : Module.Basis I₀ A X₀} {b₁ : Module.Basis I₁ A X₁} {c₀ : Module.Basis J₀ A Y₀}
  {c₁ : Module.Basis J₁ A Y₁}

/-- The parity changes the sign of the second component. -/
theorem parity_coords (z : Z) (x : X₀ × X₁) :
    parity I₀ I₁ (coords (b₀.prod b₁) z x) = coords (b₀.prod b₁) z (x.1, -x.2) := by
  ext (i | i) <;> simp [parity]

/-- The parity of the matrices of a linear map, in terms of the map. -/
theorem parity_matrixAt_iff (φ : X₀ × X₁ →ₗ[A] Y₀ × Y₁) (ε : ℂ) :
    (∀ z v, parity J₀ J₁ (matrixAt (b₀.prod b₁) (c₀.prod c₁) φ z v) =
      ε • matrixAt (b₀.prod b₁) (c₀.prod c₁) φ z (parity I₀ I₁ v)) ↔
    ∀ x, ((φ x).1, -(φ x).2) = algebraMap ℂ A ε • φ (x.1, -x.2) := by
  have key : ∀ z x, coords (c₀.prod c₁) z (algebraMap ℂ A ε • φ (x.1, -x.2)) =
      ε • matrixAt (b₀.prod b₁) (c₀.prod c₁) φ z (parity I₀ I₁ (coords (b₀.prod b₁) z x)) :=
    fun z x => by rw [parity_coords, matrixAt_coords, coords_smul]; rfl
  refine ⟨fun h x => eq_of_coords_eq (c₀.prod c₁) fun z => ?_, fun h z v => ?_⟩
  · rw [key, ← h, matrixAt_coords, parity_coords]
  · obtain ⟨x, hx⟩ := exists_coords_eq (b₀.prod b₁) (const_mem_regularMaps (R := A) v)
    rw [← hx z, ← key, ← h, matrixAt_coords, parity_coords]

/-- An element of a module over functions that is its own negative is zero. -/
theorem eq_zero_of_neg_eq (A : Subalgebra ℂ (Z → ℂ)) {Y : Type*} [AddCommGroup Y] [Module A Y]
    {y : Y} (h : -y = y) : y = 0 := by
  have h2 : algebraMap ℂ A (1 / 2) • (y + y) = y := by
    rw [← two_smul A y, smul_smul, ← map_ofNat (algebraMap ℂ A) 2, ← map_mul]
    norm_num
  rw [← h2]
  nth_rewrite 1 [← h]
  rw [neg_add_cancel, smul_zero]

/-- The maps with even matrices are the pairs of maps of the summands. -/
theorem even_iff (φ : X₀ × X₁ →ₗ[A] Y₀ × Y₁) :
    (∀ z v, parity J₀ J₁ (matrixAt (b₀.prod b₁) (c₀.prod c₁) φ z v) =
      matrixAt (b₀.prod b₁) (c₀.prod c₁) φ z (parity I₀ I₁ v)) ↔
    ∃ f g, φ = LinearMap.prodMap f g := by
  have := parity_matrixAt_iff (b₀ := b₀) (b₁ := b₁) (c₀ := c₀) (c₁ := c₁) φ 1
  simp only [one_smul, map_one] at this
  rw [this]
  constructor
  · intro h
    let f := LinearMap.fst A Y₀ Y₁ ∘ₗ φ ∘ₗ LinearMap.inl A X₀ X₁
    let g := LinearMap.snd A Y₀ Y₁ ∘ₗ φ ∘ₗ LinearMap.inr A X₀ X₁
    refine ⟨f, g, LinearMap.prod_ext ?_ ?_⟩
    · refine LinearMap.ext fun x => Prod.ext rfl ?_
      have := congrArg Prod.snd (h (x, 0))
      rw [neg_zero] at this
      exact (eq_zero_of_neg_eq A this).trans (map_zero g).symm
    · refine LinearMap.ext fun x => Prod.ext ?_ rfl
      have := congrArg Prod.fst (h (0, x))
      rw [show ((0 : X₀), -x) = -(0, x) by simp, map_neg] at this
      exact (eq_zero_of_neg_eq A this.symm).trans (map_zero f).symm
  · rintro ⟨f, g, rfl⟩ x
    exact Prod.ext rfl (map_neg g x.2).symm

/-- The maps with odd matrices are the pairs of maps that exchange the summands. -/
theorem odd_iff (φ : X₀ × X₁ →ₗ[A] Y₀ × Y₁) :
    (∀ z v, parity J₀ J₁ (matrixAt (b₀.prod b₁) (c₀.prod c₁) φ z v) =
      -matrixAt (b₀.prod b₁) (c₀.prod c₁) φ z (parity I₀ I₁ v)) ↔
    ∃ f g, φ = oddMap f g := by
  have := parity_matrixAt_iff (b₀ := b₀) (b₁ := b₁) (c₀ := c₀) (c₁ := c₁) φ (-1)
  simp only [neg_smul, one_smul, map_neg, map_one] at this
  rw [this]
  constructor
  · intro h
    let f := LinearMap.snd A Y₀ Y₁ ∘ₗ φ ∘ₗ LinearMap.inl A X₀ X₁
    let g := LinearMap.fst A Y₀ Y₁ ∘ₗ φ ∘ₗ LinearMap.inr A X₀ X₁
    refine ⟨f, g, LinearMap.prod_ext ?_ ?_⟩
    · refine LinearMap.ext fun x => Prod.ext ?_ rfl
      have := congrArg Prod.fst (h (x, 0))
      rw [neg_zero] at this
      exact (eq_zero_of_neg_eq A this.symm).trans (map_zero g).symm
    · refine LinearMap.ext fun x => Prod.ext rfl ?_
      have := congrArg Prod.snd (h (0, x))
      rw [show ((0 : X₀), -x) = -(0, x) by simp, map_neg, neg_neg] at this
      exact (eq_zero_of_neg_eq A this).trans (map_zero f).symm
  · rintro ⟨f, g, rfl⟩ x
    exact Prod.ext ((neg_neg (g x.2)).symm.trans (congrArg Neg.neg (map_neg g x.2).symm)) rfl

section Degrees

variable {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℤ → σ} {deg₀ : I₀ → ℤ}
  {deg₁ : I₁ → ℤ} {deg₀' : J₀ → ℤ} {deg₁' : J₁ → ℤ}

omit [AddSubgroupClass σ A] in
/-- A pair is homogeneous exactly when its two elements are. -/
theorem prod_isHomogeneous_iff (m : ℤ) (x : X₀ × X₁) :
    (b₀.prod b₁).IsHomogeneous 𝒜 (Sum.elim deg₀ deg₁) m x ↔
      b₀.IsHomogeneous 𝒜 deg₀ m x.1 ∧ b₁.IsHomogeneous 𝒜 deg₁ m x.2 := by
  simp [Module.Basis.IsHomogeneous]

/-- Zero is homogeneous of every degree. -/
theorem zero_isHomogeneous (m : ℤ) : b₀.IsHomogeneous 𝒜 deg₀ m 0 := fun i => by
  rw [map_zero]
  exact zero_mem _

/-- A pair of maps of the summands is homogeneous exactly when the two maps are. -/
theorem prodMap_isHomogeneous_iff (k : ℤ) (f : X₀ →ₗ[A] Y₀) (g : X₁ →ₗ[A] Y₁) :
    (LinearMap.prodMap f g).IsHomogeneous 𝒜 (b₀.prod b₁) (Sum.elim deg₀ deg₁) (c₀.prod c₁)
        (Sum.elim deg₀' deg₁') k ↔
      f.IsHomogeneous 𝒜 b₀ deg₀ c₀ deg₀' k ∧ g.IsHomogeneous 𝒜 b₁ deg₁ c₁ deg₁' k := by
  refine ⟨fun h => ⟨fun m x hx => ?_, fun m x hx => ?_⟩, fun h m x hx => ?_⟩
  · exact ((prod_isHomogeneous_iff _ _).1
      (h m (x, 0) ((prod_isHomogeneous_iff _ _).2 ⟨hx, zero_isHomogeneous m⟩))).1
  · exact ((prod_isHomogeneous_iff _ _).1
      (h m (0, x) ((prod_isHomogeneous_iff _ _).2 ⟨zero_isHomogeneous m, hx⟩))).2
  · obtain ⟨h₀, h₁⟩ := (prod_isHomogeneous_iff _ _).1 hx
    exact (prod_isHomogeneous_iff _ _).2 ⟨h.1 m _ h₀, h.2 m _ h₁⟩

/-- A pair of maps that exchange the summands is homogeneous exactly when the two maps are. -/
theorem oddMap_isHomogeneous_iff (k : ℤ) (f : X₀ →ₗ[A] Y₁) (g : X₁ →ₗ[A] Y₀) :
    (oddMap f g).IsHomogeneous 𝒜 (b₀.prod b₁) (Sum.elim deg₀ deg₁) (c₀.prod c₁)
        (Sum.elim deg₀' deg₁') k ↔
      f.IsHomogeneous 𝒜 b₀ deg₀ c₁ deg₁' k ∧ g.IsHomogeneous 𝒜 b₁ deg₁ c₀ deg₀' k := by
  refine ⟨fun h => ⟨fun m x hx => ?_, fun m x hx => ?_⟩, fun h m x hx => ?_⟩
  · exact ((prod_isHomogeneous_iff _ _).1
      (h m (x, 0) ((prod_isHomogeneous_iff _ _).2 ⟨hx, zero_isHomogeneous m⟩))).2
  · exact ((prod_isHomogeneous_iff _ _).1
      (h m (0, x) ((prod_isHomogeneous_iff _ _).2 ⟨zero_isHomogeneous m, hx⟩))).1
  · obtain ⟨h₀, h₁⟩ := (prod_isHomogeneous_iff _ _).1 hx
    exact (prod_isHomogeneous_iff _ _).2 ⟨h.2 m _ h₁, h.1 m _ h₀⟩

end Degrees

end

end SharedLemmasB.GradedFactorizations
