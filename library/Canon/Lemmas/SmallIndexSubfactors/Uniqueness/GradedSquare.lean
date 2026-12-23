import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Cells
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.FramesIsomorphic
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.FrameMoves

/-!
# Graded squares and the cells of a λ-lattice on them

A graded square is a square of four graphs with depths and bases, the two graphs `top` and
`bottom` being those of the rows `0` and `1` of a λ-lattice and the other two the vertical edges.
The cells of a vertical frame are biunitary values on the square, and two λ-lattices whose values
differ by a gauge and a symmetry of the square are isomorphic.

## Main definitions

* `SmallIndexSubfactors.GradedSquare`, `SmallIndexSubfactors.GradedSquare.values`.
* `SmallIndexSubfactors.GradedSquare.Symmetry`.

## Main results

* `SmallIndexSubfactors.GradedSquare.isBiunitary_values`: the cells are biunitary.
* `SmallIndexSubfactors.GradedSquare.isomorphic_of_gaugeEq`: the λ-lattices are isomorphic.
-/

noncomputable section

open scoped ComplexConjugate

namespace SmallIndexSubfactors

open LambdaLattice

/-- A square with depths and bases: `X` and `U` hold the even vertices of the two rows, `Y` and
`Z` the odd ones. -/
structure GradedSquare (X Y Z U : Type) extends Square X Y Z U where
  /-- The depths on `X`. -/
  dX : X → ℕ
  /-- The depths on `Y`. -/
  dY : Y → ℕ
  /-- The depths on `Z`. -/
  dZ : Z → ℕ
  /-- The depths on `U`. -/
  dU : U → ℕ
  /-- The base of the row `0`. -/
  x₀ : X
  /-- The base of the row `1`. -/
  u₀ : U
  dX_base : dX x₀ = 0
  dU_base : dU u₀ = 0
  even_dX : ∀ x, dX x % 2 = 0
  odd_dY : ∀ y, dY y % 2 = 1
  odd_dZ : ∀ z, dZ z % 2 = 1
  even_dU : ∀ u, dU u % 2 = 0
  dist_top : ∀ x y, top x y → dY y = dX x + 1 ∨ dX x = dY y + 1
  dist_bottom : ∀ z u, bottom z u → dZ z = dU u + 1 ∨ dU u = dZ z + 1
  dist_left : ∀ x z, left x z → dX x ≤ dZ z + 1
  dist_right : ∀ y u, right y u → dY y ≤ dU u + 1
  wX_pos : ∀ x, 0 < wX x
  wY_pos : ∀ y, 0 < wY y
  wZ_pos : ∀ z, 0 < wZ z
  wU_pos : ∀ u, 0 < wU u

namespace GradedSquare

variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X]
  [DecidableEq Y] [DecidableEq Z] [DecidableEq U]

/-- The relation between two sums of types given by a relation on each of the two parts. -/
def crossRel {A B A' B' : Type} (r : A → B' → Bool) (r' : B → A' → Bool) :
    A ⊕ B → A' ⊕ B' → Bool
  | .inl a, .inr b => r a b
  | .inr b, .inl a => r' b a
  | _, _ => false

/-- The graded graph of the row `0`. -/
abbrev topShape (S : GradedSquare X Y Z U) : GradedShape where
  V := X ⊕ Y
  adj a b := crossRel S.top (fun y x => S.top x y) a b = true
  depth := Sum.elim S.dX S.dY
  weight := Sum.elim S.wX S.wY
  base := .inl S.x₀
  adj_symm {a b} h := by rcases a with a | a <;> rcases b with b | b <;> exact h
  depth_adj {a b} h := by
    rcases a with x | y <;> rcases b with x' | y' <;>
      first
        | exact (Bool.false_ne_true h).elim
        | exact S.dist_top _ _ h
        | exact (S.dist_top _ _ h).symm
  depth_base := S.dX_base
  weight_pos a := by rcases a with a | a <;> [exact S.wX_pos a; exact S.wY_pos a]

/-- The graded graph of the row `1`. -/
abbrev bottomShape (S : GradedSquare X Y Z U) : GradedShape where
  V := U ⊕ Z
  adj a b := crossRel (fun u z => S.bottom z u) S.bottom a b = true
  depth := Sum.elim S.dU S.dZ
  weight := Sum.elim S.wU S.wZ
  base := .inl S.u₀
  adj_symm {a b} h := by rcases a with a | a <;> rcases b with b | b <;> exact h
  depth_adj {a b} h := by
    rcases a with u | z <;> rcases b with u' | z' <;>
      first
        | exact (Bool.false_ne_true h).elim
        | exact S.dist_bottom _ _ h
        | exact (S.dist_bottom _ _ h).symm
  depth_base := S.dU_base
  weight_pos a := by rcases a with a | a <;> [exact S.wU_pos a; exact S.wZ_pos a]

/-- The vertical edges between the two rows. -/
abbrev sideShape (S : GradedSquare X Y Z U) : VertShape S.topShape S.bottomShape where
  vadj a c := crossRel S.left S.right a c = true
  at_succ {a c j} h hc := by
    obtain ⟨h₁, h₂⟩ := hc
    rcases a with x | y <;> rcases c with u | z
    · exact (Bool.false_ne_true h).elim
    · have h₃ := S.dist_left _ _ h
      have h₄ := S.even_dX x
      have h₅ := S.odd_dZ z
      simp only [GradedShape.At, Sum.elim_inl, Sum.elim_inr] at h₁ h₂ ⊢
      omega
    · have h₃ := S.dist_right _ _ h
      have h₄ := S.odd_dY y
      have h₅ := S.even_dU u
      simp only [GradedShape.At, Sum.elim_inl, Sum.elim_inr] at h₁ h₂ ⊢
      omega
    · exact (Bool.false_ne_true h).elim

variable (S : GradedSquare X Y Z U) {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
  [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} {F : RowFrame L 0 S.topShape}
  {E : RowFrame L 1 S.bottomShape}

/-- The values of a vertical frame on the cells of the square. -/
def values (V : VertFrame F E S.sideShape) : Cells X Y Z U :=
  fun x u z y => V.cell (.inr y) (.inl x) (.inl u) (.inr z)

/-- The squares of edges that go through a cell. -/
theorem isSquare_iff {x : X} {u : U} {z : Z} {y : Y} :
    S.sideShape.IsSquare (Sum.inr y : X ⊕ Y) (Sum.inl x) (Sum.inl u : U ⊕ Z) (Sum.inr z) ↔
      S.IsCell x u z y := by
  simp only [VertShape.IsSquare, crossRel, Square.IsCell, Bool.and_eq_true]
  tauto

/-- The cells of a square and its reflection. -/
theorem values_eq (V : VertFrame F E S.sideShape) {x : X} {u : U} {z : Z} {y : Y}
    (h : S.IsCell x u z y) :
    S.values V x u z y =
      S.bottomShape.foldRatio L.modulus (.inr z) (.inl u) /
        S.topShape.foldRatio L.modulus (.inl x) (.inr y) *
      conj (V.cell (.inl x) (.inr y) (.inr z) (.inl u)) :=
  V.cell_flip ((S.isSquare_iff).2 h).flip

omit [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z] [DecidableEq U] in
/-- The product of two normalisations out of one weight. -/
theorem sqrt_mul_sqrt_div {d a b : ℝ} (h : 0 ≤ d * a / b) :
    ((√(d * a / b) : ℝ) : ℂ) * ((√(d * a / b) : ℝ) : ℂ) = ((d * a / b : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt h]

/-- **The values of a vertical frame are biunitary.** -/
theorem isBiunitary_values (V : VertFrame F E S.sideShape) :
    S.toSquare.IsBiunitary (S.values V) := by
  refine ⟨fun x u z y h => ?_, fun x u z z' h₁ h₂ h₃ h₄ => ?_, fun x u y y' h₁ h₂ h₃ h₄ => ?_,
    fun z y x x' h₁ h₂ h₃ h₄ => ?_, fun z y u u' h₁ h₂ h₃ h₄ => ?_⟩
  · exact if_neg fun hs => h ((S.isSquare_iff).1 hs)
  · have h := V.sum_conj_cell_mul (b := .inl x) (c := .inl u) (d := .inr z') (d' := .inr z)
      h₄ h₂ h₃ h₁
    have h0 : ∀ x', V.cell (Sum.inl x') (Sum.inl x) (Sum.inl u) (Sum.inr z) = 0 := fun x' =>
      if_neg fun hs => Bool.false_ne_true hs.1
    rw [Fintype.sum_sum_type] at h
    simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, Sum.inr.injEq] at h
    simp only [values, mul_comm (V.cell _ _ _ _) (conj _), h, eq_comm]
  · have h := V.sum_cell_mul_conj (a := .inr y) (a' := .inr y') (b := .inl x) (c := .inl u)
      h₁ h₃ h₂ h₄
    have h0 : ∀ u', V.cell (Sum.inr y) (Sum.inl x) (Sum.inl u) (Sum.inl u') = 0 := fun u' =>
      if_neg fun hs => Bool.false_ne_true hs.2.1
    rw [Fintype.sum_sum_type] at h
    simp only [h0, zero_mul, Finset.sum_const_zero, zero_add, Sum.inr.injEq] at h
    exact h
  · have h := V.sum_cell_mul_conj (a := .inl x') (a' := .inl x) (b := .inr y) (c := .inr z)
      h₄ h₂ h₃ h₁
    have h0 : ∀ z', V.cell (Sum.inl x') (Sum.inr y) (Sum.inr z) (Sum.inr z') = 0 := fun z' =>
      if_neg fun hs => Bool.false_ne_true hs.2.1
    rw [Fintype.sum_sum_type] at h
    simp only [h0, zero_mul, Finset.sum_const_zero, add_zero, Sum.inl.injEq] at h
    have hd := L.modulus_pos
    set K : ℂ := ((L.modulus * S.wZ z : ℝ) : ℂ) /
      (S.topShape.foldRatio L.modulus (.inl x) (.inr y) *
        S.topShape.foldRatio L.modulus (.inl x') (.inr y))
    have hu : ∀ u, (S.wU u : ℂ) * (S.values V x u z y * conj (S.values V x' u z y)) =
        K * (V.cell (Sum.inl x') (Sum.inr y) (Sum.inr z) (Sum.inl u) *
          conj (V.cell (Sum.inl x) (Sum.inr y) (Sum.inr z) (Sum.inl u))) := by
      intro u
      by_cases hc : (S.bottom z u && S.right y u) = true
      · obtain ⟨hb, hr⟩ := Bool.and_eq_true_iff.1 hc
        rw [S.values_eq V (by simp [Square.IsCell, h₁, h₂, hb, hr]),
          S.values_eq V (by simp [Square.IsCell, h₃, h₄, hb, hr])]
        simp only [map_mul, map_div₀, Complex.conj_conj, GradedShape.foldRatio, Complex.conj_ofReal,
          K, Sum.elim_inl, Sum.elim_inr]
        have hw : ((√(L.modulus * S.wZ z / S.wU u) : ℝ) : ℂ) *
            ((√(L.modulus * S.wZ z / S.wU u) : ℝ) : ℂ) * (S.wU u : ℂ) =
            ((L.modulus * S.wZ z : ℝ) : ℂ) := by
          have := S.wU_pos u
          have := S.wZ_pos z
          rw [sqrt_mul_sqrt_div (by positivity), ← Complex.ofReal_mul,
            div_mul_cancel₀ _ (S.wU_pos u).ne']
        rw [← hw]
        ring
      · have hz : ∀ x'', V.cell (Sum.inl x'') (Sum.inr y) (Sum.inr z) (Sum.inl u) = 0 := fun _ =>
          if_neg fun hs => hc (by simp [show S.bottom z u = true from hs.2.1,
            show S.right y u = true from hs.2.2.2])
        have hv : S.values V x u z y = 0 := if_neg fun hs => hc (by
          obtain ⟨-, hb, hr, -⟩ := hs
          simp [show S.bottom z u = true from hb, show S.right y u = true from hr])
        rw [hv, hz, zero_mul, mul_zero, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl fun u _ => hu u, ← Finset.mul_sum, h]
    simp only [eq_comm (a := x')]
    split_ifs with hx
    · subst hx
      have := S.wX_pos x
      have := S.wY_pos y
      rw [mul_one]
      simp only [K, GradedShape.foldRatio, Sum.elim_inl, Sum.elim_inr]
      rw [sqrt_mul_sqrt_div (by positivity), ← Complex.ofReal_div]
      congr 1
      field_simp
    · rw [mul_zero]
  · have h := V.sum_conj_cell_mul (b := .inr y) (c := .inr z) (d := .inl u) (d' := .inl u')
      h₁ h₃ h₂ h₄
    have h0 : ∀ y', V.cell (Sum.inr y') (Sum.inr y) (Sum.inr z) (Sum.inl u') = 0 := fun y' =>
      if_neg fun hs => Bool.false_ne_true hs.1
    rw [Fintype.sum_sum_type] at h
    simp only [h0, mul_zero, Finset.sum_const_zero, add_zero, Sum.inl.injEq] at h
    set K : ℂ := ((S.wY y / L.modulus : ℝ) : ℂ) *
      S.bottomShape.foldRatio L.modulus (.inr z) (.inl u) *
      S.bottomShape.foldRatio L.modulus (.inr z) (.inl u')
    have hd := L.modulus_pos
    have hx : ∀ x, (S.wX x : ℂ) * (S.values V x u z y * conj (S.values V x u' z y)) =
        K * (conj (V.cell (Sum.inl x) (Sum.inr y) (Sum.inr z) (Sum.inl u)) *
          V.cell (Sum.inl x) (Sum.inr y) (Sum.inr z) (Sum.inl u')) := by
      intro x
      by_cases hc : (S.left x z && S.top x y) = true
      · obtain ⟨hl, ht⟩ := Bool.and_eq_true_iff.1 hc
        rw [S.values_eq V (by simp [Square.IsCell, h₁, h₂, hl, ht]),
          S.values_eq V (by simp [Square.IsCell, h₃, h₄, hl, ht])]
        simp only [map_mul, map_div₀, Complex.conj_conj, GradedShape.foldRatio, Complex.conj_ofReal,
          K, Sum.elim_inl, Sum.elim_inr]
        have hwx := S.wX_pos x
        have hwy := S.wY_pos y
        have hw : (S.wX x : ℂ) / (((√(L.modulus * S.wX x / S.wY y) : ℝ) : ℂ) *
            ((√(L.modulus * S.wX x / S.wY y) : ℝ) : ℂ)) = ((S.wY y / L.modulus : ℝ) : ℂ) := by
          rw [sqrt_mul_sqrt_div (by positivity), ← Complex.ofReal_div]
          congr 1
          field_simp
        rw [← hw]
        ring
      · have hz : ∀ u'', V.cell (Sum.inl x) (Sum.inr y) (Sum.inr z) (Sum.inl u'') = 0 := fun _ =>
          if_neg fun hs => hc (by simp [show S.top x y = true from hs.1,
            show S.left x z = true from hs.2.2.1])
        have hv : S.values V x u z y = 0 := if_neg fun hs => hc (by
          obtain ⟨ht, -, -, hl⟩ := hs
          simp [show S.top x y = true from ht, show S.left x z = true from hl])
        rw [hv, hz, hz, map_zero, zero_mul, mul_zero, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl fun x _ => hx x, ← Finset.mul_sum, h]
    split_ifs with hu
    · subst hu
      have := S.wU_pos u
      have := S.wZ_pos z
      rw [mul_one]
      simp only [K, GradedShape.foldRatio, Sum.elim_inl, Sum.elim_inr]
      rw [mul_assoc, sqrt_mul_sqrt_div (by positivity), ← Complex.ofReal_mul]
      congr 1
      field_simp
    · rw [mul_zero]

/-- Permutations of the four sets of vertices that keep the whole structure. -/
structure Symmetry where
  /-- The permutation of `X`. -/
  σX : X ≃ X
  /-- The permutation of `Y`. -/
  σY : Y ≃ Y
  /-- The permutation of `Z`. -/
  σZ : Z ≃ Z
  /-- The permutation of `U`. -/
  σU : U ≃ U
  top_eq : ∀ x y, S.top (σX x) (σY y) = S.top x y
  left_eq : ∀ x z, S.left (σX x) (σZ z) = S.left x z
  right_eq : ∀ y u, S.right (σY y) (σU u) = S.right y u
  bottom_eq : ∀ z u, S.bottom (σZ z) (σU u) = S.bottom z u
  dX_eq : ∀ x, S.dX (σX x) = S.dX x
  dY_eq : ∀ y, S.dY (σY y) = S.dY y
  dZ_eq : ∀ z, S.dZ (σZ z) = S.dZ z
  dU_eq : ∀ u, S.dU (σU u) = S.dU u
  wX_eq : ∀ x, S.wX (σX x) = S.wX x
  wY_eq : ∀ y, S.wY (σY y) = S.wY y
  wZ_eq : ∀ z, S.wZ (σZ z) = S.wZ z
  wU_eq : ∀ u, S.wU (σU u) = S.wU u
  x₀_eq : σX S.x₀ = S.x₀
  u₀_eq : σU S.u₀ = S.u₀

/-- The identity is a symmetry. -/
def Symmetry.refl : S.Symmetry where
  σX := Equiv.refl X
  σY := Equiv.refl Y
  σZ := Equiv.refl Z
  σU := Equiv.refl U
  top_eq _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  bottom_eq _ _ := rfl
  dX_eq _ := rfl
  dY_eq _ := rfl
  dZ_eq _ := rfl
  dU_eq _ := rfl
  wX_eq _ := rfl
  wY_eq _ := rfl
  wZ_eq _ := rfl
  wU_eq _ := rfl
  x₀_eq := rfl
  u₀_eq := rfl

variable {S}

/-- The values after a permutation of the vertices. -/
def Symmetry.comp (σ : S.Symmetry) (W : Cells X Y Z U) : Cells X Y Z U :=
  fun x u z y => W (σ.σX x) (σ.σU u) (σ.σZ z) (σ.σY y)

/-- The symmetry of the row `0`. -/
def Symmetry.topSymm (σ : S.Symmetry) : S.topShape.Symmetry where
  perm := Equiv.sumCongr σ.σX σ.σY
  adj_iff a b := by rcases a with a | a <;> rcases b with b | b <;> simp [crossRel, σ.top_eq]
  depth_eq a := by rcases a with a | a <;> simp [σ.dX_eq, σ.dY_eq]
  weight_eq a := by rcases a with a | a <;> simp [σ.wX_eq, σ.wY_eq]
  base_eq := by simp [σ.x₀_eq]

/-- The symmetry of the row `1`. -/
def Symmetry.bottomSymm (σ : S.Symmetry) : S.bottomShape.Symmetry where
  perm := Equiv.sumCongr σ.σU σ.σZ
  adj_iff a b := by rcases a with a | a <;> rcases b with b | b <;> simp [crossRel, σ.bottom_eq]
  depth_eq a := by rcases a with a | a <;> simp [σ.dU_eq, σ.dZ_eq]
  weight_eq a := by rcases a with a | a <;> simp [σ.wU_eq, σ.wZ_eq]
  base_eq := by simp [σ.u₀_eq]

/-- A symmetry keeps the vertical edges. -/
theorem Symmetry.vadj_iff (σ : S.Symmetry) (a : X ⊕ Y) (c : U ⊕ Z) :
    S.sideShape.vadj (σ.topSymm.perm a) (σ.bottomSymm.perm c) ↔ S.sideShape.vadj a c := by
  rcases a with a | a <;> rcases c with c | c <;>
    simp [Symmetry.topSymm, Symmetry.bottomSymm, crossRel, σ.left_eq, σ.right_eq]

/-- The phases of the edges of the row `0` given by a gauge. -/
def topPhase (g : Edge X Y Z U → Circle) : X ⊕ Y → X ⊕ Y → Circle
  | .inl x, .inr y => g (.inl (.inl (x, y)))
  | .inr y, .inl x => (g (.inl (.inl (x, y))))⁻¹
  | _, _ => 1

/-- The phases of the edges of the row `1` given by a gauge. -/
def bottomPhase (g : Edge X Y Z U → Circle) : U ⊕ Z → U ⊕ Z → Circle
  | .inl u, .inr z => g (.inl (.inr (z, u)))
  | .inr z, .inl u => (g (.inl (.inr (z, u))))⁻¹
  | _, _ => 1

/-- The phases of the vertical edges given by a gauge and an overall phase. -/
def sidePhase (g : Edge X Y Z U → Circle) (w : Circle) : X ⊕ Y → U ⊕ Z → Circle
  | .inl x, .inr z => w * g (.inr (.inl (x, z)))
  | .inr y, .inl u => w * (g (.inr (.inr (y, u))))⁻¹
  | _, _ => 1

variable {𝔅 : Type*} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L' : LambdaLattice 𝔅} {F' : RowFrame L' 0 S.topShape} {E' : RowFrame L' 1 S.bottomShape}

/-- Values equal on the cells determine the cells of all squares. -/
theorem cell_eq_of_values_eq (hd : L.modulus = L'.modulus) (V : VertFrame F E S.sideShape)
    (V' : VertFrame F' E' S.sideShape) (h : S.values V = S.values V') (a b : X ⊕ Y)
    (c d : U ⊕ Z) : V.cell a b c d = V'.cell a b c d := by
  have hv : ∀ x u z y, V.cell (Sum.inr y) (Sum.inl x) (Sum.inl u) (Sum.inr z) =
      V'.cell (Sum.inr y) (Sum.inl x) (Sum.inl u) (Sum.inr z) :=
    fun x u z y => congrFun (congrFun (congrFun (congrFun h x) u) z) y
  by_cases hs : S.sideShape.IsSquare a b c d
  · obtain ⟨hab, hcd, hac, hbd⟩ := id hs
    rcases a with x | y <;> rcases b with x' | y' <;> rcases c with u | z <;>
      rcases d with u' | z' <;>
      first
        | exact (Bool.false_ne_true hab).elim
        | exact (Bool.false_ne_true hcd).elim
        | exact (Bool.false_ne_true hac).elim
        | exact hv _ _ _ _
        | (rw [V.cell_flip hs.flip, V'.cell_flip hs.flip, hv, hd])
  · rw [VertFrame.cell, VertFrame.cell, if_neg hs, if_neg hs]

/-- **Values equal up to gauge and a symmetry give isomorphic λ-lattices**, when the base of the
row `1` has one vertical edge. -/
theorem isomorphic_of_gaugeEq (hd : L.modulus = L'.modulus)
    (hone : ∀ y y', S.right y S.u₀ → S.right y' S.u₀ → y = y') (V : VertFrame F E S.sideShape)
    (V' : VertFrame F' E' S.sideShape) (σ : S.Symmetry)
    (h : GaugeEq (σ.comp (S.values V)) (S.values V')) : L.Isomorphic L' := by
  obtain ⟨g, hg⟩ := h
  set V₁ := V.relabel σ.topSymm σ.bottomSymm σ.vadj_iff
  have hθ : ∀ a b, topPhase g b a = (topPhase g a b)⁻¹ := by
    rintro (a | a) (b | b) <;> simp [topPhase]
  have hφ : ∀ a b, bottomPhase g b a = (bottomPhase g a b)⁻¹ := by
    rintro (a | a) (b | b) <;> simp [bottomPhase]
  obtain ⟨w, hw⟩ : ∃ w : Circle, ∀ a : X ⊕ Y, S.sideShape.vadj a (Sum.inl S.u₀) →
      ∃ t : ℂ, (V₁.twist (topPhase g) hθ (bottomPhase g) hφ (sidePhase g w)).vert a
          (Sum.inl S.u₀) 0 =
          t • ((F.relabel σ.topSymm).twist (topPhase g) hθ).hop (Sum.inl S.x₀) a 0 ∧
        V'.vert a (Sum.inl S.u₀) 0 = t • F'.hop (Sum.inl S.x₀) a 0 := by
    by_cases hex : ∃ y, S.right y S.u₀ = true
    · obtain ⟨y, hy⟩ := hex
      obtain ⟨-, t, ht⟩ := V₁.exists_vert_base_eq (a := Sum.inr y) hy
      obtain ⟨-, t', ht'⟩ := V'.exists_vert_base_eq (a := Sum.inr y) hy
      refine ⟨t' * g (.inl (.inl (S.x₀, y))) * g (.inr (.inr (y, S.u₀))) * t⁻¹, ?_⟩
      rintro (a | a) ha
      · exact (Bool.false_ne_true ha).elim
      · obtain rfl := hone a y ha hy
        refine ⟨(t' : ℂ), ?_, ht'⟩
        simp only [VertFrame.twist, RowFrame.twist, sidePhase, topPhase]
        rw [ht, smul_smul, smul_smul, ← Circle.coe_mul, ← Circle.coe_mul]
        congr 2
        simp only [mul_assoc, mul_comm, mul_left_comm, mul_inv_cancel, one_mul]
        rw [mul_left_comm t, mul_inv_cancel_left]
    · refine ⟨1, ?_⟩
      rintro (a | a) ha
      · exact (Bool.false_ne_true ha).elim
      · exact absurd ⟨a, ha⟩ hex
  refine isomorphic_of_cell_eq hd (V₁.twist (topPhase g) hθ (bottomPhase g) hφ (sidePhase g w)) V'
    (cell_eq_of_values_eq hd _ _ ?_) fun a ha => ⟨(V'.exists_vert_base_eq ha).1, hw a ha⟩
  rw [← hg]
  funext x u z y
  simp only [values, act, phase, Symmetry.comp, VertFrame.cell_twist, V₁, VertFrame.cell_relabel,
    topPhase, bottomPhase, sidePhase]
  simp only [Symmetry.topSymm, Symmetry.bottomSymm, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  congr 2
  rw [mul_inv_rev, inv_inv, inv_inv]
  simp only [mul_comm, mul_left_comm, mul_assoc, mul_inv_cancel_left]
  rfl

end GradedSquare

end SmallIndexSubfactors

end
