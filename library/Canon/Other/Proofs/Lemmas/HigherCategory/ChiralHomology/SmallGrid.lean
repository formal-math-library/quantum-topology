import Canon.Other.Proofs.HigherCategory.FactorizationHomology.BordismPieces
import Canon.Other.Proofs.HigherCategory.Bordism.Point

/-!
# Small grids over the point

Small grids of discs, placed so near the origin that every coordinate can be moved independently,
nest coordinate by coordinate. They map both to grids of discs and to cut boxes of the point, a
disc of radius `r` around `c` going to the box of radius `r / 2` around `(1 + c) / 2`.

## Main definitions

* `Canon.SmallGrid`, with `Canon.SmallGrid.toBase`, `Canon.SmallGrid.toGrid` and
  `Canon.SmallGrid.toCutBoxes`
-/

open CategoryTheory Opposite Set

namespace Canon

open Bordism

/-- A grid of discs of radius `(n + 1) * side` near the origin. -/
structure SmallGrid (n : ℕ) where
  /-- The multi-simplex whose tuples of edges index the discs. -/
  index : MultiSimplex n
  /-- The coordinates of the centres along each axis. -/
  coord : ∀ i, Fin (index i).len → ℝ
  /-- The radius divided by `n + 1`. -/
  side : ℝ
  side_pos : 0 < side
  spaced : ∀ i (e e' : Fin (index i).len), e < e' → coord i e + 2 * ((n + 1) * side) ≤ coord i e'
  small : ∀ i e, |coord i e| + (n + 1) * side ≤ 1 / (n + 1)
  side_le : (n + 1) * side ≤ 1 / (n + 1 : ℝ)

namespace SmallGrid

variable {n : ℕ}

/-- A map of small grids is a map of multi-simplices carrying each coordinate interval of half
length `side` which has a target into that interval. -/
def Nests (X Y : SmallGrid n) (θ : Y.index ⟶ X.index) : Prop :=
  X.side ≤ Y.side ∧ ∀ i (e : Fin (X.index i).len) (γ : Fin (Y.index i).len),
    SegalGamma.Covers (θ i) γ e → |X.coord i e - Y.coord i γ| + X.side ≤ Y.side

theorem nests_id (X : SmallGrid n) : Nests X X (𝟙 X.index) := by
  refine ⟨le_rfl, fun i e γ h ↦ ?_⟩
  obtain rfl : γ = e := h.unique ⟨le_rfl, Nat.lt_succ_self _⟩
  simp

theorem Nests.comp {X Y Z : SmallGrid n} {θ : Y.index ⟶ X.index} {φ : Z.index ⟶ Y.index}
    (h : Nests X Y θ) (h' : Nests Y Z φ) : Nests X Z (φ ≫ θ) := by
  refine ⟨h.1.trans h'.1, fun i e δ hδ ↦ ?_⟩
  obtain ⟨γ, h₁, h₂, hγ⟩ := SegalGamma.exists_covers_of_between (θ i) e _
    ((φ i).toOrderHom δ.castSucc) ((φ i).toOrderHom δ.succ)
    (Nat.add_sub_cancel' ((φ i).toOrderHom.monotone (Fin.castSucc_le_succ δ))).symm hδ.1 hδ.2
  have hδγ : SegalGamma.Covers (φ i) δ γ :=
    ⟨by simpa [Fin.le_def] using h₁, by simpa [Fin.le_def, Nat.succ_le_iff] using h₂⟩
  linarith [h.2 i e γ hγ, h'.2 i γ δ hδγ,
    abs_sub_le (X.coord i e) (Y.coord i γ) (Z.coord i δ)]

instance : Category (SmallGrid n) where
  Hom X Y := {θ : Y.index ⟶ X.index // Nests X Y θ}
  id X := ⟨𝟙 _, nests_id X⟩
  comp f g := ⟨g.1 ≫ f.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.comp_id f.1)
  comp_id f := Subtype.ext (Category.id_comp f.1)
  assoc f g h := Subtype.ext (Category.assoc h.1 g.1 f.1).symm

/-- The multi-simplex of a small grid, functorially. -/
def toBase (n : ℕ) : SmallGrid n ⥤ (MultiSimplex n)ᵒᵖ where
  obj X := op X.index
  map f := f.1.op

theorem radius_pos (X : SmallGrid n) : (0 : ℝ) < (n + 1) * X.side :=
  mul_pos (by positivity) X.side_pos

theorem norm_le_sum {x : EuclideanSpace ℝ (Fin n)} : ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg _, ?_⟩
  exact (Finset.sum_le_sum fun i _ ↦ (le_of_eq (by rw [Real.norm_eq_abs]))).trans
    (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (x i))

theorem inside (X : SmallGrid n) (e : ∀ i, Fin (X.index i).len) :
    ‖(WithLp.toLp 2 fun i ↦ X.coord i (e i) : EuclideanSpace ℝ (Fin n))‖ + (n + 1) *
        X.side ≤ 1 := by
  have h₁ : ‖(WithLp.toLp 2 fun i ↦ X.coord i (e i) : EuclideanSpace ℝ (Fin n))‖ ≤
      (n : ℝ) * (1 / (n + 1) - (n + 1) * X.side) := by
    refine le_trans (norm_le_sum.trans (Finset.sum_le_sum
      (g := fun _ ↦ 1 / (n + 1 : ℝ) - (n + 1) * X.side) fun i _ ↦ ?_)) ?_
    · change |X.coord i (e i)| ≤ _
      linarith [X.small i (e i)]
    · simp [mul_sub]
  have h₂ : (n : ℝ) * (1 / (n + 1)) + 1 / (n + 1) = 1 := by field_simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := X.side_le
    norm_num at this h₁ ⊢
    simp [Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ 0, this]
  · have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    nlinarith [X.radius_pos, X.side_le, mul_le_mul_of_nonneg_right hn' X.radius_pos.le]

/-- A small grid as a grid of discs. -/
def toGridDiscs (X : SmallGrid n) : GridDiscs n where
  index := X.index
  coord := X.coord
  radius := (n + 1) * X.side
  radius_pos := X.radius_pos
  spaced := X.spaced
  inside := X.inside

theorem nests_toGridDiscs {X Y : SmallGrid n} {θ : Y.index ⟶ X.index} (h : Nests X Y θ) :
    GridDiscs.Nests X.toGridDiscs Y.toGridDiscs θ := fun β γ hβ ↦ by
  have hc := (SegalGamma.ofSimplicesHom_eq_some_iff θ β γ).1 hβ
  have hd : dist (X.toGridDiscs.centre β) (Y.toGridDiscs.centre γ) ≤
      (n : ℝ) * (Y.side - X.side) := by
    rw [dist_eq_norm]
    refine le_trans (norm_le_sum.trans (Finset.sum_le_sum
      (g := fun _ ↦ Y.side - X.side) fun i _ ↦ ?_)) (by simp [mul_sub])
    change |X.coord i _ - Y.coord i _| ≤ _
    have hi : |X.coord i (finPiFinEquiv.symm β i) - Y.coord i (finPiFinEquiv.symm γ i)| + X.side ≤
        Y.side := h.2 i _ _ (hc i)
    linarith
  have hs : X.side ≤ Y.side := h.1
  show _ + (n + 1) * X.side ≤ (n + 1) * Y.side
  nlinarith

/-- Small grids as grids of discs, functorially. -/
def toGrid (n : ℕ) : SmallGrid n ⥤ GridDiscs n where
  obj := toGridDiscs
  map f := ⟨f.1, nests_toGridDiscs f.2⟩

/-- The cut boxes of the point over a small grid. -/
noncomputable def toBoxes (X : SmallGrid n) :
    CutBoxes (MultiSimplex.zero n) (unitGrid (fun i ↦ (MultiSimplex.zero n i).len) 0) where
  index := X.index
  over := MultiSimplex.toZero X.index
  left i e := (1 + X.coord i e - (n + 1) * X.side) / 2
  right i e := (1 + X.coord i e + (n + 1) * X.side) / 2
  left_lt_right i e := by linarith [X.radius_pos]
  left_mem i e := by
    have h₂ : 1 / (n + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    have := abs_le.1 (show |X.coord i e| ≤ 1 - (n + 1) * X.side by linarith [X.small i e])
    show (0 : ℝ) ≤ _ ∧ _ < (1 : ℝ)
    constructor <;> linarith [X.radius_pos]
  right_mem i e := by
    have h₂ : 1 / (n + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    have := abs_le.1 (show |X.coord i e| ≤ 1 - (n + 1) * X.side by linarith [X.small i e])
    show (0 : ℝ) < _ ∧ _ ≤ (1 : ℝ)
    constructor <;> linarith [X.radius_pos]
  ordered i e e' h := by linarith [X.spaced i e e' h]

theorem nests_toBoxes {X Y : SmallGrid n} {θ : Y.index ⟶ X.index} (h : Nests X Y θ) :
    CutBoxes.Nests X.toBoxes Y.toBoxes θ := by
  refine ⟨funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)), fun i e γ hc ↦ ?_⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd := h.2 i e γ hc
  have hs : X.side ≤ Y.side := h.1
  have h' := abs_le.1 (show |X.coord i e - Y.coord i γ| ≤
    (n + 1) * Y.side - (n + 1) * X.side by nlinarith)
  show (1 + Y.coord i γ - (n + 1) * Y.side) / 2 ≤ (1 + X.coord i e - (n + 1) * X.side) / 2 ∧
    (1 + X.coord i e + (n + 1) * X.side) / 2 ≤ (1 + Y.coord i γ + (n + 1) * Y.side) / 2
  constructor <;> linarith [h'.1, h'.2]

/-- Small grids as cut boxes of the point, functorially. -/
noncomputable def toCutBoxes (n : ℕ) : SmallGrid n ⥤
    CutBoxes (MultiSimplex.zero n) (unitGrid (fun i ↦ (MultiSimplex.zero n i).len) 0) where
  obj := toBoxes
  map f := ⟨f.1, nests_toBoxes f.2⟩

end SmallGrid

end Canon
