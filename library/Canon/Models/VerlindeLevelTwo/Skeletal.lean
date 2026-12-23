import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Simple
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination

noncomputable section

open CategoryTheory MonoidalCategory

namespace VerlindeLevelTwo.Skeletal

/-- The data of a multiplicity-free `F`-table on labels `Fin (n + 1)`. -/
structure FData (n : ℕ) where
  /-- `c` occurs in `a ⊗ b`. -/
  adm : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Bool
  /-- `F^{abc}_d[e, f]`, from the channel `e ⊂ a ⊗ b` to the channel `f ⊂ b ⊗ c`. -/
  F : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ

variable {n : ℕ}

/-- The pentagon equation of the `F`-symbols. -/
def FPent (D : FData n) : Prop :=
  ∀ a b c d t p q r s : Fin (n + 1),
    ∑ g, D.F a b c q p g * (D.F a g d t q s * D.F b c d s g r) = D.F p c d t q r * D.F a b r t p s

/-- Row orthogonality: `F Fᵀ = 1` on admissible blocks. -/
def FOrthRow (D : FData n) : Prop :=
  ∀ a b c d e e' : Fin (n + 1), ∑ f, D.F a b c d e f * D.F a b c d e' f =
    if e = e' ∧ D.adm a b e = true ∧ D.adm e c d = true then 1 else 0

/-- Column orthogonality: `Fᵀ F = 1` on admissible blocks. -/
def FOrthCol (D : FData n) : Prop :=
  ∀ a b c d f f' : Fin (n + 1), ∑ e, D.F a b c d e f * D.F a b c d e f' =
    if f = f' ∧ D.adm b c f = true ∧ D.adm a f d = true then 1 else 0

/-- Support: `F` vanishes off admissible labellings. -/
def FSupp (D : FData n) : Prop :=
  ∀ a b c d e f : Fin (n + 1), D.F a b c d e f ≠ 0 →
    D.adm a b e = true ∧ D.adm e c d = true ∧ D.adm b c f = true ∧ D.adm a f d = true

/-- Unit normalisation: `F^{a0c}_d[e, f] = δ_{ea} δ_{fc}` on admissible labels. -/
def FUnit (D : FData n) : Prop :=
  ∀ a c d e f : Fin (n + 1), D.F a 0 c d e f = if e = a ∧ f = c ∧ D.adm a c d = true then 1 else 0

/-- The label `0` is a unit for admissibility. -/
def FAdmUnit (D : FData n) : Prop :=
  ∀ a c : Fin (n + 1), D.adm 0 a c = decide (a = c) ∧ D.adm a 0 c = decide (a = c)

/-- A multiplicity-free `F`-table with its laws: what the skeletal monoidal category needs. -/
structure MonoidalTable (n : ℕ) extends FData n where
  /-- The pentagon. -/
  pent : FPent toFData
  /-- Row orthogonality. -/
  orthRow : FOrthRow toFData
  /-- Column orthogonality. -/
  orthCol : FOrthCol toFData
  /-- Support. -/
  supp : FSupp toFData
  /-- Unit normalisation. -/
  unit : FUnit toFData
  /-- Unit of admissibility. -/
  admUnit : FAdmUnit toFData

variable {T : MonoidalTable n}

/-- A nonzero `F`-symbol sits on an admissible labelling. -/
theorem F_supp {a b c d e f : Fin (n + 1)} (h : T.F a b c d e f ≠ 0) :
    T.adm a b e = true ∧ T.adm e c d = true ∧ T.adm b c f = true ∧ T.adm a f d = true :=
  T.supp a b c d e f h

/-- `F` vanishes when `e ⊄ a ⊗ b`. -/
theorem F_z1 {a b c d e f : Fin (n + 1)} (h : T.adm a b e = false) : T.F a b c d e f = 0 :=
  by_contra fun h' => by simp [(F_supp h').1] at h
/-- `F` vanishes when `d ⊄ e ⊗ c`. -/
theorem F_z2 {a b c d e f : Fin (n + 1)} (h : T.adm e c d = false) : T.F a b c d e f = 0 :=
  by_contra fun h' => by simp [(F_supp h').2.1] at h
/-- `F` vanishes when `f ⊄ b ⊗ c`. -/
theorem F_z3 {a b c d e f : Fin (n + 1)} (h : T.adm b c f = false) : T.F a b c d e f = 0 :=
  by_contra fun h' => by simp [(F_supp h').2.2.1] at h
/-- `F` vanishes when `d ⊄ a ⊗ f`. -/
theorem F_z4 {a b c d e f : Fin (n + 1)} (h : T.adm a f d = false) : T.F a b c d e f = 0 :=
  by_contra fun h' => by simp [(F_supp h').2.2.2] at h

/-- Unit normalisation of `F`, read off the table's `unit` field. -/
theorem F_unit (a c d e f : Fin (n + 1)) :
    T.F a 0 c d e f = if e = a ∧ f = c ∧ T.adm a c d = true then 1 else 0 := T.unit a c d e f

/-- `0 ⊗ a ∋ c` iff `a = c`. -/
theorem adm_one_left (a c : Fin (n + 1)) : T.adm 0 a c = decide (a = c) := (T.admUnit a c).1
/-- `a ⊗ 0 ∋ c` iff `a = c`. -/
theorem adm_one_right (a c : Fin (n + 1)) : T.adm a 0 c = decide (a = c) := (T.admUnit a c).2

/-- An object: a finite basis whose vectors carry a charge and a flag ⸤genuine⸥. -/
structure Obj (T : MonoidalTable n) : Type 1 where
  /-- The basis. -/
  B : Type
  [fin : Fintype B]
  [dec : DecidableEq B]
  /-- The charge of each basis vector. -/
  ch : B → Fin (n + 1)
  /-- Whether a basis vector is genuine. -/
  ok : B → Bool

attribute [instance] Obj.fin Obj.dec

/-- A matrix is charge-preserving and supported on genuine vectors. -/
def MSupp {X Y : Obj T} (M : Matrix X.B Y.B ℂ) : Prop :=
  ∀ x y, M x y ≠ 0 → X.ok x = true ∧ Y.ok y = true ∧ X.ch x = Y.ch y

/-- The morphisms `X ⟶ Y`. -/
def homSub (X Y : Obj T) : Submodule ℂ (Matrix X.B Y.B ℂ) where
  carrier := {M | MSupp M}
  add_mem' {M N} hM hN x y h := by
    by_cases h1 : M x y = 0
    · exact hN x y fun h2 => h (by simp [h1, h2])
    · exact hM x y h1
  zero_mem' _ _ h := absurd rfl h
  smul_mem' c M hM x y h := hM x y fun h0 => h (by simp [h0])

/-- The projector onto the genuine vectors. -/
def idM (X : Obj T) : Matrix X.B X.B ℂ := Matrix.diagonal fun x => if X.ok x then 1 else 0

/-- Entries of the identity projector. -/
theorem idM_apply (X : Obj T) (x x' : X.B) :
    idM X x x' = if x = x' ∧ X.ok x = true then 1 else 0 := by
  rw [idM, Matrix.diagonal_apply]
  by_cases h : x = x' <;> simp [h]

/-- The identity projector is supported. -/
theorem idM_supp (X : Obj T) : MSupp (idM X) := fun x y h => by
  rw [idM_apply] at h
  split_ifs at h with hc
  · obtain ⟨rfl, h1⟩ := hc
    exact ⟨h1, h1, rfl⟩
  · exact absurd rfl h

/-- Products of supported matrices are supported. -/
theorem mul_supp {X Y Z : Obj T} {M : Matrix X.B Y.B ℂ} {N : Matrix Y.B Z.B ℂ} (hM : MSupp M)
    (hN : MSupp N) : MSupp (M * N) := fun x z h => by
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1, -, h3⟩ := hM x y (left_ne_zero_of_mul hy)
  obtain ⟨-, h5, h6⟩ := hN y z (right_ne_zero_of_mul hy)
  exact ⟨h1, h5, h3.trans h6⟩

/-- The identity projector is a left unit on supported matrices. -/
theorem idM_mul {X Y : Obj T} {M : Matrix X.B Y.B ℂ} (hM : MSupp M) : idM X * M = M := by
  ext x y
  rw [idM, Matrix.diagonal_mul]
  by_cases h : M x y = 0
  · rw [h, mul_zero]
  · rw [(hM x y h).1, if_pos rfl, one_mul]

/-- The identity projector is a right unit on supported matrices. -/
theorem mul_idM {X Y : Obj T} {M : Matrix X.B Y.B ℂ} (hM : MSupp M) : M * idM Y = M := by
  ext x y
  rw [idM, Matrix.mul_diagonal]
  by_cases h : M x y = 0
  · rw [h, zero_mul]
  · rw [(hM x y h).2.1, if_pos rfl, mul_one]

/-- The morphisms, lifted to `Type 1` (so that `Obj T : Type 1` carries `Category.{1}`, the
universe of `VerlindeCategory.{1}`; the lift is `ULift`, no choice). -/
abbrev HomM (X Y : Obj T) : Type 1 := ULift.{1} (homSub X Y)

/-- The matrix of a morphism. -/
def HomM.m {X Y : Obj T} (f : HomM X Y) : Matrix X.B Y.B ℂ := f.down.1

/-- The matrix of a morphism is supported. -/
theorem HomM.supp {X Y : Obj T} (f : HomM X Y) : MSupp (HomM.m f) := f.down.2

/-- The morphism of a supported matrix. -/
def mkH {X Y : Obj T} (M : Matrix X.B Y.B ℂ) (h : MSupp M) : HomM X Y := ⟨⟨M, h⟩⟩

/-- The matrix of `mkH M h` is `M`. -/
@[simp] theorem HomM.m_mkH {X Y : Obj T} (M : Matrix X.B Y.B ℂ) (h : MSupp M) :
    HomM.m (mkH M h) = M := rfl

/-- Entries of the matrix of `mkH M h`. -/
@[simp] theorem HomM.m_mkH_apply {X Y : Obj T} (M : Matrix X.B Y.B ℂ) (h : MSupp M) (x : X.B)
    (y : Y.B) : HomM.m (mkH M h) x y = M x y := rfl

/-- Morphisms with equal matrices are equal. -/
theorem HomM.ext' {X Y : Obj T} {f g : HomM X Y} (h : HomM.m f = HomM.m g) : f = g :=
  ULift.ext _ _ (Subtype.ext h)

/-- The category of charged matrices. -/
instance : Category.{1} (Obj T) where
  Hom X Y := HomM X Y
  id X := mkH (idM X) (idM_supp X)
  comp f g := mkH (HomM.m f * HomM.m g) (mul_supp (HomM.supp f) (HomM.supp g))
  id_comp f := HomM.ext' (idM_mul (HomM.supp f))
  comp_id f := HomM.ext' (mul_idM (HomM.supp f))
  assoc _ _ _ := HomM.ext' (Matrix.mul_assoc _ _ _)

/-- The matrix of a composite is the product. -/
theorem comp_val {X Y Z : Obj T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    HomM.m (f ≫ g) = HomM.m f * HomM.m g := rfl
/-- The matrix of the identity is the projector `idM`. -/
theorem id_val (X : Obj T) : HomM.m (𝟙 X : X ⟶ X) = idM X := rfl

/-- The category is preadditive. -/
instance : Preadditive (Obj T) where
  homGroup X Y := inferInstanceAs (AddCommGroup (ULift.{1} (homSub X Y)))
  add_comp _ _ _ f f' g := HomM.ext' (Matrix.add_mul (HomM.m f) (HomM.m f') (HomM.m g))
  comp_add _ _ _ f g g' := HomM.ext' (Matrix.mul_add (HomM.m f) (HomM.m g) (HomM.m g'))

/-- The category is `ℂ`-linear. -/
instance : Linear ℂ (Obj T) where
  homModule X Y := inferInstanceAs (Module ℂ (ULift.{1} (homSub X Y)))
  smul_comp _ _ _ r f g := HomM.ext' (Matrix.smul_mul r (HomM.m f) (HomM.m g))
  comp_smul _ _ _ f r g := HomM.ext' (Matrix.mul_smul (HomM.m f) r (HomM.m g))

variable (T) in
/-- The simple object of charge `a`: one genuine basis vector. -/
abbrev sObj (a : Fin (n + 1)) : Obj T := ⟨Unit, fun _ => a, fun _ => true⟩

/-- The tensor product of objects: basis `X.B × Y.B × labels`. -/
abbrev tObj (X Y : Obj T) : Obj T where
  B := X.B × Y.B × Fin (n + 1)
  ch p := p.2.2
  ok p := X.ok p.1 && Y.ok p.2.1 && T.adm (X.ch p.1) (Y.ch p.2.1) p.2.2

/-- The tensor product of matrices. -/
def tM {X X' Y Y' : Obj T} (M : Matrix X.B X'.B ℂ) (N : Matrix Y.B Y'.B ℂ) :
    Matrix (tObj X Y).B (tObj X' Y').B ℂ := fun p p' =>
  if p.2.2 = p'.2.2 ∧ T.adm (X.ch p.1) (Y.ch p.2.1) p.2.2 = true then M p.1 p'.1 * N p.2.1 p'.2.1
  else 0

/-- Entries of the tensor product of matrices. -/
theorem tM_apply {X X' Y Y' : Obj T} (M : Matrix X.B X'.B ℂ) (N : Matrix Y.B Y'.B ℂ) (x : X.B)
    (y : Y.B) (c : Fin (n + 1)) (x' : X'.B) (y' : Y'.B) (c' : Fin (n + 1)) :
    tM M N ((x, y, c) : (tObj X Y).B) ((x', y', c') : (tObj X' Y').B) =
      if c = c' ∧ T.adm (X.ch x) (Y.ch y) c = true then M x x' * N y y' else 0 := rfl

/-- Tensor products of supported matrices are supported. -/
theorem tM_supp {X X' Y Y' : Obj T} {M : Matrix X.B X'.B ℂ} {N : Matrix Y.B Y'.B ℂ}
    (hM : MSupp M) (hN : MSupp N) : MSupp (tM M N) := by
  rintro ⟨x, y, c⟩ ⟨x', y', c'⟩ h
  rw [tM_apply] at h
  split_ifs at h with hc
  · obtain ⟨h1, h2, h3⟩ := hM x x' (left_ne_zero_of_mul h)
    obtain ⟨h4, h5, h6⟩ := hN y y' (right_ne_zero_of_mul h)
    obtain ⟨rfl, h7⟩ := hc
    refine ⟨?_, ?_, rfl⟩
    · simp [h1, h4, h7]
    · simp [h2, h5, ← h3, ← h6, h7]
  · exact absurd rfl h

/-- The associator matrix: the `F`-move on the fusion channel. -/
def aM (X Y Z : Obj T) : Matrix (tObj (tObj X Y) Z).B (tObj X (tObj Y Z)).B ℂ := fun s t =>
  if s.1.1 = t.1 ∧ s.1.2.1 = t.2.1.1 ∧ s.2.1 = t.2.1.2.1 ∧ s.2.2 = t.2.2 ∧
      (X.ok s.1.1 && Y.ok s.1.2.1 && Z.ok s.2.1) = true then
    T.F (X.ch s.1.1) (Y.ch s.1.2.1) (Z.ch s.2.1) s.2.2 s.1.2.2 t.2.1.2.2
  else 0

/-- Entries of the associator matrix: `F` on matching basis vectors. -/
theorem aM_apply (X Y Z : Obj T) (x : X.B) (y : Y.B) (e : Fin (n + 1)) (z : Z.B)
    (d : Fin (n + 1)) (x' : X.B) (y' : Y.B) (z' : Z.B) (f d' : Fin (n + 1)) :
    aM X Y Z (((x, y, e), z, d) : (tObj (tObj X Y) Z).B)
        ((x', (y', z', f), d') : (tObj X (tObj Y Z)).B) =
      if x = x' ∧ y = y' ∧ z = z' ∧ d = d' ∧ (X.ok x && Y.ok y && Z.ok z) = true then
        T.F (X.ch x) (Y.ch y) (Z.ch z) d e f
      else 0 := rfl

/-- The associator matrix is supported. -/
theorem aM_supp (X Y Z : Obj T) : MSupp (aM X Y Z) := by
  rintro ⟨⟨x, y, e⟩, z, d⟩ ⟨x', ⟨y', z', f⟩, d'⟩ h
  rw [aM_apply] at h
  split_ifs at h with hc
  · obtain ⟨rfl, rfl, rfl, rfl, hok⟩ := hc
    obtain ⟨h1, h2, h3, h4⟩ := F_supp h
    simp only [Bool.and_eq_true] at hok
    refine ⟨?_, ?_, rfl⟩ <;> simp [hok, h1, h2, h3, h4]
  · exact absurd rfl h

/-- Transposes of supported matrices are supported. -/
theorem transpose_supp {X Y : Obj T} {M : Matrix X.B Y.B ℂ} (hM : MSupp M) :
    MSupp M.transpose := fun x y h => by
  obtain ⟨h1, h2, h3⟩ := hM y x h
  exact ⟨h2, h1, h3.symm⟩

variable (T) in
/-- The unit object. -/
abbrev uObj : Obj T := sObj T 0

/-- The left unitor matrix. -/
def lM (X : Obj T) : Matrix (tObj (uObj T) X).B X.B ℂ := fun p x =>
  if p.2.1 = x ∧ p.2.2 = X.ch x ∧ X.ok x = true then 1 else 0

/-- The right unitor matrix. -/
def rM (X : Obj T) : Matrix (tObj X (uObj T)).B X.B ℂ := fun p x =>
  if p.1 = x ∧ p.2.2 = X.ch x ∧ X.ok x = true then 1 else 0

/-- The left unitor matrix is supported. -/
theorem lM_supp (X : Obj T) : MSupp (lM X) := by
  rintro ⟨u, x, c⟩ x' h
  unfold lM at h
  split_ifs at h with hc
  · obtain ⟨h0, h2, h1⟩ := hc
    dsimp only at h0 h2 h1 ⊢
    subst h0
    exact ⟨by simp [h1, h2, adm_one_left], h1, h2⟩
  · exact absurd rfl h

/-- The right unitor matrix is supported. -/
theorem rM_supp (X : Obj T) : MSupp (rM X) := by
  rintro ⟨x, u, c⟩ x' h
  unfold rM at h
  split_ifs at h with hc
  · obtain ⟨h0, h2, h1⟩ := hc
    dsimp only at h0 h2 h1 ⊢
    subst h0
    exact ⟨by simp [h1, h2, adm_one_right], h1, h2⟩
  · exact absurd rfl h

section Actions

variable {X X' Y Y' Z : Obj T}

/-- A row of `tM M N` against a vector. -/
theorem sum_tM_row (M : Matrix X.B X'.B ℂ) (N : Matrix Y.B Y'.B ℂ) (x : X.B) (y : Y.B)
    (c : Fin (n + 1)) (v : (tObj X' Y').B → ℂ) :
    ∑ u, tM M N ((x, y, c) : (tObj X Y).B) u * v u =
      if T.adm (X.ch x) (Y.ch y) c = true then ∑ x', ∑ y', M x x' * N y y' * v (x', y', c)
      else 0 := by
  simp only [Fintype.sum_prod_type]
  split_ifs with h
  · refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [Fintype.sum_eq_single c]
    · rw [tM_apply, if_pos ⟨rfl, h⟩]
    · intro c' hc'
      rw [tM_apply, if_neg fun h' => hc' h'.1.symm, zero_mul]
  · refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ =>
      Finset.sum_eq_zero fun c' _ => ?_
    rw [tM_apply, if_neg fun h' => h h'.2, zero_mul]

/-- A row of the associator matrix against a vector: the sum over `f` of `F`. -/
theorem sum_aM_row (x : X.B) (y : Y.B) (e : Fin (n + 1)) (z : Z.B) (d : Fin (n + 1))
    (v : (tObj X (tObj Y Z)).B → ℂ) :
    ∑ u, aM X Y Z (((x, y, e), z, d) : (tObj (tObj X Y) Z).B) u * v u =
      if (X.ok x && Y.ok y && Z.ok z) = true then
        ∑ f, T.F (X.ch x) (Y.ch y) (Z.ch z) d e f * v (x, (y, z, f), d)
      else 0 := by
  simp only [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single x, Fintype.sum_eq_single y, Fintype.sum_eq_single z]
  · split_ifs with h
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [Fintype.sum_eq_single d]
      · rw [aM_apply, if_pos ⟨rfl, rfl, rfl, rfl, h⟩]
      · intro d' hd'
        rw [aM_apply, if_neg fun h' => hd' h'.2.2.2.1.symm, zero_mul]
    · refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun d' _ => ?_
      rw [aM_apply, if_neg fun h' => h h'.2.2.2.2, zero_mul]
  all_goals
    intro w hw
    refine Finset.sum_eq_zero fun _ _ => ?_
    try refine Finset.sum_eq_zero fun _ _ => ?_
    try refine Finset.sum_eq_zero fun _ _ => ?_
    try refine Finset.sum_eq_zero fun _ _ => ?_
    rw [aM_apply, if_neg (by tauto), zero_mul]

/-- A column of the associator matrix against a vector: the sum over `e` of `F`. -/
theorem sum_aM_col (x : X.B) (y : Y.B) (z : Z.B) (f d : Fin (n + 1))
    (v : (tObj (tObj X Y) Z).B → ℂ) :
    ∑ u, v u * aM X Y Z u ((x, (y, z, f), d) : (tObj X (tObj Y Z)).B) =
      if (X.ok x && Y.ok y && Z.ok z) = true then
        ∑ e, v ((x, y, e), z, d) * T.F (X.ch x) (Y.ch y) (Z.ch z) d e f
      else 0 := by
  simp only [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single x]
  · rw [Fintype.sum_eq_single y]
    · split_ifs with h
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [Fintype.sum_eq_single z]
        · rw [Fintype.sum_eq_single d]
          · rw [aM_apply, if_pos ⟨rfl, rfl, rfl, rfl, h⟩]
          · intro d' hd'
            rw [aM_apply, if_neg fun h' => hd' h'.2.2.2.1, mul_zero]
        · intro z' hz'
          refine Finset.sum_eq_zero fun _ _ => ?_
          rw [aM_apply, if_neg fun h' => hz' h'.2.2.1, mul_zero]
      · refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun z' _ =>
          Finset.sum_eq_zero fun d' _ => ?_
        rw [aM_apply, if_neg _, mul_zero]
        rintro ⟨-, -, rfl, -, h'⟩
        exact h h'
    · intro y' hy'
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => ?_
      rw [aM_apply, if_neg fun h' => hy' h'.2.1, mul_zero]
  · intro x' hx'
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    rw [aM_apply, if_neg fun h' => hx' h'.1, mul_zero]

end Actions

/-- `tM` of identities is the identity (functoriality). -/
theorem tM_idM (X Y : Obj T) : tM (idM X) (idM Y) = idM (tObj X Y) := by
  ext ⟨x, y, c⟩ ⟨x', y', c'⟩
  rw [tM_apply, idM_apply, idM_apply, idM_apply]
  by_cases hx : x = x'; swap; · simp [hx]
  subst hx
  by_cases hy : y = y'; swap; · simp [hy]
  subst hy
  by_cases hc : c = c'; swap; · simp [hc]
  subst hc
  rcases h1 : X.ok x <;> rcases h2 : Y.ok y <;> rcases h3 : T.adm (X.ch x) (Y.ch y) c <;>
    simp [h1, h2, h3]

/-- `tM` is multiplicative (functoriality). -/
theorem tM_mul {X X' X'' Y Y' Y'' : Obj T} {M : Matrix X.B X'.B ℂ} {N : Matrix Y.B Y'.B ℂ}
    {M' : Matrix X'.B X''.B ℂ} {N' : Matrix Y'.B Y''.B ℂ} (hM : MSupp M) (hN : MSupp N) :
    tM M N * tM M' N' = tM (M * M') (N * N') := by
  ext ⟨x, y, c⟩ ⟨x'', y'', c''⟩
  rw [Matrix.mul_apply, sum_tM_row, tM_apply]
  by_cases ha : T.adm (X.ch x) (Y.ch y) c = true
  · rw [if_pos ha]
    by_cases hc : c = c''
    · rw [if_pos ⟨hc, ha⟩, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
      rw [tM_apply]
      by_cases h1 : M x x' = 0
      · simp [h1]
      by_cases h2 : N y y' = 0
      · simp [h2]
      rw [← (hM x x' h1).2.2, ← (hN y y' h2).2.2, if_pos ⟨hc, ha⟩]
      ring
    · rw [if_neg fun h => hc h.1]
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
      rw [tM_apply, if_neg fun h => hc h.1, mul_zero]
  · rw [if_neg ha, if_neg fun h => ha h.2]

/-- `α ≫ α⁻¹ = 𝟙`, from row orthogonality. -/
theorem aM_mul_aMt (X Y Z : Obj T) : aM X Y Z * (aM X Y Z).transpose = idM _ := by
  ext ⟨⟨x, y, e⟩, z, d⟩ ⟨⟨x', y', e'⟩, z', d'⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_aM_row]
  by_cases h : x' = x ∧ y' = y ∧ z' = z ∧ d' = d
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    by_cases hok : (X.ok x' && Y.ok y' && Z.ok z') = true
    · rw [if_pos hok]
      rw [Finset.sum_congr rfl fun f _ => by rw [aM_apply, if_pos ⟨rfl, rfl, rfl, rfl, hok⟩],
        T.orthRow, idM_apply]
      simp only [Bool.and_eq_true] at hok
      simp [hok]
    · rw [if_neg hok, idM_apply, if_neg]
      simp only [Bool.and_eq_true] at hok ⊢
      tauto
  · conv_rhs => rw [idM_apply, if_neg (by simp only [Prod.mk.injEq]; tauto)]
    split_ifs
    · refine Finset.sum_eq_zero fun f _ => ?_
      rw [aM_apply, if_neg (by tauto), mul_zero]
    · rfl

/-- `α⁻¹ ≫ α = 𝟙`, from column orthogonality. -/
theorem aMt_mul_aM (X Y Z : Obj T) : (aM X Y Z).transpose * aM X Y Z = idM _ := by
  ext ⟨x, ⟨y, z, f⟩, d⟩ ⟨x', ⟨y', z', f'⟩, d'⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_aM_col]
  by_cases h : x' = x ∧ y' = y ∧ z' = z ∧ d' = d
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    by_cases hok : (X.ok x' && Y.ok y' && Z.ok z') = true
    · rw [if_pos hok]
      rw [Finset.sum_congr rfl fun e _ => by rw [aM_apply, if_pos ⟨rfl, rfl, rfl, rfl, hok⟩],
        T.orthCol, idM_apply]
      simp only [Bool.and_eq_true] at hok
      simp [hok]
    · rw [if_neg hok, idM_apply, if_neg]
      simp only [Bool.and_eq_true] at hok ⊢
      tauto
  · conv_rhs => rw [idM_apply, if_neg (by simp only [Prod.mk.injEq]; tauto)]
    split_ifs
    · refine Finset.sum_eq_zero fun e _ => ?_
      rw [aM_apply, if_neg (by tauto), zero_mul]
    · rfl

/-- `λ⁻¹ ≫ λ = 𝟙`. -/
theorem lMt_mul_lM (X : Obj T) : (lM X).transpose * lM X = idM X := by
  ext x x'
  rw [Matrix.mul_apply, Fintype.sum_eq_single (((), x, X.ch x) : (tObj (uObj T) X).B)]
  · simp only [Matrix.transpose_apply, lM, idM_apply]
    by_cases h : x = x'
    · subst h
      by_cases hok : X.ok x = true <;> simp [hok]
    · simp [h]
  · rintro ⟨u, y, c⟩ hp
    simp only [Matrix.transpose_apply, lM]
    rw [if_neg, zero_mul]
    rintro ⟨rfl, rfl, -⟩
    exact hp rfl

/-- `λ ≫ λ⁻¹ = 𝟙`. -/
theorem lM_mul_lMt (X : Obj T) : lM X * (lM X).transpose = idM _ := by
  ext ⟨u, x, c⟩ ⟨u', x', c'⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single x]
  · simp only [Matrix.transpose_apply, lM, idM_apply, Prod.mk.injEq, tObj, adm_one_left]
    by_cases h : x' = x
    · subst h
      by_cases hc : c = X.ch x'
      · subst hc
        by_cases hc' : c' = X.ch x'
        · subst hc'
          by_cases hok : X.ok x' = true <;> simp [hok]
        · simp [hc', Ne.symm hc']
      · simp [hc, Ne.symm hc]
    · simp [h, Ne.symm h]
  · intro y hy
    simp only [lM]
    rw [if_neg (fun h => hy h.1.symm), zero_mul]

/-- `ρ⁻¹ ≫ ρ = 𝟙`. -/
theorem rMt_mul_rM (X : Obj T) : (rM X).transpose * rM X = idM X := by
  ext x x'
  rw [Matrix.mul_apply, Fintype.sum_eq_single ((x, (), X.ch x) : (tObj X (uObj T)).B)]
  · simp only [Matrix.transpose_apply, rM, idM_apply]
    by_cases h : x = x'
    · subst h
      by_cases hok : X.ok x = true <;> simp [hok]
    · simp [h]
  · rintro ⟨y, u, c⟩ hp
    simp only [Matrix.transpose_apply, rM]
    rw [if_neg, zero_mul]
    rintro ⟨rfl, rfl, -⟩
    exact hp rfl

/-- `ρ ≫ ρ⁻¹ = 𝟙`. -/
theorem rM_mul_rMt (X : Obj T) : rM X * (rM X).transpose = idM _ := by
  ext ⟨x, u, c⟩ ⟨x', u', c'⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single x]
  · simp only [Matrix.transpose_apply, rM, idM_apply, Prod.mk.injEq, tObj, adm_one_right]
    by_cases h : x' = x
    · subst h
      by_cases hc : c = X.ch x'
      · subst hc
        by_cases hc' : c' = X.ch x'
        · subst hc'
          by_cases hok : X.ok x' = true <;> simp [hok]
        · simp [hc', Ne.symm hc']
      · simp [hc, Ne.symm hc]
    · simp [h, Ne.symm h]
  · intro y hy
    simp only [rM]
    rw [if_neg (fun h => hy h.1.symm), zero_mul]

/-- Naturality of the associator matrix, from the support of `F`. -/
theorem aM_nat {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Obj T} {f₁ : Matrix X₁.B Y₁.B ℂ} {f₂ : Matrix X₂.B Y₂.B ℂ}
    {f₃ : Matrix X₃.B Y₃.B ℂ} (h₁ : MSupp f₁) (h₂ : MSupp f₂) (h₃ : MSupp f₃) :
    tM (tM f₁ f₂) f₃ * aM Y₁ Y₂ Y₃ = aM X₁ X₂ X₃ * tM f₁ (tM f₂ f₃) := by
  ext ⟨⟨x, y, e⟩, z, d⟩ ⟨x', ⟨y', z', g⟩, d'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_aM_col, sum_aM_row]
  rw [Fintype.sum_eq_single e (fun e' he' => by simp [tM, Ne.symm he']),
    Fintype.sum_eq_single g (fun f hf => by simp [tM, hf])]
  by_cases hf1 : f₁ x x' = 0
  · simp [tM, hf1]
  by_cases hf2 : f₂ y y' = 0
  · simp [tM, hf2]
  by_cases hf3 : f₃ z z' = 0
  · simp [tM, hf3]
  obtain ⟨ox, ox', cx⟩ := h₁ x x' hf1
  obtain ⟨oy, oy', cy⟩ := h₂ y y' hf2
  obtain ⟨oz, oz', cz⟩ := h₃ z z' hf3
  by_cases hd : d = d'
  swap
  · simp [tM, hd]
  subst hd
  simp only [tM, ← cx, ← cy, ← cz, ox, oy, oz, ox', oy', oz', Bool.and_self,
    if_true, true_and]
  by_cases hF : T.F (X₁.ch x) (X₂.ch y) (X₃.ch z) d e g = 0
  · simp [hF]
  obtain ⟨a1, a2, a3, a4⟩ := F_supp hF
  simp only [a1, a2, a3, a4, if_true]
  ring

/-- Naturality of the left unitor matrix. -/
theorem lM_nat {X Y : Obj T} {f : Matrix X.B Y.B ℂ} (hf : MSupp f) :
    tM (idM (uObj T)) f * lM Y = lM X * f := by
  ext ⟨u, x, c⟩ y
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_tM_row]
  rw [Fintype.sum_eq_single x (fun x' hx' => by simp [lM, Ne.symm hx'])]
  simp only [Fintype.sum_unique, idM_apply]
  rw [Fintype.sum_eq_single y (fun y' hy' => by simp [lM, hy'])]
  by_cases h : f x y = 0
  · simp [h]
  obtain ⟨o, o', cc⟩ := hf x y h
  simp only [lM, adm_one_left, o, o', ← cc]
  by_cases hc : c = X.ch x
  · subst hc
    simp
  · simp [hc, Ne.symm hc]

/-- Naturality of the right unitor matrix. -/
theorem rM_nat {X Y : Obj T} {f : Matrix X.B Y.B ℂ} (hf : MSupp f) :
    tM f (idM (uObj T)) * rM Y = rM X * f := by
  ext ⟨x, u, c⟩ y
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_tM_row]
  rw [Fintype.sum_eq_single x (fun x' hx' => by simp [rM, Ne.symm hx'])]
  simp only [Fintype.sum_unique, idM_apply]
  rw [Fintype.sum_eq_single y (fun y' hy' => by simp [rM, hy'])]
  by_cases h : f x y = 0
  · simp [h]
  obtain ⟨o, o', cc⟩ := hf x y h
  simp only [rM, adm_one_right, o, o', ← cc]
  by_cases hc : c = X.ch x
  · subst hc
    simp
  · simp [hc, Ne.symm hc]

/-- The triangle identity, from the unit normalisation of `F`. -/
theorem triangle_M (X Y : Obj T) :
    aM X (uObj T) Y * tM (idM X) (lM Y) = tM (rM X) (idM Y) := by
  ext ⟨⟨x, u, e⟩, y, d⟩ ⟨x', y', d'⟩
  rw [Matrix.mul_apply, sum_aM_row]
  simp only [F_unit]
  rw [Fintype.sum_eq_single (Y.ch y) (fun f hf => by simp [hf])]
  by_cases hx : x = x'
  swap
  · simp [tM, idM_apply, rM, hx]
  subst hx
  by_cases hy : y = y'
  swap
  · simp [tM, idM_apply, lM, hy]
  subst hy
  by_cases hd : d = d'
  swap
  · simp [tM, hd]
  subst hd
  by_cases he : e = X.ch x
  swap
  · simp [tM, rM, he]
  subst he
  rcases h1 : X.ok x <;> rcases h2 : Y.ok y <;> rcases h3 : T.adm (X.ch x) (Y.ch y) d <;>
    simp [tM, idM_apply, lM, rM, h1, h2, h3]

/-- A row of `tM M (idM Z)` against a vector. -/
theorem sum_tM_id_row {X X' Z : Obj T} (M : Matrix X.B X'.B ℂ) (x : X.B) (z : Z.B)
    (c : Fin (n + 1)) (v : (tObj X' Z).B → ℂ) :
    ∑ u, tM M (idM Z) ((x, z, c) : (tObj X Z).B) u * v u =
      if T.adm (X.ch x) (Z.ch z) c = true ∧ Z.ok z = true then ∑ x', M x x' * v (x', z, c)
      else 0 := by
  rw [sum_tM_row]
  by_cases ha : T.adm (X.ch x) (Z.ch z) c = true
  · rw [if_pos ha]
    by_cases hz : Z.ok z = true
    · rw [if_pos ⟨ha, hz⟩]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Fintype.sum_eq_single z (fun z' hz' => by simp [idM_apply, Ne.symm hz'])]
      simp [idM_apply, hz]
    · rw [if_neg fun h => hz h.2]
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun z' _ => ?_
      simp only [idM_apply]
      rw [if_neg (by rintro ⟨rfl, h⟩; exact hz h)]
      simp
  · rw [if_neg ha, if_neg fun h => ha h.1]

/-- The pentagon identity of the associator matrices, from `FPent`. -/
theorem pentagon_M (W X Y Z : Obj T) :
    tM (aM W X Y) (idM Z) * aM W (tObj X Y) Z * tM (idM W) (aM X Y Z) =
      aM (tObj W X) Y Z * aM W X (tObj Y Z) := by
  ext ⟨⟨⟨w, x, p⟩, y, q⟩, z, t⟩ ⟨w', ⟨x', ⟨y', z', r⟩, s⟩, t'⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply, sum_tM_id_row, Matrix.mul_apply, sum_aM_row]
  rw [Finset.sum_congr rfl fun g _ => by rw [Matrix.mul_apply, sum_aM_row]]
  conv_rhs => rw [sum_aM_row]
  simp only [tM, idM_apply, aM]
  by_cases hw : w = w'
  swap
  · simp [hw]
  subst hw
  by_cases hx : x = x'
  swap
  · simp [hx]
  subst hx
  by_cases hy : y = y'
  swap
  · simp [hy]
  subst hy
  by_cases hz : z = z'
  swap
  · simp [hz]
  subst hz
  by_cases ht : t = t'
  swap
  · simp [ht]
  subst ht
  rcases h1 : W.ok w <;> rcases h2 : X.ok x <;> rcases h3 : Y.ok y <;> rcases h4 : Z.ok z <;>
    simp only [h1, h2, h3, h4, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
      Bool.false_eq_true, and_false, false_and, if_false, and_true, true_and]
  all_goals try simp
  calc _ = ∑ g, T.F (W.ch w) (X.ch x) (Y.ch y) q p g *
        (T.F (W.ch w) g (Z.ch z) t q s * T.F (X.ch x) (Y.ch y) (Z.ch z) s g r) := by
        split_ifs with hq
        · refine Finset.sum_congr rfl fun g _ => ?_
          rw [Fintype.sum_eq_single s (fun s' hs' => by simp [hs'])]
          simp only [if_true]
          split_ifs with hg ha
          · rfl
          · rw [F_z4 (b := g) (c := Z.ch z) (e := q) (by simpa using ha)]
            simp
          · rw [F_z3 (by simpa using hg)]
            simp
        · symm
          refine Finset.sum_eq_zero fun g _ => ?_
          rw [F_z2 (a := W.ch w) (b := g) (f := s) (by simpa using hq)]
          simp
    _ = T.F p (Y.ch y) (Z.ch z) t q r * T.F (W.ch w) (X.ch x) r t p s :=
        T.pent _ _ _ _ _ _ _ _ _
    _ = _ := by
        rw [Fintype.sum_eq_single r (fun f hf => by simp [hf])]
        simp only [true_and]
        split_ifs with hp hr
        · rfl
        · rw [F_z3 (by simpa using hr)]
          simp
        · rw [F_z1 (a := W.ch w) (by simpa using hp)]
          simp

/-- The tensor product of morphisms. -/
def tH {X X' Y Y' : Obj T} (f : X ⟶ X') (g : Y ⟶ Y') : tObj X Y ⟶ tObj X' Y' :=
  mkH (tM (HomM.m f) (HomM.m g)) (tM_supp (HomM.supp f) (HomM.supp g))

/-- The associator: the `F`-move, with inverse `Fᵀ`. -/
def assocIso (X Y Z : Obj T) : tObj (tObj X Y) Z ≅ tObj X (tObj Y Z) where
  hom := mkH (aM X Y Z) (aM_supp X Y Z)
  inv := mkH (aM X Y Z).transpose (transpose_supp (aM_supp X Y Z))
  hom_inv_id := HomM.ext' (aM_mul_aMt X Y Z)
  inv_hom_id := HomM.ext' (aMt_mul_aM X Y Z)

/-- The left unitor. -/
def lIso (X : Obj T) : tObj (uObj T) X ≅ X where
  hom := mkH (lM X) (lM_supp X)
  inv := mkH (lM X).transpose (transpose_supp (lM_supp X))
  hom_inv_id := HomM.ext' (lM_mul_lMt X)
  inv_hom_id := HomM.ext' (lMt_mul_lM X)

/-- The right unitor. -/
def rIso (X : Obj T) : tObj X (uObj T) ≅ X where
  hom := mkH (rM X) (rM_supp X)
  inv := mkH (rM X).transpose (transpose_supp (rM_supp X))
  hom_inv_id := HomM.ext' (rM_mul_rMt X)
  inv_hom_id := HomM.ext' (rMt_mul_rM X)

/-- The monoidal data of the skeletal category of `T`. -/
instance : MonoidalCategoryStruct (Obj T) where
  tensorObj := tObj
  whiskerLeft X _ _ g := tH (𝟙 X) g
  whiskerRight f Y := tH f (𝟙 Y)
  tensorHom := tH
  tensorUnit := uObj T
  associator := assocIso
  leftUnitor := lIso
  rightUnitor := rIso

/-- The skeletal category of a `MonoidalTable` is monoidal (pentagon from `FPent`). -/
instance : MonoidalCategory (Obj T) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => HomM.ext' (tM_idM X Y))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ _ _ =>
      HomM.ext' (tM_mul (HomM.supp f₁) (HomM.supp f₂)))
    (associator_naturality := fun f₁ f₂ f₃ =>
      HomM.ext' (aM_nat (HomM.supp f₁) (HomM.supp f₂) (HomM.supp f₃)))
    (leftUnitor_naturality := fun f => HomM.ext' (lM_nat (HomM.supp f)))
    (rightUnitor_naturality := fun f => HomM.ext' (rM_nat (HomM.supp f)))
    (pentagon := fun W X Y Z =>
      HomM.ext' ((Matrix.mul_assoc _ _ _).symm.trans (pentagon_M W X Y Z)))
    (triangle := fun X Y => HomM.ext' (triangle_M X Y))

/-- `X ⊗ Y` is `tObj X Y`. -/
theorem tensorObj_eq (X Y : Obj T) : X ⊗ Y = tObj X Y := rfl
/-- The unit object is the charge object of label `0`. -/
theorem tensorUnit_eq : 𝟙_ (Obj T) = sObj T 0 := rfl
/-- The matrix of `α_ X Y Z` is `aM X Y Z`. -/
theorem associator_hom_val (X Y Z : Obj T) : HomM.m (α_ X Y Z).hom = aM X Y Z := rfl
/-- The matrix of `α⁻¹` is the transpose of `aM`. -/
theorem associator_inv_val (X Y Z : Obj T) :
    HomM.m (α_ X Y Z).inv = (aM X Y Z).transpose := rfl
/-- The matrix of `f ⊗ g` is `tM f g`. -/
theorem tensorHom_val {X X' Y Y' : Obj T} (f : X ⟶ X') (g : Y ⟶ Y') :
    HomM.m (f ⊗ₘ g) = tM (HomM.m f) (HomM.m g) := rfl
/-- The matrix of the zero morphism is `0`. -/
theorem zero_val {X Y : Obj T} : HomM.m (0 : X ⟶ Y) = 0 := rfl
/-- Morphisms with equal matrices are equal. -/
theorem hom_ext' {X Y : Obj T} {f g : X ⟶ Y} (h : HomM.m f = HomM.m g) : f = g := HomM.ext' h

/-- The charge object `sObj T a` is simple. -/
instance simple_sObj (a : Fin (n + 1)) : Simple (sObj T a) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ hf
      subst hf
      have h2 := IsIso.inv_hom_id (0 : Y ⟶ sObj T a)
      rw [Limits.comp_zero] at h2
      have := congrArg (fun k : sObj T a ⟶ sObj T a => HomM.m k () ()) h2
      simp [zero_val, id_val, idM_apply] at this
    · intro hf
      obtain ⟨y0, hy0⟩ : ∃ y0, HomM.m f y0 () ≠ 0 := by
        by_contra hc
        simp only [ne_eq, not_exists, not_not] at hc
        exact hf (hom_ext' (Matrix.ext fun y u => by rw [hc y]; rfl))
      obtain ⟨ok0, -, ch0⟩ := HomM.supp f y0 () hy0
      let g : sObj T a ⟶ Y := mkH (fun _ y => if y = y0 then (HomM.m f y0 ())⁻¹ else 0)
        (fun u y h => by
          by_cases hy : y = y0
          · subst hy
            exact ⟨rfl, ok0, ch0.symm⟩
          · simp [hy] at h)
      have hgf : g ≫ f = 𝟙 _ := hom_ext' (Matrix.ext fun u u' => by
        rw [comp_val, Matrix.mul_apply,
          Fintype.sum_eq_single y0 (fun y hy => by simp [g, hy, HomM.m, mkH]), id_val, idM_apply]
        cases u'
        simp [g, HomM.m, mkH]
        exact inv_mul_cancel₀ hy0)
      have hfg : f ≫ g = 𝟙 _ := by
        rw [← cancel_mono f, Category.assoc, hgf, Category.comp_id, Category.id_comp]
      exact ⟨g, hfg, hgf⟩

/-- Charge objects of different charges are not isomorphic. -/
theorem eq_of_iso_sObj {a b : Fin (n + 1)} (e : sObj T a ≅ sObj T b) : a = b := by
  by_contra hab
  have h0 : e.hom = 0 := hom_ext' (Matrix.ext fun u u' => by
    by_contra h
    exact hab (HomM.supp e.hom u u' h).2.2)
  have := e.hom_inv_id
  rw [h0, Limits.zero_comp] at this
  have := congrArg (fun k : sObj T a ⟶ sObj T a => HomM.m k () ()) this
  simp [zero_val, id_val, idM_apply] at this

/-- A splitting vector of `c ⊂ a ⊗ b` (admissible) is its single coefficient. -/
def coeffEquiv (a b c : Fin (n + 1)) (h : T.adm a b c = true) :
    (sObj T c ⟶ tObj (sObj T a) (sObj T b)) ≃ₗ[ℂ] ℂ where
  toFun f := HomM.m f () ((), (), c)
  invFun z := mkH (fun _ p => if p = ((), (), c) then z else 0) (fun _ p hp => by
    by_cases hp' : p = ((), (), c)
    · subst hp'
      exact ⟨rfl, by simp [h], rfl⟩
    · simp [hp'] at hp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := hom_ext' (Matrix.ext fun u p => by
    obtain ⟨⟨⟩, ⟨⟩, c'⟩ := p
    by_cases hc : c' = c
    · subst hc
      simp [HomM.m, mkH]
    · show (if ((), (), c') = (((), (), c) : (tObj (sObj T a) (sObj T b)).B)
          then HomM.m f () ((), (), c) else 0) = HomM.m f u ((), (), c')
      rw [if_neg (by simp [hc])]
      by_contra h0
      exact hc (HomM.supp f _ _ (Ne.symm h0)).2.2.symm)
  right_inv z := by simp [HomM.m, mkH]

/-- An endomorphism of a charge object is its single entry. -/
def endEquiv (a : Fin (n + 1)) : (sObj T a ⟶ sObj T a) ≃ₗ[ℂ] ℂ where
  toFun f := HomM.m f () ()
  invFun z := mkH (fun _ _ => z) (fun _ _ _ => ⟨rfl, rfl, rfl⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := hom_ext' (Matrix.ext fun u u' => by
    cases u
    cases u'
    rfl)
  right_inv _ := rfl

/-- `End(a) = ℂ` for a charge object: `dim End(a) = 1`. -/
theorem finrank_end (a : Fin (n + 1)) : Module.finrank ℂ (sObj T a ⟶ sObj T a) = 1 :=
  (endEquiv a).finrank_eq.trans (Module.finrank_self ℂ)

/-- `dim Hom(c, a ⊗ b) = 1` on an admissible triple. -/
theorem finrank_splitting (a b c : Fin (n + 1)) (h : T.adm a b c = true) :
    Module.finrank ℂ (sObj T c ⟶ tObj (sObj T a) (sObj T b)) = 1 :=
  (coeffEquiv a b c h).finrank_eq.trans (Module.finrank_self ℂ)

/-- `Hom(c, a ⊗ b) = 0` off admissible triples. -/
theorem splitting_eq_zero (a b c : Fin (n + 1)) (h : T.adm a b c = false)
    (f : sObj T c ⟶ tObj (sObj T a) (sObj T b)) : f = 0 := hom_ext' (Matrix.ext fun u p => by
  by_contra h0
  obtain ⟨-, hok, hch⟩ := HomM.supp f u p h0
  obtain ⟨⟨⟩, ⟨⟩, c'⟩ := p
  have h1 : T.adm a b c' = true := by simpa using hok
  have h2 : c = c' := hch
  rw [← h2, h] at h1
  exact Bool.false_ne_true h1)

end VerlindeLevelTwo.Skeletal
