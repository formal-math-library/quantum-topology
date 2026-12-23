/-
The groups in all dimensions that a system of lifted plane rotations determines.
-/
import Canon.Lemmas.SymmetryType.SpinCover.MatrixPinGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The tower of spinor groups of a group over `O(n)`

Let `T` be a system of lifted plane rotations on a group `H` with a faithful orthogonal
representation `η`, with full turn `k₀`.  The elements over `1` and over the reflection in the
first axis form the subgroup `TurnSystem.signGroup T`.  For every `m` a pair of a pin element `x`
and a sign element `e` with the same determinant acts as `x ⊗ η e` where `k₀` is `-1` and as
`1 ⊗ η e` where `k₀` is `1`; together with the orthogonal matrix of `x` this is the group
`TurnSystem.spinorGroup`.  These groups form a tower of pullback squares over the block
embeddings of the orthogonal groups.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace TurnSystem

variable {n : ℕ} {H : Type*} [Group H] (T : TurnSystem n H) (hn : 3 ≤ n) {N : ℕ}
  (η : H →* orthogonalGroup (Fin N) ℝ)

/-- The full turn in the representation. -/
def fullTurnMatrix : Matrix (Fin N) (Fin N) ℝ :=
  (η (T.fullTurn (by omega)) : Matrix (Fin N) (Fin N) ℝ)

/-- The projection on the vectors fixed by the full turn. -/
def evenProjection : Matrix (Fin N) (Fin N) ℝ := (2⁻¹ : ℝ) • (1 + T.fullTurnMatrix hn η)

/-- The projection on the vectors negated by the full turn. -/
def oddProjection : Matrix (Fin N) (Fin N) ℝ := (2⁻¹ : ℝ) • (1 - T.fullTurnMatrix hn η)

theorem fullTurnMatrix_mul_self : T.fullTurnMatrix hn η * T.fullTurnMatrix hn η = 1 := by
  rw [fullTurnMatrix, ← Submonoid.coe_mul, ← map_mul, T.fullTurn_mul_self hn, map_one,
    OneMemClass.coe_one]

theorem commute_fullTurnMatrix (h : H) :
    Commute (η h : Matrix (Fin N) (Fin N) ℝ) (T.fullTurnMatrix hn η) :=
  congrArg Subtype.val ((T.commute_fullTurn hn h).map η).eq

theorem evenProjection_add_oddProjection :
    T.evenProjection hn η + T.oddProjection hn η = 1 := by
  simp only [evenProjection, oddProjection]; module

theorem evenProjection_sub_oddProjection :
    T.evenProjection hn η - T.oddProjection hn η = T.fullTurnMatrix hn η := by
  simp only [evenProjection, oddProjection]; module

theorem projection_relations :
    T.evenProjection hn η * T.evenProjection hn η = T.evenProjection hn η ∧
      T.oddProjection hn η * T.oddProjection hn η = T.oddProjection hn η ∧
      T.evenProjection hn η * T.oddProjection hn η = 0 ∧
      T.oddProjection hn η * T.evenProjection hn η = 0 := by
  have h := T.fullTurnMatrix_mul_self hn η
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [evenProjection, oddProjection, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
      sub_mul, mul_sub, one_mul, mul_one, h] <;>
    module

/-- A pair of a gamma pair and a group element in the tensor representation. -/
def spinorMatrix (m : ℕ) :
    SymmetryType.gammaPairs m × H →* Matrix (Fin (2 ^ m) × Fin N) (Fin (2 ^ m) × Fin N) ℝ where
  toFun p := SymmetryType.gammaPart p.1 ⊗ₖ
      (T.oddProjection hn η * (η p.2 : Matrix (Fin N) (Fin N) ℝ)) +
    1 ⊗ₖ (T.evenProjection hn η * (η p.2 : Matrix (Fin N) (Fin N) ℝ))
  map_one' := by
    show SymmetryType.gammaPart (1 : SymmetryType.gammaPairs m) ⊗ₖ
      (T.oddProjection hn η * (η 1 : Matrix (Fin N) (Fin N) ℝ)) + _ = _
    have h1 : SymmetryType.gammaPart (1 : SymmetryType.gammaPairs m) = 1 := rfl
    simp only [Prod.snd_one, h1, map_one, OneMemClass.coe_one, mul_one, ← kronecker_add]
    rw [add_comm, T.evenProjection_add_oddProjection hn η, one_kronecker_one]
  map_mul' p q := by
    obtain ⟨hPP, hMM, hPM, hMP⟩ := T.projection_relations hn η
    have cM : Commute (η p.2 : Matrix (Fin N) (Fin N) ℝ) (T.oddProjection hn η) :=
      ((Commute.one_right _).sub_right (T.commute_fullTurnMatrix hn η p.2)).smul_right _
    have cP : Commute (η p.2 : Matrix (Fin N) (Fin N) ℝ) (T.evenProjection hn η) :=
      ((Commute.one_right _).add_right (T.commute_fullTurnMatrix hn η p.2)).smul_right _
    have key : ∀ A B : Matrix (Fin N) (Fin N) ℝ, Commute (η p.2 : Matrix (Fin N) (Fin N) ℝ) B →
        A * (η p.2 : Matrix (Fin N) (Fin N) ℝ) * (B * (η q.2 : Matrix (Fin N) (Fin N) ℝ)) =
          A * B * ((η p.2 : Matrix (Fin N) (Fin N) ℝ) * (η q.2 : Matrix (Fin N) (Fin N) ℝ)) :=
              fun A B hB => by
      rw [mul_assoc, ← mul_assoc (η p.2 : Matrix (Fin N) (Fin N) ℝ), hB.eq, mul_assoc B,
        ← mul_assoc]
    have hg : SymmetryType.gammaPart (p.1 * q.1) =
        SymmetryType.gammaPart p.1 * SymmetryType.gammaPart q.1 := rfl
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Submonoid.coe_mul, hg, add_mul, mul_add,
      ← mul_kronecker_mul, key _ _ cM, key _ _ cP, hPP, hMM, hPM, hMP, zero_mul, kronecker_zero,
      one_mul, add_zero, zero_add]

theorem spinorMatrix_of_gammaPart_eq_one {m : ℕ} {x : SymmetryType.gammaPairs m}
    (hx : SymmetryType.gammaPart x = 1) (e : H) :
    T.spinorMatrix hn η m (x, e) = 1 ⊗ₖ (η e : Matrix (Fin N) (Fin N) ℝ) := by
  show SymmetryType.gammaPart x ⊗ₖ (T.oddProjection hn η * (η e : Matrix (Fin N) (Fin N) ℝ)) +
    1 ⊗ₖ (T.evenProjection hn η * (η e : Matrix (Fin N) (Fin N) ℝ)) = _
  rw [hx, ← kronecker_add, ← add_mul, add_comm, T.evenProjection_add_oddProjection hn η, one_mul]

theorem spinorMatrix_of_gammaPart_eq_neg_one {m : ℕ} {x : SymmetryType.gammaPairs m}
    (hx : SymmetryType.gammaPart x = -1) (e : H) :
    T.spinorMatrix hn η m (x, e) =
      1 ⊗ₖ (η (T.fullTurn (by omega) * e) : Matrix (Fin N) (Fin N) ℝ) := by
  show SymmetryType.gammaPart x ⊗ₖ (T.oddProjection hn η * (η e : Matrix (Fin N) (Fin N) ℝ)) +
    1 ⊗ₖ (T.evenProjection hn η * (η e : Matrix (Fin N) (Fin N) ℝ)) = _
  rw [hx, ← neg_one_smul ℝ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ), smul_kronecker,
    ← kronecker_smul, ← kronecker_add, neg_one_smul, neg_add_eq_sub, ← sub_mul,
    T.evenProjection_sub_oddProjection hn η, map_mul, Submonoid.coe_mul]
  rfl

/-- The orthogonal matrix and the tensor matrix of a pair. -/
def spinorMap (m : ℕ) : SymmetryType.gammaPairs m × H →*
    orthogonalGroup (Fin m) ℝ × (Matrix (Fin (2 ^ m) × Fin N) (Fin (2 ^ m) × Fin N) ℝ)ˣ :=
  ((SymmetryType.gammaPairsHom m).comp (MonoidHom.fst _ _)).prod
    (T.spinorMatrix hn η m).toHomUnits

/-- The reflection in the first axis. -/
def firstReflection : SymmetryType.gammaPairs n :=
  SymmetryType.reflectionPair (Pi.single (⟨0, by omega⟩ : Fin n) 1) (by simp)

theorem det_firstReflection :
    (SymmetryType.gammaPairsHom n (firstReflection hn) : Matrix (Fin n) (Fin n) ℝ).det = -1 :=
  det_reflectionIn (u := Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) (by simp)

theorem gammaPairsHom_firstReflection_mul_self :
    SymmetryType.gammaPairsHom n (firstReflection hn) *
      SymmetryType.gammaPairsHom n (firstReflection hn) = 1 := by
  rw [← map_mul, firstReflection, SymmetryType.reflectionPair_mul_self, map_one]

/-- The elements over one and over the reflection in the first axis. -/
def signGroup : Subgroup H where
  carrier := {e | T.π e = 1 ∨ T.π e = SymmetryType.gammaPairsHom n (firstReflection hn)}
  mul_mem' {a b} := by
    rintro (ha | ha) (hb | hb) <;>
      simp [ha, hb, gammaPairsHom_firstReflection_mul_self hn]
  one_mem' := Or.inl (map_one _)
  inv_mem' {a} := by
    rintro (ha | ha) <;> simp [ha, inv_eq_of_mul_eq_one_right
      (gammaPairsHom_firstReflection_mul_self hn)]

/-- A pin element and a sign element of the same determinant. -/
def signPairs (m : ℕ) : Subgroup (SymmetryType.gammaPairs m × H) where
  carrier := {p | p.1 ∈ SymmetryType.pinMatrices m ∧ p.2 ∈ T.signGroup hn ∧
    (SymmetryType.gammaPairsHom m p.1 : Matrix (Fin m) (Fin m) ℝ).det = (T.mat p.2).det}
  mul_mem' {a b} := by
    rintro ⟨ha, ha', ha''⟩ ⟨hb, hb', hb''⟩
    exact ⟨mul_mem ha hb, mul_mem ha' hb', by simp [mat, det_mul, ha'', hb'']⟩
  one_mem' := ⟨one_mem _, one_mem _, by simp [mat]⟩
  inv_mem' {a} := by
    rintro ⟨ha, ha', ha''⟩
    refine ⟨inv_mem ha, inv_mem ha', ?_⟩
    rw [Prod.fst_inv, Prod.snd_inv, map_inv]
    show ((SymmetryType.gammaPairsHom m a.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ).det =
      (T.π a.2⁻¹ : Matrix (Fin n) (Fin n) ℝ).det
    rw [map_inv, det_transpose, ha'']
    exact (det_transpose (T.mat a.2)).symm

/-- The group of the tower in dimension `m`. -/
def spinorGroup (m : ℕ) :
    Subgroup (orthogonalGroup (Fin m) ℝ ×
      (Matrix (Fin (2 ^ m) × Fin N) (Fin (2 ^ m) × Fin N) ℝ)ˣ) :=
  (T.signPairs hn m).map (T.spinorMap hn η m)

/-- The homomorphism of a group of the tower to the orthogonal group. -/
def spinorHom (m : ℕ) : T.spinorGroup hn η m →* orthogonalGroup (Fin m) ℝ :=
  (MonoidHom.fst _ _).comp (T.spinorGroup hn η m).subtype

/-- The indices of the doubled tensor product. -/
def tensorDoublingEquiv (m N : ℕ) :
    (Fin (2 ^ m) × Fin N) ⊕ (Fin (2 ^ m) × Fin N) ≃ Fin (2 ^ (m + 1)) × Fin N :=
  (Equiv.sumProdDistrib _ _ _).symm.trans ((doublingEquiv m).prodCongr (Equiv.refl _))

/-- Two copies of a tensor matrix. -/
def tensorDoubled (m N : ℕ) : Matrix (Fin (2 ^ m) × Fin N) (Fin (2 ^ m) × Fin N) ℝ →*
    Matrix (Fin (2 ^ (m + 1)) × Fin N) (Fin (2 ^ (m + 1)) × Fin N) ℝ where
  toFun y := (fromBlocks y 0 0 y).submatrix (tensorDoublingEquiv m N).symm
    (tensorDoublingEquiv m N).symm
  map_one' := by rw [fromBlocks_one, submatrix_one_equiv]
  map_mul' y z := by rw [submatrix_mul_equiv, fromBlocks_multiply]; simp

theorem tensorDoubled_injective (m N : ℕ) : Function.Injective (tensorDoubled m N) := by
  intro y z h
  ext i j
  have := congrFun (congrFun h (tensorDoublingEquiv m N (Sum.inl i)))
    (tensorDoublingEquiv m N (Sum.inl j))
  simpa [tensorDoubled] using this

theorem continuous_tensorDoubled (m N : ℕ) : Continuous (tensorDoubled m N) := by
  show Continuous fun y : Matrix (Fin (2 ^ m) × Fin N) (Fin (2 ^ m) × Fin N) ℝ =>
    (fromBlocks y 0 0 y).submatrix (tensorDoublingEquiv m N).symm (tensorDoublingEquiv m N).symm
  fun_prop

theorem tensorDoubled_kronecker {m : ℕ} (a : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)
    (b : Matrix (Fin N) (Fin N) ℝ) : tensorDoubled m N (a ⊗ₖ b) = doubled a ⊗ₖ b := by
  ext ⟨i, s⟩ ⟨j, t⟩
  obtain ⟨i, rfl⟩ := (doublingEquiv m).surjective i
  obtain ⟨j, rfl⟩ := (doublingEquiv m).surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [tensorDoubled, tensorDoublingEquiv, doubled, quadBlock]

theorem tensorDoubled_add {m : ℕ} (y z : Matrix (Fin (2 ^ m) × Fin N) (Fin (2 ^ m) × Fin N) ℝ) :
    tensorDoubled m N (y + z) = tensorDoubled m N y + tensorDoubled m N z := by
  show (fromBlocks (y + z) 0 0 (y + z)).submatrix _ _ = _
  rw [← add_zero (0 : Matrix (Fin (2 ^ m) × Fin N) (Fin (2 ^ m) × Fin N) ℝ), ← fromBlocks_add,
    submatrix_add]
  simp [tensorDoubled]

/-- The stabilisation of the ambient groups. -/
def ambientStabilisation (m N : ℕ) :
    orthogonalGroup (Fin m) ℝ × (Matrix (Fin (2 ^ m) × Fin N) (Fin (2 ^ m) × Fin N) ℝ)ˣ →*
      orthogonalGroup (Fin (m + 1)) ℝ ×
        (Matrix (Fin (2 ^ (m + 1)) × Fin N) (Fin (2 ^ (m + 1)) × Fin N) ℝ)ˣ :=
  (orthogonalGroup.succEmbedding m).prodMap (Units.map (tensorDoubled m N))

theorem ambientStabilisation_spinorMap (m : ℕ) (p : SymmetryType.gammaPairs m × H) :
    ambientStabilisation m N (T.spinorMap hn η m p) =
      T.spinorMap hn η (m + 1) (SymmetryType.doubledPair m p.1, p.2) := by
  refine Prod.ext rfl (Units.ext ?_)
  show tensorDoubled m N (_ ⊗ₖ _ + 1 ⊗ₖ _) = _ ⊗ₖ _ + 1 ⊗ₖ _
  rw [tensorDoubled_add, tensorDoubled_kronecker, tensorDoubled_kronecker, doubled_one]
  rfl

/-- The stabilisation of pairs. -/
theorem doubledPair_mem_signPairs {m : ℕ} {p : SymmetryType.gammaPairs m × H}
    (hp : p ∈ T.signPairs hn m) :
    (SymmetryType.doubledPair m p.1, p.2) ∈ T.signPairs hn (m + 1) := by
  refine ⟨SymmetryType.doubledPair_mem hp.1, hp.2.1, ?_⟩
  show (succDiag _).det = _
  rw [det_succDiag]
  exact hp.2.2

/-- The homomorphism from one group of the tower to the next. -/
def spinorIncl (m : ℕ) : T.spinorGroup hn η m →* T.spinorGroup hn η (m + 1) :=
  ((ambientStabilisation m N).comp (T.spinorGroup hn η m).subtype).codRestrict _ fun g => by
    obtain ⟨p, hp, hpg⟩ := g.2
    exact ⟨_, T.doubledPair_mem_signPairs hn hp, by
      rw [← T.ambientStabilisation_spinorMap hn η]; exact congrArg _ hpg⟩

theorem spinorHom_spinorIncl (m : ℕ) (g : T.spinorGroup hn η m) :
    T.spinorHom hn η (m + 1) (T.spinorIncl hn η m g) =
      orthogonalGroup.succEmbedding m (T.spinorHom hn η m g) :=
  rfl

theorem spinorIncl_injective (m : ℕ) : Function.Injective (T.spinorIncl hn η m) := by
  intro g h e
  have e' : ambientStabilisation m N g.1 = ambientStabilisation m N h.1 := congrArg Subtype.val e
  exact Subtype.ext (Prod.ext
    (orthogonalGroup.succEmbedding_injective m (congrArg Prod.fst e'))
    (Units.ext (tensorDoubled_injective m N (congrArg (fun z => ((z.2 :
      (Matrix (Fin (2 ^ (m + 1)) × Fin N) (Fin (2 ^ (m + 1)) × Fin N) ℝ)ˣ) :
      Matrix (Fin (2 ^ (m + 1)) × Fin N) (Fin (2 ^ (m + 1)) × Fin N) ℝ)) e'))))

/-- The squares of the tower are pullbacks. -/
theorem existsUnique_spinorIncl_eq {m : ℕ} (hm : 3 ≤ m) (g : T.spinorGroup hn η (m + 1))
    (A : orthogonalGroup (Fin m) ℝ)
    (hg : T.spinorHom hn η (m + 1) g = orthogonalGroup.succEmbedding m A) :
    ∃! h, T.spinorIncl hn η m h = g ∧ T.spinorHom hn η m h = A := by
  obtain ⟨g, hgG⟩ := g
  obtain ⟨⟨x', e⟩, ⟨hx', he, hdet⟩, rfl⟩ := hgG
  change SymmetryType.gammaPairsHom (m + 1) x' = _ at hg
  obtain ⟨x, hx, rfl⟩ := SymmetryType.exists_gammaPairsHom_eq hm A
  set S := SymmetryType.gammaTurnSystem m
  have hk : SymmetryType.doubledPair m (S.fullTurn (by omega)) =
      (SymmetryType.gammaTurnSystem (m + 1)).fullTurn (by omega) := by
    refine SymmetryType.gammaPairs_ext ?_ ?_
    · show succDiag (S.mat (S.fullTurn _)) =
        (SymmetryType.gammaTurnSystem (m + 1)).mat _
      rw [mat, S.π_fullTurn hm, mat, (SymmetryType.gammaTurnSystem (m + 1)).π_fullTurn (by omega)]
      exact succDiag_one
    · show doubled _ = _
      rw [SymmetryType.gammaPart_fullTurn (by omega : 3 ≤ m + 1)]
      exact (congrArg doubled (SymmetryType.gammaPart_fullTurn hm)).trans (doubled_neg_one m)
  have hker := SymmetryType.eq_or_eq_of_gammaPairsHom_eq_one (m := m + 1) (by omega)
    (g := x' * (SymmetryType.doubledPair m x)⁻¹)
    (mul_mem hx' (inv_mem (SymmetryType.doubledPair_mem hx)))
    (by rw [map_mul, map_inv, hg, mul_inv_eq_one]; rfl)
  obtain ⟨y, hy, hyA, rfl⟩ : ∃ y ∈ SymmetryType.pinMatrices m,
      SymmetryType.gammaPairsHom m y = SymmetryType.gammaPairsHom m x ∧
        SymmetryType.doubledPair m y = x' := by
    rcases hker with h | h
    · exact ⟨x, hx, rfl, (mul_inv_eq_one.1 h).symm⟩
    · refine ⟨S.fullTurn (by omega) * x, mul_mem (SymmetryType.turnGroup_le_pinMatrices hm
        (S.fullTurn_mem_turnGroup hm 0)) hx, ?_, ?_⟩
      · rw [map_mul]
        exact (congrArg (· * _) (S.π_fullTurn hm)).trans (one_mul _)
      · rw [map_mul, hk, ← mul_inv_eq_iff_eq_mul.1 h]
  have hd : (SymmetryType.gammaPairsHom m y : Matrix (Fin m) (Fin m) ℝ).det = (T.mat e).det := by
    rw [← det_succDiag]
    exact hdet
  refine ⟨⟨T.spinorMap hn η m (y, e), ⟨(y, e), ⟨hy, he, hd⟩, rfl⟩⟩,
    ⟨Subtype.ext ?_, ?_⟩, ?_⟩
  · exact T.ambientStabilisation_spinorMap hn η m (y, e)
  · exact hyA
  · rintro h ⟨h1, -⟩
    apply T.spinorIncl_injective hn η m
    rw [h1]
    exact Subtype.ext (T.ambientStabilisation_spinorMap hn η m (y, e)).symm

/-- Every rotation has a lift in the group of the tower. -/
theorem exists_spinorHom_eq {m : ℕ} (hm : 3 ≤ m) (A : orthogonalGroup (Fin m) ℝ)
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).det = 1) :
    ∃ g, T.spinorHom hn η m g = A := by
  obtain ⟨x, hx, rfl⟩ := SymmetryType.exists_gammaPairsHom_eq hm A
  exact ⟨⟨T.spinorMap hn η m (x, 1), ⟨(x, 1), ⟨hx, one_mem _, by simpa [mat] using hA⟩, rfl⟩⟩,
    rfl⟩

section Topology

variable [TopologicalSpace H] [IsTopologicalGroup H] (hη : Continuous η) (hπ : Continuous T.π)

include hη in
theorem continuous_spinorMap (m : ℕ) : Continuous (T.spinorMap hn η m) := by
  have hx : Continuous fun p : SymmetryType.gammaPairs m × H => SymmetryType.gammaPart p.1 :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  have he : Continuous fun p : SymmetryType.gammaPairs m × H =>
      (η p.2 : Matrix (Fin N) (Fin N) ℝ) :=
    continuous_subtype_val.comp (hη.comp continuous_snd)
  have hA : Continuous (SymmetryType.gammaPairsHom m) :=
    continuous_fst.comp continuous_subtype_val
  have hS : Continuous (T.spinorMatrix hn η m) := by
    refine continuous_matrix fun i j => ?_
    show Continuous fun p : SymmetryType.gammaPairs m × H =>
      (SymmetryType.gammaPart p.1 ⊗ₖ (T.oddProjection hn η * (η p.2 : Matrix (Fin N) (Fin N) ℝ)) +
        (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) ⊗ₖ
          (T.evenProjection hn η * (η p.2 : Matrix (Fin N) (Fin N) ℝ))) i j
    simp only [Matrix.add_apply]
    exact ((hx.matrix_elem _ _).mul ((continuous_const.mul he).matrix_elem _ _)).add
      (continuous_const.mul ((continuous_const.mul he).matrix_elem _ _))
  refine (hA.comp continuous_fst).prodMk (Units.continuous_iff.2 ⟨hS, ?_⟩)
  have hv : ∀ {k : ℕ}, Continuous fun A : orthogonalGroup (Fin k) ℝ => A⁻¹ := fun {k} =>
    ((continuous_id.matrix_transpose).comp continuous_subtype_val).subtype_mk _
  have h1 : Continuous fun x : SymmetryType.gammaPairs m => x⁻¹ :=
    continuous_induced_rng.2 (((hv.comp continuous_fst).prodMk (hv.comp continuous_snd)).comp
      continuous_subtype_val)
  exact hS.comp ((h1.comp continuous_fst).prodMk (continuous_inv.comp continuous_snd))

omit [TopologicalSpace H] [IsTopologicalGroup H] in
theorem continuous_spinorIncl (m : ℕ) : Continuous (T.spinorIncl hn η m) :=
  continuous_induced_rng.2 (((orthogonalGroup.continuous_succEmbedding m).prodMap
    (Units.continuous_map (continuous_tensorDoubled m N))).comp
      continuous_subtype_val)

omit [IsTopologicalGroup H] in
include hπ in
theorem isClosed_signGroup : IsClosed (T.signGroup hn : Set H) :=
  (isClosed_eq hπ continuous_const).union (isClosed_eq hπ continuous_const)

include hη hπ in
theorem isCompact_spinorGroup [CompactSpace H] {m : ℕ} (hm : 3 ≤ m) :
    IsCompact (SetLike.coe (T.spinorGroup hn η m)) := by
  rw [spinorGroup, Subgroup.coe_map]
  refine IsCompact.image ?_ (T.continuous_spinorMap hn η hη m)
  refine ((SymmetryType.isCompact_pinMatrices hm).prod isCompact_univ).of_isClosed_subset ?_
    fun p hp => ⟨hp.1, Set.mem_univ _⟩
  have : IsClosed (SymmetryType.pinMatrices m : Set (SymmetryType.gammaPairs m)) :=
    (SymmetryType.isCompact_pinMatrices hm).isClosed
  refine (this.preimage continuous_fst).inter
    (((T.isClosed_signGroup hn hπ).preimage continuous_snd).inter (isClosed_eq ?_ ?_))
  · exact (continuous_subtype_val.comp ((continuous_fst.comp continuous_subtype_val).comp
      continuous_fst)).matrix_det
  · exact (continuous_subtype_val.comp (hπ.comp continuous_snd)).matrix_det

end Topology

/-- A group of pairs of an orthogonal matrix and an invertible real matrix has a faithful
continuous complex representation. -/
theorem exists_faithful_of_subgroup {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (G : Subgroup (orthogonalGroup (Fin m) ℝ × (Matrix I I ℝ)ˣ)) :
    ∃ (M : ℕ) (f : G →* GL (Fin M) ℂ), Continuous f ∧ Function.Injective f := by
  let e : Fin m ⊕ I ≃ Fin (Fintype.card (Fin m ⊕ I)) := Fintype.equivFin _
  let b : orthogonalGroup (Fin m) ℝ × (Matrix I I ℝ)ˣ →*
      Matrix (Fin (Fintype.card (Fin m ⊕ I))) (Fin (Fintype.card (Fin m ⊕ I))) ℂ :=
    { toFun := fun p => (fromBlocks ((p.1 : Matrix (Fin m) (Fin m) ℝ).map (algebraMap ℝ ℂ)) 0 0
        (((p.2 : (Matrix I I ℝ)ˣ) : Matrix I I ℝ).map (algebraMap ℝ ℂ))).submatrix e.symm e.symm
      map_one' := by simp [fromBlocks_one, Matrix.map_one, submatrix_one_equiv]
      map_mul' := fun p q => by
        rw [submatrix_mul_equiv, fromBlocks_multiply]
        simp only [Prod.fst_mul, Prod.snd_mul, Submonoid.coe_mul, Units.val_mul, Matrix.map_mul,
          Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] }
  have hb : Continuous b := by
    show Continuous fun p : orthogonalGroup (Fin m) ℝ × (Matrix I I ℝ)ˣ =>
      (fromBlocks ((p.1 : Matrix (Fin m) (Fin m) ℝ).map (algebraMap ℝ ℂ)) 0 0
        (((p.2 : (Matrix I I ℝ)ˣ) : Matrix I I ℝ).map (algebraMap ℝ ℂ))).submatrix e.symm e.symm
    have h1 : Continuous (algebraMap ℝ ℂ) := Complex.continuous_ofReal
    exact ((((continuous_subtype_val.comp continuous_fst).matrix_map h1).matrix_fromBlocks
      continuous_const continuous_const
      ((Units.continuous_val.comp continuous_snd).matrix_map h1))).matrix_submatrix _ _
  refine ⟨_, (b.comp G.subtype).toHomUnits, Units.continuous_iff.2
    ⟨hb.comp continuous_subtype_val, ?_⟩, fun g h hgh => ?_⟩
  · have hv : Continuous fun A : orthogonalGroup (Fin m) ℝ => A⁻¹ :=
      ((continuous_id.matrix_transpose).comp continuous_subtype_val).subtype_mk _
    exact hb.comp (((hv.comp continuous_fst).prodMk (continuous_inv.comp continuous_snd)).comp
      continuous_subtype_val)
  · have h' : fromBlocks _ _ _ _ = fromBlocks _ _ _ _ :=
      (Matrix.reindex e e).injective (congrArg Units.val hgh)
    obtain ⟨h1, -, -, h2⟩ := fromBlocks_inj.1 h'
    exact Subtype.ext (Prod.ext
      (Subtype.ext (Matrix.map_injective (algebraMap ℝ ℂ).injective h1))
      (Units.ext (Matrix.map_injective (algebraMap ℝ ℂ).injective h2)))

end TurnSystem

end
