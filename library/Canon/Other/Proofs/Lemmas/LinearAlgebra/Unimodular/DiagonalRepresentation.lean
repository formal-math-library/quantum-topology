import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.Congruence
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.DiagonalMoves
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Diagonal rational representatives of stabilised integral forms

An integral symmetric matrix represents a multiset of non-zero integers stably when, after units
are added on the diagonal, it is congruent over `ℚ` to the diagonal matrix with these entries.

## Main results

* `Canon.exists_stablyRepresents`: a non-degenerate symmetric matrix has such a representative.
* `Canon.StablyRepresents.of_moves`: the moves of `Canon.DiagonalMove` keep representatives.
-/

namespace Canon

open Matrix

variable {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]

/-- After units are added on the diagonal, `A` is congruent over `ℚ` to the diagonal matrix with
the entries `s`. -/
def StablyRepresents (A : Matrix m m ℤ) (s : Multiset ℤ) : Prop :=
  ∃ (k : ℕ) (e : Fin k → ℤ), (∀ i, IsUnit (e i)) ∧ ∃ d : m ⊕ Fin k → ℤ,
    Finset.univ.val.map d = s ∧
    MatrixCongruent ((fromBlocks A 0 0 (diagonal e)).map (Int.castRingHom ℚ))
      (diagonal fun i => (d i : ℚ))

/-- Locate a given entry. -/
theorem exists_index_of_map_univ_eq_cons {α : Type*} {d : ι → α} {a : α} {r : Multiset α}
    (h : Finset.univ.val.map d = a ::ₘ r) :
    ∃ i, d i = a ∧ (Finset.univ.erase i).val.map d = r := by
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 (h ▸ Multiset.mem_cons_self a r : a ∈ _)
  refine ⟨i, rfl, (Multiset.cons_inj_right (d i)).1 (Eq.trans ?_ h)⟩
  rw [← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase hi]

/-- Rescaling the entries of a diagonal matrix by non-zero squares is a congruence. -/
theorem matrixCongruent_diagonal_mul_sq {K : Type*} [Field K] (d c : ι → K) (hc : ∀ i, c i ≠ 0) :
    MatrixCongruent (diagonal d) (diagonal fun i => d i * c i ^ 2) := by
  have h : (diagonal c).det ≠ 0 := by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => hc i
  have := MatrixCongruent.of_isUnit_det (diagonal d) (isUnit_iff_ne_zero.2 h)
  rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal] at this
  exact (funext fun i => by ring : (fun i => d i * c i ^ 2) = fun i => c i * d i * c i) ▸ this

/-- A congruence of two diagonal entries is a congruence of the diagonal matrix. -/
theorem matrixCongruent_diagonal_pair {K : Type*} [CommRing K] (d : ι → K) {i j : ι} (hij : i ≠ j)
    {a b : K} (h : MatrixCongruent (diagonal ![d i, d j]) (diagonal ![a, b])) :
    MatrixCongruent (diagonal d) (diagonal (Function.update (Function.update d i a) j b)) := by
  let f : Fin 2 ⊕ {x // x ≠ i ∧ x ≠ j} → ι := Sum.elim ![i, j] Subtype.val
  have hf : Function.Bijective f := by
    constructor
    · rintro (x | ⟨x, hxi, hxj⟩) (y | ⟨y, hyi, hyj⟩) hxy
      · fin_cases x <;> fin_cases y <;> simp_all [f, hij.symm]
      · fin_cases x <;> simp [f] at hxy <;> exact absurd hxy.symm ‹_›
      · fin_cases y <;> simp [f] at hxy <;> exact absurd hxy ‹_›
      · simp_all [f]
    · intro x
      by_cases hi : x = i
      · exact ⟨Sum.inl 0, by simp [f, hi]⟩
      by_cases hj : x = j
      · exact ⟨Sum.inl 1, by simp [f, hj]⟩
      exact ⟨Sum.inr ⟨x, hi, hj⟩, rfl⟩
  let e := Equiv.ofBijective f hf
  have hsplit : ∀ g : ι → K, MatrixCongruent (diagonal g)
      (fromBlocks (diagonal ![g i, g j]) 0 0
        (diagonal fun x : {x // x ≠ i ∧ x ≠ j} => g x.1)) := fun g => by
    refine (congrArg (MatrixCongruent _) ?_).mp (MatrixCongruent.of_equiv (diagonal g) e)
    rw [submatrix_diagonal_equiv, fromBlocks_diagonal]
    congr 1
    ext (x | x)
    · fin_cases x <;> simp [e, f]
    · simp [e, f]
  refine ((hsplit d).trans (h.fromBlocks (MatrixCongruent.refl _))).trans ?_
  have h2 := (hsplit (Function.update (Function.update d i a) j b)).symm
  simp only [Function.update_self, Function.update_of_ne hij] at h2
  rwa [show (fun x : {x // x ≠ i ∧ x ≠ j} =>
    Function.update (Function.update d i a) j b x.1) = fun x => d x.1 from funext fun x => by
      rw [Function.update_of_ne x.2.2, Function.update_of_ne x.2.1]] at h2

/-- `⟨a, b⟩` is congruent to `⟨a + b, a b (a + b)⟩`. -/
theorem matrixCongruent_pair_add {K : Type*} [Field K] {a b : K} (h : a + b ≠ 0) :
    MatrixCongruent (diagonal ![a, b]) (diagonal ![a + b, a * b * (a + b)]) := by
  have hdet : IsUnit (!![1, b; 1, -a] : Matrix (Fin 2) (Fin 2) K).det := by
    refine isUnit_iff_ne_zero.2 ?_
    rw [det_fin_two_of]
    exact fun h0 => h (by linear_combination -h0)
  refine (congrArg (MatrixCongruent _) ?_).mp (MatrixCongruent.of_isUnit_det _ hdet)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring1

/-- A hyperbolic plane `⟨a, -a⟩` is congruent to `⟨1, -1⟩`. -/
theorem matrixCongruent_pair_hyperbolic {K : Type*} [Field K] [CharZero K] {a : K} (h : a ≠ 0) :
    MatrixCongruent (diagonal ![a, -a]) (diagonal ![1, -1]) := by
  set x : K := (1 / a + 1) / 2 with hx
  set y : K := (1 / a - 1) / 2 with hy
  have hxy : a * x ^ 2 - a * y ^ 2 = 1 := by rw [hx, hy]; field_simp; ring
  have hdet : IsUnit (!![x, y; y, x] : Matrix (Fin 2) (Fin 2) K).det := by
    refine isUnit_iff_ne_zero.2 ?_
    rw [det_fin_two_of]
    exact fun h0 => one_ne_zero (α := K) (by linear_combination a * h0 - hxy)
  refine (congrArg (MatrixCongruent _) ?_).mp (MatrixCongruent.of_isUnit_det _ hdet)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination hxy | linear_combination -hxy

/-- Replace two entries of a representative by a congruent pair. -/
theorem StablyRepresents.replace_pair {A : Matrix m m ℤ} {a b a' b' : ℤ} {r : Multiset ℤ}
    (hs : StablyRepresents A (a ::ₘ b ::ₘ r))
    (h : MatrixCongruent (diagonal ![(a : ℚ), b]) (diagonal ![(a' : ℚ), b'])) :
    StablyRepresents A (a' ::ₘ b' ::ₘ r) := by
  obtain ⟨k, e, he, d, hd, hc⟩ := hs
  obtain ⟨i, rfl, hi⟩ := exists_index_of_map_univ_eq_cons hd
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 (hi ▸ Multiset.mem_cons_self b r : b ∈ _)
  have hji : j ≠ i := Finset.ne_of_mem_erase (show j ∈ Finset.univ.erase i from hj)
  refine ⟨k, e, he, Function.update (Function.update d i a') j b', ?_, hc.trans ?_⟩
  · have hr : ((Finset.univ.erase i).erase j).val.map d = r := by
      refine (Multiset.cons_inj_right (d j)).1 (Eq.trans ?_ hi)
      rw [← Multiset.map_cons, Finset.erase_val _ j, Multiset.cons_erase hj]
    have hu : Finset.univ.val = i ::ₘ j ::ₘ ((Finset.univ.erase i).erase j).val := by
      rw [Finset.erase_val _ j, Multiset.cons_erase hj, Finset.erase_val,
        Multiset.cons_erase (Finset.mem_univ i)]
    rw [hu, Multiset.map_cons, Multiset.map_cons, Function.update_of_ne hji.symm,
      Function.update_self, Function.update_self, ← hr]
    refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun x hx => ?_))
    rw [Finset.mem_val, Finset.mem_erase, Finset.mem_erase] at hx
    rw [Function.update_of_ne hx.1, Function.update_of_ne hx.2.1]
  · refine (congrArg (MatrixCongruent _) (congrArg diagonal ?_)).mp
      (matrixCongruent_diagonal_pair (fun x => (d x : ℚ)) hji.symm h)
    funext x
    simp only [Function.update_apply]
    split_ifs <;> rfl

/-- A representative keeps its property when an entry is multiplied by a non-zero square. -/
theorem StablyRepresents.replace_single {A : Matrix m m ℤ} {a a' : ℤ} {r : Multiset ℤ}
    (hs : StablyRepresents A (a ::ₘ r)) {c : ℚ} (hc : c ≠ 0) (h : (a' : ℚ) = a * c ^ 2) :
    StablyRepresents A (a' ::ₘ r) := by
  obtain ⟨k, e, he, d, hd, hcg⟩ := hs
  obtain ⟨i, rfl, hi⟩ := exists_index_of_map_univ_eq_cons hd
  refine ⟨k, e, he, Function.update d i a', ?_, hcg.trans ?_⟩
  · rw [← Multiset.cons_erase (show i ∈ Finset.univ.val from Finset.mem_univ i), Multiset.map_cons,
      Function.update_self, ← hi, Finset.erase_val]
    refine congrArg _ (Multiset.map_congr rfl fun x hx => Function.update_of_ne ?_ _ _)
    exact (((Finset.univ (α := m ⊕ Fin k)).nodup.mem_erase_iff).1 hx).1
  · refine (congrArg (MatrixCongruent _) (congrArg diagonal ?_)).mp
      (matrixCongruent_diagonal_mul_sq (fun x => (d x : ℚ)) (Function.update (fun _ => 1) i c)
        fun x => by by_cases hx : x = i <;> simp [hx, hc])
    funext x
    by_cases hx : x = i <;> simp [hx, h]

/-- The pair `1, -1` may be added to a representative. -/
theorem StablyRepresents.add_unit {A : Matrix m m ℤ} {s : Multiset ℤ}
    (hs : StablyRepresents A s) : StablyRepresents A (1 ::ₘ -1 ::ₘ s) := by
  obtain ⟨k, e, he, d, hd, hc⟩ := hs
  let u : Fin 2 → ℤ := ![1, -1]
  let ψ : m ⊕ Fin (k + 2) ≃ (m ⊕ Fin k) ⊕ Fin 2 :=
    ((Equiv.refl m).sumCongr finSumFinEquiv.symm).trans (Equiv.sumAssoc m (Fin k) (Fin 2)).symm
  let e' : Fin (k + 2) → ℤ := fun i => Sum.elim e u (finSumFinEquiv.symm i)
  refine ⟨k + 2, e', fun i => ?_, Sum.elim d u ∘ ψ, ?_, ?_⟩
  · rcases h : finSumFinEquiv.symm i with x | x
    · simpa [e', h] using he x
    · fin_cases x <;> simp [e', h, u]
  · rw [← Multiset.map_map, ← Finset.map_univ_equiv ψ.symm, Finset.map_val, Multiset.map_map]
    have hu : (Finset.univ : Finset ((m ⊕ Fin k) ⊕ Fin 2)).val =
        Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr := rfl
    rw [Multiset.map_map, show ((Sum.elim d u ∘ ψ) ∘ ψ.symm.toEmbedding) = Sum.elim d u from
      funext fun x => by simp, hu, Multiset.map_add, Multiset.map_map, Multiset.map_map,
      Sum.elim_comp_inl, Sum.elim_comp_inr, hd]
    rw [add_comm]
    simp [u, Fin.univ_val_map, ← Multiset.cons_coe, Multiset.cons_add]
  · have hA : (fromBlocks A 0 0 (diagonal e')) =
        (fromBlocks (fromBlocks A 0 0 (diagonal e)) 0 0 (diagonal u)).submatrix ψ ψ := by
      ext (a | a) (b | b)
      · simp [ψ]
      · rcases hb : finSumFinEquiv.symm b with y | y <;> simp [ψ, hb]
      · rcases ha : finSumFinEquiv.symm a with x | x <;> simp [ψ, ha]
      · rcases ha : finSumFinEquiv.symm a with x | x <;>
          rcases hb : finSumFinEquiv.symm b with y | y <;>
          simp [ψ, e', ha, hb, diagonal_apply, ← finSumFinEquiv.symm.injective.eq_iff]
    rw [hA, ← submatrix_map]
    refine (MatrixCongruent.of_equiv _ ψ).symm.trans ?_
    rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
      diagonal_map (map_zero _)]
    refine (hc.fromBlocks (MatrixCongruent.refl _)).trans ?_
    rw [fromBlocks_diagonal]
    refine (MatrixCongruent.of_equiv _ ψ).trans ?_
    rw [submatrix_diagonal_equiv]
    refine (congrArg (MatrixCongruent _) (congrArg diagonal ?_)).mp (MatrixCongruent.refl _)
    funext x
    rcases hx : ψ x with y | y <;> simp [hx, Function.comp_apply]

/-- The moves keep representatives. -/
theorem StablyRepresents.of_moves {A : Matrix m m ℤ} {s t : Multiset ℤ}
    (hs : StablyRepresents A s) (h : DiagonalMoves s t) : StablyRepresents A t := by
  induction h with
  | refl => exact hs
  | tail _ h ih =>
    cases h with
    | @pair a b hab r =>
      refine ih.replace_pair ?_
      push_cast
      exact matrixCongruent_pair_add (by exact_mod_cast hab)
    | @mulSq a k hk r => exact ih.replace_single (c := (k : ℚ)) (by exact_mod_cast hk) (by simp)
    | @divSq a k hk r =>
      have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
      exact ih.replace_single (c := (k : ℚ)⁻¹) (inv_ne_zero hk') (by push_cast; field_simp)
    | unit r => exact ih.add_unit
    | @hyperbolic a ha r =>
      refine ih.replace_pair ?_
      push_cast
      exact matrixCongruent_pair_hyperbolic (by exact_mod_cast ha)
    | @expand a ha r =>
      refine ih.replace_pair ?_
      push_cast
      exact (matrixCongruent_pair_hyperbolic (by exact_mod_cast ha)).symm

/-- A non-degenerate symmetric integral matrix represents non-zero integers stably. -/
theorem exists_stablyRepresents (A : Matrix m m ℤ) (hA : A.IsSymm) (hdet : A.det ≠ 0) :
    ∃ s : Multiset ℤ, (∀ x ∈ s, x ≠ 0) ∧ StablyRepresents A s := by
  let A₀ : Matrix (m ⊕ Fin 0) (m ⊕ Fin 0) ℚ :=
    (fromBlocks A 0 0 (diagonal Fin.elim0)).map (Int.castRingHom ℚ)
  have hs : A₀ᵀ = A₀ := by
    show ((fromBlocks A 0 0 (diagonal Fin.elim0)).map (Int.castRingHom ℚ))ᵀ = _
    rw [← transpose_map, fromBlocks_transpose, hA.eq, transpose_zero, transpose_zero,
      diagonal_transpose]
  have hdet₀ : A₀.det ≠ 0 := by
    show ((Int.castRingHom ℚ).mapMatrix (fromBlocks A 0 0 (diagonal Fin.elim0))).det ≠ 0
    rw [← RingHom.map_det, det_fromBlocks_zero₂₁, det_diagonal]
    simpa using hdet
  let B := Matrix.toBilin' A₀
  have hB : LinearMap.IsSymm B := ⟨fun x y => by
    simp only [B, Matrix.toBilin'_apply', RingHom.id_apply]
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]⟩
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  let b : Module.Basis (m ⊕ Fin 0) ℚ (m ⊕ Fin 0 → ℚ) :=
    v.reindex ((finCongr (Module.finrank_fintype_fun_eq_card ℚ)).trans (Fintype.equivFin _).symm)
  let P : Matrix (m ⊕ Fin 0) (m ⊕ Fin 0) ℚ := (Pi.basisFun ℚ _).toMatrix b
  have : Invertible P := Module.Basis.invertibleToMatrix _ b
  have hP : IsUnit P.det := isUnit_det_of_invertible P
  let a : m ⊕ Fin 0 → ℚ := fun i => B (b i) (b i)
  have hc : Pᵀ * A₀ * P = diagonal a := by
    rw [show A₀ = LinearMap.BilinForm.toMatrix (Pi.basisFun ℚ _) B by
      rw [LinearMap.BilinForm.toMatrix_basisFun]; simp [B]]
    rw [LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, diagonal_apply]
    split_ifs with hij
    · rw [hij]
    · simp only [b, Module.Basis.reindex_apply]
      exact hv fun he => hij (Equiv.injective _ he)
  have hcong : MatrixCongruent A₀ (diagonal a) := hc ▸ MatrixCongruent.of_isUnit_det A₀ hP
  have ha : ∀ i, a i ≠ 0 := by
    intro i hi
    have h := congrArg Matrix.det hc
    rw [det_mul, det_mul, det_transpose, det_diagonal,
      Finset.prod_eq_zero (Finset.mem_univ i) hi] at h
    exact mul_ne_zero (mul_ne_zero hP.ne_zero hdet₀) hP.ne_zero h
  let d : m ⊕ Fin 0 → ℤ := fun i => (a i).num * (a i).den
  refine ⟨Finset.univ.val.map d, fun x hx => ?_, 0, Fin.elim0, fun i => i.elim0, d, rfl, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact mul_ne_zero (Rat.num_ne_zero.2 (ha i)) (by exact_mod_cast (a i).den_ne_zero)
  · refine hcong.trans ((congrArg (MatrixCongruent _) (congrArg diagonal ?_)).mp
      (matrixCongruent_diagonal_mul_sq a (fun i => ((a i).den : ℚ))
        fun i => by exact_mod_cast (a i).den_ne_zero))
    funext i
    simp only [d, Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num (a i)]
    ring

end Canon
