/-
The contraction of the Grassmann variables of a trivalent graph.
-/
import Canon.StatementNotions.FeynmanRules
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The contraction of the Grassmann variables of a graph

In the Feynman amplitude of a trivalent graph the indices of the Lie algebra are generators of a
Grassmann algebra with one copy of the Lie algebra for each vertex.  The contractions at the
vertices make of a product of as many generators as there are half-edges a determinant.  If the
half-edges are given slots, three at each vertex, the result is the product over the vertices of the
structure constants, up to the sign of the order of the half-edges and the factor `(-36)^n`.

## Main results

* `StatementNotions.AxelrodSinger.prod_contractLeft_ιMulti`: the contraction of a product of vectors
  with as many functionals.
* `StatementNotions.AxelrodSinger.totalTrace_eq`: the projections in the contractions at the vertices
  may be left out.
* `StatementNotions.AxelrodSinger.totalTrace_prod`: the contraction of the generators of a graph.

This file contains lemmas and auxiliary definitions only.
-/

open Module ExteriorAlgebra

noncomputable section

namespace StatementNotions.AxelrodSinger

section Contraction

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The contraction of a product of vectors with a functional. -/
theorem contractLeft_ιMulti (d : Dual ℝ W) {k : ℕ} (m : Fin (k + 1) → W) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ W)) d (ιMulti ℝ (k + 1) m) =
      ∑ j : Fin (k + 1), ((-1) ^ (j : ℕ) * d (m j)) • ιMulti ℝ k (m ∘ j.succAbove) := by
  induction k with
  | zero =>
    rw [ιMulti_succ_apply, ιMulti_zero_apply, mul_one]
    simp [ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι, Algebra.algebraMap_eq_smul_one]
  | succ k ih =>
    rw [ιMulti_succ_apply]
    erw [CliffordAlgebra.contractLeft_ι_mul]
    rw [Fin.sum_univ_succ, sub_eq_add_neg]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_mul]
      rfl
    · erw [ih]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ιMulti_succ_apply (m ∘ j.succ.succAbove), mul_smul_comm, ← neg_smul]
      congr 1
      · simp only [Fin.val_succ, pow_succ, Matrix.vecTail, Function.comp_apply]
        ring
      · congr 2
        funext i
        simp [Matrix.vecTail]

/-- **The contraction of a product of vectors with as many functionals** is a determinant. -/
theorem prod_contractLeft_ιMulti {k : ℕ} (d : Fin k → Dual ℝ W) (m : Fin k → W) :
    algebraMapInv ((List.ofFn fun i => (CliffordAlgebra.contractLeft
      (Q := (0 : QuadraticForm ℝ W)) (d i) : Module.End ℝ (ExteriorAlgebra ℝ W))).prod
        (ιMulti ℝ k m)) =
      (-1) ^ (k * (k - 1) / 2) * (Matrix.of fun i j => d i (m j)).det := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      Module.End.mul_apply, contractLeft_ιMulti, map_sum, map_sum,
      Matrix.det_succ_row _ (Fin.last k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
      rw [← Nat.triangle_succ, Nat.add_sub_cancel, Nat.mul_comm]
    have h2 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    have h3 : (Matrix.of fun i j => d i (m j)).submatrix (Fin.last k).succAbove j.succAbove =
        Matrix.of fun i j' => d i.castSucc ((m ∘ j.succAbove) j') := by
      ext i i'
      simp
    rw [map_smul, map_smul, ih, smul_eq_mul, h1, Fin.val_last, pow_add, pow_add, h3,
      Matrix.of_apply]
    linear_combination (-(-1 : ℝ) ^ (j : ℕ) * d (Fin.last k) (m j) * (-1) ^ (k * (k - 1) / 2) *
      (Matrix.of fun i j' => d i.castSucc ((m ∘ j.succAbove) j')).det) * h2

/-- The contraction of an image is the image of the contraction with the composite functional. -/
theorem contractLeft_map {W' : Type*} [AddCommGroup W'] [Module ℝ W'] (f : W →ₗ[ℝ] W')
    (d : Dual ℝ W') (z : ExteriorAlgebra ℝ W) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ W')) d (ExteriorAlgebra.map f z) =
      ExteriorAlgebra.map f
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ W)) (d ∘ₗ f) z) := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [AlgHom.commutes]
    erw [CliffordAlgebra.contractLeft_algebraMap, CliffordAlgebra.contractLeft_algebraMap]
    rw [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m hx =>
    have h : ∀ y, ExteriorAlgebra.map f (CliffordAlgebra.ι 0 m * y) =
        CliffordAlgebra.ι 0 (f m) * ExteriorAlgebra.map f y := fun y =>
      (map_mul _ _ _).trans (congrArg (· * _) (ExteriorAlgebra.map_apply_ι f m))
    rw [h, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul, map_sub,
      map_smul, hx, h]
    rfl

/-- A product over pairs of indices in their order. -/
theorem prod_ofFn_finProdFinEquiv {A : Type*} [Monoid A] {k l : ℕ} (F : Fin k × Fin l → A) :
    (List.ofFn fun i => F (finProdFinEquiv.symm i)).prod =
      (List.ofFn fun i => (List.ofFn fun j => F (i, j)).prod).prod := by
  rw [List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  congr 2
  funext i
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => congrArg F ?_)
  rw [Equiv.symm_apply_eq]
  ext
  simp [finProdFinEquiv, mul_comm, add_comm]

end Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {V N n : ℕ} {B : LinearMap.BilinForm ℝ E} {T : Basis (Fin N) ℝ E}

section Trace

variable (I G)

/-- The contraction with the structure constants at the vertex `i`, without the projection. -/
def vertexContraction (B : LinearMap.BilinForm ℝ E) (T : Basis (Fin N) ℝ E) (i : Fin V) :
    Module.End ℝ (ExteriorAlgebra ℝ (Fin V → E)) :=
  ∑ t : Fin N × Fin N × Fin N, bracketConstant I G B T t.1 t.2.1 t.2.2 •
    (vertexDerivative T i t.1 * vertexDerivative T i t.2.1 * vertexDerivative T i t.2.2)

variable (E V) in
/-- The projection that forgets the copy `k`. -/
def forgetVertex (k : Fin V) : (Fin V → E) →ₗ[ℝ] (Fin V → E) :=
  LinearMap.pi fun j => if j = k then 0 else LinearMap.proj j

theorem vertexTrace_eq (i : Fin V) : vertexTrace I G B T i =
    (ExteriorAlgebra.map (forgetVertex E V i)).toLinearMap * vertexContraction I G B T i := by
  rw [vertexTrace, vertexContraction, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The contraction at a vertex commutes with the projections at the others. -/
theorem vertexContraction_map {i k : Fin V} (h : i ≠ k) (z : ExteriorAlgebra ℝ (Fin V → E)) :
    vertexContraction I G B T i (ExteriorAlgebra.map (forgetVertex E V k) z) =
      ExteriorAlgebra.map (forgetVertex E V k) (vertexContraction I G B T i z) := by
  have hi : ∀ (a : Fin N) (z : ExteriorAlgebra ℝ (Fin V → E)),
      vertexDerivative T i a (ExteriorAlgebra.map (forgetVertex E V k) z) =
        ExteriorAlgebra.map (forgetVertex E V k) (vertexDerivative T i a z) := by
    intro a z
    have hd : (T.coord a ∘ₗ LinearMap.proj i) ∘ₗ forgetVertex E V k =
        T.coord a ∘ₗ LinearMap.proj i :=
      LinearMap.ext fun v => by simp [forgetVertex, h]
    rw [vertexDerivative, contractLeft_map, hd]
  simp only [vertexContraction, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, hi,
    map_sum, map_smul]

/-- **The projections in the contractions at the vertices may be left out.** -/
theorem totalTrace_eq (z : ExteriorAlgebra ℝ (Fin V → E)) : totalTrace I G B T z =
    algebraMapInv ((List.ofFn fun i : Fin V => vertexContraction I G B T i).prod z) := by
  have key : ∀ l : List (Fin V), l.Nodup → ∀ ψ : ExteriorAlgebra ℝ (Fin V → E) →ₗ[ℝ] ℝ,
      (∀ i ∈ l, ∀ z, ψ (ExteriorAlgebra.map (forgetVertex E V i) z) = ψ z) → ∀ z,
      ψ ((l.map fun i => vertexTrace I G B T i).prod z) =
        ψ ((l.map fun i => vertexContraction I G B T i).prod z) := by
    intro l hl
    induction l with
    | nil => intro ψ _ z; simp
    | cons a l ih =>
      intro ψ hψ z
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply,
        Module.End.mul_apply, vertexTrace_eq, Module.End.mul_apply, AlgHom.toLinearMap_apply,
        hψ a (by simp)]
      refine ih hl.2 (ψ ∘ₗ vertexContraction I G B T a) (fun i hi z => ?_) z
      rw [LinearMap.comp_apply, vertexContraction_map I G (fun h : a = i => hl.1 (h ▸ hi)),
        hψ i (List.mem_cons_of_mem _ hi)]
      rfl
  rw [totalTrace, List.ofFn_eq_map, List.ofFn_eq_map]
  refine key (List.finRange V) (List.nodup_finRange V) algebraMapInv.toLinearMap (fun i _ z => ?_) z
  have : algebraMapInv.comp (ExteriorAlgebra.map (forgetVertex E V i)) =
      (algebraMapInv : ExteriorAlgebra ℝ (Fin V → E) →ₐ[ℝ] ℝ) :=
    ExteriorAlgebra.hom_ext (LinearMap.ext fun v => by simp [algebraMapInv])
  exact DFunLike.congr_fun this z

/-- The product of the contractions at the vertices, expanded over the colourings of the slots. -/
theorem prod_vertexContraction :
    (List.ofFn fun i : Fin V => vertexContraction I G B T i).prod =
      ∑ r : Fin V × Fin 3 → Fin N,
        (∏ v, bracketConstant I G B T (r (v, 0)) (r (v, 1)) (r (v, 2))) •
          (List.ofFn fun k : Fin (V * 3) => vertexDerivative T (finProdFinEquiv.symm k).1
            (r (finProdFinEquiv.symm k))).prod := by
  simp only [vertexContraction]
  rw [← MultilinearMap.mkPiAlgebraFin_apply (R := ℝ), MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ, MultilinearMap.mkPiAlgebraFin_apply]
  let e : (Fin V × Fin 3 → Fin N) ≃ (Fin V → Fin N × Fin N × Fin N) :=
    { toFun := fun r v => (r (v, 0), r (v, 1), r (v, 2))
      invFun := fun r s => ![(r s.1).1, (r s.1).2.1, (r s.1).2.2] s.2
      left_inv := fun r => by
        funext s
        obtain ⟨v, i⟩ := s
        fin_cases i <;> rfl
      right_inv := fun r => rfl }
  refine (Fintype.sum_equiv e _ _ fun r => ?_).symm
  congr 1
  rw [prod_ofFn_finProdFinEquiv fun s => vertexDerivative T s.1 (r s)]
  congr 2

end Trace

/-- The numbering of the slots at the vertices by the ends of the edges, both in their orders. -/
def standardSlot (n : ℕ) : Fin (3 * n) × Fin 2 ≃ Fin (2 * n) × Fin 3 :=
  (finProdFinEquiv.trans (finCongr (by omega))).trans finProdFinEquiv.symm

/-- The contraction of a product of vectors, two for each edge. -/
theorem totalTrace_prod_ι (m : Fin (3 * n) × Fin 2 → Fin (2 * n) → E) :
    totalTrace I G B T (List.ofFn fun e : Fin (3 * n) =>
        ExteriorAlgebra.ι ℝ (m (e, 0)) * ExteriorAlgebra.ι ℝ (m (e, 1))).prod =
      (-1) ^ n * ∑ r : Fin (2 * n) × Fin 3 → Fin N,
        (∏ v, bracketConstant I G B T (r (v, 0)) (r (v, 1)) (r (v, 2))) *
          (Matrix.of fun h' h =>
            T.coord (r (standardSlot n h')) (m h (standardSlot n h').1)).det := by
  have h1 : (List.ofFn fun e : Fin (3 * n) =>
      ExteriorAlgebra.ι ℝ (m (e, 0)) * ExteriorAlgebra.ι ℝ (m (e, 1))).prod =
      ιMulti ℝ (3 * n * 2) fun k => m (finProdFinEquiv.symm k) := by
    rw [ιMulti_apply, prod_ofFn_finProdFinEquiv fun h => ExteriorAlgebra.ι ℝ (m h)]
    congr 2
    funext e
    simp
  rw [h1, totalTrace_eq, prod_vertexContraction, LinearMap.sum_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [LinearMap.smul_apply, map_smul, smul_eq_mul, mul_left_comm]
  congr 1
  have key : ∀ {k k' : ℕ} (h : k = k') (d : Fin k → Dual ℝ (Fin (2 * n) → E))
      (m : Fin k' → Fin (2 * n) → E), algebraMapInv ((List.ofFn fun i =>
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (Fin (2 * n) → E))) (d i) :
          Module.End ℝ (ExteriorAlgebra ℝ (Fin (2 * n) → E)))).prod (ιMulti ℝ k' m)) =
      (-1) ^ (k' * (k' - 1) / 2) * (Matrix.of fun i j => d (finCongr h.symm i) (m j)).det := by
    rintro k _ rfl d m
    exact prod_contractLeft_ιMulti d m
  refine (key (by omega : 2 * n * 3 = 3 * n * 2)
    (fun k => T.coord (r (finProdFinEquiv.symm k)) ∘ₗ LinearMap.proj (finProdFinEquiv.symm k).1)
    (fun k => m (finProdFinEquiv.symm k))).trans ?_
  congr 1
  · have h2 : 3 * n * 2 * (3 * n * 2 - 1) / 2 = n + 2 * (n * (9 * n - 2)) := by
      rw [show 3 * n * 2 * (3 * n * 2 - 1) = 3 * n * (3 * n * 2 - 1) * 2 by ring,
        Nat.mul_div_cancel _ two_pos]
      rcases n with _ | n
      · simp
      · rw [show 3 * (n + 1) * 2 - 1 = 6 * n + 5 by omega,
          show 9 * (n + 1) - 2 = 9 * n + 7 by omega]
        ring
    rw [h2, pow_add, pow_mul]
    simp
  · rw [← Matrix.det_submatrix_equiv_self finProdFinEquiv]
    congr 1
    ext h' h
    simp only [Matrix.submatrix_apply, Matrix.of_apply, LinearMap.comp_apply,
      Equiv.symm_apply_apply]
    rfl

/-- Structure constants that are antisymmetric and cyclic change by the sign under a permutation of
the three indices. -/
theorem bracketConstant_perm (hf : ∀ a b c,
      bracketConstant I G B T b a c = -bracketConstant I G B T a b c ∧
        bracketConstant I G B T b c a = bracketConstant I G B T a b c) (σ : Equiv.Perm (Fin 3))
    (c : Fin 3 → Fin N) : bracketConstant I G B T (c (σ 0)) (c (σ 1)) (c (σ 2)) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * bracketConstant I G B T (c 0) (c 1) (c 2) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing c with
  | one => simp
  | swap_mul f x y hxy ih =>
    have h := ih (c ∘ Equiv.swap x y)
    simp only [Function.comp_apply] at h
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, h, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hxy]
    have hs : bracketConstant I G B T (c (Equiv.swap x y 0)) (c (Equiv.swap x y 1))
        (c (Equiv.swap x y 2)) = -bracketConstant I G B T (c 0) (c 1) (c 2) := by
      have h01 := (hf (c 0) (c 1) (c 2)).1
      have h12 : bracketConstant I G B T (c 0) (c 2) (c 1) = _ :=
        (hf (c 1) (c 0) (c 2)).2.trans h01
      have h02 : bracketConstant I G B T (c 2) (c 1) (c 0) = _ :=
        (hf (c 1) (c 2) (c 0)).1.trans (congrArg Neg.neg (hf (c 0) (c 1) (c 2)).2)
      fin_cases x <;> fin_cases y <;> simp at hxy <;>
        simp [Equiv.swap_apply_def, h01, h12, h02]
    rw [hs]
    push_cast
    ring

/-- The contraction at one vertex of three generators. -/
theorem sum_bracketConstant_mul_det (hf : ∀ a b c,
      bracketConstant I G B T b a c = -bracketConstant I G B T a b c ∧
        bracketConstant I G B T b c a = bracketConstant I G B T a b c) (c : Fin 3 → Fin N) :
    ∑ r : Fin 3 → Fin N, bracketConstant I G B T (r 0) (r 1) (r 2) *
        (Matrix.of fun i j => if r i = c j then (1 : ℝ) else 0).det =
      6 * bracketConstant I G B T (c 0) (c 1) (c 2) := by
  simp only [Matrix.det_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ σ : Equiv.Perm (Fin 3), ∑ r : Fin 3 → Fin N,
      bracketConstant I G B T (r 0) (r 1) (r 2) * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, (Matrix.of fun i j => if r i = c j then (1 : ℝ) else 0) (σ i) i) =
      bracketConstant I G B T (c 0) (c 1) (c 2) := by
    intro σ
    rw [Finset.sum_eq_single fun i => c (σ.symm i)]
    · rw [bracketConstant_perm hf, Finset.prod_eq_one fun i _ => by simp, mul_one,
        Equiv.Perm.sign_symm, mul_right_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    · intro r _ hr
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
      rw [Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) (by simp [hi]), mul_zero, mul_zero]
    · simp
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

/-- **The contraction of the generators of a trivalent graph.**  The ends of the edges are given
slots, three at each vertex, by `β`, and the slots are coloured by `c`. -/
theorem totalTrace_prod (hf : ∀ a b c,
      bracketConstant I G B T b a c = -bracketConstant I G B T a b c ∧
        bracketConstant I G B T b c a = bracketConstant I G B T a b c)
    (β : Fin (3 * n) × Fin 2 ≃ Fin (2 * n) × Fin 3) (c : Fin (2 * n) × Fin 3 → Fin N) :
    totalTrace I G B T (List.ofFn fun e : Fin (3 * n) =>
        vertexGenerator T (β (e, 0)).1 (c (β (e, 0))) *
          vertexGenerator T (β (e, 1)).1 (c (β (e, 1)))).prod =
      (-36) ^ n * ((Equiv.Perm.sign (β.trans (standardSlot n).symm) : ℤ) : ℝ) *
        ∏ v, bracketConstant I G B T (c (v, 0)) (c (v, 1)) (c (v, 2)) := by
  refine (totalTrace_prod_ι fun h => Pi.single (β h).1 (T (c (β h)))).trans ?_
  have h1 : ∀ r : Fin (2 * n) × Fin 3 → Fin N, (Matrix.of fun h' h =>
      T.coord (r (standardSlot n h')) (Pi.single (M := fun _ => E) (β h).1 (T (c (β h)))
        (standardSlot n h').1)).det =
      ((Equiv.Perm.sign (β.trans (standardSlot n).symm) : ℤ) : ℝ) *
        ∏ v, (Matrix.of fun i j => if r (v, i) = c (v, j) then (1 : ℝ) else 0).det := by
    intro r
    rw [← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self
      ((standardSlot n).trans (Equiv.prodComm _ _)), ← Matrix.det_permute']
    congr 1
    ext h' h
    have h2 : ∀ s s' : Fin (2 * n) × Fin 3, T.coord (r s')
        (Pi.single (M := fun _ => E) s.1 (T (c s)) s'.1) =
        if s'.1 = s.1 then if r (s'.1, s'.2) = c (s'.1, s.2) then (1 : ℝ) else 0 else 0 := by
      rintro ⟨v, i⟩ ⟨v', j⟩
      by_cases hv : v' = v
      · subst hv
        simp [Finsupp.single_apply, eq_comm]
      · simp [hv]
    simpa [Matrix.blockDiagonal_apply] using h2 (β h) (standardSlot n h')
  have h2 : ∑ r : Fin (2 * n) × Fin 3 → Fin N,
      ∏ v, (bracketConstant I G B T (r (v, 0)) (r (v, 1)) (r (v, 2)) *
        (Matrix.of fun i j => if r (v, i) = c (v, j) then (1 : ℝ) else 0).det) =
      36 ^ n * ∏ v, bracketConstant I G B T (c (v, 0)) (c (v, 1)) (c (v, 2)) := by
    refine (Equiv.sum_comp (Equiv.curry _ _ _).symm _).symm.trans ?_
    refine (Fintype.prod_sum fun v (t : Fin 3 → Fin N) =>
      bracketConstant I G B T (t 0) (t 1) (t 2) *
        (Matrix.of fun i j => if t i = c (v, j) then (1 : ℝ) else 0).det).symm.trans ?_
    simp only [sum_bracketConstant_mul_det hf fun i => c (_, i), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    norm_num
  simp only [Finset.prod_mul_distrib] at h2
  simp only [h1, mul_left_comm _ ((Equiv.Perm.sign _ : ℤ) : ℝ)]
  rw [← Finset.mul_sum, h2, show (-36 : ℝ) ^ n = (-1) ^ n * 36 ^ n by rw [← mul_pow]; norm_num]
  ring

end StatementNotions.AxelrodSinger

end
