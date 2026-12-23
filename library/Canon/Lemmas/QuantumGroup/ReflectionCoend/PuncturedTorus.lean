/-
The quantum differential operators of a loop are the moduli algebra of the punctured torus.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ColumnEquations
import Canon.Lemmas.QuantumGroup.ReflectionCoend.SurfaceLoop
import Canon.Lemmas.ShortProofs.QuiverFinite.BlockCrossing
import Canon.Lemmas.ShortProofs.QuiverFinite.Straightening

/-!
# Quantum differential operators of a loop and the punctured torus

At a root of unity of odd order the localised algebra `D_q(N)°` of a loop is the moduli algebra of
the torus with one hole for `GL_N`: both are the ordered products of two reflection equation
algebras.

* `QuantumGroup.LocalizedQuantumQuiverAlgebra.exists_algEquiv_moduliAlgebra`: the isomorphism.
* `QuantumGroup.LocalizedQuantumQuiverAlgebra.nontrivial_and_subsingleton_of_printed`: the loop
  relation of `D` needs the R-matrix on both sides.
-/

open SourceTargetQuiver TensorProduct ChainFactorization FurtherNotions.ModuliAlgebra
open FurtherTheory.CharacterVariety QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius
open ShortProofs ShortProofs.CharacterVariety.Model
open ShortProofs.QuiverFinite (crossSpan scalar_mul_mem mul_scalar_mem legTwo_scalar_legOne_mem
  mem_of_smul_add_mem smul_mem_of_tower mem_crossSpan_loop adjoin_union_le_mul)
open ShortProofs.CharacterVariety.Vacuum (loopEntries)
open scoped Kronecker

noncomputable section

namespace QuantumGroup.ReflectionCoend

/-- The exchange of two elements of a group gives those of their inverses. -/
theorem exchange_inverses {H : Type*} [Group H] {r s a d : H}
    (h : s * d * r * a = a * s * d * s⁻¹) :
    d⁻¹ * s⁻¹ * a = r * (a * s * d⁻¹) * s⁻¹ ∧ d * s⁻¹ * a⁻¹ = s⁻¹ * (a⁻¹ * s * d) * r ∧
      d⁻¹ * s⁻¹ * a⁻¹ = s⁻¹ * (a⁻¹ * r⁻¹ * d⁻¹) * s⁻¹ := by
  have h1 : d⁻¹ * s⁻¹ * a = r * (a * s * d⁻¹) * s⁻¹ := by
    have := congrArg (fun z => (s * d)⁻¹ * z * (s * d⁻¹ * s⁻¹)) h
    simpa [mul_assoc] using this.symm
  refine ⟨h1, ?_, ?_⟩
  · have := congrArg (fun z => s⁻¹ * a⁻¹ * z * a⁻¹) h
    simpa [mul_assoc] using this.symm
  · have := congrArg (fun z => s⁻¹ * a⁻¹ * r⁻¹ * z * a⁻¹) h1
    simpa [mul_assoc] using this.symm

section Cross

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N : ℕ}

/-- Matrices that move past each other with the R-matrix between them do so linearly. -/
theorem mem_crossSpan_of_eq {P P' : Matrix (Fin N) (Fin N) B}
    {K₁ K₂ K₃ : Matrix (Fin N × Fin N) (Fin N × Fin N) k}
    (h : legOne P' N * rMat21 q⁻¹ N * legTwo N P = K₁.map (algebraMap k B) *
      (legTwo N P * K₂.map (algebraMap k B) * legOne P' N) * K₃.map (algebraMap k B))
    (i j a b : Fin N) : P' i j * P a b ∈ crossSpan k P P' := by
  have hmem : ∀ x y, (legTwo N P' * rMat q⁻¹ N * legOne P N :
      Matrix (Fin N × Fin N) (Fin N × Fin N) B) x y ∈ crossSpan k P P' := fun x y => by
    have e : (legTwo N P' * rMat q⁻¹ N * legOne P N : Matrix _ _ B) =
        (legOne P' N * rMat21 q⁻¹ N * legTwo N P).submatrix Prod.swap Prod.swap := by
      rw [swap_mul, swap_mul, swap_rMat21, kronecker_one_submatrix_swap,
        one_kronecker_submatrix_swap]
    rw [e, h, Matrix.submatrix_apply]
    exact mul_scalar_mem _ (scalar_mul_mem _ fun _ _ => legTwo_scalar_legOne_mem P P' _ _ _) _ _
  induction a using Fin.strong_induction_on generalizing i j b with
  | _ a ih =>
    have e := hmem (a, i) (b, j)
    rw [dx_apply] at e
    refine mem_of_smul_add_mem (QuiverFrobenius.glRDiag_ne_zero q⁻¹ a j) e ?_
    split_ifs
    · refine Submodule.sum_mem _ fun s _ => ?_
      by_cases hs : s < a
      · exact smul_mem_of_tower _ (ih s hs _ _ _)
      · rw [glROff, if_neg hs, zero_smul]
        exact zero_mem _
    · exact zero_mem _

/-- In a loop with inverse matrices these move past the matrices as well. -/
theorem mem_crossSpan_inverses {A D A' D' : Matrix (Fin N) (Fin N) B} (h : IsLoopPair q A D)
    (hA : A * A' = 1) (hA' : A' * A = 1) (hD : D * D' = 1) (hD' : D' * D = 1) (i j a b : Fin N) :
    D' i j * A a b ∈ crossSpan k A D' ∧ D i j * A' a b ∈ crossSpan k A' D ∧
      D' i j * A' a b ∈ crossSpan k A' D' := by
  let r : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
    ⟨rMat q N, rMat q⁻¹ N, rMat_mul_inv q N, rMat_inv_mul q N⟩
  let s : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
    ⟨rMat21 q N, rMat21 q⁻¹ N, rMat21_mul_inv q N, rMat21_inv_mul q N⟩
  let x : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
    ⟨legTwo N A, legTwo N A', by rw [one_kronecker_mul, hA, Matrix.one_kronecker_one], by
      rw [one_kronecker_mul, hA', Matrix.one_kronecker_one]⟩
  let d : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
    ⟨legOne D N, legOne D' N, by rw [kronecker_one_mul, hD, Matrix.one_kronecker_one], by
      rw [kronecker_one_mul, hD', Matrix.one_kronecker_one]⟩
  obtain ⟨h1, h2, h3⟩ := exchange_inverses (r := r) (s := s) (a := x) (d := d) (Units.ext h.da)
  have hR (p : kˣ) : (rMat21 p N : Matrix _ _ B) =
      ((glRMatrix p N).submatrix Prod.swap Prod.swap).map (algebraMap k B) :=
    Matrix.submatrix_map _ _ _ _
  refine ⟨mem_crossSpan_of_eq (q := q) (K₁ := glRMatrix q N)
      (K₂ := (glRMatrix q N).submatrix Prod.swap Prod.swap)
      (K₃ := (glRMatrix q⁻¹ N).submatrix Prod.swap Prod.swap) ?_ i j a b,
    mem_crossSpan_of_eq (q := q) (K₁ := (glRMatrix q⁻¹ N).submatrix Prod.swap Prod.swap)
      (K₂ := (glRMatrix q N).submatrix Prod.swap Prod.swap) (K₃ := glRMatrix q N) ?_ i j a b,
    mem_crossSpan_of_eq (q := q) (K₁ := (glRMatrix q⁻¹ N).submatrix Prod.swap Prod.swap)
      (K₂ := glRMatrix q⁻¹ N) (K₃ := (glRMatrix q⁻¹ N).submatrix Prod.swap Prod.swap) ?_ i j a b⟩
  · rw [← hR q, ← hR q⁻¹]
    exact congrArg Units.val h1
  · rw [← hR q, ← hR q⁻¹]
    exact congrArg Units.val h2
  · rw [← hR q⁻¹]
    exact congrArg Units.val h3

variable (q N) in
/-- The two matrices of the quantum differential operators of a loop give the reflection equation
algebra twice, and the products of the two images are everything. -/
theorem exists_algHom_reflection :
    ∃ i j : ReflectionAlgebra q N →ₐ[k] LocalizedQuantumQuiverAlgebra q oneLoop fun _ => N,
      (reflGen q N).map i = LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inl 0) ∧
        (reflGen q N).map j = LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inr 0) ∧
          Subalgebra.toSubmodule i.range * Subalgebra.toSubmodule j.range = ⊤ := by
  let A := LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inl 0)
  let D := LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inr 0)
  let A' := genSourceInv q oneLoop (fun _ => N) 0
  let D' := genTargetInv q oneLoop (fun _ => N) 0
  have hf := isLocalizedFamily_gen (q := q) (Q := oneLoop) (d := fun _ => N)
  have h : IsLoopPair q A D := hf.loop 0 rfl
  have hA : A * A' = 1 := hf.source_mul 0
  have hA' : A' * A = 1 := hf.mul_source 0
  have hD : D * D' = 1 := hf.target_mul 0
  have hD' : D' * D = 1 := hf.mul_target 0
  refine ⟨reflectionLift A A' h.aa hA hA', reflectionLift D D' h.dd hD hD',
    Matrix.ext fun _ _ => reflectionLift_gen _ _ _ _ _, Matrix.ext fun _ _ =>
      reflectionLift_gen _ _ _ _ _, eq_top_iff.2 ?_⟩
  let S : Set (LocalizedQuantumQuiverAlgebra q oneLoop fun _ => N) :=
    (Set.range fun u : Fin N × Fin N => A u.1 u.2) ∪ Set.range fun u : Fin N × Fin N => A' u.1 u.2
  let T : Set (LocalizedQuantumQuiverAlgebra q oneLoop fun _ => N) :=
    (Set.range fun u : Fin N × Fin N => D u.1 u.2) ∪ Set.range fun u : Fin N × Fin N => D' u.1 u.2
  have hST : (⊤ : Subalgebra k _) ≤ Algebra.adjoin k (S ∪ T) := fun x _ => by
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
    have hy : y ∈ (Algebra.adjoin k (S ∪ T)).comap (RingQuot.mkAlgHom k _) := by
      refine Algebra.adjoin_le ?_ ((FreeAlgebra.adjoin_range_ι k _).symm ▸ Algebra.mem_top)
      rintro _ ⟨⟨x | x, i, j⟩ | ⟨x, i, j⟩ | ⟨x, i, j⟩, rfl⟩ <;>
        obtain rfl : x = 0 := Subsingleton.elim _ _
      exacts [Algebra.subset_adjoin (.inl (.inl ⟨(i, j), rfl⟩)),
        Algebra.subset_adjoin (.inr (.inl ⟨(i, j), rfl⟩)),
        Algebra.subset_adjoin (.inl (.inr ⟨(i, j), rfl⟩)),
        Algebra.subset_adjoin (.inr (.inr ⟨(i, j), rfl⟩))]
    exact hy
  refine (show (⊤ : Submodule k _) ≤ _ from hST).trans ((adjoin_union_le_mul ?_).trans
    (mul_le_mul' (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)))
  · have hmono {P P' : Matrix (Fin N) (Fin N) (LocalizedQuantumQuiverAlgebra q oneLoop fun _ => N)}
        (hP : (Set.range fun u : Fin N × Fin N => P u.1 u.2) ⊆ S)
        (hP' : (Set.range fun u : Fin N × Fin N => P' u.1 u.2) ⊆ T) :
        crossSpan k P P' ≤ Submodule.span k (insert 1 S) * Submodule.span k (insert 1 T) :=
      mul_le_mul' (Submodule.span_mono (Set.insert_subset_insert hP))
        (Submodule.span_mono (Set.insert_subset_insert hP'))
    have hc := mem_crossSpan_inverses h hA hA' hD hD'
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩) _ (⟨v, rfl⟩ | ⟨v, rfl⟩)
    exacts [hmono Set.subset_union_left Set.subset_union_left (mem_crossSpan_loop k h _ _ _ _),
      hmono Set.subset_union_right Set.subset_union_left (hc _ _ _ _).2.1,
      hmono Set.subset_union_left Set.subset_union_right (hc _ _ _ _).1,
      hmono Set.subset_union_right Set.subset_union_right (hc _ _ _ _).2.2]
  all_goals
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
    exacts [⟨_, reflectionLift_gen _ _ _ _ _⟩, ⟨_, reflectionLift_inv _ _ _ _ _⟩]

end Cross

/-- A homomorphism to the moduli algebra of the punctured torus is bijective if its source consists
of the products of two algebras that it identifies with those of the loops `b` and `a`. -/
theorem bijective_of_loops {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {A L : Type*}
    [Ring A] [Algebra ℂ A] [Ring L] [Algebra ℂ L]
    {φ : L →ₐ[ℂ] moduliAlgebra D 1} {f : Fin (2 * 1) → A →ₐ[ℂ] L}
    (hf : Subalgebra.toSubmodule (f 0).range * Subalgebra.toSubmodule (f 1).range = ⊤)
    (hφ : ∀ m, Function.Injective (φ.comp (f m)))
    (hr : ∀ m, Subalgebra.toSubmodule (φ.comp (f m)).range = loopEntries D 1 (orderedLoop m)) :
    Function.Bijective φ := by
  let b := Module.Basis.ofVectorSpace ℂ A
  let b' (m : Fin (2 * 1)) : Module.Basis _ ℂ (loopEntries D 1 (orderedLoop m)) :=
    b.map ((LinearEquiv.ofInjective (φ.comp (f m)).toLinearMap (hφ m)).trans
      (LinearEquiv.ofEq _ _ (hr m)))
  let B := ((Basis.piTensorProduct b').map (LinearEquiv.ofBijective _
    (bijective_orderedProduct (D := D)))).reindex (finTwoArrowEquiv _)
  let μ : A ⊗[ℂ] A →ₗ[ℂ] L :=
    LinearMap.mul' ℂ L ∘ₗ TensorProduct.map (f 0).toLinearMap (f 1).toLinearMap
  have hμ : Function.Surjective μ := by
    refine LinearMap.range_eq_top.1 (eq_top_iff.2 (hf.ge.trans (Submodule.mul_le.2 ?_)))
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊗ₜ y, rfl⟩
  have e : φ.toLinearMap ∘ₗ μ = ((b.tensorProduct b).equiv B (Equiv.refl _)).toLinearMap :=
    (b.tensorProduct b).ext fun ⟨x, y⟩ => by
      have hB : B (x, y) = φ (f 0 (b x)) * φ (f 1 (b y)) := by
        refine (Module.Basis.reindex_apply _ _ _).trans ((congrArg (orderedProduct D 1)
          (Basis.piTensorProduct_apply b' _)).trans ((orderedProduct_tprod _).trans ?_))
        exact congrArg (φ (f 0 (b x)) * ·) (mul_one (φ (f 1 (b y))))
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply]
      refine Eq.trans ?_ hB.symm
      rw [Module.Basis.tensorProduct_apply]
      exact map_mul φ _ _
  have h : Function.Bijective (φ ∘ μ) := by
    have h := ((b.tensorProduct b).equiv B (Equiv.refl _)).bijective
    rwa [← LinearEquiv.coe_coe, ← e] at h
  exact ⟨h.1.of_comp_right hμ, h.2.of_comp⟩

/-- An invertible matrix with the relation `R₂₁ D₁ R D₂ = D₂ R₂₁ D₁` exists only over the zero
algebra. -/
theorem subsingleton_of_relation {k : Type*} [Field k] {q : kˣ} (hq : (q : k) ^ 2 ≠ 1) {B : Type*}
    [Ring B] [Algebra k B] {N : ℕ} [NeZero N] {D E : Matrix (Fin N) (Fin N) B} (hE : D * E = 1)
    (h : rMat21 q N * legOne D N * rMat q N * legTwo N D =
      legTwo N D * rMat21 q N * legOne D N) : Subsingleton B := by
  let Z : Matrix (Fin N × Fin N) (Fin N × Fin N) B := legOne D N * rMat q N * legTwo N D
  have hs : legTwo N D * rMat21 q N * legOne D N = Z.submatrix Prod.swap Prod.swap := by
    rw [swap_mul, swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap]
  have h1 (y : Fin N × Fin N) : (q : k) • Z (0, 0) y = Z (0, 0) y.swap := by
    have e := congrFun (congrFun (h.trans hs) (0, 0)) y
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (legOne D N)] at e
    refine Eq.trans ?_ e
    have hr (y : Fin N × Fin N) : (rMat21 q N : Matrix _ _ B) (0, 0) y =
        if y = (0, 0) then algebraMap k B q else 0 := by
      have e : y.swap = (0, 0) ↔ y = (0, 0) :=
        ⟨fun e => congrArg Prod.swap e, fun e => by rw [e]; rfl⟩
      rw [rMat21, Matrix.submatrix_apply, rMat, Matrix.map_apply, glRMatrix_apply_eq]
      simp [e, glRDiag, glROff, apply_ite (algebraMap k B)]
    rw [Matrix.mul_apply]
    simp only [hr, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Algebra.smul_def _ _
  have hZ (y : Fin N × Fin N) : Z (0, 0) y = 0 := by
    have e : ((q : k) ^ 2 - 1) • Z (0, 0) y = 0 := by
      rw [sub_smul, one_smul, sq, mul_smul, h1, h1, Prod.swap_swap, sub_self]
    exact (smul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hq)
  have hD (c : Fin N) : D 0 c = 0 := by
    have e : Z * (legTwo N E * rMat q⁻¹ N) = legOne D N := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (legOne D N * _), one_kronecker_mul, hE,
        Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_assoc, rMat_mul_inv, Matrix.mul_one]
    refine ((kronecker_one_apply D (0, 0) (c, 0)).trans (if_pos rfl)).symm.trans
      ((congrFun (congrFun e.symm (0, 0)) (c, 0)).trans ?_)
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun y _ => by rw [hZ, zero_mul]
  refine subsingleton_of_zero_eq_one ?_
  have e := congrFun (congrFun hE 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
  exact (Finset.sum_eq_zero fun c _ => by rw [hD, zero_mul]).symm.trans e

end QuantumGroup.ReflectionCoend

namespace QuantumGroup

open ReflectionCoend

/-- `LocalizedQuantumQuiverAlgebra` of a loop is **the moduli algebra of the torus with one hole**
for `GL_N`, at a root of unity of odd order: its matrices `A` and `D` are those of the inverses of
the loops `b` and `a` on the vector representation. -/
theorem LocalizedQuantumQuiverAlgebra.exists_algEquiv_moduliAlgebra {N ℓ : ℕ} {q : ℂˣ}
    (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    ∃ φ : LocalizedQuantumQuiverAlgebra q oneLoop (fun _ => N) ≃ₐ[ℂ] moduliAlgebra (glData N q) 1,
      (LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inl 0)).map φ =
          vectorMatrix N q (.bInv 0) ∧
        (LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inr 0)).map φ =
          vectorMatrix N q (.aInv 0) := by
  have hG := isFrobeniusOrder_gl hℓ hℓ1 hq N
  obtain ⟨φ, hφ, hφ'⟩ := exists_algHom_differentialOperators N q
  obtain ⟨i, j, hi, hj, hij⟩ := exists_algHom_reflection q N
  choose p hp hr hgen using fun m : Fin (2 * 1) =>
    exists_algHom_loopEntries hG (orderedLoop_mem_positiveLoops m)
  have h0 : φ.comp i = p 0 := reflectionAlgHom_ext fun x y =>
    congrFun (congrFun ((congrArg (Matrix.map · φ) hi).trans (hφ.trans (hgen 0).symm)) x) y
  have h1 : φ.comp j = p 1 := reflectionAlgHom_ext fun x y =>
    congrFun (congrFun ((congrArg (Matrix.map · φ) hj).trans (hφ'.trans (hgen 1).symm)) x) y
  have h : ∀ m, φ.comp ((![i, j] : Fin (2 * 1) → _) m) = p m := Fin.forall_fin_two.2 ⟨h0, h1⟩
  have hb : Function.Bijective φ := bijective_of_loops (f := ![i, j]) hij
    (fun m => h m ▸ hp m) fun m => h m ▸ hr m
  exact ⟨AlgEquiv.ofBijective φ hb, hφ, hφ'⟩

/-- `LocalizedQuantumQuiverAlgebra` of a loop is not zero.  The second loop relation as printed in
the source, `R₂₁ D₁ R D₂ = D₂ R₂₁ D₁`, would make it zero: unless `q² = 1` an invertible matrix has
this relation only over the zero algebra. -/
theorem LocalizedQuantumQuiverAlgebra.nontrivial_and_subsingleton_of_printed (N : ℕ) [NeZero N]
    {q : ℂˣ} (hq : (q : ℂ) ^ 2 ≠ 1) :
    Nontrivial (LocalizedQuantumQuiverAlgebra q oneLoop fun _ => N) ∧
      ∀ {B : Type*} [Ring B] [Algebra ℂ B] {D E : Matrix (Fin N) (Fin N) B}, D * E = 1 →
        rMat21 q N * legOne D N * rMat q N * legTwo N D = legTwo N D * rMat21 q N * legOne D N →
          Subsingleton B := by
  refine ⟨?_, fun hE h => subsingleton_of_relation hq hE h⟩
  obtain ⟨φ, -⟩ := exists_algHom_differentialOperators N q
  obtain ⟨χ, hχ⟩ := exists_functional_moduliAlgebra (glData N q) (g := 1) (fun _ _ => 1)
    fun _ _ _ _ => rfl
  have h := hχ (fun _ => trivialFree (gl N) q) fun _ => unitFunctional (gl N) q
  have : Nontrivial (moduliAlgebra (glData N q) 1) := nontrivial_of_ne _ 0 fun h0 =>
    zero_ne_one ((map_zero χ).symm.trans ((congrArg χ h0.symm).trans
      (h.trans (Finset.prod_eq_one fun _ _ => rfl))))
  exact φ.toRingHom.domain_nontrivial

end QuantumGroup
