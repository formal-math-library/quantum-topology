import Canon.Lemmas.QuantumGroup.Corep.FreeGroupDual
import Canon.QuantumGroup.Corepresentation
import Mathlib.Data.Matrix.PEquiv

/-!
# Commutativity of the tensor product of corepresentations

The generators of the dual of a free group are one-dimensional corepresentations, and the tensor
products of two of them in the two orders are inequivalent.  Over a commutative C*-algebra, on
the other hand, the flip of the factors intertwines `v ⊗ w` with `w ⊗ v`.  A
monoidal equivalence carries this property over, so the dual of a free group on at least two
letters is monoidally equivalent to no compact matrix quantum group with commutative algebra.
-/

noncomputable section

open CategoryTheory MonoidalCategory Matrix

universe u

variable {n m : ℕ}

namespace CompactMatrixQuantumGroup.FreeGroupDual

/-- The one-dimensional corepresentation given by a generator. -/
def genCorep (i : Fin n) : UnitaryCorep (freeGroupDual n) where
  dim := 1
  mat := Matrix.of fun _ _ => gen i
  mat_mem_unitary := const_gen_mem_unitary i
  comul_mat a _ := (UniversalCStarAlgebra.lift_gen _ _
    (eval_relations_of_unitary _ tmul_gen_mem_unitary) i).trans
    (Fintype.sum_subsingleton (fun _ : Fin 1 => CStarMinTensor.tmul (gen i) (gen i)) a).symm

theorem subsingleton_tensor (k l : Fin n) :
    Subsingleton (Fin ((genCorep k).tensor (genCorep l)).dim) :=
  inferInstanceAs (Subsingleton (Fin 1))

theorem tensor_mat_apply (k l : Fin n) (a c : Fin ((genCorep k).tensor (genCorep l)).dim) :
    ((genCorep k).tensor (genCorep l)).mat a c = gen k * gen l :=
  rfl

/-- The tensor products of two different generators in the two orders have no intertwiner but
zero. -/
theorem intertwiners_tensor_comm_eq_zero {i j : Fin n} (h : i ≠ j)
    (T : Matrix (Fin ((genCorep j).tensor (genCorep i)).dim)
      (Fin ((genCorep i).tensor (genCorep j)).dim) ℂ)
    (hT : T ∈ UnitaryCorep.intertwiners ((genCorep i).tensor (genCorep j))
      ((genCorep j).tensor (genCorep i))) : T = 0 := by
  refine Matrix.ext fun p q => ?_
  have := subsingleton_tensor i j
  have := subsingleton_tensor j i
  have e : algebraMap ℂ _ (T p q) * (gen i * gen j) = gen j * gen i * algebraMap ℂ _ (T p q) := by
    refine Eq.trans ?_ ((congrFun (congrFun (UnitaryCorep.mem_intertwiners.1 hT) p) q).trans ?_)
    · rw [Matrix.mul_apply, Fintype.sum_subsingleton _ q]
      rfl
    · exact (Matrix.mul_apply).trans (Fintype.sum_subsingleton _ p)
  rw [← Algebra.commutes (T p q) (gen j * gen i), ← sub_eq_zero, ← mul_sub, ← Algebra.smul_def,
    smul_eq_zero] at e
  exact e.resolve_right (sub_ne_zero.2 (gen_mul_gen_ne h))

/-- The tensor product is not commutative: two different generators in the two orders give
inequivalent corepresentations. -/
theorem isEmpty_tensor_comm_iso {i j : Fin n} (h : i ≠ j) :
    IsEmpty ((genCorep i).tensor (genCorep j) ≅ (genCorep j).tensor (genCorep i)) := by
  refine ⟨fun e => ?_⟩
  have h1 := congrArg (fun f => UnitaryCorep.Hom.matrix f) e.hom_inv_id
  simp only [UnitaryCorep.matrix_comp, UnitaryCorep.matrix_id] at h1
  rw [show UnitaryCorep.Hom.matrix e.hom = 0 from
    intertwiners_tensor_comm_eq_zero h _ e.hom.2, Matrix.mul_zero] at h1
  let a : Fin ((genCorep i).tensor (genCorep j)).dim := ⟨0, Nat.one_pos⟩
  exact zero_ne_one ((congrFun (congrFun h1 a) a).trans (Matrix.one_apply_eq a))

end CompactMatrixQuantumGroup.FreeGroupDual

namespace UnitaryCorep

variable {G : CompactMatrixQuantumGroup.{u} n}

/-- Corepresentations whose matrices agree after a renumbering of the basis are isomorphic. -/
theorem nonempty_iso_of_equiv {V W : UnitaryCorep G} (e : Fin V.dim ≃ Fin W.dim)
    (h : V.mat = W.mat.submatrix e e) : Nonempty (V ≅ W) := by
  have hS : ∀ {a b : ℕ} (f : Fin a ≃ Fin b),
      scalarMat (G := G) (f.toPEquiv.toMatrix : Matrix (Fin a) (Fin b) ℂ) =
        f.toPEquiv.toMatrix := fun f => PEquiv.map_toMatrix (algebraMap ℂ G.carrier) _
  have hmem : (e.symm.toPEquiv.toMatrix : Matrix (Fin W.dim) (Fin V.dim) ℂ) ∈
      intertwiners V W := by
    rw [mem_intertwiners, hS, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, h]
    ext i j
    simp
  have hmem' : (e.toPEquiv.toMatrix : Matrix (Fin V.dim) (Fin W.dim) ℂ) ∈
      intertwiners W V := by
    rw [mem_intertwiners, hS, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, h]
    ext i j
    simp
  refine ⟨⟨homMk _ hmem, homMk _ hmem', hom_ext ?_, hom_ext ?_⟩⟩ <;>
    simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, PEquiv.toMatrix_refl]

/-- Over a commutative algebra the tensor product of corepresentations is commutative. -/
theorem nonempty_tensor_comm_iso (hG : ∀ a b : G.carrier, a * b = b * a) (V W : UnitaryCorep G) :
    Nonempty (V.tensor W ≅ W.tensor V) :=
  nonempty_iso_of_equiv
    (finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv))
    (finKron_ext fun i k j l => by
      refine (finKron_apply _ _ i k j l).trans ((hG _ _).trans ?_)
      refine (finKron_apply W.mat V.mat k i l j).symm.trans ?_
      exact congrArg₂ (finKron W.mat V.mat)
        (congrArg (finProdFinEquiv ∘ Prod.swap) (Equiv.symm_apply_apply _ (i, k))).symm
        (congrArg (finProdFinEquiv ∘ Prod.swap) (Equiv.symm_apply_apply _ (j, l))).symm)

end UnitaryCorep

namespace CompactMatrixQuantumGroup

variable {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{u} m}

/-- A monoidal equivalence with a quantum group of commutative algebra makes the tensor product
commutative. -/
theorem IsMonoidallyEquivalent.nonempty_tensor_comm_iso (h : IsMonoidallyEquivalent G H)
    (hH : ∀ a b : H.carrier, a * b = b * a) (V W : UnitaryCorep G) :
    Nonempty (V.tensor W ≅ W.tensor V) := by
  obtain ⟨F, _, _, -, _, -⟩ := h
  obtain ⟨e⟩ := UnitaryCorep.nonempty_tensor_comm_iso hH (F.obj V) (F.obj W)
  exact ⟨F.preimageIso ((Functor.Monoidal.μIso F V W).symm ≪≫ e ≪≫
    Functor.Monoidal.μIso F W V)⟩

/-- The same with the quantum group of commutative algebra on the left. -/
theorem IsMonoidallyEquivalent.nonempty_tensor_comm_iso' (h : IsMonoidallyEquivalent G H)
    (hG : ∀ a b : G.carrier, a * b = b * a) (V W : UnitaryCorep H) :
    Nonempty (V.tensor W ≅ W.tensor V) := by
  obtain ⟨F, _, _, -, _, -⟩ := h
  have v := F.objObjPreimageIso V
  have w := F.objObjPreimageIso W
  obtain ⟨e⟩ := UnitaryCorep.nonempty_tensor_comm_iso hG (F.objPreimage V) (F.objPreimage W)
  exact ⟨(tensorIso v w).symm ≪≫ Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso e ≪≫
    (Functor.Monoidal.μIso F _ _).symm ≪≫ tensorIso w v⟩

/-- The dual of a free group on at least two letters is monoidally equivalent to no quantum group
with commutative algebra. -/
theorem not_isMonoidallyEquivalent_freeGroupDual {H : CompactMatrixQuantumGroup.{0} m}
    (hn : 2 ≤ n) (hH : ∀ a b : H.carrier, a * b = b * a) :
    ¬IsMonoidallyEquivalent (freeGroupDual n) H := fun h =>
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  (h.nonempty_tensor_comm_iso hH _ _).elim (FreeGroupDual.isEmpty_tensor_comm_iso hne).false

/-- No quantum group with commutative algebra is monoidally equivalent to the dual of a free
group on at least two letters. -/
theorem not_isMonoidallyEquivalent_commutative_freeGroupDual
    {G : CompactMatrixQuantumGroup.{0} m} (hn : 2 ≤ n) (hG : ∀ a b : G.carrier, a * b = b * a) :
    ¬IsMonoidallyEquivalent G (freeGroupDual n) := fun h =>
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  (h.nonempty_tensor_comm_iso' hG _ _).elim (FreeGroupDual.isEmpty_tensor_comm_iso hne).false

end CompactMatrixQuantumGroup
