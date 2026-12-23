import Canon.NumberTheory.GaloisRepresentation.Deformation.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi

open scoped TensorProduct

namespace WellPlacedBaseChange

variable (O R : Type*) [CommRing O] [CommRing R] [Algebra O R] (r d : ℕ)

/-- The entrywise image `M_d(O)^r → M_d(R)^r`, `O`-linear: the map under which
`IsWellPlaced` takes the image of `V`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 74, proof of Theorem 2.36. -/
def entrywise : (Fin r → Matrix (Fin d) (Fin d) O) →ₗ[O] (Fin r → Matrix (Fin d) (Fin d) R) where
  toFun v i := (v i).map (algebraMap O R)
  map_add' v w := funext fun i ↦ Matrix.ext fun a b ↦ map_add (algebraMap O R) _ _
  map_smul' c v := funext fun i ↦ Matrix.ext fun a b ↦ by
    change algebraMap O R (c * v i a b) = c • algebraMap O R (v i a b)
    rw [map_mul, Algebra.smul_def]

variable {r d}

/-- The map `V ⊗_O R → M_d(R)^r` (written `R ⊗[O] V`): `x ⊗ v ↦ x · (image of v)`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 74, proof of Theorem 2.36. -/
def tensorMap (V : Submodule O (Fin r → Matrix (Fin d) (Fin d) O)) :
    R ⊗[O] V →ₗ[R] (Fin r → Matrix (Fin d) (Fin d) R) :=
  (entrywise O R r d ∘ₗ V.subtype).liftBaseChange R

/-- The span that `IsWellPlaced` uses, written as it stands there: the `R`-span of the entrywise
image of `V`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 74, proof of Theorem 2.36. -/
def statedSpan (V : Submodule O (Fin r → Matrix (Fin d) (Fin d) O)) :
    Submodule R (Fin r → Matrix (Fin d) (Fin d) R) :=
  Submodule.span R ((fun v i ↦ (v i).map (algebraMap O R)) ''
    (V : Set (Fin r → Matrix (Fin d) (Fin d) O)))

/-- For every `V`, the range of `V ⊗_O R → M_d(R)^r` is the stated span.
See more: unprinted auxiliary; serves Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 74, proof of
Theorem 2.36. -/
theorem range_tensorMap (V : Submodule O (Fin r → Matrix (Fin d) (Fin d) O)) :
    LinearMap.range (tensorMap O R V) = statedSpan O R V := by
  rw [tensorMap, LinearMap.range_liftBaseChange, LinearMap.range_comp, Submodule.range_subtype,
    Submodule.map_coe]
  rfl

/-- The map `R ⊗_O M_d(O)^r → M_d(R)^r`, read through `TensorProduct.piRight` and
`matrixEquivTensor`.
See more: unprinted auxiliary; serves Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 74, proof of
Theorem 2.36. -/
theorem liftBaseChange_entrywise_apply (x : R ⊗[O] (Fin r → Matrix (Fin d) (Fin d) O)) :
    (entrywise O R r d).liftBaseChange R x = fun k ↦ (matrixEquivTensor (Fin d) O R).symm
      (TensorProduct.piRight O O R (fun _ : Fin r ↦ Matrix (Fin d) (Fin d) O) x k) := by
  induction x using TensorProduct.induction_on with
  | zero => funext k; simp
  | tmul c m =>
    funext k
    ext a b
    simp [entrywise]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    funext k
    simp

/-- The map `R ⊗_O M_d(O)^r → M_d(R)^r` is injective.
See more: unprinted auxiliary; serves Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 74, proof of
Theorem 2.36. -/
theorem injective_liftBaseChange_entrywise :
    Function.Injective ((entrywise O R r d).liftBaseChange R) := by
  intro x y h
  rw [liftBaseChange_entrywise_apply, liftBaseChange_entrywise_apply] at h
  exact (TensorProduct.piRight O O R _).injective
    (funext fun k ↦ (matrixEquivTensor (Fin d) O R).symm.injective (congrFun h k))

/-- For `V` a direct summand of `M_d(O)^r`, the map `V ⊗_O R → M_d(R)^r` is injective.
See more: unprinted auxiliary; serves Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 74, proof of
Theorem 2.36. -/
theorem injective_tensorMap (V : Submodule O (Fin r → Matrix (Fin d) (Fin d) O))
    (hV : ∃ W, IsCompl V W) : Function.Injective (tensorMap O R V) := by
  obtain ⟨W, hW⟩ := hV
  have hsplit : Function.Injective (V.subtype.lTensor R) := by
    refine Function.LeftInverse.injective (g := (V.projectionOnto W hW).lTensor R) ?_
    intro x
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have : V.projectionOnto W hW ∘ₗ V.subtype = LinearMap.id :=
      LinearMap.ext fun v ↦ Submodule.projectionOnto_apply_left hW v
    rw [this, LinearMap.lTensor_id, LinearMap.id_apply]
  have hfac : ⇑(tensorMap O R V) =
      (entrywise O R r d).liftBaseChange R ∘ V.subtype.lTensor R := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c v => simp [tensorMap]
    | add x y hx hy => simp only [map_add, hx, hy, Function.comp_apply]
  rw [hfac]
  exact (injective_liftBaseChange_entrywise O R).comp hsplit

/-- For `V` a direct summand of `M_d(O)^r`, the map `R ⊗[O] V → M_d(R)^r` is injective with range
the stated span; unprinted, it justifies the source's `⊂`.
See more: unprinted lemma; serves Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 74, proof of
Theorem 2.36.
Catalogue: nt-def-well-placed-lifting. -/
theorem injective_tensorMap_and_range_eq (V : Submodule O (Fin r → Matrix (Fin d) (Fin d) O))
    (hV : ∃ W, IsCompl V W) :
    Function.Injective (tensorMap O R V) ∧ LinearMap.range (tensorMap O R V) = statedSpan O R V :=
  ⟨injective_tensorMap O R V hV, range_tensorMap O R V⟩

/-- In `Submodule.baseChange` form: the image of `R ⊗_O V` in `R ⊗_O M_d(O)^r` is carried onto the
stated span by `R ⊗_O M_d(O)^r → M_d(R)^r`.
See more: unprinted auxiliary; serves Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 74, proof of
Theorem 2.36. -/
theorem map_baseChange_eq (V : Submodule O (Fin r → Matrix (Fin d) (Fin d) O)) :
    (V.baseChange R).map ((entrywise O R r d).liftBaseChange R) = statedSpan O R V := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, ← range_tensorMap O R V,
    tensorMap, LinearMap.range_liftBaseChange]
  congr 1
  ext y
  simp

/-- `IsWellPlaced` says that `v_ρ = (ρ(g_i) − A_i)_i` lies in the range of
`V ⊗_O R → M_d(R)^r`: the source's `v_ρ ∈ V ⊗_O R ⊂ M_d(R)^r`.
See more: unprinted auxiliary; serves Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 74, proof of
Theorem 2.36. -/
theorem isWellPlaced_iff_mem_range {G : Type*} [Monoid G] (g : Fin r → G)
    (A : Fin r → Matrix (Fin d) (Fin d) O) (V : Submodule O (Fin r → Matrix (Fin d) (Fin d) O))
    (ρ : G →* GL (Fin d) R) :
    Matrix.GeneralLinearGroup.IsWellPlaced g A V ρ ↔
      (fun i ↦ (ρ (g i) : Matrix (Fin d) (Fin d) R) - (A i).map (algebraMap O R)) ∈
        LinearMap.range (tensorMap O R V) := by
  rw [range_tensorMap]
  rfl

end WellPlacedBaseChange
