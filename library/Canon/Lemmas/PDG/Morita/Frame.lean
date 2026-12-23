import Canon.Lemmas.PDG.Derived.ModCategory
import Canon.Lemmas.PDG.MatrixUnitsEval

/-!
# Matrix units in a p-DG algebra

A `PDG.MatrixFrame A` is a finite graded `p`-complex `U` with a homogeneous basis and an algebra
map `End U →ₐ A` compatible with gradings and differentials. For a module `M` it gives the space
of equivariant maps `U → M`, graded by degree (`PDG.MatrixFrame.isInternal_mapsGrading`), with
the differential `f ↦ d f - f d` (`PDG.MatrixFrame.mapsD`), and the projections
`PDG.MatrixFrame.toMaps` of `M` onto it, which invert evaluation
(`PDG.MatrixFrame.evalEquiv_symm_apply`).
-/

noncomputable section

open Module DirectSum

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ}

/-- A finite graded `p`-complex with a homogeneous basis, whose endomorphisms map to `A`
compatibly with the degrees and the differentials. -/
structure MatrixFrame (A : Alg k p δ) where
  /-- The space. -/
  U : Type u
  [isAddCommGroup : AddCommGroup U]
  [isModule : Module k U]
  /-- The index set of the basis. -/
  ι : Type
  [isFintype : Fintype ι]
  [isNonempty : Nonempty ι]
  /-- The basis. -/
  basis : Basis ι k U
  /-- The degree of a basis vector. -/
  deg : ι → ℤ
  /-- The differential. -/
  dU : Module.End k U
  /-- The differential has degree `δ`. -/
  dU_mem : ∀ l, dU (basis l) ∈ Submodule.span k (basis '' {i | deg i = deg l + δ})
  /-- The differential is `p`-nilpotent. -/
  dU_pow : dU ^ p = 0
  /-- The map of the endomorphisms into the algebra. -/
  j : Module.End k U →ₐ[k] A.carrier
  /-- The matrix units have their degrees. -/
  j_mem : ∀ i l, j ((basis.coord l).smulRight (basis i)) ∈ A.grading (deg i - deg l)
  /-- The map is compatible with the differentials. -/
  j_d : ∀ e, A.d (j e) = j (dU * e - e * dU)

section Instances

variable {A : Alg k p δ} (D : MatrixFrame A)

instance : AddCommGroup D.U :=
  D.isAddCommGroup

instance : Module k D.U :=
  D.isModule

instance : Fintype D.ι :=
  D.isFintype

instance : Nonempty D.ι :=
  D.isNonempty

end Instances

namespace MatrixFrame

variable {A : Alg k p δ} (D : MatrixFrame A) (M : Mod A)

/-- The equivariant maps from the frame to a module. -/
abbrev maps : Submodule k (D.U →ₗ[k] M.carrier) :=
  PComplex.equivariantMaps D.j

/-- The Leibniz rule for the matrix units. -/
theorem leibniz_units (e : Module.End k D.U) (m : M.carrier) :
    M.d (D.j e • m) = D.j (D.dU * e - e * D.dU) • m + D.j e • M.d m := by
  rw [M.leibniz, D.j_d]

/-- The element `m` as the map `w ↦ j (E w l) • m`. -/
def toMaps (l : D.ι) : M.carrier →ₗ[k] D.maps M where
  toFun m :=
    ⟨{ toFun := fun w => D.j ((D.basis.coord l).smulRight w) • m
       map_add' := fun v w => by
        rw [show (D.basis.coord l).smulRight (v + w) =
          (D.basis.coord l).smulRight v + (D.basis.coord l).smulRight w from
            LinearMap.ext fun x => smul_add _ _ _, map_add, add_smul]
       map_smul' := fun c v => by
        rw [show (D.basis.coord l).smulRight (c • v) = c • (D.basis.coord l).smulRight v from
          LinearMap.ext fun x => smul_comm _ _ _, map_smul, smul_assoc, RingHom.id_apply] },
      fun e w => by
        change D.j ((D.basis.coord l).smulRight (e w)) • m = D.j e • _
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [← mul_smul, ← map_mul]
        exact congrArg (fun a => D.j a • m) (LinearMap.ext fun x => by simp)⟩
  map_add' m n := Subtype.ext <| LinearMap.ext fun w => smul_add _ _ _
  map_smul' c m := Subtype.ext <| LinearMap.ext fun w => smul_comm _ c m

/-- The values of `toMaps`. -/
@[simp]
theorem toMaps_apply (l : D.ι) (m : M.carrier) (w : D.U) :
    (D.toMaps M l m).1 w = D.j ((D.basis.coord l).smulRight w) • m := rfl

variable {M}

/-- An equivariant map is determined by its value at one basis vector. -/
theorem toMaps_eval (l : D.ι) (f : D.maps M) : D.toMaps M l (f.1 (D.basis l)) = f := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  rw [toMaps_apply, ← f.2]
  simp

variable (M)

/-- The inverse of evaluation. -/
theorem evalEquiv_symm_apply (m : M.carrier) :
    (PComplex.evalEquiv D.j D.basis).symm m = fun l => D.toMaps M l m := by
  classical
  rw [LinearEquiv.symm_apply_eq, PComplex.evalEquiv_apply]
  simp only [toMaps_apply, ← Finset.sum_smul, ← map_sum]
  rw [show (∑ i, (D.basis.coord i).smulRight (D.basis i) : Module.End k D.U) = 1 from
    D.basis.ext fun l => by simp [Finsupp.single_apply], map_one, one_smul]

/-- The equivariant maps of degree `n`. -/
def mapsGrading (n : ℤ) : Submodule k (D.maps M) :=
  ⨅ l, (M.grading (D.deg l + n)).comap ((LinearMap.applyₗ (D.basis l)).comp (D.maps M).subtype)

/-- A map has degree `n` when its values on the basis have the degrees raised by `n`. -/
theorem mem_mapsGrading {n : ℤ} {f : D.maps M} :
    f ∈ D.mapsGrading M n ↔ ∀ l, f.1 (D.basis l) ∈ M.grading (D.deg l + n) := by
  simp [mapsGrading]

/-- The projection at the `l`-th basis vector lowers degrees by that of the vector. -/
theorem toMaps_mem (l : D.ι) {n : ℤ} {m : M.carrier} (hm : m ∈ M.grading n) :
    D.toMaps M l m ∈ D.mapsGrading M (n - D.deg l) :=
  (D.mem_mapsGrading M).2 fun i => by
    have := M.smul_mem (D.j_mem i l) hm
    rw [toMaps_apply]
    rwa [show D.deg i + (n - D.deg l) = D.deg i - D.deg l + n by ring]

/-- The equivariant maps are the direct sum of their pieces. -/
theorem isInternal_mapsGrading : IsInternal (D.mapsGrading M) := by
  obtain ⟨l⟩ := (inferInstance : Nonempty D.ι)
  obtain ⟨hi, ht⟩ := (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
  refine isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun n => Submodule.disjoint_def.2 fun f hf hf' => ?_)
    (Submodule.eq_top_iff'.2 fun f => ?_)
  · let ev := (LinearMap.applyₗ (D.basis l)).comp (D.maps M).subtype
    have h0 : f.1 (D.basis l) = 0 := by
      refine Submodule.disjoint_def.1 (hi (D.deg l + n)) _ ((D.mem_mapsGrading M).1 hf l) ?_
      have hle : (⨆ (i) (_ : i ≠ n), D.mapsGrading M i) ≤
          (⨆ (i) (_ : i ≠ D.deg l + n), M.grading i).comap ev := iSup₂_le fun i hne g hg =>
        le_iSup₂ (f := fun i (_ : i ≠ D.deg l + n) => M.grading i) (D.deg l + i)
          (fun h => hne (add_left_cancel h)) ((D.mem_mapsGrading M).1 hg l)
      exact hle hf'
    rw [← D.toMaps_eval l f, h0, map_zero]
  · rw [← D.toMaps_eval l f]
    refine Submodule.iSup_induction _
      (motive := fun m => D.toMaps M l m ∈ ⨆ n, D.mapsGrading M n)
      (ht ▸ Submodule.mem_top : f.1 (D.basis l) ∈ ⨆ n, M.grading n)
      (fun n m hm => Submodule.mem_iSup_of_mem _ (D.toMaps_mem M l hm))
      (by simp only [map_zero, zero_mem]) fun a b ha hb => by rw [map_add]; exact add_mem ha hb

/-- The differential on all maps from the frame. -/
def commD : Module.End k (D.U →ₗ[k] M.carrier) :=
  LinearMap.llcomp k D.U M.carrier M.carrier M.d - LinearMap.lcomp k M.carrier D.dU

/-- The differential on equivariant maps. -/
def mapsD : D.maps M →ₗ[k] D.maps M :=
  (D.commD M).restrict fun _ hf => PComplex.commutator_equivariant D.j (D.leibniz_units M) hf

/-- The differential of an equivariant map. -/
@[simp]
theorem coe_mapsD (f : D.maps M) :
    (D.mapsD M f : D.U →ₗ[k] M.carrier) = M.d.comp f.1 - f.1.comp D.dU := rfl

/-- The iterates of the differential on equivariant maps are those on all maps. -/
theorem coe_mapsD_pow (i : ℕ) (f : D.maps M) :
    ((D.mapsD M ^ i) f : D.U →ₗ[k] M.carrier) = (D.commD M ^ i) f.1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl

/-- The differential has degree `δ`. -/
theorem mapsD_mem {n : ℤ} {f : D.maps M} (hf : f ∈ D.mapsGrading M n) :
    D.mapsD M f ∈ D.mapsGrading M (n + δ) := by
  refine (D.mem_mapsGrading M).2 fun l => ?_
  rw [coe_mapsD, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  refine sub_mem ?_ ?_
  · have := M.map_mem _ _ ((D.mem_mapsGrading M).1 hf l)
    rwa [← add_assoc]
  · refine (Submodule.span_le.2 ?_ : _ ≤ (M.grading _).comap f.1) (D.dU_mem l)
    rintro _ ⟨i, hi, rfl⟩
    have := (D.mem_mapsGrading M).1 hf i
    rw [hi] at this
    rwa [SetLike.mem_coe, Submodule.mem_comap, show D.deg l + (n + δ) = D.deg l + δ + n by ring]

/-- The differential is `p`-nilpotent. -/
theorem mapsD_pow [Fact p.Prime] [CharP k p] : D.mapsD M ^ p = 0 := by
  let E := Module.End k (D.U →ₗ[k] M.carrier)
  let X : E := LinearMap.llcomp k D.U M.carrier M.carrier M.d
  let Y : E := LinearMap.lcomp k M.carrier D.dU
  have hX (i : ℕ) (g : D.U →ₗ[k] M.carrier) : (X ^ i) g = (M.d ^ i).comp g := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ']; rfl
  have hY (i : ℕ) (g : D.U →ₗ[k] M.carrier) : (Y ^ i) g = g.comp (D.dU ^ i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ]; rfl
  have hcomm : Commute X (-Y) := (show Commute X Y from
    LinearMap.ext fun g => LinearMap.ext fun w => rfl).neg_right
  obtain ⟨r, hr⟩ := hcomm.exists_add_pow_prime_eq (Fact.out : p.Prime)
  rw [← sub_eq_add_neg, show (p : E) = 0 by
    rw [← map_natCast (algebraMap k E), CharP.cast_eq_zero, map_zero]] at hr
  simp only [zero_mul, add_zero] at hr
  have hX0 : X ^ p = 0 := LinearMap.ext fun g => by simp [hX, M.pow_eq_zero]
  have hY0 : Y ^ p = 0 := LinearMap.ext fun g => by simp [hY, D.dU_pow]
  have hneg : (-Y) ^ p = 0 := neg_one_mul Y ▸ by
    rw [(Commute.neg_one_left Y).mul_pow, hY0, mul_zero]
  refine LinearMap.ext fun f => Subtype.ext ?_
  rw [coe_mapsD_pow, show D.commD M = X - Y from rfl, hr, hX0, hneg]
  simp

end MatrixFrame

end PDG
