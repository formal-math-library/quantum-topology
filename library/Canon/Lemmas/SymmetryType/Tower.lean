/-
Properties of stabilizations of symmetry types.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Stabilization
import Canon.Lemmas.SymmetryType.BlockDiag
import Canon.Lemmas.SymmetryType.Examples

/-!
# Stabilizations of symmetry types: properties

The block embedding `O(n) → O(n + 1)`, `A ↦ diag(1, A)`, is a closed embedding that preserves the
determinant, and its image is the group of the orthogonal matrices with entry `1` in row and
column `0`, the stabilizer of the first basis vector.  For a stabilization `(H_m, ρ_m, i_m)` of a
symmetry type this gives: the homomorphisms `i_m` are closed embeddings, the image of `i_m` is the
preimage of that stabilizer, and `i_m` identifies the kernels of `ρ_m` and `ρ_{m+1}`.

The file ends with the stabilizations `O(n) ⊂ O(n + 1) ⊂ ⋯` and `SO(n) ⊂ SO(n + 1) ⊂ ⋯`.
-/

open Matrix

universe u

namespace Matrix

variable {n : ℕ}

theorem det_succDiag (A : Matrix (Fin n) (Fin n) ℝ) : (succDiag A).det = A.det :=
  (det_of_cons_single 1 A).trans (one_mul _)

theorem succDiag_injective :
    Function.Injective
      (succDiag : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  of_cons_single_injective 1

theorem continuous_succDiag {X : Type*} [TopologicalSpace X] {A : X → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) : Continuous fun x => succDiag (A x) :=
  continuous_of_cons_single continuous_const hA

namespace orthogonalGroup

theorem succEmbedding_injective (n : ℕ) : Function.Injective (succEmbedding n) := fun _ _ h =>
  Subtype.ext (succDiag_injective (congrArg Subtype.val h))

theorem continuous_succEmbedding (n : ℕ) : Continuous (succEmbedding n) :=
  Continuous.subtype_mk (continuous_succDiag continuous_subtype_val) _

theorem det_succEmbedding (A : orthogonalGroup (Fin n) ℝ) :
    (succEmbedding n A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det =
      (A : Matrix (Fin n) (Fin n) ℝ).det :=
  det_succDiag _

/-- The image of the block embedding `O(n) → O(n + 1)` is the group of the orthogonal matrices
with entry `1` in row and column `0`: the stabilizer of the first basis vector. -/
theorem mem_range_succEmbedding_iff {g : orthogonalGroup (Fin (n + 1)) ℝ} :
    g ∈ Set.range (succEmbedding n) ↔ (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 = 1 := by
  constructor
  · rintro ⟨A, rfl⟩
    exact succDiag_zero_zero _
  · intro h
    obtain ⟨A, hA, hg⟩ := exists_eq_of_cons_single_of_mem_orthogonalGroup g.2 h
    exact ⟨⟨A, hA⟩, Subtype.ext hg.symm⟩

end orthogonalGroup

end Matrix

namespace SymmetryType

variable {n : ℕ} {H : Type u} [Group H] [TopologicalSpace H]

namespace Stabilization

variable {S : SymmetryType n H} (T : S.Stabilization) (k : ℕ)

/-- The groups of a stabilization are Hausdorff: they have faithful continuous
representations. -/
instance instT2SpaceGroup : T2Space (T.group k) := by
  obtain ⟨N, f, hf, hinj⟩ := T.exists_faithful k
  exact T2Space.of_injective_continuous
    (f := fun x => ((f x : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ))
    (fun x y h => hinj (Units.ext h)) (Units.continuous_val.comp hf)

/-- A group of a stabilization whose homomorphism to the orthogonal group has a Lorentzian real
form is a symmetry type. -/
def symmetryType (h : Nonempty (LorentzianRealForm (T.ρ k))) :
    SymmetryType (n + k) (T.group k) where
  isTopologicalGroup := T.isTopologicalGroup k
  compactSpace := T.compactSpace k
  exists_faithful := T.exists_faithful k
  ρ := T.ρ k
  continuous_ρ := T.continuous_ρ k
  specialOrthogonal_le := T.specialOrthogonal_le k
  exists_lorentzianRealForm := h

theorem coe_ρ_incl (h : T.group k) :
    (T.ρ (k + 1) (T.incl k h) : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) =
      succDiag (T.ρ k h : Matrix (Fin (n + k)) (Fin (n + k)) ℝ) :=
  congrArg Subtype.val (T.ρ_incl k h)

/-- The homomorphisms `i_m` of a stabilization are injective. -/
theorem incl_injective : Function.Injective (T.incl k) := by
  intro h h' hh
  have hρ : T.ρ k h = T.ρ k h' := by
    apply orthogonalGroup.succEmbedding_injective
    rw [← T.ρ_incl, ← T.ρ_incl, hh]
  obtain ⟨x, -, hx⟩ := T.existsUnique_incl_eq k (T.incl k h) (T.ρ k h) (T.ρ_incl k h)
  exact (hx h ⟨rfl, rfl⟩).trans (hx h' ⟨hh.symm, hρ.symm⟩).symm

/-- The homomorphisms `i_m` of a stabilization are closed embeddings. -/
theorem isClosedEmbedding_incl : Topology.IsClosedEmbedding (T.incl k) :=
  (T.continuous_incl k).isClosedEmbedding (T.incl_injective k)

/-- The image of `i_m` is the preimage under `ρ_{m+1}` of the stabilizer of the first basis
vector. -/
theorem mem_range_incl_iff {g : T.group (k + 1)} :
    g ∈ Set.range (T.incl k) ↔
      (T.ρ (k + 1) g : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) 0 0 = 1 := by
  constructor
  · rintro ⟨h, rfl⟩
    rw [T.coe_ρ_incl]
    exact succDiag_zero_zero _
  · intro h
    obtain ⟨A, hA⟩ : ∃ A : orthogonalGroup (Fin (n + k)) ℝ,
        orthogonalGroup.succEmbedding (n + k) A = T.ρ (k + 1) g :=
      orthogonalGroup.mem_range_succEmbedding_iff.2 h
    obtain ⟨x, ⟨hx, -⟩, -⟩ := T.existsUnique_incl_eq k g A hA.symm
    exact ⟨x, hx⟩

/-- Every orthogonal matrix of determinant `1` is in the image of `ρ_m`. -/
theorem exists_ρ_eq_of_det_eq_one (A : orthogonalGroup (Fin (n + k)) ℝ)
    (hA : (A : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = 1) : ∃ h, T.ρ k h = A := by
  obtain ⟨h, hh⟩ := T.specialOrthogonal_le k A (mem_specialOrthogonalGroup_iff.2 ⟨A.2, hA⟩)
  exact ⟨h, Subtype.ext hh⟩

/-- The homomorphism `i_m` restricts to an isomorphism between the kernels of `ρ_m` and
`ρ_{m+1}`: the internal symmetry group does not depend on the dimension. -/
theorem exists_incl_eq_of_ρ_eq_one {g : T.group (k + 1)} (hg : T.ρ (k + 1) g = 1) :
    ∃ h, T.ρ k h = 1 ∧ T.incl k h = g := by
  obtain ⟨x, ⟨hx, hx'⟩, -⟩ := T.existsUnique_incl_eq k g 1 (by rw [hg, map_one])
  exact ⟨x, hx', hx⟩

theorem ρ_incl_eq_one_iff (h : T.group k) : T.ρ (k + 1) (T.incl k h) = 1 ↔ T.ρ k h = 1 := by
  rw [T.ρ_incl, ← map_one (orthogonalGroup.succEmbedding (n + k))]
  exact (orthogonalGroup.succEmbedding_injective (n + k)).eq_iff

end Stabilization

end SymmetryType

/-! ### The stabilizations of `O(n)` and of `SO(n)` -/

namespace Matrix

/-- The block embedding `SO(n) → SO(n + 1)`, `A ↦ diag(1, A)`. -/
def specialOrthogonalGroup.succEmbedding (n : ℕ) :
    specialOrthogonalGroup (Fin n) ℝ →* specialOrthogonalGroup (Fin (n + 1)) ℝ where
  toFun A := ⟨succDiag (A : Matrix (Fin n) (Fin n) ℝ), mem_specialOrthogonalGroup_iff.2
    ⟨(orthogonalGroup.succEmbedding n (specialOrthogonalGroup.toOrthogonalGroup n A)).2, by
      rw [det_succDiag]
      exact (mem_specialOrthogonalGroup_iff.1 A.2).2⟩⟩
  map_one' := Subtype.ext succDiag_one
  map_mul' A B := Subtype.ext (succDiag_mul _ _)

theorem specialOrthogonalGroup.continuous_succEmbedding (n : ℕ) :
    Continuous (specialOrthogonalGroup.succEmbedding n) :=
  Continuous.subtype_mk (continuous_succDiag continuous_subtype_val) _

end Matrix

namespace SymmetryType

namespace Stabilization

variable {n : ℕ} {H : Type u} [Group H] [TopologicalSpace H] {S : SymmetryType n H}

/-- The stabilization formed by symmetry types `(H_{n+k}, ρ_{n+k})` in all dimensions `n + k`
and by homomorphisms `i_{n+k}` over the block embeddings whose squares are pullbacks. -/
def ofSymmetryType (group : ℕ → Type u) [∀ k, Group (group k)]
    [∀ k, TopologicalSpace (group k)] (symmetryType : ∀ k, SymmetryType (n + k) (group k))
    (equiv : H ≃* group 0) (incl : ∀ k, group k →* group (k + 1))
    (ρ_equiv : ∀ h, (symmetryType 0).ρ (equiv h) = S.ρ h)
    (ρ_incl : ∀ k h, (symmetryType (k + 1)).ρ (incl k h) =
      orthogonalGroup.succEmbedding (n + k) ((symmetryType k).ρ h))
    (existsUnique_incl_eq : ∀ k (g : group (k + 1)) (A : orthogonalGroup (Fin (n + k)) ℝ),
      (symmetryType (k + 1)).ρ g = orthogonalGroup.succEmbedding (n + k) A →
        ∃! h, incl k h = g ∧ (symmetryType k).ρ h = A)
    (continuous_equiv : Continuous equiv) (continuous_incl : ∀ k, Continuous (incl k)) :
    S.Stabilization where
  group := group
  ρ k := (symmetryType k).ρ
  equiv := equiv
  incl := incl
  ρ_equiv := ρ_equiv
  ρ_incl := ρ_incl
  existsUnique_incl_eq := existsUnique_incl_eq
  isTopologicalGroup k := (symmetryType k).isTopologicalGroup
  compactSpace k := (symmetryType k).compactSpace
  exists_faithful k := (symmetryType k).exists_faithful
  continuous_ρ k := (symmetryType k).continuous_ρ
  specialOrthogonal_le k := (symmetryType k).specialOrthogonal_le
  continuous_equiv := continuous_equiv
  continuous_incl := continuous_incl

/-- The stabilization `O(n) ⊂ O(n + 1) ⊂ ⋯` of the symmetry type `O(n)`: the group of index `k` is
`O(n + k)`, the homomorphisms `ρ` are identities, and `i` is the block embedding. -/
def full (n : ℕ) : (SymmetryType.full n).Stabilization :=
  ofSymmetryType (fun k => orthogonalGroup (Fin (n + k)) ℝ) (fun k => SymmetryType.full (n + k))
    (MulEquiv.refl _) (fun k => orthogonalGroup.succEmbedding (n + k)) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ A h => ⟨A, ⟨h.symm, rfl⟩, fun _ hB => hB.2⟩) continuous_id
    fun k => orthogonalGroup.continuous_succEmbedding (n + k)

/-- The stabilization `SO(n) ⊂ SO(n + 1) ⊂ ⋯` of the symmetry type `SO(n)`: the group of index `k`
is `SO(n + k)`, the homomorphisms `ρ` are the inclusions in `O(n + k)`, and `i` is the block
embedding. -/
def special (n : ℕ) : (SymmetryType.special n).Stabilization :=
  ofSymmetryType (fun k => specialOrthogonalGroup (Fin (n + k)) ℝ)
    (fun k => SymmetryType.special (n + k)) (MulEquiv.refl _)
    (fun k => specialOrthogonalGroup.succEmbedding (n + k)) (fun _ => rfl) (fun _ _ => rfl)
    (fun k g A h => by
      have hdet : (A : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = 1 := by
        rw [← orthogonalGroup.det_succEmbedding, ← h]
        exact (mem_specialOrthogonalGroup_iff.1 g.2).2
      refine ⟨⟨A, mem_specialOrthogonalGroup_iff.2 ⟨A.2, hdet⟩⟩, ⟨?_, rfl⟩, fun B hB => ?_⟩
      · exact Subtype.ext (congrArg (fun M : orthogonalGroup (Fin (n + k + 1)) ℝ =>
          (M : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ)) h.symm)
      · exact Subtype.ext (congrArg (fun M : orthogonalGroup (Fin (n + k)) ℝ =>
          (M : Matrix (Fin (n + k)) (Fin (n + k)) ℝ)) hB.2))
    continuous_id fun k => specialOrthogonalGroup.continuous_succEmbedding (n + k)

end Stabilization

end SymmetryType
