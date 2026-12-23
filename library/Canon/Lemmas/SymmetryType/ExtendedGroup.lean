/-
Properties of the extended symmetry groups of a stabilization of a symmetry type.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Extended
import Canon.Lemmas.SymmetryType.Tower

/-!
# Extended symmetry groups: properties

Let `(H_m, ρ_m, i_m)` be a stabilization of a symmetry type.  The extended symmetry groups `Ĥ_m`
are compact Hausdorff groups, the homomorphisms `ρ̂_m` and `î_m` are continuous, `φ_m` and `î_m`
are injective, the image of `î_m` is the preimage of the stabilizer of the first basis vector, the
component of `ρ̂_m` in `O(m)` is surjective, and `Ĥ_{m+1}` is transitive on the rays of `ℝ^{m+1}`.
-/

open Matrix

universe u

namespace Matrix

variable {n : ℕ}

theorem det_blockDiagThree (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    (blockDiagThree A c).det = A.det * c ^ 3 := by
  rw [blockDiagThree, det_reindex_self, det_fromBlocks_zero₂₁, det_smul, det_one,
    Fintype.card_fin, mul_one]

theorem blockDiagThree_injective :
    Function.Injective fun p : Matrix (Fin n) (Fin n) ℝ × ℝ => blockDiagThree p.1 p.2 := by
  rintro ⟨A, c⟩ ⟨B, d⟩ h
  have h1 : A = B := by
    ext i j
    simpa [blockDiagThree_castAdd_castAdd] using
      congrFun (congrFun h (Fin.castAdd 3 i)) (Fin.castAdd 3 j)
  have h2 : c = d := by
    simpa [blockDiagThree_natAdd_natAdd] using
      congrFun (congrFun h (Fin.natAdd n 0)) (Fin.natAdd n 0)
  rw [h1, h2]

theorem continuous_blockDiagThree {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin n) (Fin n) ℝ} {c : X → ℝ} (hA : Continuous A) (hc : Continuous c) :
    Continuous fun x => blockDiagThree (A x) (c x) := by
  unfold blockDiagThree
  exact (Continuous.matrix_fromBlocks hA continuous_const continuous_const
    (hc.smul continuous_const)).matrix_reindex _ _

end Matrix

namespace SymmetryType

variable {n : ℕ} {H : Type u} [Group H] [TopologicalSpace H]

theorem continuous_signBlock (n : ℕ) : Continuous (signBlock n) := by
  have h : Continuous fun p : ℤˣ × orthogonalGroup (Fin n) ℝ =>
      blockDiagThree (p.2 : Matrix (Fin n) (Fin n) ℝ) ((p.1 : ℤ) : ℝ) :=
    continuous_blockDiagThree (continuous_subtype_val.comp continuous_snd)
      ((continuous_of_discreteTopology (f := fun ε : ℤˣ => ((ε : ℤ) : ℝ))).comp continuous_fst)
  exact Continuous.subtype_mk h _

theorem signBlock_injective (n : ℕ) : Function.Injective (signBlock n) := by
  rintro ⟨ε, A⟩ ⟨δ, B⟩ h
  have h1 := blockDiagThree_injective
    (a₁ := ((A : Matrix (Fin n) (Fin n) ℝ), ((ε : ℤ) : ℝ)))
    (a₂ := ((B : Matrix (Fin n) (Fin n) ℝ), ((δ : ℤ) : ℝ))) (congrArg Subtype.val h)
  simp only [Prod.mk.injEq] at h1
  exact Prod.ext (Units.ext (Int.cast_injective h1.2)) (Subtype.ext h1.1)

namespace Stabilization

variable {S : SymmetryType n H} (T : S.Stabilization) (k : ℕ)

theorem mem_extendedGroup_iff {x : T.group (k + 3) × ℤˣ × orthogonalGroup (Fin (n + k)) ℝ} :
    x ∈ T.extendedGroup k ↔ T.ρ (k + 3) x.1 = signBlock (n + k) x.2 :=
  Iff.rfl

/-- The projections of the extended symmetry group form a commuting square:
`ρ_{m+3} ∘ φ_m = β ∘ ρ̂_m`. -/
theorem ρ_extendedFst (x : T.extendedGroup k) :
    T.ρ (k + 3) (T.extendedFst k x) = signBlock (n + k) (T.extendedHom k x) :=
  x.2

theorem isClosed_extendedGroup :
    IsClosed (T.extendedGroup k : Set (T.group (k + 3) × ℤˣ × orthogonalGroup (Fin (n + k)) ℝ)) :=
  isClosed_eq ((T.continuous_ρ (k + 3)).comp continuous_fst)
    ((continuous_signBlock (n + k)).comp continuous_snd)

instance compactSpace_extendedGroup : CompactSpace (T.extendedGroup k) :=
  haveI := compactSpace_orthogonalGroup (n + k)
  isCompact_iff_compactSpace.mp (T.isClosed_extendedGroup k).isCompact

theorem continuous_extendedFst : Continuous (T.extendedFst k) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_extendedHom : Continuous (T.extendedHom k) :=
  continuous_snd.comp continuous_subtype_val

@[simp]
theorem extendedFst_extendedIncl (x : T.extendedGroup k) :
    T.extendedFst (k + 1) (T.extendedIncl k x) = T.incl (k + 3) (T.extendedFst k x) :=
  rfl

@[simp]
theorem extendedHom_extendedIncl (x : T.extendedGroup k) :
    T.extendedHom (k + 1) (T.extendedIncl k x) =
      ((T.extendedHom k x).1, orthogonalGroup.succEmbedding (n + k) (T.extendedHom k x).2) :=
  rfl

theorem continuous_extendedIncl : Continuous (T.extendedIncl k) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
  · exact (T.continuous_incl (k + 3)).comp (T.continuous_extendedFst k)
  · exact continuous_fst.comp (T.continuous_extendedHom k)
  · exact (orthogonalGroup.continuous_succEmbedding (n + k)).comp
      (continuous_snd.comp (T.continuous_extendedHom k))

/-- The projection `φ_m : Ĥ_m → H_{m+3}` is injective, since `β` is. -/
theorem extendedFst_injective : Function.Injective (T.extendedFst k) := by
  intro x y h
  have h2 : signBlock (n + k) (T.extendedHom k x) = signBlock (n + k) (T.extendedHom k y) := by
    rw [← T.ρ_extendedFst, ← T.ρ_extendedFst, h]
  exact Subtype.ext (Prod.ext h (signBlock_injective (n + k) h2))

/-- The homomorphisms `î_m` of extended symmetry groups are injective. -/
theorem extendedIncl_injective : Function.Injective (T.extendedIncl k) := by
  intro x y h
  apply T.extendedFst_injective k
  apply T.incl_injective (k + 3)
  rw [← extendedFst_extendedIncl, ← extendedFst_extendedIncl, h]

/-- The image of `î_m` is the preimage, under the component of `ρ̂_{m+1}` in `O(m + 1)`, of the
stabilizer of the first basis vector. -/
theorem mem_range_extendedIncl_iff {g : T.extendedGroup (k + 1)} :
    g ∈ Set.range (T.extendedIncl k) ↔
      ((T.extendedHom (k + 1) g).2 : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) 0 0 = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [extendedHom_extendedIncl]
    exact succDiag_zero_zero _
  · intro h
    obtain ⟨A, hA⟩ : ∃ A : orthogonalGroup (Fin (n + k)) ℝ,
        orthogonalGroup.succEmbedding (n + k) A = (T.extendedHom (k + 1) g).2 :=
      orthogonalGroup.mem_range_succEmbedding_iff.2 h
    have hg : T.ρ (k + 1 + 3) (T.extendedFst (k + 1) g) =
        orthogonalGroup.succEmbedding (n + k + 3)
          (signBlock (n + k) ((T.extendedHom (k + 1) g).1, A)) := by
      rw [succEmbedding_signBlock, hA]
      exact T.ρ_extendedFst (k + 1) g
    obtain ⟨x, ⟨hx, hx'⟩, -⟩ := T.existsUnique_incl_eq (k + 3) (T.extendedFst (k + 1) g) _ hg
    refine ⟨⟨(x, (T.extendedHom (k + 1) g).1, A), hx'⟩, ?_⟩
    apply T.extendedFst_injective (k + 1)
    exact hx

/-- Every pair `(ε, A)` in `{±1} × O(m)` with `ε = det A` is a value of `ρ̂_m`. -/
theorem exists_extendedHom_eq (ε : ℤˣ) (A : orthogonalGroup (Fin (n + k)) ℝ)
    (h : ((ε : ℤ) : ℝ) = (A : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det) :
    ∃ g, T.extendedHom k g = (ε, A) := by
  have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  have hdet :
      (signBlock (n + k) (ε, A) : Matrix (Fin (n + k + 3)) (Fin (n + k + 3)) ℝ).det = 1 := by
    rw [coe_signBlock, det_blockDiagThree, ← h]
    calc ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) ^ 3
        = (((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ)) * (((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ)) := by ring
      _ = 1 := by rw [hε, mul_one]
  obtain ⟨x, hx⟩ := T.exists_ρ_eq_of_det_eq_one (k + 3) (signBlock (n + k) (ε, A)) hdet
  exact ⟨⟨(x, ε, A), hx⟩, rfl⟩

/-- The component of `ρ̂_m` in `O(m)` is surjective. -/
theorem exists_extendedHom_snd_eq (A : orthogonalGroup (Fin (n + k)) ℝ) :
    ∃ g, (T.extendedHom k g).2 = A := by
  have hA : (A : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det *
      (A : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = 1 := by
    have h := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin (n + k)) ℝ).1 A.2)
    rwa [det_mul, det_transpose, det_one] at h
  rcases mul_self_eq_one_iff.1 hA with h | h
  · obtain ⟨g, hg⟩ := T.exists_extendedHom_eq k 1 A (by rw [h]; simp)
    exact ⟨g, by rw [hg]⟩
  · obtain ⟨g, hg⟩ := T.exists_extendedHom_eq k (-1) A (by rw [h]; simp)
    exact ⟨g, by rw [hg]⟩

/-- The group `Ĥ_{m+1}` is transitive on the rays of `ℝ^{m+1}`: every vector is taken by the
component of `ρ̂_{m+1}` in `O(m + 1)` of some element to a non-negative multiple of the first basis
vector. -/
theorem exists_extendedHom_snd_mulVec (c : Fin (n + k + 1) → ℝ) :
    ∃ g : T.extendedGroup (k + 1),
      0 ≤ (((T.extendedHom (k + 1) g).2 : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) *ᵥ c) 0 ∧
        ∀ j : Fin (n + k), (((T.extendedHom (k + 1) g).2 :
          Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) *ᵥ c) j.succ = 0 := by
  obtain ⟨A, hA, hc⟩ := exists_mem_orthogonalGroup_mulVec_eq_single c 0
  obtain ⟨g, hg⟩ := T.exists_extendedHom_snd_eq (k + 1) ⟨A, hA⟩
  refine ⟨g, ?_, fun j => ?_⟩
  · rw [hg]
    show 0 ≤ (A *ᵥ c) 0
    rw [hc, Pi.single_eq_same]
    exact Real.sqrt_nonneg _
  · rw [hg]
    show (A *ᵥ c) j.succ = 0
    rw [hc, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]

/-- An element of `Ĥ_{m+1}` whose component in `O(m + 1)` fixes the first basis vector lies in the
image of `î_m`. -/
theorem mem_range_extendedIncl (g : T.extendedGroup (k + 1))
    (hg : ((T.extendedHom (k + 1) g).2 : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) 0 0 = 1) :
    g ∈ (T.extendedIncl k).range :=
  (T.mem_range_extendedIncl_iff k).2 hg

end Stabilization

end SymmetryType
