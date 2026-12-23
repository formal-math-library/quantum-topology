/-
Tests for the stable orthogonal group.
-/
import Canon.LinearAlgebra.StableOrthogonalGroup
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Canon.Lemmas.Topology.SequentialColimitProd
import Canon.Topology.VectorBundle.StringStructure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Tests for `Matrix.StableOrthogonalGroup`

* The transition maps: `A ↦ diag(A, 1)`, by entries and as a block matrix; they are injective.
* The colimit: the maps `O(d) → O` are injective homomorphisms, compatible with the transition
  maps, and every element of `O` comes from some `O(d)`; two matrices give the same element
  exactly when they agree after adding ones; homomorphisms out of `O` are the compatible families
  of homomorphisms out of the `O(d)`.
* Values: the determinant is a homomorphism on `O` with values `1` and `-1`, both taken; the
  reflection of the line gives an element of order two; `O` is not commutative.
* The topology: the maps `O(d) → O` are continuous; a subset of `O` is open exactly when its
  preimages in the `O(d)` are; a map out of `O` is continuous exactly when its restrictions to
  the `O(d)` are; the product `O × O` is the colimit of the products `O(d) × O(d)`, so `O` is a
  topological group; the determinant is continuous; the rotations of the plane form a path in
  `O`, and `O` is not discrete.
* Comparison with `StableOrthogonalGroup`, the colimit of the same groups along the composites of
  the maps `Matrix.orthogonalGroup.stabilize`: the transition maps agree and the two groups are
  isomorphic, by an isomorphism that is a homeomorphism.
-/

namespace Matrix

namespace StableOrthogonalGroup

open orthogonalGroup

section Transition

variable {m n : ℕ}

/-- The transition map sends `A` to the block matrix `diag(A, 1)`: the entries in the first `m`
rows and columns are those of `A`, the others those of the identity. -/
theorem stabilization_apply (h : m ≤ n) (A : orthogonalGroup (Fin m) ℝ) (i j : Fin n) :
    (stabilization h A : Matrix (Fin n) (Fin n) ℝ) i j =
      if hij : (i : ℕ) < m ∧ (j : ℕ) < m then
        (A : Matrix (Fin m) (Fin m) ℝ) ⟨i, hij.1⟩ ⟨j, hij.2⟩
      else if i = j then 1 else 0 :=
  blockOne_apply h _ i j

/-- The map `O(d) → O(d + 1)` in block form: `A ↦ diag(A, 1)`, the new coordinate being the last
one. -/
theorem stabilization_succ (d : ℕ) (A : orthogonalGroup (Fin d) ℝ) :
    (stabilization (Nat.le_add_right d 1) A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (A : Matrix (Fin d) (Fin d) ℝ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  ext i j
  rw [stabilization_apply]
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases x with a | b <;> rcases y with c | e
  · rw [fromBlocks_apply₁₁, dif_pos ⟨by simp, by simp⟩]
    congr 1
  · have hb : (finSumFinEquiv (Sum.inr e : Fin d ⊕ Fin 1) : ℕ) = d + e := by simp
    rw [fromBlocks_apply₁₂, dif_neg (fun hh => by omega), if_neg (fun hh => by
      have h1 := congrArg Fin.val hh
      have h2 : (finSumFinEquiv (Sum.inl a : Fin d ⊕ Fin 1) : ℕ) = a := by simp
      have := a.2
      omega)]
    rfl
  · have hb : (finSumFinEquiv (Sum.inr b : Fin d ⊕ Fin 1) : ℕ) = d + b := by simp
    rw [fromBlocks_apply₂₁, dif_neg (fun hh => by omega), if_neg (fun hh => by
      have h1 := congrArg Fin.val hh
      have h2 : (finSumFinEquiv (Sum.inl c : Fin d ⊕ Fin 1) : ℕ) = c := by simp
      have := c.2
      omega)]
    rfl
  · have hb : (finSumFinEquiv (Sum.inr b : Fin d ⊕ Fin 1) : ℕ) = d + b := by simp
    rw [fromBlocks_apply₂₂, dif_neg (fun hh => by omega), one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq]

/-- For `m = n` the transition map is the identity. -/
theorem stabilization_self (A : orthogonalGroup (Fin m) ℝ) : stabilization (le_refl m) A = A :=
  Subtype.ext (blockOne_self _)

/-- The transition maps compose. -/
theorem stabilization_stabilization {k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k)
    (A : orthogonalGroup (Fin m) ℝ) :
    stabilization h₂ (stabilization h₁ A) = stabilization (h₁.trans h₂) A :=
  Subtype.ext (blockOne_blockOne h₁ h₂ _)

/-- The transition maps are injective. -/
theorem stabilization_injective (h : m ≤ n) : Function.Injective (stabilization h) :=
  fun _ _ hAB => Subtype.ext (blockOne_injective h (congrArg Subtype.val hAB))

/-- The transition maps preserve the determinant. -/
theorem det_stabilization (h : m ≤ n) (A : orthogonalGroup (Fin m) ℝ) :
    (stabilization h A : Matrix (Fin n) (Fin n) ℝ).det = (A : Matrix (Fin m) (Fin m) ℝ).det :=
  det_blockOne h _

end Transition

section Colimit

variable {m n : ℕ}

/-- The maps `O(d) → O` are compatible with the transition maps. -/
theorem of_stabilization (h : m ≤ n) (A : orthogonalGroup (Fin m) ℝ) :
    of n (stabilization h A) = of m A :=
  (DirectLimit.eq_of_le (f := fun _ _ h => stabilization h)
    (⟨m, A⟩ : Σ d : ℕ, orthogonalGroup (Fin d) ℝ) n h).symm

/-- Each `O(d)` embeds into the stable orthogonal group. -/
theorem of_injective (d : ℕ) : Function.Injective (of d) :=
  DirectLimit.mk_injective (fun _ _ h => stabilization h)
    (fun _ _ h => stabilization_injective h) d

/-- Every element of the stable orthogonal group comes from some `O(d)`. -/
theorem exists_of_eq (x : StableOrthogonalGroup) :
    ∃ (d : ℕ) (A : orthogonalGroup (Fin d) ℝ), of d A = x := by
  obtain ⟨d, A, hx⟩ := DirectLimit.exists_eq_mk (f := fun _ _ h => stabilization h) x
  exact ⟨d, A, hx.symm⟩

/-- Any two elements of the stable orthogonal group come from one `O(d)`. -/
theorem exists_of_eq_and_of_eq (x y : StableOrthogonalGroup) :
    ∃ (d : ℕ) (A B : orthogonalGroup (Fin d) ℝ), of d A = x ∧ of d B = y := by
  obtain ⟨d, A, B, hx, hy⟩ :=
    DirectLimit.exists_eq_mk₂ (f := fun _ _ h => stabilization h) x y
  exact ⟨d, A, B, hx.symm, hy.symm⟩

/-- Two orthogonal matrices give the same element of the stable orthogonal group exactly when
they agree after adding ones up to a common size. -/
theorem of_eq_of_iff (A : orthogonalGroup (Fin m) ℝ) (B : orthogonalGroup (Fin n) ℝ) :
    of m A = of n B ↔
      stabilization (le_max_left m n) A = stabilization (le_max_right m n) B := by
  rw [← of_stabilization (le_max_left m n) A, ← of_stabilization (le_max_right m n) B]
  exact (of_injective _).eq_iff

/-- The universal property of the colimit: a family of homomorphisms out of the groups `O(d)`
that is compatible with the transition maps comes from exactly one homomorphism out of the
stable orthogonal group. -/
theorem existsUnique_monoidHom {G : Type*} [Monoid G]
    (φ : ∀ d : ℕ, orthogonalGroup (Fin d) ℝ →* G)
    (hφ : ∀ (m n : ℕ) (h : m ≤ n) (A : orthogonalGroup (Fin m) ℝ),
      φ n (stabilization h A) = φ m A) :
    ∃! Φ : StableOrthogonalGroup →* G, ∀ (d : ℕ) (A : orthogonalGroup (Fin d) ℝ),
      Φ (of d A) = φ d A := by
  let F : StableOrthogonalGroup → G :=
    DirectLimit.lift (fun _ _ h => stabilization h) (fun d A => φ d A)
      (fun m n h A => (hφ m n h A).symm)
  have hF : ∀ (d : ℕ) (A : orthogonalGroup (Fin d) ℝ), F (of d A) = φ d A := fun _ _ => rfl
  refine ⟨
    { toFun := F
      map_one' := by rw [← map_one (of 0), hF, map_one]
      map_mul' := fun x y => by
        obtain ⟨d, A, B, rfl, rfl⟩ := exists_of_eq_and_of_eq x y
        rw [← map_mul, hF, hF, hF, map_mul] },
    hF, fun Ψ hΨ => ?_⟩
  ext x
  obtain ⟨d, A, rfl⟩ := exists_of_eq x
  exact (hΨ d A).trans (hF d A).symm

end Colimit

section Values

/-- The determinant passes to the stable orthogonal group: there is exactly one homomorphism to
the real numbers that is the determinant on every `O(d)`. -/
theorem existsUnique_det :
    ∃! χ : StableOrthogonalGroup →* ℝ, ∀ (d : ℕ) (A : orthogonalGroup (Fin d) ℝ),
      χ (of d A) = (A : Matrix (Fin d) (Fin d) ℝ).det :=
  existsUnique_monoidHom
    (fun d => (detMonoidHom (n := Fin d) (R := ℝ)).comp (orthogonalGroup (Fin d) ℝ).subtype)
    fun _ _ h A => det_stabilization h A

/-- The determinant on the stable orthogonal group takes only the values `1` and `-1`. -/
theorem det_eq_one_or_eq_neg_one (χ : StableOrthogonalGroup →* ℝ)
    (hχ : ∀ (d : ℕ) (A : orthogonalGroup (Fin d) ℝ),
      χ (of d A) = (A : Matrix (Fin d) (Fin d) ℝ).det)
    (x : StableOrthogonalGroup) : χ x = 1 ∨ χ x = -1 := by
  obtain ⟨d, A, rfl⟩ := exists_of_eq x
  rw [hχ]
  have h1 : (A : Matrix (Fin d) (Fin d) ℝ).det * (A : Matrix (Fin d) (Fin d) ℝ).det = 1 := by
    have h2 := congrArg det ((mem_orthogonalGroup_iff (Fin d) ℝ).mp A.2)
    rwa [det_mul, det_transpose, det_one] at h2
  exact mul_self_eq_one_iff.mp h1

/-- The reflection of the line, the matrix `-1` of size one, gives an element of the stable
orthogonal group of determinant `-1`. -/
theorem det_of_neg_one (χ : StableOrthogonalGroup →* ℝ)
    (hχ : ∀ (d : ℕ) (A : orthogonalGroup (Fin d) ℝ),
      χ (of d A) = (A : Matrix (Fin d) (Fin d) ℝ).det) :
    χ (of 1 (-1)) = -1 := by
  have h1 : ((-1 : orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = -1 := rfl
  rw [hχ, h1, det_unique, neg_apply, one_apply_eq]

/-- The reflection of the line gives an element of order two of the stable orthogonal group. -/
theorem of_neg_one_ne_one_and_mul_self :
    of 1 (-1) ≠ 1 ∧ of 1 (-1) * of 1 (-1) = 1 := by
  constructor
  · intro h
    rw [← map_one (of 1)] at h
    have h2 := congrArg (fun A : orthogonalGroup (Fin 1) ℝ =>
      (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0) (of_injective 1 h)
    have h1 : ((-1 : orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = -1 := rfl
    have h3 : ((1 : orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = 1 := rfl
    simp only [h1, h3, neg_apply, one_apply_eq] at h2
    norm_num at h2
  · rw [← map_mul, neg_one_mul, neg_neg, map_one]

/-- The stable orthogonal group is not commutative: the images of a reflection and of a quarter
turn of the plane do not commute. -/
theorem exists_mul_ne_mul : ∃ x y : StableOrthogonalGroup, x * y ≠ y * x := by
  have hs : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hr : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨of 2 ⟨_, hs⟩, of 2 ⟨_, hr⟩, fun h => ?_⟩
  rw [← map_mul, ← map_mul] at h
  have h2 := congrArg (fun A : orthogonalGroup (Fin 2) ℝ =>
    (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) (of_injective 2 h)
  simp at h2
  norm_num at h2

end Values

section Topology

variable {m n : ℕ}

/-- The transition maps are continuous. -/
theorem continuous_stabilization (h : m ≤ n) : Continuous (stabilization h) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  by_cases hij : (i : ℕ) < m ∧ (j : ℕ) < m
  · have he : (fun A : orthogonalGroup (Fin m) ℝ => blockOne h (A : Matrix (Fin m) (Fin m) ℝ) i j)
        = fun A : orthogonalGroup (Fin m) ℝ =>
          (A : Matrix (Fin m) (Fin m) ℝ) ⟨i, hij.1⟩ ⟨j, hij.2⟩ :=
      funext fun A => by rw [blockOne_apply, dif_pos hij]
    exact he ▸ (continuous_apply_apply _ _).comp continuous_subtype_val
  · have he : (fun A : orthogonalGroup (Fin m) ℝ => blockOne h (A : Matrix (Fin m) (Fin m) ℝ) i j)
        = fun _ => if i = j then 1 else 0 :=
      funext fun A => by rw [blockOne_apply, dif_neg hij]
    exact he ▸ continuous_const

/-- The map from the disjoint union of the `O(d)` onto `O` is a quotient map. -/
theorem isQuotientMap_mk :
    Topology.IsQuotientMap fun x : Σ d : ℕ, orthogonalGroup (Fin d) ℝ => of x.1 x.2 :=
  isQuotientMap_quotient_mk'

/-- The maps `O(d) → O` are continuous. -/
theorem continuous_of (d : ℕ) : Continuous (of d) :=
  isQuotientMap_mk.continuous.comp continuous_sigmaMk

/-- **The colimit topology**: a subset of `O` is open exactly when its preimage in every `O(d)`
is open. -/
theorem isOpen_iff (s : Set StableOrthogonalGroup) : IsOpen s ↔ ∀ d, IsOpen (of d ⁻¹' s) :=
  (isQuotientMap_mk.isOpen_preimage (s := s)).symm.trans isOpen_sigma_iff

/-- **The universal property of the colimit topology**: a map out of `O` is continuous exactly
when its restriction to every `O(d)` is continuous. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] (f : StableOrthogonalGroup → Y) :
    Continuous f ↔ ∀ d, Continuous (f ∘ of d) :=
  (isQuotientMap_mk.continuous_iff (g := f)).trans continuous_sigma_iff

/-- **The product `O × O` is the colimit of the products `O(d) × O(d)`**: a subset of `O × O` is
open, for the product topology, exactly when its preimage in every `O(d) × O(d)` is open. -/
theorem isOpen_prod_iff_forall (W : Set (StableOrthogonalGroup × StableOrthogonalGroup)) :
    IsOpen W ↔ ∀ d, IsOpen (Prod.map (of d) (of d) ⁻¹' W) := by
  refine ⟨fun h d => h.preimage ((continuous_of d).prodMap (continuous_of d)), fun h => ?_⟩
  have hc : ∀ d, CompactSpace (orthogonalGroup (Fin d) ℝ) := compactSpace_orthogonalGroup
  refine Topology.SequentialColimit.isOpen_prod_of_forall_isOpen_preimage
    (Y := fun d => orthogonalGroup (Fin d) ℝ) (f := fun d => of d)
    (j := fun d => stabilization (Nat.le_succ d)) (fun d => continuous_stabilization _)
    of_injective (fun d A => of_stabilization _ A) (fun U hU => (isOpen_iff U).2 hU)
    (fun x y => ?_) h
  obtain ⟨d, A, B, rfl, rfl⟩ := exists_of_eq_and_of_eq x y
  exact ⟨d, A, B, rfl, rfl⟩

/-- **`O` is a topological group**: multiplication and inversion are continuous for the colimit
topology. -/
theorem isTopologicalGroup : IsTopologicalGroup StableOrthogonalGroup where
  continuous_mul := by
    refine continuous_def.2 fun U hU => (isOpen_prod_iff_forall _).2 fun d => ?_
    have he : Prod.map (of d) (of d) ⁻¹'
          ((fun p : StableOrthogonalGroup × StableOrthogonalGroup => p.1 * p.2) ⁻¹' U) =
        (fun p : orthogonalGroup (Fin d) ℝ × orthogonalGroup (Fin d) ℝ => p.1 * p.2) ⁻¹'
          (of d ⁻¹' U) := by
      ext p
      simp only [Set.mem_preimage, Prod.map_fst, Prod.map_snd, map_mul]
    rw [he]
    exact ((continuous_of d).isOpen_preimage U hU).preimage continuous_mul
  continuous_inv := (continuous_iff _).2 fun d => by
    have he : (fun x : StableOrthogonalGroup => x⁻¹) ∘ of d = of d ∘ fun A => A⁻¹ :=
      funext fun A => (map_inv (of d) A).symm
    rw [he]
    exact (continuous_of d).comp continuous_inv

/-- The determinant is continuous on `O`. -/
theorem continuous_det (χ : StableOrthogonalGroup →* ℝ)
    (hχ : ∀ (d : ℕ) (A : orthogonalGroup (Fin d) ℝ),
      χ (of d A) = (A : Matrix (Fin d) (Fin d) ℝ).det) : Continuous χ :=
  (continuous_iff _).2 fun d => by
    have he : χ ∘ of d = fun A : orthogonalGroup (Fin d) ℝ =>
        (A : Matrix (Fin d) (Fin d) ℝ).det := funext fun A => hχ d A
    rw [he]
    exact continuous_subtype_val.matrix_det

/-- The rotation of the plane by the angle `t`. -/
noncomputable def rotation (t : ℝ) : orthogonalGroup (Fin 2) ℝ :=
  ⟨!![Real.cos t, -Real.sin t; Real.sin t, Real.cos t], by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← sq, Real.cos_sq_add_sin_sq,
        Real.sin_sq_add_cos_sq, mul_comm]⟩

/-- **The rotations of the plane form a path in `O`**: the map sending `t` to the class of the
rotation by `t` is continuous. -/
theorem continuous_of_rotation : Continuous fun t : ℝ => of 2 (rotation t) := by
  refine (continuous_of 2).comp (Continuous.subtype_mk (continuous_matrix fun i j => ?_) _)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The half turn is not the identity of `O`. -/
theorem of_rotation_pi_ne : of 2 (rotation Real.pi) ≠ of 2 (rotation 0) := by
  intro h
  have h2 := congrArg (fun A : orthogonalGroup (Fin 2) ℝ =>
    (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0) (of_injective 2 h)
  simp [rotation] at h2
  norm_num at h2

/-- **`O` is not discrete**: the rotations join the identity to the half turn. -/
theorem not_discreteTopology : ¬ DiscreteTopology StableOrthogonalGroup := by
  intro hd
  exact of_rotation_pi_ne (PreconnectedSpace.constant inferInstance continuous_of_rotation)

end Topology

section Comparison

variable {m n : ℕ}

/-- The map `O(d) → O(d + 1)` is `Matrix.orthogonalGroup.stabilize`. -/
theorem stabilization_succ_eq_stabilize (d : ℕ) (A : orthogonalGroup (Fin d) ℝ) :
    stabilization (Nat.le_add_right d 1) A = orthogonalGroup.stabilize d A :=
  Subtype.ext (stabilization_succ d A)

/-- The transition maps are the composites of the maps `Matrix.orthogonalGroup.stabilize`. -/
theorem stabilization_eq_natLERec (h : m ≤ n) (A : orthogonalGroup (Fin m) ℝ) :
    stabilization h A = MonoidHom.natLERec orthogonalGroup.stabilize m n h A := by
  induction n, h using Nat.le_induction with
  | base => rw [stabilization_self, MonoidHom.natLERec_apply, Nat.leRecOn_self]
  | succ n h ih =>
    rw [← stabilization_stabilization h (Nat.le_add_right n 1), stabilization_succ_eq_stabilize,
      ih, MonoidHom.natLERec_apply, MonoidHom.natLERec_apply, Nat.leRecOn_succ h]

/-- The stable orthogonal group is isomorphic to `StableOrthogonalGroup`, the colimit of the
same groups along the composites of the maps `Matrix.orthogonalGroup.stabilize`, by an
isomorphism of groups that respects the maps from the groups `O(d)` and is a homeomorphism. -/
theorem exists_mulEquiv_stableOrthogonalGroup :
    ∃ e : StableOrthogonalGroup ≃* _root_.StableOrthogonalGroup,
      (∀ (d : ℕ) (A : orthogonalGroup (Fin d) ℝ),
        e (of d A) = (⟦⟨d, A⟩⟧ : _root_.StableOrthogonalGroup)) ∧
        Continuous e ∧ Continuous e.symm := by
  let ι : ∀ d : ℕ, orthogonalGroup (Fin d) ℝ →* _root_.StableOrthogonalGroup := fun d =>
    { toFun := fun A => ⟦⟨d, A⟩⟧
      map_one' :=
        (DirectLimit.one_def (f := MonoidHom.natLERec orthogonalGroup.stabilize) d).symm
      map_mul' := fun A B =>
        (DirectLimit.mul_def (f := MonoidHom.natLERec orthogonalGroup.stabilize) d A B).symm }
  have hι : ∀ (m n : ℕ) (h : m ≤ n) (A : orthogonalGroup (Fin m) ℝ),
      ι n (stabilization h A) = ι m A := fun m n h A => by
    rw [stabilization_eq_natLERec]
    exact (DirectLimit.eq_of_le (⟨m, A⟩ : Σ d : ℕ, orthogonalGroup (Fin d) ℝ) n h).symm
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_monoidHom ι hι
  have hinj : Function.Injective Φ := fun x y hxy => by
    obtain ⟨d, A, B, rfl, rfl⟩ := exists_of_eq_and_of_eq x y
    rw [hΦ, hΦ] at hxy
    have h2 : A = B := DirectLimit.mk_injective (MonoidHom.natLERec orthogonalGroup.stabilize)
      (fun i j hij A B hAB => stabilization_injective hij (by
        rw [stabilization_eq_natLERec, stabilization_eq_natLERec]
        exact hAB)) d hxy
    rw [h2]
  have hsurj : Function.Surjective Φ := fun y => by
    obtain ⟨d, A, rfl⟩ :=
      DirectLimit.exists_eq_mk (MonoidHom.natLERec orthogonalGroup.stabilize) y
    exact ⟨of d A, hΦ d A⟩
  refine ⟨MulEquiv.ofBijective Φ ⟨hinj, hsurj⟩, hΦ, (continuous_iff _).2 fun d => ?_,
    isQuotientMap_quotient_mk'.continuous_iff.2 (continuous_sigma_iff.2 fun d => ?_)⟩
  · have he : Φ ∘ of d = fun A => (⟦⟨d, A⟩⟧ : _root_.StableOrthogonalGroup) :=
      funext fun A => hΦ d A
    exact he ▸ continuous_quotient_mk'.comp continuous_sigmaMk
  · have he : (fun A : orthogonalGroup (Fin d) ℝ => (MulEquiv.ofBijective Φ ⟨hinj, hsurj⟩).symm
        (⟦⟨d, A⟩⟧ : _root_.StableOrthogonalGroup)) = of d :=
      funext fun A => (MulEquiv.symm_apply_eq _).2 (hΦ d A).symm
    exact he ▸ continuous_of d

end Comparison

end StableOrthogonalGroup

end Matrix
