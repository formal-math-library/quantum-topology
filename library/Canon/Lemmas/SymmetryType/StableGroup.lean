/-
Properties of the stable symmetry group and of the stable orthogonal group.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Stabilization
import Canon.Lemmas.SymmetryType.Tower
import Canon.Lemmas.Topology.SequentialColimitProd

/-!
# The stable symmetry group: properties

The stable orthogonal group `O` and the stable symmetry group `H` of a stabilization are colimits
of sequences of injective homomorphisms.  This file proves: the groups of the sequences embed in
the colimits and exhaust them; the universal property of the colimits; the determinant on `O`;
the colimit topologies (a map from a colimit is continuous when its restrictions to the groups
of the sequence are), for which the colimits are topological groups; the formula of the stable
homomorphism `ρ : H → O`, its kernel (the internal
symmetry group of the symmetry type) and its image (which contains the classes of the matrices of
determinant `1`); and it computes `ρ` for the stabilizations of `O(n)` and of `SO(n)`.
-/

open Matrix

universe u

namespace Matrix.orthogonalGroup

/-- The block embedding `O(i) → O(j)`, for `i ≤ j`, is injective. -/
theorem succEmbeddingLE_injective {i j : ℕ} (h : i ≤ j) :
    Function.Injective (succEmbeddingLE i j h) := by
  induction j, h using Nat.le_induction with
  | base => rw [succEmbeddingLE_self]; exact Function.injective_id
  | succ j h ih =>
    rw [succEmbeddingLE_succ h]
    exact (succEmbedding_injective j).comp ih

/-- The block embedding `O(i) → O(j)`, for `i ≤ j`, keeps the determinant. -/
theorem det_succEmbeddingLE {i j : ℕ} (h : i ≤ j) (A : orthogonalGroup (Fin i) ℝ) :
    (succEmbeddingLE i j h A : Matrix (Fin j) (Fin j) ℝ).det =
      (A : Matrix (Fin i) (Fin i) ℝ).det := by
  induction j, h using Nat.le_induction with
  | base => rw [succEmbeddingLE_self]; rfl
  | succ j h ih =>
    rw [succEmbeddingLE_succ h, MonoidHom.comp_apply, det_succEmbedding, ih]

/-- The block embeddings `O(i) → O(j)` and `O(j) → O(k)` compose to the block embedding `O(i) →
O(k)`. -/
theorem succEmbeddingLE_trans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (A : orthogonalGroup (Fin i) ℝ) :
    succEmbeddingLE j k hjk (succEmbeddingLE i j hij A) = succEmbeddingLE i k (hij.trans hjk) A :=
  DirectedSystem.map_map' (f := succEmbeddingLE) hij hjk A

/-- A matrix and its image under a block embedding have the same class in `O`. -/
theorem toStable_succEmbeddingLE {i j : ℕ} (h : i ≤ j) (A : orthogonalGroup (Fin i) ℝ) :
    toStable j (succEmbeddingLE i j h A) = toStable i A :=
  DirectLimit.mk_apply (F := fun m => orthogonalGroup (Fin m) ℝ) (f := succEmbeddingLE) i j A h

/-- The matrices `A` and `diag(1, A)` have the same class in `O`. -/
theorem toStable_succEmbedding (m : ℕ) (A : orthogonalGroup (Fin m) ℝ) :
    toStable (m + 1) (succEmbedding m A) = toStable m A := by
  have h := toStable_succEmbeddingLE (Nat.le_succ m) A
  rwa [succEmbeddingLE_succ le_rfl, succEmbeddingLE_self] at h

/-- Two orthogonal matrices have the same class in `O` exactly when they become equal in some
larger orthogonal group. -/
theorem toStable_eq_toStable_iff {i j : ℕ} (A : orthogonalGroup (Fin i) ℝ)
    (B : orthogonalGroup (Fin j) ℝ) :
    toStable i A = toStable j B ↔
      ∃ (k : ℕ) (hi : i ≤ k) (hj : j ≤ k), succEmbeddingLE i k hi A = succEmbeddingLE j k hj B :=
  Quotient.eq (r := DirectLimit.setoid (F := fun m => orthogonalGroup (Fin m) ℝ) succEmbeddingLE)

/-- The groups `O(m)` embed in the stable orthogonal group. -/
theorem toStable_injective (m : ℕ) : Function.Injective (toStable m) :=
  DirectLimit.mk_injective (F := fun m => orthogonalGroup (Fin m) ℝ) succEmbeddingLE
    (fun _ _ h => succEmbeddingLE_injective h) m

/-- Every element of the stable orthogonal group is the class of a matrix. -/
theorem exists_toStable_eq (x : Stable) : ∃ (m : ℕ) (A : orthogonalGroup (Fin m) ℝ),
    toStable m A = x := by
  obtain ⟨m, A, rfl⟩ := DirectLimit.exists_eq_mk
    (F := fun m => orthogonalGroup (Fin m) ℝ) succEmbeddingLE x
  exact ⟨m, A, rfl⟩

/-- Every element of the stable orthogonal group is the class of a matrix of any given size or
more. -/
theorem exists_toStable_add_eq (x : Stable) (N : ℕ) :
    ∃ (k : ℕ) (A : orthogonalGroup (Fin (N + k)) ℝ), toStable (N + k) A = x := by
  obtain ⟨m, A, rfl⟩ := exists_toStable_eq x
  exact ⟨m, succEmbeddingLE m (N + m) (Nat.le_add_left m N) A, toStable_succEmbeddingLE _ A⟩

/-- The universal property of the stable orthogonal group: a family of homomorphisms on the
groups `O(m)` that is compatible with the block embeddings extends uniquely to `O`. -/
theorem existsUnique_lift_stable {G : Type*} [Group G] (f : ∀ m, orthogonalGroup (Fin m) ℝ →* G)
    (hf : ∀ m A, f (m + 1) (succEmbedding m A) = f m A) :
    ∃! F : Stable →* G, ∀ m A, F (toStable m A) = f m A := by
  have hle : ∀ i j (h : i ≤ j) (A : orthogonalGroup (Fin i) ℝ),
      f i A = f j (succEmbeddingLE i j h A) := by
    intro i j h A
    induction j, h using Nat.le_induction with
    | base => rw [succEmbeddingLE_self]; rfl
    | succ j h ih => rw [succEmbeddingLE_succ h, MonoidHom.comp_apply, hf, ih]
  refine ⟨{ toFun := DirectLimit.lift succEmbeddingLE (fun m A => f m A) hle
            map_one' := ?_
            map_mul' := ?_ }, fun m A => rfl, fun F hF => ?_⟩
  · change DirectLimit.lift succEmbeddingLE _ _
      (1 : DirectLimit (fun m => orthogonalGroup (Fin m) ℝ) succEmbeddingLE) = 1
    rw [DirectLimit.one_def 0]
    exact map_one (f 0)
  · intro x y
    induction x, y using DirectLimit.induction₂ with
    | _ k a b =>
      change DirectLimit.lift succEmbeddingLE _ _
        ((⟦⟨k, a⟩⟧ : DirectLimit (fun m => orthogonalGroup (Fin m) ℝ) succEmbeddingLE) *
          ⟦⟨k, b⟩⟧) = _
      rw [DirectLimit.mul_def]
      exact map_mul (f k) a b
  · ext x
    obtain ⟨m, A, rfl⟩ := exists_toStable_eq x
    exact hF m A

/-- The determinant is defined on the stable orthogonal group. -/
theorem existsUnique_det_stable :
    ∃! d : Stable →* ℝ, ∀ (m : ℕ) (A : orthogonalGroup (Fin m) ℝ),
      d (toStable m A) = (A : Matrix (Fin m) (Fin m) ℝ).det := by
  have h := existsUnique_lift_stable (G := ℝˣ)
    (fun m => (Units.map (detMonoidHom (n := Fin m) (R := ℝ))).comp
      (Unitary.toUnits (R := Matrix (Fin m) (Fin m) ℝ))) (fun m A => Units.ext (det_succEmbedding A))
  obtain ⟨F, hF, -⟩ := h
  refine ⟨(Units.coeHom ℝ).comp F, fun m A => congrArg Units.val (hF m A), fun d hd => ?_⟩
  ext x
  obtain ⟨m, A, rfl⟩ := exists_toStable_eq x
  exact (hd m A).trans (congrArg Units.val (hF m A)).symm

/-! ### The colimit topology of the stable orthogonal group -/

/-- A subset of the stable orthogonal group is open exactly when its preimages in the groups
`O(m)` are open. -/
theorem isOpen_stable_iff {U : Set Stable} : IsOpen U ↔ ∀ m, IsOpen (toStable m ⁻¹' U) :=
  isOpen_iSup_iff.trans (forall_congr' fun _ => isOpen_coinduced)

/-- A map from the stable orthogonal group is continuous exactly when its restrictions to the
groups `O(m)` are continuous. -/
theorem continuous_stable_iff {X : Type*} [TopologicalSpace X] {f : Stable → X} :
    Continuous f ↔ ∀ m, Continuous (f ∘ toStable m) :=
  continuous_iSup_dom.trans (forall_congr' fun _ => continuous_coinduced_dom)

/-- The block embedding `O(i) → O(j)`, for `i ≤ j`, is continuous. -/
theorem continuous_succEmbeddingLE {i j : ℕ} (h : i ≤ j) : Continuous (succEmbeddingLE i j h) := by
  induction j, h using Nat.le_induction with
  | base => rw [succEmbeddingLE_self]; exact continuous_id
  | succ j h ih =>
    rw [succEmbeddingLE_succ h]
    exact (continuous_succEmbedding j).comp ih

/-- The determinant is a continuous homomorphism on the stable orthogonal group. -/
theorem exists_continuous_det_stable :
    ∃ d : Stable →ₜ* ℝ, ∀ (m : ℕ) (A : orthogonalGroup (Fin m) ℝ),
      d (toStable m A) = (A : Matrix (Fin m) (Fin m) ℝ).det := by
  obtain ⟨d, hd, -⟩ := existsUnique_det_stable
  refine ⟨⟨d, continuous_stable_iff.2 fun m => ?_⟩, hd⟩
  have h : (d ∘ toStable m) = fun A : orthogonalGroup (Fin m) ℝ =>
      (A : Matrix (Fin m) (Fin m) ℝ).det := funext (hd m)
  exact h ▸ continuous_subtype_val.matrix_det

/-- The product of the stable orthogonal group with itself is the colimit of the products
`O(m) × O(m)`: a subset is open exactly when its preimages in these products are open. -/
theorem isOpen_prod_stable_iff {W : Set (Stable × Stable)} :
    IsOpen W ↔ ∀ m, IsOpen (Prod.map (toStable m) (toStable m) ⁻¹' W) := by
  refine ⟨fun h m => h.preimage ((continuous_toStable m).prodMap (continuous_toStable m)),
    fun h => ?_⟩
  have hc : ∀ m, CompactSpace (orthogonalGroup (Fin m) ℝ) := compactSpace_orthogonalGroup
  refine Topology.SequentialColimit.isOpen_prod_of_forall_isOpen_preimage
    (Y := fun m => orthogonalGroup (Fin m) ℝ) (f := fun m => toStable m)
    (j := fun m => succEmbedding m) continuous_succEmbedding toStable_injective
    toStable_succEmbedding (fun U hU => isOpen_stable_iff.2 hU) (fun x x' => ?_) h
  obtain ⟨i, A, rfl⟩ := exists_toStable_eq x
  obtain ⟨i', B, rfl⟩ := exists_toStable_eq x'
  exact ⟨max i i', succEmbeddingLE i _ (le_max_left i i') A,
    succEmbeddingLE i' _ (le_max_right i i') B, toStable_succEmbeddingLE _ A,
    toStable_succEmbeddingLE _ B⟩

/-- The stable orthogonal group, with the colimit topology, is a topological group. -/
instance instIsTopologicalGroupStable : IsTopologicalGroup Stable where
  continuous_mul := by
    refine continuous_def.2 fun U hU => isOpen_prod_stable_iff.2 fun m => ?_
    have h1 : Prod.map (toStable m) (toStable m) ⁻¹'
          ((fun p : Stable × Stable => p.1 * p.2) ⁻¹' U) =
        (fun p : orthogonalGroup (Fin m) ℝ × orthogonalGroup (Fin m) ℝ => p.1 * p.2) ⁻¹'
          (toStable m ⁻¹' U) := by
      ext p
      simp only [Set.mem_preimage, Prod.map_fst, Prod.map_snd, map_mul]
    rw [h1]
    exact ((continuous_toStable m).isOpen_preimage U hU).preimage continuous_mul
  continuous_inv := continuous_stable_iff.2 fun m => by
    have h1 : (fun x : Stable => x⁻¹) ∘ toStable m = toStable m ∘ fun A => A⁻¹ :=
      funext fun A => (map_inv (toStable m) A).symm
    rw [h1]
    exact (continuous_toStable m).comp continuous_inv

/-- The group `O(1)`, embedded in `O(2)` by `A ↦ diag(1, A)`, is not open in `O(2)`: the rotations
of the plane join the unit matrix, which lies in it, to its negative, which does not. -/
theorem not_isOpen_range_succEmbedding_one : ¬IsOpen (Set.range (succEmbedding 1)) := by
  intro hopen
  have hmem : ∀ θ : ℝ, (!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] :
      Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) ∈ orthogonalGroup (Fin (1 + 1)) ℝ := by
    intro θ
    rw [mem_orthogonalGroup_iff]
    have h := Real.cos_sq_add_sin_sq θ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  let c : ℝ → orthogonalGroup (Fin (1 + 1)) ℝ := fun θ => ⟨_, hmem θ⟩
  have hc : Continuous c :=
    Continuous.subtype_mk (continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _
  have hpre : c ⁻¹' Set.range (succEmbedding 1) = {θ : ℝ | Real.cos θ = 1} := by
    ext θ
    exact mem_range_succEmbedding_iff
  have hclopen : IsClopen {θ : ℝ | Real.cos θ = 1} :=
    ⟨isClosed_eq Real.continuous_cos continuous_const, hpre ▸ hopen.preimage hc⟩
  rcases isClopen_iff.1 hclopen with h | h
  · have h0 : (0 : ℝ) ∈ {θ : ℝ | Real.cos θ = 1} := Real.cos_zero
    rw [h] at h0
    exact h0
  · have hπ : Real.pi ∈ {θ : ℝ | Real.cos θ = 1} := h ▸ Set.mem_univ _
    have : Real.cos Real.pi = 1 := hπ
    rw [Real.cos_pi] at this
    norm_num at this

end Matrix.orthogonalGroup

namespace SymmetryType.Stabilization

variable {n : ℕ} {H : Type u} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- The homomorphism `inclLE i j` of a stabilization, for `i ≤ j`, is injective. -/
theorem inclLE_injective {i j : ℕ} (h : i ≤ j) : Function.Injective (T.inclLE i j h) := by
  induction j, h using Nat.le_induction with
  | base => rw [inclLE_self]; exact Function.injective_id
  | succ j h ih =>
    rw [T.inclLE_succ h]
    exact (T.incl_injective j).comp ih

/-- An element of `H_m` and its image in a later group have the same class in `H`. -/
theorem toStableGroup_inclLE {i j : ℕ} (h : i ≤ j) (x : T.group i) :
    T.toStableGroup j (T.inclLE i j h x) = T.toStableGroup i x :=
  DirectLimit.mk_apply (F := T.group) (f := T.inclLE) i j x h

/-- An element of `H_m` and its image under `i_m` have the same class in `H`. -/
theorem toStableGroup_incl (k : ℕ) (x : T.group k) :
    T.toStableGroup (k + 1) (T.incl k x) = T.toStableGroup k x := by
  have h := T.toStableGroup_inclLE (Nat.le_succ k) x
  rwa [T.inclLE_succ le_rfl, inclLE_self] at h

/-- Two elements of groups of a stabilization have the same class in `H` exactly when they
become equal in some later group. -/
theorem toStableGroup_eq_toStableGroup_iff {i j : ℕ} (x : T.group i) (y : T.group j) :
    T.toStableGroup i x = T.toStableGroup j y ↔
      ∃ (k : ℕ) (hi : i ≤ k) (hj : j ≤ k), T.inclLE i k hi x = T.inclLE j k hj y :=
  Quotient.eq (r := DirectLimit.setoid (F := T.group) T.inclLE)

/-- The groups of a stabilization embed in the stable symmetry group. -/
theorem toStableGroup_injective (k : ℕ) : Function.Injective (T.toStableGroup k) :=
  DirectLimit.mk_injective (F := T.group) T.inclLE (fun _ _ h => T.inclLE_injective h) k

/-- Every element of the stable symmetry group is the class of an element of a group of the
stabilization. -/
theorem exists_toStableGroup_eq (x : T.stableGroup) :
    ∃ (k : ℕ) (h : T.group k), T.toStableGroup k h = x := by
  obtain ⟨k, h, rfl⟩ := DirectLimit.exists_eq_mk (F := T.group) T.inclLE x
  exact ⟨k, h, rfl⟩

/-- The universal property of the stable symmetry group: a family of homomorphisms on the groups
`H_m` that is compatible with the homomorphisms `i_m` extends uniquely to `H`. -/
theorem existsUnique_lift_stableGroup {G : Type*} [Group G] (f : ∀ k, T.group k →* G)
    (hf : ∀ k x, f (k + 1) (T.incl k x) = f k x) :
    ∃! F : T.stableGroup →* G, ∀ k x, F (T.toStableGroup k x) = f k x := by
  have hle : ∀ i j (h : i ≤ j) (x : T.group i), f i x = f j (T.inclLE i j h x) := by
    intro i j h x
    induction j, h using Nat.le_induction with
    | base => rw [inclLE_self]; rfl
    | succ j h ih => rw [T.inclLE_succ h, MonoidHom.comp_apply, hf, ih]
  refine ⟨{ toFun := DirectLimit.lift T.inclLE (fun k x => f k x) hle
            map_one' := ?_
            map_mul' := ?_ }, fun k x => rfl, fun F hF => ?_⟩
  · change DirectLimit.lift T.inclLE _ _ (1 : DirectLimit T.group T.inclLE) = 1
    rw [DirectLimit.one_def 0]
    exact map_one (f 0)
  · intro x y
    induction x, y using DirectLimit.induction₂ with
    | _ k a b =>
      change DirectLimit.lift T.inclLE _ _
        ((⟦⟨k, a⟩⟧ : DirectLimit T.group T.inclLE) * ⟦⟨k, b⟩⟧) = _
      rw [DirectLimit.mul_def]
      exact map_mul (f k) a b
  · ext x
    obtain ⟨k, h, rfl⟩ := T.exists_toStableGroup_eq x
    exact hF k h

/-- The stable homomorphism sends the class of `h` in `H_{n+k}` to the class of `ρ_{n+k}(h)`. -/
@[simp]
theorem stableHom_toStableGroup (k : ℕ) (h : T.group k) :
    T.stableHom (T.toStableGroup k h) = orthogonalGroup.toStable (n + k) (T.ρ k h) :=
  rfl

/-- An element of `H_{n+k}` on which `ρ_{n+k}` is trivial comes from an element of `H_n` on which
`ρ_n` is trivial. -/
theorem exists_inclLE_eq_of_ρ_eq_one (k : ℕ) {g : T.group k} (hg : T.ρ k g = 1) :
    ∃ h : T.group 0, T.ρ 0 h = 1 ∧ T.inclLE 0 k (Nat.zero_le k) h = g := by
  induction k with
  | zero => exact ⟨g, hg, by rw [inclLE_self]; rfl⟩
  | succ k ih =>
    obtain ⟨x, hx, rfl⟩ := T.exists_incl_eq_of_ρ_eq_one k hg
    obtain ⟨h, hh, rfl⟩ := ih hx
    exact ⟨h, hh, by rw [T.inclLE_succ (Nat.zero_le k)]; rfl⟩

/-- The kernel of the stable homomorphism is the image of the kernel of `ρ_n`: the internal
symmetry group is the kernel of `ρ : H → O`. -/
theorem stableHom_eq_one_iff (x : T.stableGroup) :
    T.stableHom x = 1 ↔ ∃ h : T.group 0, T.ρ 0 h = 1 ∧ T.toStableGroup 0 h = x := by
  constructor
  · intro hx
    obtain ⟨k, g, rfl⟩ := T.exists_toStableGroup_eq x
    rw [stableHom_toStableGroup, ← map_one (orthogonalGroup.toStable (n + k))] at hx
    obtain ⟨h, hh, rfl⟩ := T.exists_inclLE_eq_of_ρ_eq_one k
      (orthogonalGroup.toStable_injective (n + k) hx)
    exact ⟨h, hh, (T.toStableGroup_inclLE (Nat.zero_le k) h).symm⟩
  · rintro ⟨h, hh, rfl⟩
    rw [stableHom_toStableGroup, hh, map_one]

/-- The stable homomorphism is injective exactly when `ρ_n` is. -/
theorem stableHom_injective_iff :
    Function.Injective T.stableHom ↔ Function.Injective (T.ρ 0) := by
  constructor
  · intro hinj a b hab
    apply T.toStableGroup_injective 0
    apply hinj
    rw [stableHom_toStableGroup, stableHom_toStableGroup, hab]
  · intro hinj
    refine (injective_iff_map_eq_one T.stableHom).2 fun x hx => ?_
    obtain ⟨h, hh, rfl⟩ := (T.stableHom_eq_one_iff x).1 hx
    rw [(injective_iff_map_eq_one (T.ρ 0)).1 hinj h hh, map_one]

/-- The image of the stable homomorphism contains the classes of the matrices of determinant `1`
of every size `n + k`. -/
theorem exists_stableHom_eq_of_det_eq_one (k : ℕ) (A : orthogonalGroup (Fin (n + k)) ℝ)
    (hA : (A : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = 1) :
    ∃ x, T.stableHom x = orthogonalGroup.toStable (n + k) A := by
  obtain ⟨h, hh⟩ := T.exists_ρ_eq_of_det_eq_one k A hA
  exact ⟨T.toStableGroup k h, by rw [stableHom_toStableGroup, hh]⟩

/-- The stable homomorphism is surjective exactly when all the homomorphisms `ρ_m` are. -/
theorem stableHom_surjective_iff :
    Function.Surjective T.stableHom ↔ ∀ k, Function.Surjective (T.ρ k) := by
  constructor
  · intro hsurj k A
    obtain ⟨x, hx⟩ := hsurj (orthogonalGroup.toStable (n + k) A)
    obtain ⟨j, g, rfl⟩ := T.exists_toStableGroup_eq x
    rw [stableHom_toStableGroup, orthogonalGroup.toStable_eq_toStable_iff] at hx
    obtain ⟨m, hj, hk, hm⟩ := hx
    -- the element `g` of `H_{n+j}` and the matrix `A` agree in `O(m)`, and `m = n + l`
    obtain ⟨l, rfl⟩ : ∃ l, m = n + l := ⟨m - n, by omega⟩
    have hjl : j ≤ l := by omega
    have hkl : k ≤ l := by omega
    have h1 : T.ρ l (T.inclLE j l hjl g) =
        orthogonalGroup.succEmbeddingLE (n + k) (n + l) hk A := by
      rw [T.ρ_inclLE hjl, ← hm]
    -- descend from `H_{n+l}` to `H_{n+k}` through the pullback squares
    clear hm hj
    generalize T.inclLE j l hjl g = y at h1
    clear hjl g j
    induction l, hkl using Nat.le_induction with
    | base =>
      rw [orthogonalGroup.succEmbeddingLE_self] at h1
      exact ⟨y, h1⟩
    | succ l hkl ih =>
      have h2 : T.ρ (l + 1) y = orthogonalGroup.succEmbedding (n + l)
          (orthogonalGroup.succEmbeddingLE (n + k) (n + l) (Nat.add_le_add_left hkl n) A) := by
        rw [h1]
        exact DFunLike.congr_fun
          (orthogonalGroup.succEmbeddingLE_succ (Nat.add_le_add_left hkl n)) A
      obtain ⟨z, ⟨-, hz⟩, -⟩ := T.existsUnique_incl_eq l y _ h2
      exact ih (Nat.add_le_add_left hkl n) z hz
  · intro hsurj x
    obtain ⟨k, A, rfl⟩ := orthogonalGroup.exists_toStable_add_eq x n
    obtain ⟨h, rfl⟩ := hsurj k A
    exact ⟨T.toStableGroup k h, rfl⟩

/-! ### The colimit topology of the stable symmetry group -/

/-- A subset of the stable symmetry group is open exactly when its preimages in the groups
`H_{n+k}` are open. -/
theorem isOpen_stableGroup_iff {U : Set T.stableGroup} :
    IsOpen U ↔ ∀ k, IsOpen (T.toStableGroup k ⁻¹' U) :=
  isOpen_iSup_iff.trans (forall_congr' fun _ => isOpen_coinduced)

/-- A map from the stable symmetry group is continuous exactly when its restrictions to the
groups `H_{n+k}` are continuous. -/
theorem continuous_stableGroup_iff {X : Type*} [TopologicalSpace X] {f : T.stableGroup → X} :
    Continuous f ↔ ∀ k, Continuous (f ∘ T.toStableGroup k) :=
  continuous_iSup_dom.trans (forall_congr' fun _ => continuous_coinduced_dom)

/-- The product of the stable symmetry group with itself is the colimit of the products
`H_m × H_m`: a subset is open exactly when its preimages in these products are open. -/
theorem isOpen_prod_stableGroup_iff {W : Set (T.stableGroup × T.stableGroup)} :
    IsOpen W ↔ ∀ k, IsOpen (Prod.map (T.toStableGroup k) (T.toStableGroup k) ⁻¹' W) := by
  refine ⟨fun h k => h.preimage ((T.continuous_toStableGroup k).prodMap
    (T.continuous_toStableGroup k)), fun h => ?_⟩
  refine Topology.SequentialColimit.isOpen_prod_of_forall_isOpen_preimage
    (Y := T.group) (f := fun k => T.toStableGroup k) (j := fun k => T.incl k)
    T.continuous_incl T.toStableGroup_injective T.toStableGroup_incl
    (fun U hU => T.isOpen_stableGroup_iff.2 hU) (fun x x' => ?_) h
  obtain ⟨i, a, rfl⟩ := T.exists_toStableGroup_eq x
  obtain ⟨i', b, rfl⟩ := T.exists_toStableGroup_eq x'
  exact ⟨max i i', T.inclLE i _ (le_max_left i i') a, T.inclLE i' _ (le_max_right i i') b,
    T.toStableGroup_inclLE _ a, T.toStableGroup_inclLE _ b⟩

/-- The stable symmetry group, with the colimit topology, is a topological group: it is the
colimit of the topological groups `H_m`. -/
instance instIsTopologicalGroupStableGroup : IsTopologicalGroup T.stableGroup where
  continuous_mul := by
    refine continuous_def.2 fun U hU => T.isOpen_prod_stableGroup_iff.2 fun k => ?_
    have h1 : Prod.map (T.toStableGroup k) (T.toStableGroup k) ⁻¹'
          ((fun p : T.stableGroup × T.stableGroup => p.1 * p.2) ⁻¹' U) =
        (fun p : T.group k × T.group k => p.1 * p.2) ⁻¹' (T.toStableGroup k ⁻¹' U) := by
      ext p
      simp only [Set.mem_preimage, Prod.map_fst, Prod.map_snd, map_mul]
    rw [h1]
    exact ((T.continuous_toStableGroup k).isOpen_preimage U hU).preimage continuous_mul
  continuous_inv := T.continuous_stableGroup_iff.2 fun k => by
    have h1 : (fun x : T.stableGroup => x⁻¹) ∘ T.toStableGroup k =
        T.toStableGroup k ∘ fun a => a⁻¹ := funext fun a => (map_inv (T.toStableGroup k) a).symm
    rw [h1]
    exact (T.continuous_toStableGroup k).comp continuous_inv

/-- The universal property of the stable symmetry group among topological groups: a family of
continuous homomorphisms from the groups `H_m` to a topological group that is compatible with the
homomorphisms `i_m` extends uniquely to a continuous homomorphism on `H`. -/
theorem existsUnique_continuousMonoidHom_lift_stableGroup {G : Type*} [Group G]
    [TopologicalSpace G] (f : ∀ k, T.group k →ₜ* G)
    (hf : ∀ k x, f (k + 1) (T.incl k x) = f k x) :
    ∃! F : T.stableGroup →ₜ* G, ∀ k x, F (T.toStableGroup k x) = f k x := by
  obtain ⟨F, hF, hu⟩ := T.existsUnique_lift_stableGroup (fun k => (f k).toMonoidHom) hf
  have hc : Continuous F := T.continuous_stableGroup_iff.2 fun k => by
    have h1 : F ∘ T.toStableGroup k = f k := funext (hF k)
    rw [h1]
    exact (f k).continuous_toFun
  refine ⟨⟨F, hc⟩, hF, fun F' hF' => ?_⟩
  have h2 : F'.toMonoidHom = F := hu F'.toMonoidHom hF'
  exact ContinuousMonoidHom.toMonoidHom_injective h2

/-! ### The stable homomorphisms of the stabilizations of `O(n)` and of `SO(n)` -/

/-- For the stabilization `O(n) ⊂ O(n + 1) ⊂ ⋯` the stable homomorphism is an isomorphism: the
stable symmetry group is the stable orthogonal group. -/
theorem bijective_stableHom_full (n : ℕ) : Function.Bijective (full n).stableHom :=
  ⟨(stableHom_injective_iff _).2 Function.injective_id,
    (stableHom_surjective_iff _).2 fun _ => Function.surjective_id⟩

/-- For the stabilization `O(n) ⊂ O(n + 1) ⊂ ⋯` the stable homomorphism is a homeomorphism: the
stable symmetry group is the stable orthogonal group, with its topology. -/
theorem isHomeomorph_stableHom_full (n : ℕ) : IsHomeomorph (full n).stableHom := by
  refine ⟨(full n).stableHom.continuous_toFun, fun U hU => ?_, bijective_stableHom_full n⟩
  refine orthogonalGroup.isOpen_stable_iff.2 fun m => ?_
  have hcont : Continuous fun A : orthogonalGroup (Fin m) ℝ => (full n).toStableGroup m
      (orthogonalGroup.succEmbeddingLE m (n + m) (Nat.le_add_left m n) A) :=
    ((full n).continuous_toStableGroup m).comp (orthogonalGroup.continuous_succEmbeddingLE _)
  convert hU.preimage hcont using 1
  ext A
  constructor
  · rintro ⟨x, hx, hxA⟩
    have h : x = (full n).toStableGroup m
        (orthogonalGroup.succEmbeddingLE m (n + m) (Nat.le_add_left m n) A) :=
      (bijective_stableHom_full n).injective
        (hxA.trans (orthogonalGroup.toStable_succEmbeddingLE _ A).symm)
    rw [h] at hx
    exact hx
  · intro hA
    exact ⟨_, hA, orthogonalGroup.toStable_succEmbeddingLE _ A⟩

/-- For the stabilization `SO(n) ⊂ SO(n + 1) ⊂ ⋯` the stable homomorphism is injective. -/
theorem injective_stableHom_special (n : ℕ) : Function.Injective (special n).stableHom :=
  (stableHom_injective_iff _).2 fun _ _ h => Subtype.ext (congrArg
    (fun M : orthogonalGroup (Fin (n + 0)) ℝ => (M : Matrix (Fin (n + 0)) (Fin (n + 0)) ℝ)) h)

/-- For the stabilization `SO(n) ⊂ SO(n + 1) ⊂ ⋯` the image of the stable homomorphism consists
of the classes of the matrices of determinant `1`: the stable symmetry group is `SO`. -/
theorem toStable_mem_range_stableHom_special_iff (n m : ℕ) (A : orthogonalGroup (Fin m) ℝ) :
    orthogonalGroup.toStable m A ∈ Set.range (special n).stableHom ↔
      (A : Matrix (Fin m) (Fin m) ℝ).det = 1 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, g, rfl⟩ := (special n).exists_toStableGroup_eq x
    rw [stableHom_toStableGroup, orthogonalGroup.toStable_eq_toStable_iff] at hx
    obtain ⟨l, h1, h2, hl⟩ := hx
    rw [← orthogonalGroup.det_succEmbeddingLE h2, ← hl, orthogonalGroup.det_succEmbeddingLE]
    exact (mem_specialOrthogonalGroup_iff.1 g.2).2
  · intro hA
    have hdet : ((orthogonalGroup.succEmbeddingLE m (n + m) (Nat.le_add_left m n) A :
        orthogonalGroup (Fin (n + m)) ℝ) : Matrix (Fin (n + m)) (Fin (n + m)) ℝ).det = 1 := by
      rw [orthogonalGroup.det_succEmbeddingLE, hA]
    obtain ⟨x, hx⟩ := (special n).exists_stableHom_eq_of_det_eq_one m _ hdet
    exact ⟨x, hx.trans (orthogonalGroup.toStable_succEmbeddingLE _ A)⟩

end SymmetryType.Stabilization
