/-
The tensor square of a sum of highest weight modules is generated over the lowering operators.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.Lemmas.QuantumInvariant.HighestWeightLattice
import Canon.Lemmas.QuantumInvariant.HighestWeightDominant

/-!
# Generation of the tensor square and uniqueness of the braiding

The tensor square of a sum `V` of highest weight modules is generated, under the operators
`Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, by the vectors `x ⊗ z` with `z` a singular weight vector:
`x ⊗ F_i y = Δ F_i (x ⊗ y) - F_i x ⊗ K_i⁻¹ y`.  Hence a matrix that commutes with the `Δ F_i` is
determined by its values on these vectors, and at most one matrix has the two properties of
`QuantumGroup.IsBraiding`.

The generation statement is proved for the tensor product of any space carrying matrices `Φ i`
with `V` and the operators `Φ i ⊗ K_i⁻¹ + 1 ⊗ F_i` (`QuantumGroup.tensor_induction`); the tensor
square is the case `Φ i = F_i`.
-/

open scoped Kronecker

namespace QuantumGroup

open QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- A sum of highest weight modules, at a parameter that is not a root of unity, is spanned by
the vectors obtained from a family of singular weight vectors by the monomials in the divided
powers of the lowering operators. -/
theorem exists_span_fMono_mulVec_eq_top (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (col : ι → I → ℤ) (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) :
    ∃ x : (I → ℤ) → ι → K, (∀ μ, IsWeightVector C s ρ μ (x μ)) ∧ (∀ μ, IsSingular C s ρ (x μ)) ∧
      Submodule.span K {y | ∃ (l : List (I × ℕ)) (μ : I → ℤ),
        y = (ρ (fMono C s l)).mulVec (x μ)} = ⊤ := by
  classical
  obtain ⟨-, hsum⟩ := hρ
  choose z hz0 hzsupp hzwt hzsing using fun a => (hsum a).1
  set x : (I → ℤ) → ι → K := fun μ =>
    if h : ∃ a, col a = μ then z (Classical.choose h) else 0 with hxdef
  have hxpos : ∀ (μ : I → ℤ) (h : ∃ a, col a = μ), x μ = z (Classical.choose h) := fun μ h => by
    rw [hxdef]
    exact dif_pos h
  have hxneg : ∀ μ : I → ℤ, (¬ ∃ a, col a = μ) → x μ = 0 := fun μ h => by
    rw [hxdef]
    exact dif_neg h
  have hxsupp : ∀ μ b, col b ≠ μ → x μ b = 0 := by
    intro μ b hb
    by_cases h : ∃ a, col a = μ
    · rw [hxpos μ h]
      exact hzsupp _ b (by rw [Classical.choose_spec h]; exact hb)
    · rw [hxneg μ h]
      rfl
  have hxwt : ∀ μ, IsWeightVector C s ρ μ (x μ) := by
    intro μ
    by_cases h : ∃ a, col a = μ
    · rw [hxpos μ h]
      have h1 := hzwt (Classical.choose h)
      rwa [Classical.choose_spec h] at h1
    · rw [hxneg μ h]
      exact (weightVectors C s ρ μ).zero_mem
  have hxsing : ∀ μ, IsSingular C s ρ (x μ) := by
    intro μ
    by_cases h : ∃ a, col a = μ
    · rw [hxpos μ h]
      exact hzsing _
    · rw [hxneg μ h]
      exact fun i => Matrix.mulVec_zero _
  have hxne : ∀ a, x (col a) ≠ 0 := fun a => by
    rw [hxpos (col a) ⟨a, rfl⟩]
    exact hz0 _
  refine ⟨x, hxwt, hxsing, ?_⟩
  have h := span_hwLattice_eq_top (A := K) hq (fun μ ν => ⟨_, rfl⟩) hxwt hxsing
    fun a y hy => (hsum a).2 (x (col a)) (hxne a) (hxsupp (col a)) y hy
  rw [hwLattice, Submodule.span_span_of_tower] at h
  exact h

/-- **Generation of a tensor product.**  Let `V` be a sum of highest weight modules and let
`Φ i` be matrices on a second space with basis `X`.  A subspace of the tensor product of the two
spaces that contains the vectors `t ⊗ z` with `z` a singular weight vector of `V` and is stable
under the operators `Φ i ⊗ K_i⁻¹ + 1 ⊗ F_i` is the whole tensor product. -/
theorem tensor_induction (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (col : ι → I → ℤ)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) {X : Type*} [Fintype X] [DecidableEq X]
    (Φ : I → Matrix X X K) (W : Submodule K (X × ι → K))
    (hW : ∀ (t : X → K) (z : ι → K) (ν : I → ℤ), IsWeightVector C s ρ ν z → IsSingular C s ρ z →
      (fun p : X × ι => t p.1 * z p.2) ∈ W)
    (hF : ∀ i, ∀ T ∈ W,
      (Φ i ⊗ₖ ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
        (1 : Matrix X X K) ⊗ₖ ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec T ∈ W) :
    W = ⊤ := by
  classical
  obtain ⟨x, hxwt, hxsing, hspan⟩ := exists_span_fMono_mulVec_eq_top C s ρ hq col hρ
  -- the vectors `y` with `t ⊗ y ∈ W` for all `t`, spanned by weight vectors
  set G : Set (ι → K) := {y | (∃ μ, IsWeightVector C s ρ μ y) ∧
    ∀ t : X → K, (fun p : X × ι => t p.1 * y p.2) ∈ W} with hG
  have hmem : ∀ y ∈ Submodule.span K G, ∀ t : X → K, (fun p : X × ι => t p.1 * y p.2) ∈ W := by
    intro y hy t
    induction hy using Submodule.span_induction with
    | mem y hy => exact hy.2 t
    | zero =>
      have h0 : (fun p : X × ι => t p.1 * (0 : ι → K) p.2) = 0 := by
        funext p
        simp
      rw [h0]
      exact W.zero_mem
    | add u v _ _ hu hv =>
      have h0 : (fun p : X × ι => t p.1 * (u + v) p.2) =
          (fun p : X × ι => t p.1 * u p.2) + fun p : X × ι => t p.1 * v p.2 := by
        funext p
        simp [mul_add]
      rw [h0]
      exact W.add_mem hu hv
    | smul a u _ hu =>
      have h0 : (fun p : X × ι => t p.1 * (a • u) p.2) =
          a • fun p : X × ι => t p.1 * u p.2 := by
        funext p
        simp [mul_left_comm]
      rw [h0]
      exact W.smul_mem a hu
  -- stability under the lowering operators
  have hFstab : ∀ i, ∀ y ∈ Submodule.span K G,
      (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec y ∈ Submodule.span K G := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨μ, hμ⟩, hyW⟩ := hy
      refine Submodule.subset_span ⟨⟨_, F_mulVec_mem_weightVectors (ρ := ρ) hμ i⟩, fun t => ?_⟩
      have h1 := hF i _ (hyW t)
      rw [Matrix.add_mulVec, kronecker_mulVec_pure, kronecker_mulVec_pure, Matrix.one_mulVec,
        K_mulVec_of_mem_weightVectors (ρ := ρ) hμ] at h1
      have h2 : (fun p : X × ι => t p.1 *
          (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec y p.2) =
          ((fun p : X × ι => (Φ i).mulVec t p.1 *
            ((((s ^ C.index) ^ (∑ j, (-Finsupp.single i (1 : ℤ)) j * ((C.d j : ℤ) * μ j)) : Kˣ) : K)
              • y) p.2) +
            fun p : X × ι => t p.1 *
              (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec y p.2) -
          (((s ^ C.index) ^ (∑ j, (-Finsupp.single i (1 : ℤ)) j * ((C.d j : ℤ) * μ j)) : Kˣ) : K)
            • fun p : X × ι => (Φ i).mulVec t p.1 * y p.2 := by
        funext p
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h2]
      exact W.sub_mem h1 (W.smul_mem _ (hyW _))
    | zero =>
      rw [Matrix.mulVec_zero]
      exact Submodule.zero_mem _
    | add u v _ _ hu hv =>
      rw [Matrix.mulVec_add]
      exact Submodule.add_mem _ hu hv
    | smul a u _ hu =>
      rw [Matrix.mulVec_smul]
      exact Submodule.smul_mem _ a hu
  have hpow : ∀ (i : I) (n : ℕ), ∀ y ∈ Submodule.span K G,
      (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i ^ n)).mulVec y ∈
        Submodule.span K G := by
    intro i n
    induction n with
    | zero =>
      intro y hy
      rwa [pow_zero, map_one, Matrix.one_mulVec]
    | succ n ih =>
      intro y hy
      rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec]
      exact ih _ (hFstab i y hy)
  have hmono : ∀ (l : List (I × ℕ)), ∀ y ∈ Submodule.span K G,
      (ρ (fMono C s l)).mulVec y ∈ Submodule.span K G := by
    intro l
    induction l with
    | nil =>
      intro y hy
      rwa [fMono_nil, map_one, Matrix.one_mulVec]
    | cons p l ih =>
      intro y hy
      rw [fMono_cons, map_mul, ← Matrix.mulVec_mulVec, dividedPowerB, map_smul,
        Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ (hpow p.1 _ _ (ih y hy))
  have htop : Submodule.span K G = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨l, μ, rfl⟩
    exact hmono l _ (Submodule.subset_span ⟨⟨μ, hxwt μ⟩, fun t => hW t _ μ (hxwt μ) (hxsing μ)⟩)
  -- every vector is a combination of the vectors `e_a ⊗ e_b`
  rw [eq_top_iff]
  intro T _
  have hT : T = ∑ q : X × ι, T q • fun p : X × ι =>
      (Pi.single q.1 1 : X → K) p.1 * (Pi.single q.2 1 : ι → K) p.2 := by
    funext p
    rw [Finset.sum_apply, Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      have h1 : (Pi.single q.1 1 : X → K) p.1 * (Pi.single q.2 1 : ι → K) p.2 = 0 := by
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := fun h2 => hq (Prod.ext h1.symm h2.symm)
          rw [Pi.single_eq_of_ne h2, mul_zero]
        · rw [Pi.single_eq_of_ne h1, zero_mul]
      rw [Pi.smul_apply, h1, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ p) h
  rw [hT]
  exact W.sum_mem fun q _ => W.smul_mem _ (hmem _ (htop ▸ Submodule.mem_top) _)

/-- **Generation.** The tensor square of a sum of highest weight modules is generated,
under the operators `Δ F_i`, by the vectors `x ⊗ z` with `z` a singular weight vector. -/
theorem tensorSquare_induction (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (col : ι → I → ℤ)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) (W : Submodule K (ι × ι → K))
    (hW : ∀ (x z : ι → K) (ν : I → ℤ), IsWeightVector C s ρ ν z → IsSingular C s ρ z →
      (fun p : ι × ι => x p.1 * z p.2) ∈ W)
    (hF : ∀ i, ∀ t ∈ W, (tensorF C s ρ i).mulVec t ∈ W) : W = ⊤ :=
  tensor_induction C s ρ hq col hρ
    (fun i => ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) W hW hF

/-- **Uniqueness of the braiding.** On a sum of highest weight modules at most one matrix
has the two properties of the braiding. -/
theorem IsBraiding.unique (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (col : ι → I → ℤ)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) {c c' : Matrix (ι × ι) (ι × ι) K}
    (hc : IsBraiding C s ρ c) (hc' : IsBraiding C s ρ c') : c = c' := by
  have hwt := hρ.iSup_weightVectors_eq_top hq
  have hker : LinearMap.ker (Matrix.mulVecLin (c - c')) = ⊤ := by
    refine tensorSquare_induction C s ρ hq col hρ _ ?_ ?_
    · intro x z ν hz hzs
      -- the vectors `x` with `(c - c') (x ⊗ z) = 0` form a subspace containing the weight spaces
      let S : Submodule K (ι → K) :=
        { carrier := {x | (c - c').mulVec (fun p : ι × ι => x p.1 * z p.2) = 0}
          add_mem' := fun {x x'} hx hx' => by
            have h : (fun p : ι × ι => (x + x') p.1 * z p.2) =
                (fun p : ι × ι => x p.1 * z p.2) + fun p : ι × ι => x' p.1 * z p.2 := by
              funext p
              simp [add_mul]
            show (c - c').mulVec (fun p : ι × ι => (x + x') p.1 * z p.2) = 0
            rw [h, Matrix.mulVec_add, hx, hx', add_zero]
          zero_mem' := by
            have h : (fun p : ι × ι => (0 : ι → K) p.1 * z p.2) = 0 := by
              funext p
              simp
            show (c - c').mulVec (fun p : ι × ι => (0 : ι → K) p.1 * z p.2) = 0
            rw [h, Matrix.mulVec_zero]
          smul_mem' := fun a x hx => by
            have h : (fun p : ι × ι => (a • x) p.1 * z p.2) =
                a • fun p : ι × ι => x p.1 * z p.2 := by
              funext p
              simp [mul_assoc]
            show (c - c').mulVec (fun p : ι × ι => (a • x) p.1 * z p.2) = 0
            rw [h, Matrix.mulVec_smul, hx, smul_zero] }
      have hS : S = ⊤ := by
        rw [eq_top_iff, ← hwt, iSup_le_iff]
        intro κ x hx
        show (c - c').mulVec (fun p : ι × ι => x p.1 * z p.2) = 0
        rw [Matrix.sub_mulVec, hc.2.2.2 κ ν x z hx hz hzs, hc'.2.2.2 κ ν x z hx hz hzs, sub_self]
      have hx : x ∈ S := by
        rw [hS]
        exact Submodule.mem_top
      exact LinearMap.mem_ker.2 hx
    · intro i t ht
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ht ⊢
      have hcomm : (c - c') * tensorF C s ρ i = tensorF C s ρ i * (c - c') := by
        rw [sub_mul, mul_sub, hc.2.1 i, hc'.2.1 i]
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, ht, Matrix.mulVec_zero]
  have h0 : c - c' = 0 := by
    apply Matrix.mulVec_injective
    funext t
    have ht : t ∈ LinearMap.ker (Matrix.mulVecLin (c - c')) := by
      rw [hker]
      exact Submodule.mem_top
    rw [Matrix.zero_mulVec]
    exact LinearMap.mem_ker.1 ht
  exact sub_eq_zero.1 h0

end QuantumGroup
