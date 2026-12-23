/-
The classical limit of the trace of a braid word on a weight space of a tensor power.
-/
import Canon.Lemmas.QuantumInvariant.ClassicalLimit
import Canon.Lemmas.QuantumInvariant.SlotTrace

/-!
# The classical limit of braid traces on weight spaces

Let `ρ` be a sum of simple highest weight modules of the quantum group of a Cartan datum of
finite type, and `A` an integrally closed domain inside the field with an element `π` modulo
which every power of the parameter `s` is `1`.  For a braid word whose closure is a knot and
weights `μ j`, one for each slot, the trace of the operator of the word followed by the weight
projections `weightProj (μ j)` is congruent modulo `π` to the dimension of the weight space of
weight `μ₀` if all `μ j` are `μ₀`, and to `0` otherwise
(`QuantumGroup.exists_trace_permTensor_weightProj_mul_wordOp_eq`).  Summing over the families
`μ` with a given sum gives the classical limit of the trace of the word on a weight space of the
tensor power: for a torus knot these are the coefficients of an Adams operation.
-/

namespace QuantumInvariant

open IsLinkValue

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- The operator of a braid word for the flip permutes the slots by the permutation of the
word. -/
theorem wordOp_flipMatrix_eq_permTensor (w : List (Fin (n - 1) × Bool)) :
    wordOp (flipMatrix ι K) w =
      SiteMatrix.permTensor (Braid.strandPerm w) fun _ => (1 : Matrix ι ι K) := by
  ext f g
  rw [wordOp_flipMatrix_apply, SiteMatrix.permTensor_apply]
  simp only [Matrix.one_apply]
  rw [Fintype.prod_boole]
  by_cases h : g = f ∘ Braid.strandPerm w
  · rw [if_pos h, if_pos]
    exact fun m => (congrFun h m).symm
  · rw [if_neg h, if_neg]
    exact fun h' => h (funext fun m => (h' m).symm)

variable {A : Type*} [CommRing A] [Algebra A K] {M : Submodule A (ι → K)}

omit [DecidableEq ι] in
/-- Matrices preserving a lattice, one in each slot, give a matrix preserving the tensor power
of the lattice. -/
theorem preserves_permTensor_one (z : Fin n → Matrix ι ι K) (hz : ∀ j, Preserves M (z j)) :
    Preserves (tpow M n) (SiteMatrix.permTensor 1 z) := by
  refine preserves_span ?_
  rintro _ ⟨x, hx, rfl⟩
  refine Submodule.subset_span ⟨fun j => (z j).mulVec (x j), fun j => hz j _ (hx j), ?_⟩
  funext f
  simp only [Matrix.mulVec, dotProduct, SiteMatrix.permTensor_apply, Equiv.Perm.one_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun g _ => (Finset.prod_mul_distrib).symm

end QuantumInvariant

namespace QuantumGroup

open QuantumInvariant QuantumInvariant.IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- A sum of highest weight modules has a family of singular weight vectors, one in each block,
each of which generates its block. -/
theorem exists_singular_family {col : ι → I → ℤ}
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) :
    ∃ x : (I → ℤ) → ι → K, (∀ μ b, col b ≠ μ → x μ b = 0) ∧
      (∀ μ, IsWeightVector C s ρ μ (x μ)) ∧ (∀ μ, IsSingular C s ρ (x μ)) ∧
      (∀ a, x (col a) ≠ 0) ∧ {μ | x μ ≠ 0}.Finite := by
  classical
  choose z hz0 hzsupp hzwt hzsing using fun a => (hρ.2 a).1
  refine ⟨fun μ => if h : ∃ a, col a = μ then z h.choose else 0, fun μ b hb => ?_, fun μ => ?_,
    fun μ => ?_, fun a => ?_, (Set.finite_range col).subset fun μ hμ => ?_⟩ <;>
    beta_reduce
  · by_cases h : ∃ a, col a = μ
    · rw [dif_pos h]
      exact hzsupp _ b (by rw [h.choose_spec]; exact hb)
    · rw [dif_neg h]
      rfl
  · by_cases h : ∃ a, col a = μ
    · rw [dif_pos h]
      have h1 := hzwt h.choose
      rwa [h.choose_spec] at h1
    · rw [dif_neg h]
      exact (weightVectors C s ρ μ).zero_mem
  · by_cases h : ∃ a, col a = μ
    · rw [dif_pos h]
      exact hzsing _
    · rw [dif_neg h]
      exact fun i => Matrix.mulVec_zero _
  · have h : ∃ b, col b = col a := ⟨a, rfl⟩
    simp only [dif_pos h]
    exact hz0 _
  · by_contra h
    exact hμ (dif_neg h)

variable {A : Type*} [CommRing A] [Algebra A K]

/-- **The classical limit of a braid trace on weight spaces.**  For a braid word whose
permutation has one orbit, the trace of the braidings along the word followed by the projection
onto the weight `μ j` in each slot `j` is congruent modulo `π` to the dimension of the weight
space of `μ i₀` when all `μ j` are equal to it, and to `0` when they are not all equal. -/
theorem exists_trace_permTensor_weightProj_mul_wordOp_eq [IsDomain A] [IsIntegrallyClosed A]
    (hinj : Function.Injective (algebraMap A K))
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {π : A}
    (hs : ∀ e : ℤ, ∃ a : A, ((s ^ e : Kˣ) : K) = 1 + algebraMap A K (π * a))
    {col : ι → I → ℤ} (hρ : IsLinkValue.IsHighestWeightSum C s ρ col)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (hw : ∀ a b, (Braid.strandPerm w).SameCycle a b) (μ : Fin n → I → ℤ) (i₀ : Fin n) :
    ∃ a : A, (SiteMatrix.permTensor 1 (fun j => weightProj C s ρ (μ j)) *
        wordOp (braiding C s ρ ρ w₀) w).trace =
      (if ∀ j, μ j = μ i₀ then (weightProj C s ρ (μ i₀)).trace else 0) +
        algebraMap A K (π * a) := by
  classical
  have hC : C.IsFiniteType := CartanDatum.IsLongestWord.isFiniteType C hw₀
  obtain ⟨x, hxsupp, hxwt, hxsing, hxne, hxfin⟩ := exists_singular_family hρ
  have hA : ∀ μ ν, ((s ^ C.scaledWeightForm μ ν : Kˣ) : K) ∈ (algebraMap A K).range :=
    fun _ _ => zpow_mem_range_of_congr hs _
  have hcyc : ∀ a (y : ι → K), (∀ b, col b ≠ col a → y b = 0) →
      ∃ u, (ρ u).mulVec (x (col a)) = y :=
    fun a y hy => (hρ.2 a).2 (x (col a)) (hxne a) (hxsupp (col a)) y hy
  have hsimple' : ∀ a (y : ι → K), y ≠ 0 → (∀ b, col b ≠ col a → y b = 0) →
      ∃ u, (ρ u).mulVec y = x (col a) :=
    fun a y hy0 hy => (hρ.2 a).2 y hy0 hy (x (col a)) (hxsupp (col a))
  -- the lattice and its properties
  have hW := iSup_weightVectors_eq_top hq hA hxwt hxsing hcyc
  have hspan := span_hwLattice_eq_top hq hA hxwt hxsing hcyc
  have hfg : (hwLattice C s ρ A x).FG := hwLattice_fg hC hq hxwt hxfin
  obtain ⟨h, h', hh, hd⟩ := exists_descent_hwLattice hinj hC hq hA hW hρ.1 hxsupp hxwt hxsing
    hxne hsimple' hspan
  obtain ⟨hc, hc'⟩ := congruentMod_braiding (A := A) hq hs hW hxwt hxsing hw₀
  have hflip : Preserves (tmul (hwLattice C s ρ A x) (hwLattice C s ρ A x)) (flipMatrix ι K) :=
    preserves_flipMatrix
  have hflip' : Preserves (tmul (hwLattice C s ρ A x) (hwLattice C s ρ A x))
      (flipMatrix ι K)⁻¹ := by
    rw [flipMatrix_inv]
    exact preserves_flipMatrix
  rw [← flipMatrix_inv] at hc'
  have hπr : algebraMap A K π ∈ (algebraMap A K).range := ⟨π, rfl⟩
  obtain ⟨Q, hQ, hQtr⟩ := (CongruentMod.mul hπr (CongruentMod.refl _)
    (CongruentMod.wordOp hπr hc hc' hflip hflip' w)
    (preserves_permTensor_one (M := hwLattice C s ρ A x) (fun j => weightProj C s ρ (μ j))
      fun j => preserves_weightProj hq hW hxwt _)
    (preserves_wordOp hflip hflip' w)).exists_trace
  obtain ⟨a, ha⟩ := Matrix.trace_mem_range_of_lattice_of_descent hinj
    (tpow (hwLattice C s ρ A x) n) (tpow_fg hfg n) (span_tpow_eq_top hspan n) (powOp h)
    (powOp h') (by rw [powOp_mul, hh, powOp_one]) (tpow_descent hinj h hd n) Q hQ
  refine ⟨a, ?_⟩
  rw [hQtr, ← ha, map_mul, wordOp_flipMatrix_eq_permTensor, SiteMatrix.permTensor_mul, one_mul]
  simp only [mul_one]
  rw [SiteMatrix.trace_permTensor_orthogonal (Braid.strandPerm w) hw (weightProj C s ρ)
    (weightProj_mul_self hq hW) (fun _ _ h => weightProj_mul_of_ne hq hW h)
    (fun m => μ (Braid.strandPerm w m)) ((Braid.strandPerm w).symm i₀)]
  simp only [Equiv.apply_symm_apply]
  congr 1
  exact if_congr ((Braid.strandPerm w).forall_congr_right (q := fun j => μ j = μ i₀)) rfl rfl

end QuantumGroup
