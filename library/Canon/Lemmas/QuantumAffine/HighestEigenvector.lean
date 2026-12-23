import Canon.Lemmas.LinearAlgebra.MaximalWeightVector
import Canon.Lemmas.QuantumAffine.Composition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Highest eigenvectors and the monomials of all eigenvalues

For a Cartan matrix of nonzero determinant and integral zero modes, a nonzero finite-dimensional
action has a common eigenvector killed by all raising currents. If the eigenvalues of every such
vector, modulo stable subspaces, are monomials, then so are all eigenvalues.
-/

open Module

namespace QuantumAffine

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A matrix of nonzero determinant has a functional with value one on every column. -/
theorem exists_functional_one_on_columns [Fintype I] [DecidableEq I] {a : Matrix I I ℤ}
    (ha : a.det ≠ 0) : ∃ c : I → ℚ, ∀ j, ∑ i, c i * (a i j : ℚ) = 1 := by
  have hdet : IsUnit (a.map (Int.castRingHom ℚ)).det := by
    rw [isUnit_iff_ne_zero]
    change ((Int.castRingHom ℚ).mapMatrix a).det ≠ 0
    rw [← RingHom.map_det]
    exact fun h => ha (Int.cast_eq_zero.1 h)
  refine ⟨Matrix.vecMul (fun _ => (1 : ℚ)) (a.map (Int.castRingHom ℚ))⁻¹, fun j => ?_⟩
  have h := congrFun (Matrix.vecMul_vecMul (fun _ => (1 : ℚ))
    (a.map (Int.castRingHom ℚ))⁻¹ (a.map (Int.castRingHom ℚ))) j
  rw [Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one] at h
  exact h

namespace LoopAction

variable {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ} (A : LoopAction C d q V)

/-- The zero modes have integral powers of `qᵢ` as eigenvalues. -/
def IntegralWeights : Prop :=
  ∀ p, A.lSpace p ≠ ⊥ → ∀ i, ∃ z : ℤ, p (.inl (i, 0)) = ((q ^ ((d i : ℤ) * z) : Kˣ) : K)

variable {A} {N M : Submodule K V}

/-- An eigenvalue of a subquotient is one of the whole space. -/
theorem lSpace_ne_bot_of_subquotient [IsAlgClosed K] [FiniteDimensional K V] (hN : A.IsStable N)
    (hM : A.IsStable M) {p : CartanIndex I → K}
    (hp : (LoopAction.quotient (hN.comap_subtype hM)).lSpace p ≠ ⊥) : A.lSpace p ≠ ⊥ := by
  intro h0
  have h1 := finrank_lSpace_add hN p
  have h2 := finrank_lSpace_add (A := LoopAction.restrict hN) (hN.comap_subtype hM) p
  rw [h0, finrank_bot] at h1
  refine hp (Submodule.finrank_eq_zero.mp ?_)
  omega

/-- A common eigenvector lies in its joint eigenspace. -/
theorem lSpace_ne_bot_of_eigenvector {v : V} (hv0 : v ≠ 0) {p : CartanIndex I → K}
    (hv : ∀ x, A.cartan x v = p x • v) : A.lSpace p ≠ ⊥ := by
  refine fun h0 => hv0 ((Submodule.mem_bot K).mp (h0 ▸ ?_))
  exact (Submodule.mem_iInf _).mpr fun x =>
    End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.mpr (hv x))

/-- With integral weights and a Cartan matrix of nonzero determinant a nonzero action has a common
eigenvector that all raising currents kill. -/
theorem exists_highest_eigenvector [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V]
    [Fintype I] [DecidableEq I] (hdet : Matrix.det (Matrix.of C) ≠ 0) (hd : ∀ i, 0 < d i)
    (hq : ¬ IsOfFinOrder q) (hint : A.IntegralWeights) :
    ∃ (v : V) (p : CartanIndex I → K), v ≠ 0 ∧ (∀ j n, A.xPlus j n v = 0) ∧
      ∀ x, A.cartan x v = p x • v := by
  obtain ⟨f, hf⟩ := exists_functional_one_on_columns hdet
  let W : (I → ℤ) → Submodule K V := fun μ =>
    ⨅ i, (A.cartan (.inl (i, 0))).eigenspace ((q ^ ((d i : ℤ) * μ i) : Kˣ) : K)
  have hW : ∀ μ v, v ∈ W μ ↔ ∀ i, A.cartan (.inl (i, 0)) v =
      ((q ^ ((d i : ℤ) * μ i) : Kˣ) : K) • v := fun μ v => by simp [W]
  have hfin : {μ | W μ ≠ ⊥}.Finite := LinearMap.finite_setOf_iInf_eigenspace_ne_bot
    (fun i => A.cartan (.inl (i, 0))) (fun i z => ((q ^ ((d i : ℤ) * z) : Kˣ) : K)) fun i z z' h =>
      mul_left_cancel₀ (Int.natCast_ne_zero.mpr (hd i).ne')
        (injective_zpow_iff_not_isOfFinOrder.mpr hq (Units.ext h))
  obtain ⟨v, -, hv0, he⟩ := LinearMap.exists_mem_ne_zero_forall_apply_eq_smul A.cartan
    (⊤ : Submodule K V) top_ne_bot (fun a b u _ => LinearMap.congr_fun (A.cartan_comm a b).eq u)
    fun _ _ _ => Submodule.mem_top
  choose p hp using he
  choose z hz using hint p (lSpace_ne_bot_of_eigenvector hv0 hp)
  have hvW : v ∈ W z := (hW z v).mpr fun i => hz i ▸ hp _
  obtain ⟨μ, hμ, hmax⟩ := Set.exists_max_image _ (fun μ : I → ℤ => ∑ i, f i * (μ i : ℚ)) hfin
    ⟨z, fun h0 => hv0 ((Submodule.mem_bot K).mp (h0 ▸ hvW))⟩
  obtain ⟨w, hw, hw0, he⟩ := LinearMap.exists_mem_ne_zero_forall_apply_eq_smul A.cartan (W μ) hμ
    (fun a b u _ => LinearMap.congr_fun (A.cartan_comm a b).eq u) fun a u hu => (hW μ _).mpr fun i => by
      rw [← Module.End.mul_apply, (A.cartan_comm _ a).eq, Module.End.mul_apply, (hW μ u).mp hu i,
        map_smul]
  choose p' hp' using he
  refine ⟨w, p', hw0, fun j n => ?_, hp'⟩
  by_contra h0
  have hmem : A.xPlus j n w ∈ W fun i => μ i + C i j := (hW _ _).mpr fun i => by
    rw [← Module.End.mul_apply, (A.raising_exchange j).zero i n, LinearMap.smul_apply,
      Module.End.mul_apply, (hW μ w).mp hw i, map_smul, smul_smul, ← Units.val_mul, ← zpow_add,
      mul_add, add_comm]
  refine absurd (hmax _ fun hbot => h0 ((Submodule.mem_bot K).mp (hbot ▸ hmem))) (not_le.mpr ?_)
  simp only [Int.cast_add, mul_add, Finset.sum_add_distrib]
  have := hf j
  simp only [Matrix.of_apply] at this
  rw [this]
  exact lt_add_of_pos_right _ one_pos

/-- **All eigenvalues are monomials** as soon as those of the vectors singular modulo a stable
subspace are. -/
theorem exists_monomial_of_lSpace_ne_bot [IsAlgClosed K] [FiniteDimensional K V] [Fintype I]
    [DecidableEq I] (hdet : Matrix.det (Matrix.of C) ≠ 0) (hdiag : ∀ i, C i i = 2)
    (hoff : ∀ i j, i ≠ j → C i j ≤ 0) (hd : ∀ i, 0 < d i) (hq : ¬ IsOfFinOrder q)
    (hd' : ∀ i, (q : K) ^ d i - ((q : K) ^ d i)⁻¹ ≠ 0)
    (hsh : ShortStrings C d) (hint : A.IntegralWeights)
    (hsing : ∀ N, A.IsStable N → ∀ (v : V) (p : CartanIndex I → K), v ∉ N →
      (∀ j n, A.xPlus j n v ∈ N) → (∀ x, A.cartan x v - p x • v ∈ N) →
        ∃ m, p = monomialEigen d q m)
    {p : CartanIndex I → K} (hp : A.lSpace p ≠ ⊥) : ∃ m, p = monomialEigen d q m := by
  let P : ((CartanIndex I → K) → ℕ) → Prop := fun f =>
    ∀ p, f p ≠ 0 → ∃ m, p = monomialEigen d q m
  refine (?_ : P fun p => finrank K (A.lSpace p)) p fun h => hp (Submodule.finrank_eq_zero.mp h)
  refine A.dimension_induction (fun p h => absurd rfl h) (fun f g hf hg p h => ?_) ?_
  · by_cases h0 : f p = 0
    · exact hg p (by simpa [h0] using h)
    · exact hf p h0
  intro N M hN hM hMN hsimple r hr
  set hS := hN.comap_subtype hM
  set Q := LoopAction.quotient hS
  have : Nontrivial (N ⧸ M.comap N.subtype) := Submodule.Quotient.nontrivial_iff.mpr fun h =>
    hMN.not_ge fun u hu => (h.symm ▸ Submodule.mem_top : (⟨u, hu⟩ : N) ∈ M.comap N.subtype)
  obtain ⟨v, p, hv0, hvp, hv⟩ := Q.exists_highest_eigenvector hdet hd hq
    fun r h => hint r (lSpace_ne_bot_of_subquotient hN hM h)
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ v
  obtain ⟨m, rfl⟩ := hsing M hM (u : V) p
    (fun hu => hv0 ((Submodule.Quotient.mk_eq_zero _).mpr hu))
    (fun j n => (Submodule.Quotient.mk_eq_zero (M.comap N.subtype)
      (x := (LoopAction.restrict hN).xPlus j n u)).mp (hvp j n))
    (fun x => (Submodule.Quotient.eq (M.comap N.subtype)
      (x := (LoopAction.restrict hN).cartan x u) (y := p x • u)).mp (hv x))
  obtain ⟨k, s, -, rfl⟩ := (Q.lSpace_highest hdiag hoff hd hq hsh hv
    (Q.iSup_layer_eq_top hd' hv hvp hv0 hsimple)).2 r
    fun h => hr (Submodule.finrank_eq_zero.mpr h)
  exact ⟨_, rfl⟩

end LoopAction

end QuantumAffine
