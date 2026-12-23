/-
Highest weight vectors of representations of the quantum group of `gl_N`.
-/
import Canon.Hopf.FDRep
import Canon.Hopf.Irreducible
import Canon.Lemmas.QuantumGroup.HighestWeight.Integrable
import Canon.QuantumGroup.GlVector
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Highest weights of `U_q(gl_N)`

For `q` not a root of unity, a representation of `U_q(gl_N)` with a nonzero vector killed by all
`E_i` on which `K_j` acts as `q ^ l_j` has a weakly decreasing `l` if it is finite-dimensional
(`QuantumSchurWeyl.antitone_highestWeight`), and it is determined up to isomorphism by `l` if it
is irreducible (`QuantumSchurWeyl.nonempty_iso_of_highestWeight`).
-/

namespace QuantumSchurWeyl

open QuantumGroup

variable {K : Type*} [Field K] {q : Kˣ} {N : ℕ}

/-- The weight of `gl_N` with the exponents `l`. -/
def glWeight (l : Fin N → ℤ) : (Fin N → ℤ) →+ ℤ where
  toFun μ := ∑ j, l j * μ j
  map_zero' := by simp
  map_add' μ ν := by simp [mul_add, Finset.sum_add_distrib]

/-- The exponent of a torus generator. -/
theorem glWeight_single (l : Fin N → ℤ) (j : Fin N) : glWeight l (Pi.single j 1) = l j := by
  simp [glWeight, Pi.single_apply]

/-- The value of the weight on the `i`-th root is the difference of two consecutive exponents. -/
theorem glWeight_root (l : Fin N → ℤ) (i : Fin (N - 1)) :
    glWeight l ((glLattice N).root i) =
      l ⟨i, by have := i.isLt; omega⟩ - l ⟨i + 1, by have := i.isLt; omega⟩ := by
  rw [show (glLattice N).root i = Pi.single _ 1 - Pi.single _ 1 from rfl, map_sub, glWeight_single,
    glWeight_single]

/-- The positive combinations of the simple roots of `gl_N` do not vanish on the lattice. -/
theorem glLattice_separates (N : ℕ) : (glLattice N).Separates := by
  intro w hw
  refine ⟨fun a => -(a.val : ℤ), ?_⟩
  have h1 : ∀ i : Fin (N - 1), (glLattice N).pairing i (fun a => -(a.val : ℤ)) = 1 := fun i => by
    simp [glLattice]
  simp only [h1, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one]
  exact_mod_cast fun h => hw (List.length_eq_zero_iff.1 h)

variable {V : Type*} [AddCommGroup V] [Module K V] [Module (Uq K q (glLattice N)) V]
  [IsScalarTower K (Uq K q (glLattice N)) V]

/-- A vector killed by all `E_i` on which `K_j` acts as `q ^ l_j` is a highest weight vector. -/
theorem isHighestWeightVector_glWeight {l : Fin N → ℤ} {v : V} (hv : v ≠ 0)
    (hE : ∀ i, Uq.E K q (glLattice N) i • v = 0)
    (hK : ∀ j, Uq.K K q (glLattice N) (Pi.single j 1) • v = ((q ^ l j : Kˣ) : K) • v) :
    IsHighestWeightVector q (glLattice N) V (glWeight l) v := by
  have hcl : AddSubgroup.closure (Set.range fun j : Fin N => (Pi.single j 1 : Fin N → ℤ)) = ⊤ := by
    refine eq_top_iff.2 fun μ _ => ?_
    rw [← Finset.univ_sum_single μ]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    rw [show (Pi.single j (μ j) : Fin N → ℤ) = μ j • Pi.single j 1 by simp [← Pi.single_smul]]
    exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self j)) _
  refine ⟨hv, mem_weightSpace_of_closure hcl ?_, hE⟩
  rintro _ ⟨j, rfl⟩
  rw [glWeight_single]
  exact hK j

/-- In a finite-dimensional module the exponents of a highest weight vector weakly decrease. -/
theorem antitone_of_isHighestWeightVector [FiniteDimensional K V]
    (hroot : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {l : Fin N → ℤ} {v : V}
    (hv : IsHighestWeightVector q (glLattice N) V (glWeight l) v) (i : Fin (N - 1)) :
    l ⟨i + 1, by have := i.isLt; omega⟩ ≤ l ⟨i, by have := i.isLt; omega⟩ := by
  have hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1 := fun m hm => hroot m (Nat.pos_of_ne_zero hm)
  by_contra hlt
  obtain ⟨hv0, hvw, hvE⟩ := hv
  set m := l ⟨i, by have := i.isLt; omega⟩ - l ⟨i + 1, by have := i.isLt; omega⟩
  have hd : ((glCartan N).d i : ℤ) = 1 := by
    simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm]
  have hy : v ∈ Uq.rootEigenspace q (glLattice N) V i m := by
    refine weightSpace_le_rootEigenspace ?_ hvw
    rw [glWeight_root, hd, one_mul]
  let F := Algebra.lsmul K K V (Uq.F K q (glLattice N) i)
  let E := Algebra.lsmul K K V (Uq.E K q (glLattice N) i)
  have hF : ∀ z x, x ∈ Uq.rootEigenspace q (glLattice N) V i z →
      F x ∈ Uq.rootEigenspace q (glLattice N) V i (z - 2) :=
    fun _ _ hx => Uq.F_smul_mem_rootEigenspace hx
  have hexists : ∃ b, (F ^ b) v = 0 := by
    by_contra h
    push Not at h
    have : Finite {c // (Algebra.lsmul K K V
        (Uq.K K q (glLattice N) ((glLattice N).root i))).HasEigenvalue c} :=
      (Module.End.finite_hasEigenvalue _).to_subtype
    refine not_injective_infinite_finite (fun b : ℕ => (⟨((q ^ (m - 2 * b) : Kˣ) : K), ?_⟩ :
      {c // (Algebra.lsmul K K V (Uq.K K q (glLattice N) ((glLattice N).root i))).HasEigenvalue c}))
      fun a b hab => ?_
    · have hmem := WeightString.F_pow_mem hF hy b
      rw [Uq.mem_rootEigenspace, hd, one_mul] at hmem
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 hmem, h b⟩
    · have h1 : q ^ (m - 2 * (a : ℤ)) = q ^ (m - 2 * (b : ℤ)) :=
        Units.ext (congrArg Subtype.val hab)
      have h2 := Uq.pow_d_zpow_eq_one (C := glCartan N) hq i
        ((m - 2 * (a : ℤ)) - (m - 2 * (b : ℤ)))
      rw [← zpow_natCast, ← zpow_mul, hd, one_mul, zpow_sub, h1, mul_inv_cancel] at h2
      have := h2 rfl
      omega
  classical
  obtain ⟨b, hb, hb'⟩ : ∃ b, (F ^ (b + 1)) v = 0 ∧ (F ^ b) v ≠ 0 := by
    refine ⟨Nat.find hexists - 1, ?_, fun h => ?_⟩
    · rw [Nat.sub_add_cancel ((Nat.find_pos hexists).2 (by simpa using hv0))]
      exact Nat.find_spec hexists
    · have h1 := Nat.find_min' hexists h
      have h2 := (Nat.find_pos hexists).2 (by simpa using hv0)
      omega
  have h := WeightString.E_F_pow_succ_apply (E := E) (F := F)
    (W := Uq.rootEigenspace q (glLattice N) V i) (c := qInt (q ^ (glCartan N).d i))
    hF (fun _ _ hx => Uq.E_smul_F_smul_sub hq hx) hy (hvE i) b
  rw [hb, map_zero, sum_qInt_string] at h
  have hne := Uq.pow_d_zpow_eq_one (C := glCartan N) hq i
  rcases smul_eq_zero.1 h.symm with h0 | h0
  · exact mul_ne_zero (qInt_ne_zero _ hne (by omega)) (qInt_ne_zero _ hne (by omega)) h0
  · exact hb' h0

section Rep

variable {k : Type*} [Field k] {t : kˣ}

/-- **Dominance.** The exponents of a highest weight vector of a finite-dimensional
representation of `U_q(gl_N)` weakly decrease. -/
theorem antitone_highestWeight (hroot : ∀ m : ℕ, 0 < m → t ^ m ≠ 1)
    (L : Hopf.FDRep k (Uq k t (glLattice N))) {l : Fin N → ℕ} {v : L.V} (hv : v ≠ 0)
    (hE : ∀ i, L.ρ (Uq.E k t (glLattice N) i) v = 0)
    (hK : ∀ j, L.ρ (Uq.K k t (glLattice N) (Pi.single j 1)) v = (t : k) ^ l j • v) :
    Antitone l := by
  let _ : Module (Uq k t (glLattice N)) L.V := Module.compHom L.V L.ρ.toRingHom
  have hsmul : ∀ (a : Uq k t (glLattice N)) (x : L.V), a • x = L.ρ a x := fun _ _ => rfl
  have : IsScalarTower k (Uq k t (glLattice N)) L.V :=
    ⟨fun c a x => by rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  have h := isHighestWeightVector_glWeight (l := fun j => (l j : ℤ)) hv
    (fun i => (hsmul _ v).trans (hE i)) (fun j => by
      rw [hsmul, hK j, zpow_natCast, Units.val_pow_eq_pow_val])
  cases N with
  | zero => exact fun a => a.elim0
  | succ N =>
    refine Fin.antitone_iff_succ_le.2 fun i => ?_
    exact_mod_cast antitone_of_isHighestWeightVector hroot h ⟨i, by have := i.isLt; omega⟩

/-- An irreducible representation with a highest weight vector is the simple highest weight
module of its weight. -/
theorem exists_linearEquiv_simpleModule (hroot : ∀ m : ℕ, 0 < m → t ^ m ≠ 1)
    (L : Hopf.FDRep k (Uq k t (glLattice N))) (hL : Hopf.IsIrreducibleRep L.ρ) {l : Fin N → ℕ}
    {v : L.V} (hv : v ≠ 0) (hE : ∀ i, L.ρ (Uq.E k t (glLattice N) i) v = 0)
    (hK : ∀ j, L.ρ (Uq.K k t (glLattice N) (Pi.single j 1)) v = (t : k) ^ l j • v) :
    ∃ e : L.V ≃ₗ[k] SimpleModule t (glLattice N) (glWeight fun j => (l j : ℤ)),
      ∀ a x, e (L.ρ a x) = a • e x := by
  let _ : Module (Uq k t (glLattice N)) L.V := Module.compHom L.V L.ρ.toRingHom
  have hsmul : ∀ (a : Uq k t (glLattice N)) (x : L.V), a • x = L.ρ a x := fun _ _ => rfl
  have : IsScalarTower k (Uq k t (glLattice N)) L.V :=
    ⟨fun c a x => by rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  have : Nontrivial L.V := hL.1
  have : IsSimpleModule (Uq k t (glLattice N)) L.V := by
    refine @IsSimpleModule.mk _ _ _ _ _ ?_
    refine { exists_pair_ne := exists_pair_ne _, eq_bot_or_eq_top := fun W => ?_ }
    rcases hL.2 (W.restrictScalars k) (fun a w hw => W.smul_mem a hw) with h | h
    · exact Or.inl ((Submodule.restrictScalars_eq_bot_iff ..).1 h)
    · exact Or.inr ((Submodule.restrictScalars_eq_top_iff ..).1 h)
  obtain ⟨e⟩ := nonempty_equiv_simpleModule (wt := glWeight fun j => (l j : ℤ))
    (Uq.serreDatum_wt_ne_one (fun m hm => hroot m (Nat.pos_of_ne_zero hm)) (glLattice_separates N))
    (isHighestWeightVector_glWeight hv (fun i => (hsmul _ v).trans (hE i)) fun j => by
      rw [hsmul, hK j, zpow_natCast, Units.val_pow_eq_pow_val])
  exact ⟨e.restrictScalars k, fun a x => (congrArg e (hsmul a x).symm).trans (e.map_smul a x)⟩

/-- **The highest weight determines the irreducible representation.** -/
theorem nonempty_iso_of_highestWeight (hroot : ∀ m : ℕ, 0 < m → t ^ m ≠ 1)
    {L L' : Hopf.FDRep k (Uq k t (glLattice N))} {l : Fin N → ℕ}
    (hL : Hopf.IsIrreducibleRep L.ρ ∧ ∃ v : L.V, v ≠ 0 ∧
      (∀ i, L.ρ (Uq.E k t (glLattice N) i) v = 0) ∧
      ∀ j, L.ρ (Uq.K k t (glLattice N) (Pi.single j 1)) v = (t : k) ^ l j • v)
    (hL' : Hopf.IsIrreducibleRep L'.ρ ∧ ∃ v : L'.V, v ≠ 0 ∧
      (∀ i, L'.ρ (Uq.E k t (glLattice N) i) v = 0) ∧
      ∀ j, L'.ρ (Uq.K k t (glLattice N) (Pi.single j 1)) v = (t : k) ^ l j • v) :
    Nonempty (L' ≅ L) := by
  obtain ⟨hirr, v, hv, hE, hK⟩ := hL
  obtain ⟨hirr', v', hv', hE', hK'⟩ := hL'
  obtain ⟨e, he⟩ := exists_linearEquiv_simpleModule hroot L hirr hv hE hK
  obtain ⟨e', he'⟩ := exists_linearEquiv_simpleModule hroot L' hirr' hv' hE' hK'
  refine ⟨Hopf.FDRep.isoOfLinearEquiv (e'.trans e.symm) fun a => LinearMap.ext fun x => ?_⟩
  apply e.injective
  simp [he, he']

end Rep

end QuantumSchurWeyl
