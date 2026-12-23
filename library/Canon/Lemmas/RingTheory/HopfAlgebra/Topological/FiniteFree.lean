import Canon.Topology.Algebra.Module.TopologicallyFree
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Topologically free modules of finite rank over `k⟦h⟧`

The `k⟦h⟧`-module `G → k⟦h⟧` is the module `(G → k)[[h]]` of formal series with coefficients in
`G → k`, coefficient by coefficient; for a finite `G` it has the topological basis of the
indicator functions, and so has the group algebra `k⟦h⟧[G]`. Both are `h`-adically complete.
These facts feed the examples of topological Hopf algebras.
-/

universe u v w

noncomputable section

namespace PowerSeriesModule

variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]

/-- Two formal series with the same coefficients are equal. -/
theorem ext_coeff {x y : PowerSeriesModule k A} (h : ∀ n, coeff n x = coeff n y) : x = y :=
  HahnModule.ext x y (funext h)

theorem coeff_add (n : ℕ) (x y : PowerSeriesModule k A) :
    coeff n (x + y) = coeff n x + coeff n y := rfl

/-- The action of `k⟦h⟧` on `A[[h]]` is the Cauchy product. -/
theorem coeff_smul (n : ℕ) (p : PowerSeries k) (x : PowerSeriesModule k A) :
    coeff n (p • x) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff ij.1 p • coeff ij.2 x := by
  have hp : ∀ i, (HahnSeries.ofPowerSeries ℕ k p).coeff i = PowerSeries.coeff i p := fun i => by
    simpa only [Nat.cast_id] using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℕ) p i
  refine (HahnModule.coeff_smul (R := k) (V := A) (Γ := ℕ) (Γ' := ℕ)
    (HahnSeries.ofPowerSeries ℕ k p) x n).trans ?_
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro ij hij
    rw [Finset.mem_vaddAntidiagonal] at hij
    exact Finset.HasAntidiagonal.mem_antidiagonal.2 hij.2.2
  · intro ij hij
    rw [Finset.mem_sdiff, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.mem_vaddAntidiagonal] at hij
    by_cases h1 : PowerSeries.coeff ij.1 p = 0
    · rw [h1, zero_smul]
    · by_cases h2 : coeff ij.2 x = 0
      · rw [h2, smul_zero]
      · exact absurd ⟨by rwa [HahnSeries.mem_support, hp], h2, hij.1⟩ hij.2
  · intro ij _
    rw [hp]
    rfl

/-- Multiplication by `h` shifts the coefficients of a formal series. -/
theorem coeff_succ_X_smul (n : ℕ) (x : PowerSeriesModule k A) :
    coeff (n + 1) ((PowerSeries.X : PowerSeries k) • x) = coeff n x := by
  rw [coeff_smul, Finset.sum_eq_single (1, n)]
  · rw [PowerSeries.coeff_one_X, one_smul]
  · intro ij hij hne
    rw [PowerSeries.coeff_X, if_neg, zero_smul]
    rintro h1
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    exact hne (Prod.ext h1 (by simp only [h1] at hij ⊢; omega))
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_comm 1 n)) h

/-- `h` acts injectively on formal series. -/
theorem X_smul_eq_zero {x : PowerSeriesModule k A}
    (h : (PowerSeries.X : PowerSeries k) • x = 0) : x = 0 :=
  ext_coeff fun n => by rw [← coeff_succ_X_smul, h]; rfl

/-- The formal series with prescribed coefficients. -/
def ofCoeffs (c : ℕ → A) : PowerSeriesModule k A :=
  HahnModule.of k ⟨c, Set.isPWO_of_wellQuasiOrderedLE _⟩

@[simp] theorem coeff_ofCoeffs (c : ℕ → A) (n : ℕ) : coeff n (ofCoeffs (k := k) c) = c n := rfl

theorem coeff_const (a : A) (n : ℕ) :
    coeff n (const (k := k) a) = if n = 0 then a else 0 := by
  simp only [coeff, const, Equiv.symm_apply_apply, HahnSeries.coeff_single]
  split_ifs <;> rfl

variable (k) in
/-- `(G → k)[[h]] ≅ (G → k⟦h⟧)`: a series of functions is a function into series. -/
def piEquiv (G : Type w) : PowerSeriesModule k (G → k) ≃ₗ[PowerSeries k] (G → PowerSeries k) where
  toFun x g := PowerSeries.mk fun n => coeff n x g
  invFun y := ofCoeffs fun n g => PowerSeries.coeff n (y g)
  left_inv x := ext_coeff fun n => funext fun g => by
    rw [coeff_ofCoeffs, PowerSeries.coeff_mk]
  right_inv y := funext fun g => PowerSeries.ext fun n => by
    rw [PowerSeries.coeff_mk, coeff_ofCoeffs]
  map_add' x y := funext fun g => PowerSeries.ext fun n => by
    rw [PowerSeries.coeff_mk, coeff_add, Pi.add_apply, Pi.add_apply, map_add,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  map_smul' p x := funext fun g => PowerSeries.ext fun n => by
    rw [PowerSeries.coeff_mk, coeff_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      PowerSeries.coeff_mul, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_mk]

theorem piEquiv_apply (G : Type w) (x : PowerSeriesModule k (G → k)) (g : G) (n : ℕ) :
    PowerSeries.coeff n (piEquiv k G x g) = coeff n x g := by
  change PowerSeries.coeff n (PowerSeries.mk fun n => coeff n x g) = _
  rw [PowerSeries.coeff_mk]

/-- The constant series at an indicator function is the indicator function with value `1`. -/
theorem piEquiv_const (G : Type w) [DecidableEq G] (g : G) :
    piEquiv k G (const (Pi.single g (1 : k))) = Pi.single g 1 :=
  funext fun g' => PowerSeries.ext fun n => by
    rw [piEquiv_apply, coeff_const]
    by_cases hg : g' = g
    · subst hg
      rw [Pi.single_eq_same, PowerSeries.coeff_one]
      split_ifs
      · exact Pi.single_eq_same _ _
      · rfl
    · rw [Pi.single_eq_of_ne hg, map_zero]
      split_ifs
      · exact Pi.single_eq_of_ne hg _
      · rfl

end PowerSeriesModule

namespace Module

variable {k : Type u} [Field k]

section Transfer

variable {V : Type v} [AddCommGroup V] [Module (PowerSeries k) V]
  {W : Type v} [AddCommGroup W] [Module (PowerSeries k) W]

/-- Topological freeness passes along a `k⟦h⟧`-linear isomorphism. -/
theorem TopologicallyFree.of_linearEquiv (e : V ≃ₗ[PowerSeries k] W)
    (h : TopologicallyFree k V) : TopologicallyFree k W := by
  obtain ⟨A, _, _, ⟨f⟩⟩ := h
  exact ⟨A, _, _, ⟨f.trans e⟩⟩

/-- `h` acts injectively on a topologically free module. -/
theorem TopologicallyFree.X_smul_eq_zero (hV : TopologicallyFree k V) {x : V}
    (h : (PowerSeries.X : PowerSeries k) • x = 0) : x = 0 := by
  obtain ⟨A, _, _, ⟨f⟩⟩ := hV
  have h' : (PowerSeries.X : PowerSeries k) • f.symm x = 0 := by rw [← map_smul, h, map_zero]
  exact f.symm.map_eq_zero_iff.1 (PowerSeriesModule.X_smul_eq_zero h')

/-- A topological basis passes along a `k⟦h⟧`-linear isomorphism. -/
theorem IsTopologicalBasis.of_linearEquiv {ι : Type w} {b : ι → V}
    (e : V ≃ₗ[PowerSeries k] W) (h : IsTopologicalBasis (k := k) b) :
    IsTopologicalBasis (k := k) fun i => e (b i) := by
  obtain ⟨A, _, _, c, f, hf⟩ := h
  exact ⟨A, _, _, c, f.trans e, fun i => by rw [LinearEquiv.trans_apply, hf]⟩

/-- A module with a countable topological basis has countable topological rank. -/
theorem topologicalRank_le_aleph0 {ι : Type v} [Countable ι] {b : ι → V}
    (h : IsTopologicalBasis (k := k) b) : topologicalRank k V ≤ Cardinal.aleph0 :=
  (csInf_le' (s := {c | ∃ (J : Type v) (e : J → V),
    IsTopologicalBasis (k := k) e ∧ Cardinal.mk J = c}) ⟨ι, b, h, rfl⟩).trans
      Cardinal.mk_le_aleph0

end Transfer

/-- `h`-adic completeness passes along a linear isomorphism. -/
theorem isAdicComplete_of_linearEquiv {R : Type*} [CommRing R] (I : Ideal R)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) [IsAdicComplete I M] : IsAdicComplete I N := by
  rw [← AdicCompletion.of_bijective_iff]
  have h : ⇑(AdicCompletion.of I N) =
      AdicCompletion.congr I e ∘ AdicCompletion.of I M ∘ e.symm := by
    funext x
    simp only [Function.comp_apply, AdicCompletion.congr_apply, AdicCompletion.map_of,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [h]
  exact (AdicCompletion.congr I e).bijective.comp
    ((AdicCompletion.of_bijective I M).comp e.symm.bijective)

/-- Membership in `hⁿ M`, for a module `M` over `k⟦h⟧`. -/
theorem mem_span_X_pow_smul_top {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M] (n : ℕ)
    (x : M) :
    x ∈ (Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n • ⊤ : Submodule (PowerSeries k) M) ↔
      ∃ y : M, (PowerSeries.X : PowerSeries k) ^ n • y = x := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

section Pi

variable (k) (G : Type w)

/-- `G → k⟦h⟧` is topologically free. -/
theorem topologicallyFree_pi : TopologicallyFree k (G → PowerSeries k) :=
  ⟨G → k, inferInstance, inferInstance, ⟨PowerSeriesModule.piEquiv k G⟩⟩

/-- For a finite `G` the indicator functions form a topological basis of `G → k⟦h⟧`. -/
theorem isTopologicalBasis_single [Fintype G] [DecidableEq G] :
    IsTopologicalBasis (k := k) fun g : G => (Pi.single g 1 : G → PowerSeries k) :=
  ⟨G → k, inferInstance, inferInstance, Pi.basisFun k G, PowerSeriesModule.piEquiv k G,
    fun g => by rw [Pi.basisFun_apply]; exact PowerSeriesModule.piEquiv_const G g⟩

theorem mem_span_X_pow_smul_top_pi (n : ℕ) (x : G → PowerSeries k) :
    x ∈ (Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n • ⊤ :
        Submodule (PowerSeries k) (G → PowerSeries k)) ↔
      ∀ g, x g ∈ (Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n • ⊤ :
        Submodule (PowerSeries k) (PowerSeries k)) := by
  simp only [mem_span_X_pow_smul_top]
  constructor
  · rintro ⟨y, rfl⟩ g
    exact ⟨y g, rfl⟩
  · intro h
    choose y hy using h
    exact ⟨y, funext hy⟩

/-- `G → k⟦h⟧` is `h`-adically complete and separated. -/
theorem isAdicComplete_pi :
    IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries k)}) (G → PowerSeries k) where
  haus' x hx := funext fun g =>
    IsHausdorff.haus (inferInstance :
        IsHausdorff (Ideal.span {(PowerSeries.X : PowerSeries k)}) (PowerSeries k)) (x g) fun n =>
      SModEq.zero.2 ((mem_span_X_pow_smul_top_pi k G n x).1 (SModEq.zero.1 (hx n)) g)
  prec' f hf := by
    have key : ∀ g, ∃ L : PowerSeries k, ∀ n,
        f n g ≡ L [SMOD (Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n • ⊤ :
          Submodule (PowerSeries k) (PowerSeries k))] := fun g =>
      IsPrecomplete.prec (inferInstance :
          IsPrecomplete (Ideal.span {(PowerSeries.X : PowerSeries k)}) (PowerSeries k))
        fun {m n} hmn =>
          SModEq.sub_mem.2
            ((mem_span_X_pow_smul_top_pi k G m _).1 (SModEq.sub_mem.1 (hf hmn)) g)
    choose L hL using key
    exact ⟨L, fun n => SModEq.sub_mem.2 ((mem_span_X_pow_smul_top_pi k G n _).2 fun g =>
      SModEq.sub_mem.1 (hL g n))⟩

end Pi

section GroupAlgebra

variable (k) (G : Type u) [Fintype G]

/-- The coefficients of an element of `k⟦h⟧[G]`, as a function on the finite `G`. -/
def monoidAlgebraCoeffEquiv :
    MonoidAlgebra (PowerSeries k) G ≃ₗ[PowerSeries k] (G → PowerSeries k) :=
  (MonoidAlgebra.coeffLinearEquiv (R := PowerSeries k) (S := PowerSeries k) (M := G)).trans
    (Finsupp.linearEquivFunOnFinite (PowerSeries k) (PowerSeries k) G)

theorem monoidAlgebraCoeffEquiv_symm_single [DecidableEq G] (g : G) :
    (monoidAlgebraCoeffEquiv k G).symm (Pi.single g 1) = MonoidAlgebra.single g 1 := by
  rw [LinearEquiv.symm_apply_eq]
  funext g'
  change _ = (MonoidAlgebra.single g (1 : PowerSeries k)).coeff g'
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, Pi.single_apply]
  simp only [eq_comm]

/-- The group algebra `k⟦h⟧[G]` of a finite `G` is topologically free. -/
theorem topologicallyFree_monoidAlgebra :
    TopologicallyFree k (MonoidAlgebra (PowerSeries k) G) :=
  (topologicallyFree_pi k G).of_linearEquiv (monoidAlgebraCoeffEquiv k G).symm

/-- The elements of `G` form a topological basis of `k⟦h⟧[G]`. -/
theorem isTopologicalBasis_monoidAlgebra :
    IsTopologicalBasis (k := k)
      fun g : G => (MonoidAlgebra.single g 1 : MonoidAlgebra (PowerSeries k) G) := by
  classical
  have h := (isTopologicalBasis_single k G).of_linearEquiv (monoidAlgebraCoeffEquiv k G).symm
  simpa only [monoidAlgebraCoeffEquiv_symm_single] using h

/-- The group algebra `k⟦h⟧[G]` of a finite `G` has finite topological rank. -/
theorem topologicalRank_monoidAlgebra_lt :
    topologicalRank k (MonoidAlgebra (PowerSeries k) G) < Cardinal.aleph0 :=
  (csInf_le' (s := {c | ∃ (J : Type u) (e : J → MonoidAlgebra (PowerSeries k) G),
    IsTopologicalBasis (k := k) e ∧ Cardinal.mk J = c})
      ⟨G, _, isTopologicalBasis_monoidAlgebra k G, rfl⟩).trans_lt (Cardinal.mk_lt_aleph0)

/-- The group algebra `k⟦h⟧[G]` of a finite `G` has countable topological rank. -/
theorem topologicalRank_monoidAlgebra_le :
    topologicalRank k (MonoidAlgebra (PowerSeries k) G) ≤ Cardinal.aleph0 :=
  (topologicalRank_monoidAlgebra_lt k G).le

/-- The group algebra `k⟦h⟧[G]` of a finite `G` is `h`-adically complete and separated. -/
theorem isAdicComplete_monoidAlgebra :
    IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries k)})
      (MonoidAlgebra (PowerSeries k) G) :=
  haveI := isAdicComplete_pi k G
  isAdicComplete_of_linearEquiv _ (monoidAlgebraCoeffEquiv k G).symm

end GroupAlgebra

end Module
