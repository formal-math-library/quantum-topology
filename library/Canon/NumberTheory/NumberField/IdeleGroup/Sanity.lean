import Canon.NumberTheory.NumberField.IdeleGroup
import Mathlib.NumberTheory.NumberField.ProductFormula

noncomputable section

open IsDedekindDomain HeightOneSpectrum Module
open scoped RestrictedProduct

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

namespace FiniteIdeleGroup

/-- A unit `u` of `K_v` lies in `U_v = O_v^×` iff `|u|_v = 1`.
Catalogue: nt-con-the-finite-id-le-group-i-f. -/
theorem mem_units_iff_norm_eq_one (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    u ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units ↔
      ‖(u : v.adicCompletion K)‖ = 1 := by
  refine adicCompletionIntegers.mem_units_iff_valued_eq_one.trans ?_
  rw [FinitePlace.norm_def, NNReal.coe_eq_one,
    WithZeroMulInt.toNNReal_eq_one_iff _ _ (HeightOneSpectrum.one_lt_absNorm_nnreal v).ne']

/-- `U_v` is open in `K_v^×`.
Catalogue: nt-con-the-finite-id-le-group-i-f. -/
theorem isOpen_units (v : HeightOneSpectrum (𝓞 K)) :
    IsOpen ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
      Set (v.adicCompletion K)ˣ) :=
  have hO : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    Valued.isOpen_valuationSubring _
  (Units.continuous_val.isOpen_preimage _ hO).inter (Units.continuous_coe_inv.isOpen_preimage _ hO)

/-- `∏_v U_v` is open in `I_f` (it is not open for the subspace topology of the full product).
Catalogue: nt-con-the-finite-id-le-group-i-f. -/
theorem isOpen_integralUnits :
    IsOpen {a : FiniteIdeleGroup K |
      ∀ v, a.1 v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units} :=
  RestrictedProduct.isOpen_forall_mem (isOpen_units K)

/-- `I_f` is a topological group.
Catalogue: nt-con-the-finite-id-le-group-i-f. -/
theorem isTopologicalGroup : IsTopologicalGroup (FiniteIdeleGroup K) :=
  haveI : Fact (∀ v : HeightOneSpectrum (𝓞 K), IsOpen
      ((Submonoid.ofClass (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ)) :=
    ⟨isOpen_units K⟩
  inferInstanceAs (IsTopologicalGroup (Πʳ v : HeightOneSpectrum (𝓞 K),
    [(v.adicCompletion K)ˣ, (Submonoid.ofClass (v.adicCompletionIntegers K)).units]))

/-- `I_f` is the unit group of the finite adèle ring `𝔸_{K,f}`.
Catalogue: nt-con-the-finite-id-le-group-i-f. -/
theorem nonempty_mulEquiv_units_finiteAdeleRing :
    Nonempty ((FiniteAdeleRing (𝓞 K) K)ˣ ≃* FiniteIdeleGroup K) :=
  ⟨RestrictedProduct.unitsEquiv _⟩

end FiniteIdeleGroup

namespace IdeleGroup

/-- Every `I_S` is open in `I_K` (false for the subspace topology from `𝔸_K`).
Catalogue: nt-con-restricted-product-topology-on-the-idele-group. -/
theorem isOpen_supportedOn (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsOpen (supportedOn K S : Set (IdeleGroup K)) :=
  continuous_snd.isOpen_preimage _
    (RestrictedProduct.isOpen_forall_imp_mem (p := fun v => v ∉ S)
      (FiniteIdeleGroup.isOpen_units K))

/-- `I_K` is a topological group.
Catalogue: nt-con-restricted-product-topology-on-the-idele-group. -/
theorem isTopologicalGroup : IsTopologicalGroup (IdeleGroup K) :=
  haveI := FiniteIdeleGroup.isTopologicalGroup K
  inferInstanceAs (IsTopologicalGroup
    ((Π w : InfinitePlace K, (w.Completion)ˣ) × FiniteIdeleGroup K))

/-- `U(S, ε) ⊆ I_S`: its members are units at every finite prime outside `S`.
Catalogue: nt-con-restricted-product-topology-on-the-idele-group. -/
theorem basicNhd_subset_supportedOn (S : Finset (HeightOneSpectrum (𝓞 K))) (ε : ℝ) :
    basicNhd K S ε ⊆ supportedOn K S := by
  intro a ha v hv
  obtain ⟨-, -, h⟩ := ha
  exact (FiniteIdeleGroup.mem_units_iff_norm_eq_one K v _).2 (h v hv)

/-- `1 ∈ U(S, ε)` for `ε > 0`.
Catalogue: nt-con-restricted-product-topology-on-the-idele-group. -/
theorem one_mem_basicNhd (S : Finset (HeightOneSpectrum (𝓞 K))) {ε : ℝ} (hε : 0 < ε) :
    (1 : IdeleGroup K) ∈ basicNhd K S ε := by
  refine ⟨fun w => ?_, fun v _ => ?_, fun v _ => ?_⟩
  · show ‖((1 : (w.Completion)ˣ) : w.Completion) - 1‖ ^ w.mult < ε
    simpa [zero_pow InfinitePlace.mult_ne_zero] using hε
  · show ‖((1 : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1‖ < ε
    simpa using hε
  · show ‖((1 : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ = 1
    simp

/-- `I_S ⊆ I_T` for `S ⊆ T`.
Catalogue: nt-con-i-s-the-id-les-supported-on-a-finite-set-s. -/
theorem supportedOn_mono {S T : Finset (HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) :
    supportedOn K S ≤ supportedOn K T := by
  intro a ha v hv
  exact ha v fun hS => hv (h hS)

/-- `I_∅ = ∏_{w | ∞} K_w^× × ∏_v U_v`: with `S = S_∞` every finite component is a unit.
Catalogue: nt-con-i-s-the-id-les-supported-on-a-finite-set-s. -/
theorem mem_supportedOn_empty (a : IdeleGroup K) :
    a ∈ supportedOn K ∅ ↔ ∀ v, a.2.1 v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units :=
  ⟨fun h v => h v (Finset.notMem_empty v), fun h v _ => h v⟩

/-- The norm of the `w`-component of a principal idèle is `w(x)`.
Catalogue: nt-con-content-idele-norm-map. -/
theorem norm_principal_fst (x : Kˣ) (w : InfinitePlace K) :
    ‖((principal K x).1 w : w.Completion)‖ = w x :=
  (InfinitePlace.Completion.norm_coe w ((WithAbs.equiv w.1).symm x)).trans rfl

/-- The product formula: `c(x) = 1` for `x ∈ K^×`.
Catalogue: nt-con-content-idele-norm-map. -/
theorem content_principal (x : Kˣ) : content K (principal K x) = 1 := by
  refine Subtype.ext ?_
  show (∏ w : InfinitePlace K, ‖((principal K x).1 w : w.Completion)‖ ^ w.mult) *
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖((principal K x).2.1 v : v.adicCompletion K)‖ = 1
  have hfin : ∀ v : HeightOneSpectrum (𝓞 K),
      ‖((principal K x).2.1 v : v.adicCompletion K)‖ =
        (FinitePlace.equivHeightOneSpectrum.symm v) (x : K) := fun v => rfl
  simp only [norm_principal_fst, hfin]
  rw [finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w : FinitePlace K => w (x : K))]
  exact prod_abs_eq_one x.ne_zero

/-- `K^× ⊆ I^1`.
Catalogue: nt-con-content-idele-norm-map. -/
theorem principal_mem_normOne (x : Kˣ) : principal K x ∈ normOne K :=
  (content K).mem_ker.2 (content_principal K x)

/-- The idèle equal to `2` at every infinite place and to `1` at every finite prime. -/
def twoAtInfinity : IdeleGroup K :=
  Prod.mk (β := FiniteIdeleGroup K) (principal K (Units.mk0 2 two_ne_zero)).1 1

/-- The idèle `(2, …, 2; 1, 1, …)` has content `2^[K:ℚ]` (normalised absolute values).
Catalogue: nt-con-content-idele-norm-map. -/
theorem content_twoAtInfinity :
    (content K (twoAtInfinity K) : ℝ) = 2 ^ finrank ℚ K := by
  show (∏ w : InfinitePlace K,
      ‖((principal K (Units.mk0 2 two_ne_zero)).1 w : w.Completion)‖ ^ w.mult) *
    ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      ‖(((1 : FiniteIdeleGroup K).1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ = _
  have h1 : ∀ v : HeightOneSpectrum (𝓞 K),
      ‖(((1 : FiniteIdeleGroup K).1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ = 1 :=
    fun v => norm_one
  have h2 : ∀ w : InfinitePlace K, w (2 : K) = 2 := fun w => by simpa using w.map_natCast 2
  simp only [norm_principal_fst, Units.val_mk0, h2, h1, finprod_one, mul_one]
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

/-- `I^1 ≠ I_K`: the idèle `(2, …, 2; 1, 1, …)` does not have norm one.
Catalogue: nt-con-content-idele-norm-map. -/
theorem twoAtInfinity_notMem_normOne : twoAtInfinity K ∉ normOne K := by
  intro h
  have h' := congrArg Subtype.val ((content K).mem_ker.1 h)
  rw [content_twoAtInfinity] at h'
  exact (one_lt_pow₀ one_lt_two finrank_pos.ne').ne' h'

end IdeleGroup

/-- Product formula for `T`-units: `λ(a)` lies in the trace-zero hyperplane `∑_w x_w = 0`.
Catalogue: nt-con-logarithmic-embedding-3. -/
theorem sum_sUnitLogEmbedding (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    ∑ t, sUnitLogEmbedding K S (Additive.ofMul a) t = 0 := by
  set x : K := ((a : Kˣ) : K) with hxdef
  have hx : x ≠ 0 := Units.ne_zero _
  have hS : ∀ v ∉ S, FinitePlace.mk v x = 1 := by
    intro v hv
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
      Set.unit_valuation_eq_one (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (K := K) a
        (by simpa using hv), map_one, NNReal.coe_one]
  have hprod := prod_abs_eq_one hx
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w : FinitePlace K => w x)] at hprod
  have hprod' : (∏ w : InfinitePlace K, w x ^ w.mult) * ∏ v ∈ S, FinitePlace.mk v x = 1 := by
    rw [← finprod_eq_prod_of_mulSupport_subset (fun v => FinitePlace.mk v x)
      fun v hv => Classical.byContradiction fun h => Function.mem_mulSupport.1 hv (hS v h)]
    exact hprod
  have hinf : ∀ w : InfinitePlace K, w x ^ w.mult ≠ 0 :=
    fun w => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx).ne'
  have hfin : ∀ v : HeightOneSpectrum (𝓞 K), FinitePlace.mk v x ≠ 0 :=
    fun v => (FinitePlace.pos_iff.2 hx).ne'
  have hlog := congrArg Real.log hprod'
  rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ => hinf w)
      (Finset.prod_ne_zero_iff.2 fun v _ => hfin v),
    Real.log_prod (fun w _ => hinf w), Real.log_prod (fun v _ => hfin v), Real.log_one] at hlog
  simp only [Real.log_pow] at hlog
  rw [Fintype.sum_sum_type]
  simp only [sUnitLogEmbedding, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, Sum.elim_inl,
    Sum.elim_inr, ← hxdef]
  rw [Finset.sum_coe_sort S (fun v => Real.log (FinitePlace.mk v x))]
  exact hlog

/-- The roots of unity lie in the kernel of `λ`.
Catalogue: nt-con-logarithmic-embedding-3. -/
theorem sUnitLogEmbedding_eq_zero_of_pow_eq_one (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) {n : ℕ} (hn : n ≠ 0) (ha : a ^ n = 1) :
    sUnitLogEmbedding K S (Additive.ofMul a) = 0 := by
  have hx : ((a : Kˣ) : K) ^ n = 1 := by
    simpa using congrArg (fun u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K => ((u : Kˣ) : K)) ha
  have hw : ∀ w : InfinitePlace K, w ((a : Kˣ) : K) = 1 := fun w =>
    (pow_eq_one_iff_of_nonneg (apply_nonneg w _) hn).1 (by rw [← map_pow, hx, map_one])
  have hv : ∀ v : HeightOneSpectrum (𝓞 K), FinitePlace.mk v ((a : Kˣ) : K) = 1 := fun v =>
    (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) hn).1 (by rw [← map_pow, hx, map_one])
  have hv' : ∀ v : HeightOneSpectrum (𝓞 K), ‖FinitePlace.embedding v ((a : Kˣ) : K)‖ = 1 :=
    fun v => hv v
  funext t
  rcases t with w | v
  · simp [sUnitLogEmbedding, hw]
  · simp [sUnitLogEmbedding, hv']

end NumberField
