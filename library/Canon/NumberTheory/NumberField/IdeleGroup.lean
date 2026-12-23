import Canon.Topology.Algebra.RestrictedProduct.Basic
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.Topology.Algebra.RestrictedProduct.Units

noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped RestrictedProduct

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The logarithmic embedding `λ : U(T) → Hom(T, ℝ)`, `a ↦ (log |a|_w)_{w ∈ T}`, of the `T`-units,
`T = S_∞ ∪ S`, with normalised absolute values: `mult w · log w(a)` at infinite `w`, `log |a|_v`
at `v ∈ S`.
Original citation: Milne (2020), Class Field Theory, p. 209.
See more: Kedlaya, Notes on class field theory, §6.2, proof of Corollary 6.2.11; normalisation
Definition 6.1.11; Stevenhagen, Number Rings.
Catalogue: nt-con-logarithmic-embedding-3. -/
def sUnitLogEmbedding (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Additive ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) →+ (InfinitePlace K ⊕ S → ℝ) where
  toFun a := Sum.elim (fun w => w.mult * Real.log (w ((a.toMul : Kˣ) : K)))
    fun v => Real.log (FinitePlace.mk v.1 ((a.toMul : Kˣ) : K))
  map_zero' := by
    funext t
    rcases t with w | v
    · simp only [toMul_zero, OneMemClass.coe_one, Units.val_one, map_one, Real.log_one, mul_zero,
        Sum.elim_inl, Pi.zero_apply]
    · simp only [toMul_zero, OneMemClass.coe_one, Units.val_one, map_one, Real.log_one, mul_zero,
        Sum.elim_inr, Pi.zero_apply]
  map_add' a b := by
    funext t
    rcases t with w | v
    · simp only [toMul_add, Subgroup.coe_mul, Units.val_mul, map_mul, ne_eq, map_eq_zero,
        Units.ne_zero, not_false_eq_true, Real.log_mul, mul_add, FinitePlace.mk_apply, norm_eq_zero,
        Sum.elim_inl, Pi.add_apply]
    · simp only [toMul_add, Subgroup.coe_mul, Units.val_mul, map_mul, ne_eq, map_eq_zero,
        Units.ne_zero, not_false_eq_true, Real.log_mul, mul_add, FinitePlace.mk_apply, norm_eq_zero,
        Sum.elim_inr, Pi.add_apply]

/-- The finite idèle group `I_f = ∏'_{v finite} (K_v^×, U_v)`: families `(a_v)` of units of the
completions at the finite primes with `a_v ∈ U_v = O_v^×` for almost all `v`.
Original citation: Milne (2020), Class Field Theory.
See more: Kedlaya, Notes on class field theory, Definition 6.2.1; Conrad, History of class field
theory, Definition 8.1.
Catalogue: nt-con-the-finite-id-le-group-i-f. -/
def FiniteIdeleGroup : Type _ :=
  Πʳ v : HeightOneSpectrum (𝓞 K),
    [(v.adicCompletion K)ˣ, (Submonoid.ofClass (v.adicCompletionIntegers K)).units]

/-- `I_f` is a group under componentwise multiplication.
Original citation: Milne (2020), Class Field Theory.
See more: Kedlaya, Notes on class field theory, Definition 6.2.1; Conrad, History of class field
theory, Definition 8.1.
Catalogue: nt-con-the-finite-id-le-group-i-f. -/
instance : CommGroup (FiniteIdeleGroup K) := by delta FiniteIdeleGroup; infer_instance

/-- The restricted-product topology on `I_f`: `∏_v U_v` with its product topology is open.
Original citation: Milne (2020), Class Field Theory.
See more: Kedlaya, Notes on class field theory, Definition 6.2.1; Conrad, History of class field
theory, Definition 8.1.
Catalogue: nt-con-the-finite-id-le-group-i-f. -/
instance : TopologicalSpace (FiniteIdeleGroup K) := by delta FiniteIdeleGroup; infer_instance

/-- The idèle group `I_K = ⋃_S I_S`, the restricted product of the `K_v^×` over all places with
respect to the `U_v`, written as `(∏_{w | ∞} K_w^×) × I_f`.
Original citation: Milne (2020), Class Field Theory, p. 170.
See more: Sharifi, Algebraic Number Theory, Definition 13.3.1; proof of Lemma 13.3.8 (basic opens);
Sutherland, 18.785 Number theory I, Lecture 26 (Fall 2021), Definition 26.2; Poonen, A brief summary
of the statements of class field theory, 2.3.
Catalogue: nt-con-restricted-product-topology-on-the-idele-group. -/
def IdeleGroup : Type _ := (Π w : InfinitePlace K, (w.Completion)ˣ) × FiniteIdeleGroup K

/-- `I_K` is a group under componentwise multiplication.
Original citation: Milne (2020), Class Field Theory, p. 170.
See more: Sharifi, Algebraic Number Theory, Definition 13.3.1; proof of Lemma 13.3.8 (basic opens);
Sutherland, 18.785 Number theory I, Lecture 26 (Fall 2021), Definition 26.2; Poonen, A brief summary
of the statements of class field theory, 2.3.
Catalogue: nt-con-restricted-product-topology-on-the-idele-group. -/
instance : CommGroup (IdeleGroup K) := by delta IdeleGroup; infer_instance

/-- The restricted-product topology on `I_K` (product topology at the infinite places).
Original citation: Milne (2020), Class Field Theory, p. 170.
See more: Sharifi, Algebraic Number Theory, Definition 13.3.1; proof of Lemma 13.3.8 (basic opens);
Sutherland, 18.785 Number theory I, Lecture 26 (Fall 2021), Definition 26.2; Poonen, A brief summary
of the statements of class field theory, 2.3.
Catalogue: nt-con-restricted-product-topology-on-the-idele-group. -/
instance : TopologicalSpace (IdeleGroup K) := by delta IdeleGroup; infer_instance

namespace IdeleGroup

/-- The diagonal embedding `K^× → I_K`, `a ↦ (a, a, …)`.
Original citation: Milne (2020), Class Field Theory.
See more: Sharifi, Algebraic Number Theory, Definitions 13.3.5 and 13.3.10; Kedlaya, Notes on class
field theory, Definition 6.2.4.
Catalogue: nt-con-content-idele-norm-map. -/
def principal : Kˣ →* IdeleGroup K :=
  (MonoidHom.pi fun w => Units.map (algebraMap K w.Completion)).prod
    ((RestrictedProduct.unitsEquiv _).toMonoidHom.comp (FiniteAdeleRing.unitEmbedding (𝓞 K) K))

/-- The neighbourhood `U(S, ε) = {a : |a_v - 1|_v < ε for v ∈ S, |a_v|_v = 1 for v ∉ S}` of `1`,
for `S ⊇ S_∞` (every infinite place lies in `S`).
Original citation: Milne (2020), Class Field Theory, p. 170.
See more: Sharifi, Algebraic Number Theory, Definition 10.1.1; Sutherland, 18.785 Number theory I,
Lecture 26 (Fall 2021), Definition 26.2.
Catalogue: nt-con-restricted-product-topology-on-the-idele-group. -/
def basicNhd (S : Finset (HeightOneSpectrum (𝓞 K))) (ε : ℝ) : Set (IdeleGroup K) :=
  {a | (∀ w, ‖(a.1 w : w.Completion) - 1‖ ^ w.mult < ε) ∧
    (∀ v ∈ S, ‖(a.2.1 v : v.adicCompletion K) - 1‖ < ε) ∧
    ∀ v ∉ S, ‖(a.2.1 v : v.adicCompletion K)‖ = 1}

/-- `I_S = ∏_{v ∈ S} K_v^× × ∏_{v ∉ S} U_v` for `S ⊇ S_∞`: the idèles with `a_v ∈ U_v` at every
finite `v ∉ S`.
Original citation: Milne (2020), Class Field Theory, p. 170.
See more: Sharifi, Algebraic Number Theory, Definition 13.3.1; proof of Lemma 13.3.8 (basic opens);
Sutherland, 18.785 Number theory I, Lecture 26 (Fall 2021), Definition 26.2; Poonen, A brief summary
of the statements of class field theory, 2.3.
Catalogue: nt-con-i-s-the-id-les-supported-on-a-finite-set-s. -/
def supportedOn (S : Finset (HeightOneSpectrum (𝓞 K))) : Subgroup (IdeleGroup K) where
  carrier := {a | ∀ v ∉ S, a.2.1 v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units}
  one_mem' _ _ := one_mem _
  mul_mem' ha hb v hv := mul_mem (ha v hv) (hb v hv)
  inv_mem' ha v hv := inv_mem (ha v hv)

/-- The content `c(a) = ∏_v |a_v|_v ∈ ℝ_{>0}` (normalised: `‖a_w‖^{mult w}` at infinite `w`,
`‖a_v‖ = N(p_v)^{-ord_v a_v}` at finite `v`, almost all equal to `1`).
Original citation: Milne (2020), Class Field Theory.
See more: Sharifi, Algebraic Number Theory, Definitions 13.3.5 and 13.3.10; Kedlaya, Notes on class
field theory, Definition 6.2.4.
Catalogue: nt-con-content-idele-norm-map. -/
def content : IdeleGroup K →* {x : ℝ // 0 < x} :=
  have hf (x : FiniteIdeleGroup K) :
      Function.HasFiniteMulSupport fun v => ‖(x.1 v : v.adicCompletion K)‖ :=
    (Filter.eventually_cofinite.1 x.2).subset fun v hv h => Function.mem_mulSupport.1 hv <| by
      rw [FinitePlace.norm_def, adicCompletionIntegers.mem_units_iff_valued_eq_one.1 h, map_one,
        NNReal.coe_one]
  { toFun a := ⟨(∏ w, ‖(a.1 w : w.Completion)‖ ^ w.mult) * ∏ᶠ v, ‖(a.2.1 v : v.adicCompletion K)‖,
      mul_pos (Finset.prod_pos fun w _ => pow_pos (norm_pos_iff.2 (a.1 w).ne_zero) _)
        (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos)
          fun v => norm_pos_iff.2 (a.2.1 v).ne_zero)⟩
    map_one' := Subtype.ext <| by
      show (∏ w : InfinitePlace K, ‖((1 : (w.Completion)ˣ) : w.Completion)‖ ^ w.mult) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖((1 : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ = 1
      simp only [Units.val_one, norm_one, one_pow, Finset.prod_const_one, finprod_one, mul_one]
    map_mul' a b := Subtype.ext <| by
      show (∏ w : InfinitePlace K,
            ‖((a.1 w * b.1 w : (w.Completion)ˣ) : w.Completion)‖ ^ w.mult) *
          ∏ᶠ v : HeightOneSpectrum (𝓞 K),
            ‖((a.2.1 v * b.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ =
        (∏ w, ‖(a.1 w : w.Completion)‖ ^ w.mult) * (∏ᶠ v, ‖(a.2.1 v : v.adicCompletion K)‖) *
          ((∏ w, ‖(b.1 w : w.Completion)‖ ^ w.mult) * ∏ᶠ v, ‖(b.2.1 v : v.adicCompletion K)‖)
      simp only [Units.val_mul, norm_mul, mul_pow, Finset.prod_mul_distrib]
      rw [finprod_mul_distrib (hf a.2) (hf b.2)]
      ring }

/-- The norm-one idèles `I^1 = ker c = {a ∈ I_K : c(a) = 1}`.
Original citation: Milne (2020), Class Field Theory.
See more: Sharifi, Algebraic Number Theory, Definitions 13.3.5 and 13.3.10; Kedlaya, Notes on class
field theory, Definition 6.2.4.
Catalogue: nt-con-content-idele-norm-map. -/
def normOne : Subgroup (IdeleGroup K) := (content K).ker

end IdeleGroup

end NumberField
