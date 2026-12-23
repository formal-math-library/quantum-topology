import Canon.Lemmas.ComplementaryLemmas.FormalGroupPoints.TanhLaw
import Canon.NumberTheory.LocalField.LubinTate
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Topology.Algebra.Valued.NormedValued

open scoped NNReal

namespace LubinTateModule

variable {A : Type*} [CommRing A] {ϖ : A}

/-- Over a DVR with uniformizer `ϖ`, `[ϖ]_{F_e}` lifts the Frobenius `X^q` modulo `𝔪`: `ϖ` is
the uniformizing element `π(F_e)` of (25.3.1). -/
theorem isFrobeniusLift [IsDomain A] [IsDiscreteValuationRing A] (hϖ : Irreducible ϖ)
    (M : LubinTateModule A ϖ) : M.toFormalAModule.IsFrobeniusLift ϖ := by
  intro n
  rw [hϖ.maximalIdeal_eq]
  exact M.smul_mem_lubinTateSeries.2.2 n

/-- For `ϖ` not a unit, `[ϖ]_{F_e}` is never the additive `ϖX`: `F_e` has height `1`, not `∞`. -/
theorem smul_ne_C_mul_X (M : LubinTateModule A ϖ) (hϖ : ¬ IsUnit ϖ) :
    M.smul ϖ ≠ PowerSeries.C ϖ * PowerSeries.X := by
  intro h
  have hm := M.smul_mem_lubinTateSeries.2.2 (Nat.card (A ⧸ Ideal.span {ϖ}))
  rw [h, Ideal.mem_span_singleton, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow_self] at hm
  refine hϖ (isUnit_of_dvd_one ?_)
  split_ifs at hm
  all_goals simpa using hm

end LubinTateModule

namespace FormalAModule

variable {A : Type*} [CommRing A] (M : FormalAModule A A) (L : Type*) [Field L] [Valued L ℝ≥0]
  [Algebra A (Valued.integer L)]

/-- `[1]_e` acts as the identity on `M_e(L)`. -/
theorem evalSMul_one (x : Valued.integer L) : M.evalSMul L 1 x = x := by
  rw [evalSMul, M.smul_one, PowerSeries.map_X, PowerSeries.eval₂_X]

/-- When `[a]_F(X)` is a polynomial `p`, `a · x` is the value `p(x)`, not the ring product. -/
theorem evalSMul_coe (a : A) (p : Polynomial A) (h : M.smul a = p) (x : Valued.integer L) :
    M.evalSMul L a x = p.eval₂ (algebraMap A (Valued.integer L)) x := by
  rw [evalSMul, h, ← Polynomial.polynomial_map_coe, PowerSeries.eval₂_coe, Polynomial.eval₂_map,
    RingHom.id_comp]

/-- `Λ_{e,0} = {0}`. -/
theorem piPowerTorsion_zero (ϖ : A) : M.piPowerTorsion L ϖ 0 = {0} := by
  ext x
  simp only [piPowerTorsion, Set.mem_ofPred_eq, pow_zero, evalSMul_one, Set.mem_singleton_iff]
  exact ⟨fun h ↦ FormalGroup.IdealPoint.ext h, fun h ↦ h ▸ rfl⟩

/-- `0 ∈ Λ_e`. -/
theorem zero_mem_piTorsion (ϖ : A) : 0 ∈ M.piTorsion L ϖ :=
  Set.mem_iUnion.2 ⟨0, by rw [piPowerTorsion_zero]; rfl⟩

/-- Every element `(x_m)` of `T_e(F)` has `x_0 = 0`. -/
theorem piTateModule_zero (ϖ : A) (x : ℕ → M.law.toFormalGroup.Points L)
    (hx : x ∈ M.piTateModule L ϖ) : x 0 = 0 := by
  have h := hx.1 0
  rwa [piPowerTorsion_zero] at h

variable (K : Type*) [Field K] [Algebra K L]

/-- `L_{e,0} = K`. -/
theorem adjoinPiPowerTorsion_zero (ϖ : A) : M.adjoinPiPowerTorsion L K ϖ 0 = ⊥ := by
  rw [adjoinPiPowerTorsion, piPowerTorsion_zero, Set.image_singleton,
    IntermediateField.adjoin_simple_eq_bot_iff]
  exact zero_mem _

/-- `L_e = ⋃ₘ L_{e,m}`. -/
theorem adjoinPiTorsion_eq_iSup (ϖ : A) :
    M.adjoinPiTorsion L K ϖ = ⨆ m, M.adjoinPiPowerTorsion L K ϖ m := by
  rw [adjoinPiTorsion, piTorsion, Set.image_iUnion, IntermediateField.adjoin_iUnion]
  rfl

namespace LubinTateReciprocity

variable {M L K} [Algebra A K] {ϖ : A} {Knr : IntermediateField K L} {hϖ : algebraMap A K ϖ ≠ 0}

/-- `s_e(u⁻¹)` acts on `Λ_e` by `[u]_e`: the source's `u ↦ r(u⁻¹)`. -/
theorem map_inv_unit_torsion (s : M.LubinTateReciprocity L K ϖ Knr hϖ) (u : Aˣ)
    (z : ↥(M.adjoinPiTorsion L K ϖ ⊔ Knr)) (x : M.law.toFormalGroup.Points L)
    (hx : x ∈ M.piTorsion L ϖ) (hz : (z : L) = x.val) :
    (s.toMonoidHom (Units.map (algebraMap A K).toMonoidHom u⁻¹) z : L) =
      M.evalSMul L (u : A) x.val := by
  rw [s.unit_torsion u⁻¹ z x hx hz, inv_inv]

/-- `s_e(ϖ^n)` fixes `Λ_e` for every `n`. -/
theorem map_uniformizer_pow_torsion (s : M.LubinTateReciprocity L K ϖ Knr hϖ) (n : ℕ)
    (z : ↥(M.adjoinPiTorsion L K ϖ ⊔ Knr)) (x : M.law.toFormalGroup.Points L)
    (hx : x ∈ M.piTorsion L ϖ) (hz : (z : L) = x.val) :
    s.toMonoidHom (Units.mk0 _ hϖ ^ n) z = z := by
  have h1 : s.toMonoidHom (Units.mk0 _ hϖ) z = z :=
    Subtype.ext ((s.uniformizer_torsion z x hx hz).trans hz.symm)
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, map_mul, AlgEquiv.mul_apply, h1, ih]

/-- The trivial homomorphism is not `s_e` when `K_nr` has an integral `y` with `y^q ≢ y`. -/
theorem toMonoidHom_ne_one (s : M.LubinTateReciprocity L K ϖ Knr hϖ)
    (z : ↥(M.adjoinPiTorsion L K ϖ ⊔ Knr)) (hz : (z : L) ∈ Knr) (hv : Valued.v (z : L) ≤ 1)
    (hq : ¬ Valued.v ((z : L) - (z : L) ^ Nat.card (A ⧸ Ideal.span {ϖ})) < 1) :
    s.toMonoidHom ≠ 1 := by
  intro h
  have hf := s.frobenius z hz hv
  rw [h] at hf
  exact hq (by simpa using hf)

end LubinTateReciprocity

end FormalAModule

namespace FormalGroup

open ComplementaryLemmas.FormalGroup

variable {K L : Type*} [Field K] [Valued K ℝ≥0] [CompleteSpace K] [Field L] [Valued L ℝ≥0]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [(Valued.v (R := K) (Γ₀ := ℝ≥0)).IsNontrivial]
  [(Valued.v (R := K) (Γ₀ := ℝ≥0)).HasExtension (Valued.v (R := L) (Γ₀ := ℝ≥0))]

/-- The norm is the only point with values in `K` whose image in `L` is the sum of the conjugates:
the chosen point does not depend on the choice. -/
theorem galoisNorm_eq_iff (F : FormalGroup (Valued.integer K)) (x : F.Points L) (y : F.Points K) :
    F.galoisNorm x = y ↔ algebraMap K L y.val = (galoisConjSum F x).val := by
  have h := (exists_eq_galoisConjSum F x).choose_spec
  refine ⟨fun e ↦ e ▸ h, fun e ↦ ?_⟩
  exact IdealPoint.ext (Subtype.ext ((algebraMap K L).injective (h.trans e.symm)))

lemma algebraMap_galoisNorm (F : FormalGroup (Valued.integer K)) (x : F.Points L) :
    algebraMap K L (F.galoisNorm x).val = conjSum F (K := K) v_algEquiv_apply x.val := by
  rw [← galoisConjSum_val, ← galoisNorm_eq_iff]

/-- For `𝔾ₘ(X, Y) = X + Y + XY`, `F-Norm_{L/K}(x) = N_{L/K}(1 + x) - 1`. -/
theorem galoisNorm_multiplicative (x : (𝔾ₘ (R := Valued.integer K)).Points L) :
    ((𝔾ₘ.galoisNorm x).val : K) = Algebra.norm K (1 + (x.val : L)) - 1 := by
  refine (algebraMap K L).injective ?_
  have := completeSpace_of_hasExtension K L
  rw [algebraMap_galoisNorm, conjSum_multiplicative, map_sub, map_one]

/-- Agreement: for `𝔾ₐ(X, Y) = X + Y`, `F-Norm_{L/K}` is the trace `Tr_{L/K}`. -/
theorem galoisNorm_additive (x : (𝔾ₐ (R := Valued.integer K)).Points L) :
    ((𝔾ₐ.galoisNorm x).val : K) = Algebra.trace K L x.val := by
  refine (algebraMap K L).injective ?_
  have key (y w : Valued.integer L) : (𝔾ₐ (R := Valued.integer K)).evalAdd y w = y + w := by
    have : ((𝔾ₐ (R := Valued.integer K)).map (algebraMap _ (Valued.integer L))).toPowerSeries =
        ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (Valued.integer L)) :
          MvPowerSeries (Fin 2) (Valued.integer L)) := by
      simp [MvPowerSeries.map_X]
    rw [evalAdd, this, MvPowerSeries.eval₂_coe]
    simp
  rw [algebraMap_galoisNorm, trace_eq_sum_automorphisms, conjSum, ← Finset.sum_map_toList]
  induction (Finset.univ : Finset Gal(L/K)).toList with
  | nil => simp
  | cons g l ih => rw [List.foldr_cons, List.map_cons, List.sum_cons, key, Subring.coe_add, ih]

omit [IsGalois K L] in
/-- The inclusion `F(K) ⊆ F(L)` respects addition. -/
lemma algebraMap_evalAdd (F : FormalGroup (Valued.integer K)) (x y : F.Points K) :
    algebraMap (Valued.integer K) (Valued.integer L) (F.evalAdd x.val y.val) =
      F.evalAdd (algebraMap (Valued.integer K) (Valued.integer L) x.val)
        (algebraMap (Valued.integer K) (Valued.integer L) y.val) := by
  have := completeSpace_of_hasExtension K L
  exact map_evalAdd F (Algebra.ofId _ _) (((continuous_algebraMap_of_hasExtension K L).comp
    continuous_subtype_val).subtype_mk _) (isTopologicallyNilpotent_of_mem x.mem)
    (isTopologicallyNilpotent_of_mem y.mem)

omit [IsGalois K L] in
/-- The automorphisms of `L/K` respect addition in `F(L)`. -/
lemma galoisConjPoint_evalAdd (F : FormalGroup (Valued.integer K)) (σ : Gal(L/K))
    {x y z : F.Points L} (h : z.val = F.evalAdd x.val y.val) :
    (galoisConjPoint F σ z).val =
      F.evalAdd (galoisConjPoint F σ x).val (galoisConjPoint F σ y).val := by
  have := completeSpace_of_hasExtension K L
  let φ : Valued.integer L →ₐ[Valued.integer K] Valued.integer L :=
    { toFun := fun a ↦ ⟨σ a, (v_algEquiv_apply σ _).trans_le a.2⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun a b ↦ Subtype.ext (map_mul σ (a : L) b)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun a b ↦ Subtype.ext (map_add σ (a : L) b)
      commutes' := fun a ↦ Subtype.ext (σ.commutes a) }
  have hφ : Continuous φ := ((continuous_of_hasExtension K L σ.toLinearMap).comp
    continuous_subtype_val).subtype_mk _
  exact (congrArg φ h).trans (map_evalAdd F φ hφ (isTopologicallyNilpotent_of_mem x.mem)
    (isTopologicallyNilpotent_of_mem y.mem))

/-- The norm is a homomorphism `F(L) → F(K)`. -/
theorem galoisNorm_evalAdd (F : FormalGroup (Valued.integer K)) {x y z : F.Points L}
    (h : z.val = F.evalAdd x.val y.val) :
    (F.galoisNorm z).val = F.evalAdd (F.galoisNorm x).val (F.galoisNorm y).val := by
  have := isComm_of_isDomain F
  have := completeSpace_of_hasExtension K L
  let _ := pointsAddCommGroup F L
  have hz (σ : Gal(L/K)) :
      galoisConjPoint F σ z = galoisConjPoint F σ x + galoisConjPoint F σ y :=
    IdealPoint.ext (galoisConjPoint_evalAdd F σ h)
  have hs : galoisConjSum F z = galoisConjSum F x + galoisConjSum F y := by
    rw [galoisConjSum, Finset.sum_congr rfl fun σ _ ↦ hz σ, Finset.sum_add_distrib]
    rfl
  have hN (w : F.Points L) : algebraMap (Valued.integer K) (Valued.integer L)
      (F.galoisNorm w).val = (galoisConjSum F w).val :=
    Subtype.ext ((galoisNorm_eq_iff F w _).1 rfl)
  refine Valuation.HasExtension.algebraMap_injective
    (vK := Valued.v (R := K) (Γ₀ := ℝ≥0)) (vA := Valued.v (R := L) (Γ₀ := ℝ≥0)) ?_
  exact (hN z).trans ((congrArg IdealPoint.val hs).trans
    ((congrArg₂ F.evalAdd (hN x) (hN y)).symm.trans (algebraMap_evalAdd F _ _).symm))

/-- For a point `x` with values in `K`, `F-Norm_{L/K}(x) = [n]_F(x)`, `n = [L : K]`. -/
theorem galoisNorm_of_algebraMap (F : FormalGroup (Valued.integer K)) (x : F.Points K)
    (y : F.Points L) (h : (y.val : L) = algebraMap K L x.val) :
    (F.galoisNorm y).val = F.nsmulEval x.val (Module.finrank K L) := by
  have := isComm_of_isDomain F
  have hxy : y.val = algebraMap (Valued.integer K) (Valued.integer L) x.val := Subtype.ext h
  have hn (n : ℕ) : F.nsmulEval x.val n ∈ Valued.maximalIdeal K ∧
      algebraMap (Valued.integer K) (Valued.integer L) (F.nsmulEval x.val n) =
        F.nsmulEval y.val n := by
    induction n with
    | zero => exact ⟨Ideal.zero_mem _, map_zero _⟩
    | succ n ih =>
      let p : F.Points K := ⟨F.nsmulEval x.val n, ih.1⟩
      refine ⟨evalAdd_mem F isClosed_maximalIdeal (isTopologicallyNilpotent_of_mem x.mem)
        (isTopologicallyNilpotent_of_mem p.mem) x.mem p.mem, ?_⟩
      rw [nsmulEval, nsmulEval, ← ih.2, hxy]
      exact algebraMap_evalAdd F x p
  have key (l : List Gal(L/K)) : l.foldr (fun σ z ↦
      F.evalAdd ⟨σ y.val, (v_algEquiv_apply σ _).trans_le y.val.2⟩ z) 0 =
        F.nsmulEval y.val l.length := by
    induction l with
    | nil => rfl
    | cons σ l ih =>
      rw [List.foldr_cons, ih, List.length_cons, nsmulEval]
      congr 1
      exact Subtype.ext ((congrArg σ h).trans ((σ.commutes _).trans h.symm))
  refine Subtype.ext ((algebraMap K L).injective ?_)
  rw [algebraMap_galoisNorm, conjSum, key, Finset.length_toList, Finset.card_univ,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, ← (hn _).2]
  rfl

/-- For every law, `F-Norm_{L/K}(x)` and `Tr_{L/K}(x)` differ by at most `|x|²`. -/
theorem v_galoisNorm_sub_trace_le (F : FormalGroup (Valued.integer K)) (x : F.Points L) :
    Valued.v (algebraMap K L ((F.galoisNorm x).val - Algebra.trace K L x.val)) ≤
      Valued.v (x.val : L) ^ 2 := by
  have := completeSpace_of_hasExtension K L
  rw [map_sub, algebraMap_galoisNorm]
  exact v_conjSum_sub_trace_le F v_algEquiv_apply x.mem

/-- For `F(X, Y) = (X + Y) / (1 + XY)`, which is no polynomial, and a quadratic extension `L/K`,
`F-Norm_{L/K}(x) = Tr_{L/K}(x) / (1 + N_{L/K}(x))`. -/
theorem galoisNorm_tanhLaw (h2 : Module.finrank K L = 2)
    (x : (tanhLaw (Valued.integer K)).Points L) :
    (1 + Algebra.norm K (x.val : L)) * ((tanhLaw (Valued.integer K)).galoisNorm x).val =
      Algebra.trace K L x.val := by
  classical
  have := isComm_of_isDomain (tanhLaw (Valued.integer K))
  have := completeSpace_of_hasExtension K L
  let _ := pointsAddCommGroup (tanhLaw (Valued.integer K)) L
  obtain ⟨σ, τ, hστ, hu⟩ := Finset.card_eq_two.1
    ((Nat.card_eq_fintype_card.symm.trans (IsGalois.card_aut_eq_finrank K L)).trans h2 :
      (Finset.univ : Finset Gal(L/K)).card = 2)
  refine (algebraMap K L).injective ?_
  have hs : galoisConjSum (tanhLaw (Valued.integer K)) x =
      galoisConjPoint _ σ x + galoisConjPoint _ τ x := by
    rw [galoisConjSum, hu, Finset.sum_pair hστ]
  have h := one_add_mul_evalAdd_tanhLaw (A := Valued.integer K)
    (isTopologicallyNilpotent_of_mem (galoisConjPoint _ σ x).mem)
    (isTopologicallyNilpotent_of_mem (galoisConjPoint _ τ x).mem)
  rw [map_mul, (galoisNorm_eq_iff _ x _).1 rfl, hs, map_add, map_one,
    Algebra.norm_eq_prod_automorphisms, trace_eq_sum_automorphisms, hu, Finset.prod_pair hστ,
    Finset.sum_pair hστ]
  exact congrArg Subtype.val h

end FormalGroup

namespace FormalAModule

section Additive

variable {B : Type*} [CommRing B]

/-- `(cX)(f) = c f` for a substitutable `f`. -/
lemma smul_X_subst (c : B) {σ : Type} {f : MvPowerSeries σ B} (hf : PowerSeries.HasSubst f) :
    (c • PowerSeries.X : PowerSeries B).subst f = c • f := by
  rw [PowerSeries.subst_smul hf, PowerSeries.subst_X hf]

/-- `cX` has no constant term. -/
lemma constantCoeff_smul_X (c : B) : (c • PowerSeries.X : PowerSeries B).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_X, smul_zero]

/-- `cX` is an endomorphism of `𝔾_a`. -/
lemma smul_X_map_add (c : B) : (c • PowerSeries.X : PowerSeries B).subst
    (FormalGroup.𝔾ₐ (R := B)).toPowerSeries = (FormalGroup.𝔾ₐ (R := B)).toPowerSeries.subst
      fun i ↦ (c • PowerSeries.X : PowerSeries B).subst
        (MvPowerSeries.X i : MvPowerSeries (Fin 2) B) := by
  have hs : MvPowerSeries.HasSubst
      fun i : Fin 2 ↦ c • (MvPowerSeries.X i : MvPowerSeries (Fin 2) B) :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ PowerSeries.HasSubst.smul_X c i
  have hf : (fun i ↦ (c • PowerSeries.X : PowerSeries B).subst
      (MvPowerSeries.X i : MvPowerSeries (Fin 2) B)) = fun i ↦ c • MvPowerSeries.X i :=
    funext fun i ↦ smul_X_subst c (PowerSeries.HasSubst.X i)
  rw [hf, smul_X_subst c (PowerSeries.HasSubst.of_constantCoeff_zero
      FormalGroup.𝔾ₐ.zero_constantCoeff), FormalGroup.𝔾ₐ_toPowerSeries,
    MvPowerSeries.subst_add hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs,
    _root_.smul_add]

variable (A : Type*) [CommRing A] [Algebra A B]

/-- The additive formal `A`-module `𝔾_a(X, Y) = X + Y`, `[a](X) = aX`, over `B`. -/
noncomputable def sanityAdditive : FormalAModule A B where
  law := { toFormalGroup := FormalGroup.𝔾ₐ }
  smul a := algebraMap A B a • PowerSeries.X
  constantCoeff_smul a := constantCoeff_smul_X _
  smul_map_add a := smul_X_map_add _
  smul_add a b := by
    have hs : MvPowerSeries.HasSubst ![algebraMap A B a • (PowerSeries.X : PowerSeries B),
        algebraMap A B b • PowerSeries.X] :=
      MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ by
        fin_cases i
        exacts [PowerSeries.HasSubst.smul_X' _, PowerSeries.HasSubst.smul_X' _]
    show _ = (FormalGroup.𝔾ₐ (R := B)).toPowerSeries.subst _
    rw [FormalGroup.𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_X hs,
      MvPowerSeries.subst_X hs, map_add, add_smul]
    rfl
  smul_mul a b := by
    rw [smul_X_subst _ (PowerSeries.HasSubst.smul_X' _), map_mul, mul_smul]
  smul_one := by rw [map_one, one_smul]
  coeff_one_smul a := by
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_one_X, smul_eq_mul, mul_one]

lemma sanityAdditive_smul (a : A) : (sanityAdditive A (B := B)).smul a =
    PowerSeries.C (algebraMap A B a) * PowerSeries.X :=
  PowerSeries.smul_eq_C_mul _ _

end Additive

/-- The additive formal `ℤ`-module over `ℤ`. -/
noncomputable abbrev additiveInt : FormalAModule ℤ ℤ := sanityAdditive ℤ

/-- `[a](x) = a x` for the additive formal `ℤ`-module. -/
theorem additiveInt_evalSMul (L : Type*) [Field L] [Valued L ℝ≥0] (a : ℤ)
    (x : Valued.integer L) : additiveInt.evalSMul L a x = (a : Valued.integer L) * x := by
  have h : additiveInt.smul a = ((Polynomial.C a * Polynomial.X : Polynomial ℤ) :
      PowerSeries ℤ) := by
    rw [sanityAdditive_smul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    rfl
  rw [evalSMul_coe _ L a _ h, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
  rfl

namespace LubinTateReciprocity

attribute [local instance] NormedField.toValued

/-- Degenerate witness: `A = ℤ`, `ϖ = 1` (a unit, so `q = 1` and `Λ_e = {0}`), `K = L = ℚ_2`,
`K_nr = K`, `s_e = 1`, for the additive formal `ℤ`-module. -/
noncomputable def degenerate :
    additiveInt.LubinTateReciprocity ℚ_[2] ℚ_[2] (1 : ℤ) ⊥ (by simp) where
  toMonoidHom := 1
  frobenius z _ _ := by
    simp
  uniformizer_torsion z x _ hz := by simpa using hz
  unit_unramified u z _ := by simp
  unit_torsion u z x hx hz := by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
    have h0 : x.val = 0 := by
      simpa [piPowerTorsion, evalSMul_one] using hm
    simp [hz, h0, additiveInt_evalSMul]

end LubinTateReciprocity

end FormalAModule

namespace FormalAModule

section MultiplicativeInt

/-- `1 + X`, a unit of `ℤ⟦X⟧`. -/
noncomputable def onePlusX : (PowerSeries ℤ)ˣ where
  val := 1 + PowerSeries.X
  inv := PowerSeries.mk fun k ↦ (-1 : ℤ) ^ k
  val_inv := by
    ext n
    rw [mul_comm, mul_add, mul_one, map_add]
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, if_neg n.succ_ne_zero, pow_succ]
      ring
  inv_val := by
    ext n
    rw [mul_add, mul_one, map_add]
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, if_neg n.succ_ne_zero, pow_succ]
      ring

lemma coe_onePlusX : (onePlusX : PowerSeries ℤ) = 1 + PowerSeries.X := rfl

lemma constantCoeff_onePlusX_zpow (a : ℤ) :
    PowerSeries.constantCoeff ((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
  have h : Units.map (PowerSeries.constantCoeff (R := ℤ)).toMonoidHom onePlusX = 1 :=
    Units.ext (by simp [coe_onePlusX])
  rw [show PowerSeries.constantCoeff ((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
    ((Units.map (PowerSeries.constantCoeff (R := ℤ)).toMonoidHom (onePlusX ^ a) : ℤˣ) : ℤ) from rfl,
    map_zpow, h, one_zpow, Units.val_one]

/-- `((1 + X)^a - 1)(g) = (1 + g)^a - 1`, computed in the units. -/
lemma subst_onePlusX_zpow {τ : Type} {g : MvPowerSeries τ ℤ} (hg : PowerSeries.HasSubst g)
    (a : ℤ) : (((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1).subst g =
      (((Units.map (PowerSeries.substAlgHom hg).toMonoidHom onePlusX) ^ a :
        (MvPowerSeries τ ℤ)ˣ) : MvPowerSeries τ ℤ) - 1 := by
  rw [← PowerSeries.coe_substAlgHom hg, map_sub, map_one, ← map_zpow]
  rfl

lemma coe_map_onePlusX {τ : Type} {g : MvPowerSeries τ ℤ} (hg : PowerSeries.HasSubst g) :
    ((Units.map (PowerSeries.substAlgHom hg).toMonoidHom onePlusX : (MvPowerSeries τ ℤ)ˣ) :
      MvPowerSeries τ ℤ) = 1 + g := by
  show PowerSeries.substAlgHom hg (1 + PowerSeries.X) = 1 + g
  rw [map_add, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hg]

lemma constantCoeff_onePlusX_zpow_sub_one (a : ℤ) :
    PowerSeries.constantCoeff (((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1) = 0 := by
  rw [map_sub, constantCoeff_onePlusX_zpow, map_one, sub_self]

lemma hasSubst_onePlusX_zpow (a : ℤ) :
    PowerSeries.HasSubst (((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_onePlusX_zpow_sub_one a)

/-- `𝔾̂_m(f, g) = f + g + f g`. -/
lemma subst_𝔾ₘ_int {τ : Type} (f : Fin 2 → MvPowerSeries τ ℤ) (hf : MvPowerSeries.HasSubst f) :
    (FormalGroup.𝔾ₘ (R := ℤ)).toPowerSeries.subst f = f 0 + f 1 + f 0 * f 1 := by
  rw [FormalGroup.𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hf, MvPowerSeries.subst_add hf,
    MvPowerSeries.subst_mul hf, MvPowerSeries.subst_X hf, MvPowerSeries.subst_X hf]

lemma coeff_one_mul_onePlusX (P : PowerSeries ℤ) :
    PowerSeries.coeff 1 (P * (1 + PowerSeries.X)) = PowerSeries.coeff 1 P +
      PowerSeries.constantCoeff P := by
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma coeff_one_onePlusX_zpow (a : ℤ) :
    PowerSeries.coeff 1 ((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = a := by
  induction a using Int.induction_on with
  | zero => simp [PowerSeries.coeff_one]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, coe_onePlusX, coeff_one_mul_onePlusX, ih,
      constantCoeff_onePlusX_zpow]
  | pred n ih =>
    have h := coeff_one_mul_onePlusX ((onePlusX ^ (-(n : ℤ) - 1) : (PowerSeries ℤ)ˣ) :
      PowerSeries ℤ)
    rw [← coe_onePlusX, ← Units.val_mul, ← zpow_add_one, sub_add_cancel, ih,
      constantCoeff_onePlusX_zpow] at h
    linarith

/-- The formal `ℤ`-module `𝔾̂_m(X, Y) = X + Y + XY` over `ℤ`, `[a](X) = (1 + X)^a - 1`
(a polynomial for `a ≥ 0`, `[-1](X) = ∑_{n ≥ 1} (-X)^n`). -/
noncomputable def multiplicativeInt : FormalAModule ℤ ℤ where
  law := { toFormalGroup := FormalGroup.𝔾ₘ }
  smul a := ((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1
  constantCoeff_smul := constantCoeff_onePlusX_zpow_sub_one
  smul_map_add a := by
    have hF : PowerSeries.HasSubst (FormalGroup.𝔾ₘ (R := ℤ)).toPowerSeries :=
      PowerSeries.HasSubst.of_constantCoeff_zero (FormalGroup.𝔾ₘ (R := ℤ)).zero_constantCoeff
    have hs : MvPowerSeries.HasSubst fun i : Fin 2 ↦
        (((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1).subst
          (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
          (constantCoeff_onePlusX_zpow_sub_one a)
    show _ = (FormalGroup.𝔾ₘ (R := ℤ)).toPowerSeries.subst _
    rw [subst_𝔾ₘ_int _ hs, subst_onePlusX_zpow hF, subst_onePlusX_zpow (.X 0),
      subst_onePlusX_zpow (.X 1)]
    have hV : Units.map (PowerSeries.substAlgHom hF).toMonoidHom onePlusX =
        Units.map (PowerSeries.substAlgHom
          (PowerSeries.HasSubst.X (S := ℤ) (0 : Fin 2))).toMonoidHom
          onePlusX *
        Units.map (PowerSeries.substAlgHom
          (PowerSeries.HasSubst.X (S := ℤ) (1 : Fin 2))).toMonoidHom
          onePlusX := by
      ext1
      rw [Units.val_mul, coe_map_onePlusX, coe_map_onePlusX, coe_map_onePlusX,
        FormalGroup.𝔾ₘ_toPowerSeries]
      ring
    rw [hV, mul_zpow, Units.val_mul]
    ring
  smul_add a b := by
    have hs : MvPowerSeries.HasSubst
        ![((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1,
          ((onePlusX ^ b : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        exacts [constantCoeff_onePlusX_zpow_sub_one a, constantCoeff_onePlusX_zpow_sub_one b]
    show _ = (FormalGroup.𝔾ₘ (R := ℤ)).toPowerSeries.subst _
    rw [subst_𝔾ₘ_int _ hs, zpow_add, Units.val_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  smul_mul a b := by
    rw [subst_onePlusX_zpow (hasSubst_onePlusX_zpow b)]
    have hW : Units.map (PowerSeries.substAlgHom (hasSubst_onePlusX_zpow b)).toMonoidHom
        onePlusX = onePlusX ^ b := by
      ext1
      rw [coe_map_onePlusX, add_sub_cancel]
    rw [hW, ← zpow_mul, mul_comm]
  smul_one := by rw [zpow_one, coe_onePlusX, add_sub_cancel_left]
  coeff_one_smul a := by
    rw [map_sub, coeff_one_onePlusX_zpow, PowerSeries.coeff_one, if_neg one_ne_zero, sub_zero,
      Algebra.algebraMap_self_apply]

/-- `[n](X) = (1 + X)^n - 1` is a polynomial for `n ∈ ℕ`. -/
lemma multiplicativeInt_smul_natCast (n : ℕ) : multiplicativeInt.smul (n : ℤ) =
    (((1 + Polynomial.X) ^ n - 1 : Polynomial ℤ) : PowerSeries ℤ) := by
  show ((onePlusX ^ (n : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1 = _
  rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_onePlusX]
  simp

/-- The coefficients of `[-1](X) = (1 + X)^{-1} - 1 = ∑_{n ≥ 1} (-1)^n X^n`. -/
lemma coeff_multiplicativeInt_smul_neg_one (k : ℕ) :
    PowerSeries.coeff k (multiplicativeInt.smul (-1)) = (-1) ^ k - if k = 0 then 1 else 0 := by
  have hinv : ((onePlusX ^ (-1 : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      PowerSeries.mk fun k ↦ (-1 : ℤ) ^ k := by
    rw [zpow_neg_one]
    rfl
  show PowerSeries.coeff k (((onePlusX ^ (-1 : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1) = _
  rw [hinv, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]

section Eval

open Filter Topology MvPowerSeries.WithPiTopology

variable {L : Type*} [Field L] [Valued L ℝ≥0]

/-- A power series over `𝒪[L]` evaluated at `x` with `v(x) < 1` (Mathlib's `eval₂`, a
limit off the polynomials) is `y` once its truncations satisfy `v(f_{≤N}(x) - y) ≤ v(x)^{N+1}`. -/
lemma eval₂_id_eq_of_trunc (f : PowerSeries (Valued.integer L)) (x y : Valued.integer L)
    (hx : Valued.v (x : L) < 1)
    (h : ∀ N : ℕ, Valued.v ((((PowerSeries.trunc (N + 1) f).eval x : Valued.integer L) : L) -
      y) ≤ Valued.v (x : L) ^ (N + 1)) :
    PowerSeries.eval₂ (RingHom.id _) x f = y := by
  classical
  have T : Tendsto (MvPolynomial.eval₂ (RingHom.id (Valued.integer L)) fun _ : Unit ↦ x)
      (comap MvPolynomial.toMvPowerSeries (𝓝 (f : MvPowerSeries Unit (Valued.integer L))))
      (𝓝 y) := by
    rw [Topology.IsInducing.subtypeVal.nhds_eq_comap, tendsto_comap_iff]
    intro s hs
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 hs
    set ε : ℝ≥0 := MonoidWithZeroHom.ValueGroup₀.embedding γ.1 with hε_def
    have hball (c : L) : {w : L | Valued.v (w - c) < ε} ∈ 𝓝 c :=
      Valued.mem_nhds.2 ⟨γ, fun w hw ↦ (Valuation.restrict_lt_iff_lt_embedding _).1 hw⟩
    have hε : 0 < ε := by
      refine pos_iff_ne_zero.2 fun h0 ↦ γ.ne_zero ?_
      exact MonoidWithZeroHom.ValueGroup₀.embedding_injective (by rw [← hε_def, h0, map_zero])
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hx
    have hN : Valued.v (x : L) ^ (n + 1) < ε :=
      (pow_le_pow_of_le_one zero_le hx.le n.le_succ).trans_lt hn
    have hev : ∀ᶠ g in 𝓝 (f : MvPowerSeries Unit (Valued.integer L)), ∀ k ∈ Finset.range (n + 1),
        Valued.v (((MvPowerSeries.coeff (Finsupp.single () k) g : Valued.integer L) : L) -
          ((PowerSeries.coeff k f : Valued.integer L) : L)) < ε := by
      rw [Filter.eventually_all_finset]
      intro k _
      exact ((continuous_subtype_val.comp (continuous_coeff (Valued.integer L)
        (Finsupp.single () k))).tendsto _).eventually_mem (hball _)
    rw [Filter.mem_map]
    filter_upwards [hev.comap MvPolynomial.toMvPowerSeries] with p hp
    refine hγ ((Valuation.restrict_lt_iff_lt_embedding _).2 ?_)
    have hp' (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
        Valued.v (((p.coeff (Finsupp.single () k) : Valued.integer L) : L) -
          ((PowerSeries.coeff k f : Valued.integer L) : L)) < ε := by
      simpa [MvPolynomial.coeff_coe] using hp k hk
    have hv1 (c : Valued.integer L) : Valued.v (c : L) ≤ 1 := c.2
    have hxk (k : ℕ) : Valued.v (x : L) ^ k ≤ 1 := pow_le_one₀ zero_le hx.le
    rw [← hε_def, Function.comp_apply, MvPolynomial.eval₂_eq',
      ← Finset.sum_filter_add_sum_filter_not p.support
      (fun d ↦ d () ≤ n)]
    simp only [RingHom.id_apply, Finset.univ_unique, Finset.prod_singleton]
    have hLow : ∑ d ∈ p.support.filter (fun d ↦ d () ≤ n), p.coeff d * x ^ d PUnit.unit =
        ∑ k ∈ Finset.range (n + 1), p.coeff (Finsupp.single () k) * x ^ k := by
      have := Finset.sum_map (Finset.range (n + 1)) ⟨Finsupp.single (), Finsupp.single_injective ()⟩
        (fun d ↦ p.coeff d * x ^ d PUnit.unit)
      simp only [Function.Embedding.coeFn_mk, Finsupp.single_eq_same] at this
      rw [← this]
      apply Finset.sum_subset
      · intro d hd
        simp only [Finset.mem_filter, MvPolynomial.mem_support_iff] at hd
        refine Finset.mem_map.2 ⟨d (), Finset.mem_range.2 (Nat.lt_succ_of_le hd.2), ?_⟩
        ext
        simp
      · intro d hd hnot
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hd
        have hk' : (Finsupp.single () k : Unit →₀ ℕ) () ≤ n := by
          simpa using Nat.le_of_lt_succ (Finset.mem_range.1 hk)
        have : p.coeff (Finsupp.single () k) = 0 := by
          by_contra hc
          exact hnot (Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 hc, hk'⟩)
        simp [this]
    have ht : (((PowerSeries.trunc (n + 1) f).eval x : Valued.integer L) : L) =
        ∑ k ∈ Finset.range (n + 1),
          ((PowerSeries.coeff k f : Valued.integer L) : L) * (x : L) ^ k := by
      rw [Polynomial.eval_eq_sum_range' (PowerSeries.natDegree_trunc_lt f n)]
      push_cast
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.1 hk)]
    rw [hLow]
    have hsplit : ((∑ k ∈ Finset.range (n + 1), p.coeff (Finsupp.single () k) * x ^ k +
        ∑ d ∈ p.support.filter (fun d ↦ ¬ d () ≤ n), p.coeff d * x ^ d PUnit.unit :
          Valued.integer L) : L) - y =
        (∑ k ∈ Finset.range (n + 1), (((p.coeff (Finsupp.single () k) : Valued.integer L) : L) -
          ((PowerSeries.coeff k f : Valued.integer L) : L)) * (x : L) ^ k +
        ∑ d ∈ p.support.filter (fun d ↦ ¬ d () ≤ n), ((p.coeff d : Valued.integer L) : L) *
          (x : L) ^ d PUnit.unit) +
        ((((PowerSeries.trunc (n + 1) f).eval x : Valued.integer L) : L) - y) := by
      rw [ht]
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ((h n).trans_lt hN)
    · refine Valuation.map_sum_lt _ hε.ne' fun k hk ↦ ?_
      rw [Valuation.map_mul, map_pow]
      exact (mul_le_of_le_one_right zero_le (hxk k)).trans_lt (hp' k hk)
    · refine Valuation.map_sum_lt _ hε.ne' fun d hd ↦ ?_
      rw [Valuation.map_mul, map_pow]
      have hd' : n + 1 ≤ d PUnit.unit := by
        exact Nat.succ_le_of_lt (not_le.1 (Finset.mem_filter.1 hd).2)
      refine (mul_le_of_le_one_left zero_le (hv1 _)).trans_lt ?_
      exact (pow_le_pow_of_le_one zero_le hx.le hd').trans_lt hN
  unfold PowerSeries.eval₂ MvPowerSeries.eval₂
  split_ifs with H
  · refine tendsto_nhds_unique (tendsto_pure_nhds _ _) (T.mono_left ?_)
    intro s ⟨t, ht, hts⟩
    refine hts ?_
    show ((H.choose : MvPolynomial Unit _) : MvPowerSeries Unit _) ∈ t
    rw [H.choose_spec]
    exact mem_of_mem_nhds ht
  · exact MvPolynomial.toMvPowerSeries_isDenseInducing.extend_eq_of_tendsto T

/-- `[-1](x) = (1 + x)^{-1} - 1` for `v(x) < 1`: the value of the series `∑_{n ≥ 1} (-x)^n`. -/
lemma multiplicativeInt_evalSMul_neg_one (x y : Valued.integer L) (hx : Valued.v (x : L) < 1)
    (hy : (1 + y) * (1 + x) = 1) : multiplicativeInt.evalSMul L (-1) x = y := by
  refine eval₂_id_eq_of_trunc _ x y hx fun N ↦ ?_
  have ht : (((PowerSeries.trunc (N + 1) (PowerSeries.map (algebraMap ℤ (Valued.integer L))
      (multiplicativeInt.smul (-1)))).eval x : Valued.integer L) : L) =
      ∑ k ∈ Finset.range (N + 1), (-(x : L)) ^ k - 1 := by
    rw [Polynomial.eval_eq_sum_range' (PowerSeries.natDegree_trunc_lt _ N)]
    push_cast
    have hterm (k : ℕ) (hk : k ∈ Finset.range (N + 1)) :
        (((PowerSeries.trunc (N + 1) (PowerSeries.map (algebraMap ℤ (Valued.integer L))
          (multiplicativeInt.smul (-1)))).coeff k : Valued.integer L) : L) * (x : L) ^ k =
        (-(x : L)) ^ k - if k = 0 then 1 else 0 := by
      rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.1 hk), PowerSeries.coeff_map,
        coeff_multiplicativeInt_smul_neg_one, neg_pow (x : L)]
      split_ifs with h0
      · subst h0; simp
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' (Finset.range (N + 1)) 0 (fun _ ↦ (1 : L)),
      if_pos (Finset.mem_range.2 N.succ_pos)]
  have hx1 : Valued.v (1 + (x : L)) = 1 := Valuation.map_one_add_of_lt _ hx
  have key : (∑ k ∈ Finset.range (N + 1), (-(x : L)) ^ k - 1 - y) * (1 + x) =
      -(-(x : L)) ^ (N + 1) := by
    have hg := geom_sum_mul (-(x : L)) (N + 1)
    have hy' : (1 + (y : L)) * (1 + x) = 1 := by exact_mod_cast congrArg Subtype.val hy
    linear_combination (-1 : L) * hg - hy'
  rw [ht]
  have := congrArg Valued.v key
  rw [Valuation.map_mul, hx1, mul_one, Valuation.map_neg, map_pow, Valuation.map_neg] at this
  exact this.le

end Eval

/-- `x ∈ 𝓂[L]` iff `v(x) < 1`. -/
lemma mem_maximalIdeal_iff_v_lt {L : Type*} [Field L] [Valued L ℝ≥0] (x : Valued.integer L) :
    x ∈ Valued.maximalIdeal L ↔ Valued.v (x : L) < 1 :=
  (IsLocalRing.mem_maximalIdeal x).trans
    (mem_nonunits_iff.trans Valuation.Integer.not_isUnit_iff_valuation_lt_one)

/-- The point of `M_e(L)` given by `x ∈ L` with `v(x) < 1`. -/
def mkPoint {L : Type*} [Field L] [Valued L ℝ≥0] (x : L) (hx : Valued.v x < 1) :
    multiplicativeInt.law.toFormalGroup.Points L :=
  ⟨⟨x, hx.le⟩, (mem_maximalIdeal_iff_v_lt _).2 hx⟩

/-- `[n](x) = (1 + x)^n - 1` for `n ∈ ℕ`. -/
lemma multiplicativeInt_evalSMul_natCast (L : Type*) [Field L] [Valued L ℝ≥0]
    (x : Valued.integer L) (n : ℕ) : multiplicativeInt.evalSMul L (n : ℤ) x = (1 + x) ^ n - 1 := by
  rw [evalSMul_coe _ L _ _ (multiplicativeInt_smul_natCast n), Polynomial.eval₂_sub,
    Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]

/-- `Λ_{e,m}` of `𝔾̂_m` for `ϖ = 2`: the `x` with `(1 + x)^{2^m} = 1`. -/
lemma multiplicativeInt_mem_piPowerTorsion_iff (L : Type*) [Field L] [Valued L ℝ≥0]
    (x : multiplicativeInt.law.toFormalGroup.Points L) (m : ℕ) :
    x ∈ multiplicativeInt.piPowerTorsion L (2 : ℤ) m ↔ (1 + x.val) ^ 2 ^ m = 1 := by
  simp only [piPowerTorsion, Set.mem_ofPred_eq]
  rw [show (2 : ℤ) ^ m = ((2 ^ m : ℕ) : ℤ) by push_cast; rfl,
    multiplicativeInt_evalSMul_natCast, sub_eq_zero]

end MultiplicativeInt

section Gaussian

/-- `‖1 + s²‖ ≥ 1/2` for `s ∈ ℤ₂` (`1 + s² ≢ 0 mod 4`). -/
lemma inv_two_le_norm_one_add_sq (s : ℤ_[2]) : (2 : ℝ)⁻¹ ≤ ‖1 + s ^ 2‖ := by
  have h : PadicInt.toZModPow 2 (1 + s ^ 2) ≠ 0 := by
    rw [map_add, map_one, map_pow]
    generalize PadicInt.toZModPow 2 s = x
    revert x; decide
  have h2 : ¬ ‖1 + s ^ 2‖ ≤ ((2 : ℕ) : ℝ) ^ (-(2 : ℕ) : ℤ) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact h
  rw [PadicInt.norm_le_pow_iff_norm_lt_pow_add_one] at h2
  norm_num at h2
  simpa [one_div] using h2

/-- `max(|a|, |b|)² ≤ 2 |a² + b²|` in `ℚ₂`. -/
lemma max_sq_le_two_mul_norm (a b : ℚ_[2]) : max ‖a‖ ‖b‖ ^ 2 ≤ 2 * ‖a ^ 2 + b ^ 2‖ := by
  wlog hab : ‖b‖ ≤ ‖a‖ generalizing a b
  · rw [add_comm, max_comm]; exact this b a (le_of_not_ge hab)
  rw [max_eq_left hab]
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  have hs : ‖b / a‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ hab (norm_nonneg _)
  have h1 : (2 : ℝ)⁻¹ ≤ ‖1 + (b / a) ^ 2‖ := by
    have := inv_two_le_norm_one_add_sq ⟨b / a, hs⟩
    rwa [PadicInt.norm_def] at this
  have : a ^ 2 + b ^ 2 = a ^ 2 * (1 + (b / a) ^ 2) := by field_simp
  rw [this, norm_mul, norm_pow]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖a‖)]

lemma not_sq_eq_neg_one_two (r : ℚ_[2]) : r ^ 2 ≠ -1 := by
  intro h
  have h1 := max_sq_le_two_mul_norm r 1
  rw [one_pow, h, neg_add_cancel, norm_zero, mul_zero] at h1
  have : (1 : ℝ) ≤ max ‖r‖ ‖(1 : ℚ_[2])‖ := by rw [norm_one]; exact le_max_right _ _
  nlinarith

instance : Fact (∀ r : ℚ_[2], r ^ 2 ≠ -1 + 0 * r) :=
  ⟨fun r ↦ by simpa using not_sq_eq_neg_one_two r⟩

/-- `|a² + b²|₂ ≤ 1` forces `|a|₂ ≤ 1`. -/
lemma norm_le_one_of_norm_sq_add_sq (a b : ℚ_[2]) (h : ‖a ^ 2 + b ^ 2‖ ≤ 1) : ‖a‖ ≤ 1 := by
  have h1 := max_sq_le_two_mul_norm a b
  have h2 : ‖a‖ ^ 2 ≤ max ‖a‖ ‖b‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have h3 : ‖a‖ < ((2 : ℕ) : ℝ) ^ ((0 : ℤ) + 1) := by norm_num; nlinarith [norm_nonneg a]
  simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one a 0).2 h3

lemma norm_sq_ne_two (a : ℚ_[2]) : ‖a‖ ^ 2 ≠ 2 := by
  intro h
  rcases lt_or_ge ‖a‖ 2 with h1 | h1
  · have h3 : ‖a‖ < ((2 : ℕ) : ℝ) ^ ((0 : ℤ) + 1) := by norm_num; exact h1
    have : ‖a‖ ≤ 1 := by simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one a 0).2 h3
    nlinarith [norm_nonneg a]
  · nlinarith

lemma norm_two_padic : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)

/-- `ℚ₂(i)`, `i² = -1`, the ramified quadratic extension of `ℚ₂`. -/
abbrev Q2i : Type := QuadraticAlgebra ℚ_[2] (-1) 0

lemma Q2i.norm_eq (z : Q2i) : QuadraticAlgebra.norm z = z.re ^ 2 + z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

/-- `|N(z + w)|₂ ≤ max(|N z|₂, |N w|₂)` on `ℚ₂(i)`. -/
lemma Q2i.norm_norm_add_le (z w : Q2i) :
    ‖(z + w).norm‖ ≤ max ‖z.norm‖ ‖w.norm‖ := by
  wlog h : ‖w.norm‖ ≤ ‖z.norm‖ generalizing z w
  · rw [add_comm, max_comm]; exact this w z (le_of_not_ge h)
  rw [max_eq_left h]
  rcases eq_or_ne z 0 with rfl | hz
  · simpa using h
  set t := w * z⁻¹ with ht_def
  have hzt : z + w = z * (1 + t) := by
    rw [mul_add, mul_one, ht_def, mul_comm w, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  have hNz : ‖z.norm‖ * ‖z⁻¹.norm‖ = 1 := by
    rw [← norm_mul, ← map_mul, mul_inv_cancel₀ hz, map_one, norm_one]
  have ht : ‖t.re ^ 2 + t.im ^ 2‖ ≤ 1 := by
    rw [← Q2i.norm_eq, ht_def, map_mul, norm_mul, ← hNz]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hre := norm_le_one_of_norm_sq_add_sq t.re t.im ht
  have him := norm_le_one_of_norm_sq_add_sq t.im t.re (by rwa [add_comm])
  have h1t : ‖(1 + t).norm‖ ≤ 1 := by
    rw [Q2i.norm_eq]
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one, zero_add]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _)
        ((Padic.nonarchimedean _ _).trans (max_le (by simp) hre))
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) him
  rw [hzt, map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) h1t

/-- The valuation `v(a + b i) = |a² + b²|₂^{1/2}` of `ℚ₂(i)`, extending `|·|₂`. -/
noncomputable def vQ2i : Valuation Q2i ℝ≥0 where
  toFun z := NNReal.sqrt ‖QuadraticAlgebra.norm z‖₊
  map_zero' := by simp
  map_one' := by simp
  map_mul' z w := by simp only [map_mul, nnnorm_mul, NNReal.sqrt_mul]
  map_add_le_max' z w := by
    rw [← NNReal.sqrt.monotone.map_max]
    refine NNReal.sqrt.monotone ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_max, coe_nnnorm, coe_nnnorm, coe_nnnorm]
    exact Q2i.norm_norm_add_le z w

noncomputable instance : Valued Q2i ℝ≥0 := Valued.mk' vQ2i

lemma Q2i.v_def (z : Q2i) : Valued.v z = NNReal.sqrt ‖QuadraticAlgebra.norm z‖₊ := rfl

lemma Q2i.v_lt_one_iff (z : Q2i) : Valued.v z < 1 ↔ ‖QuadraticAlgebra.norm z‖ < 1 := by
  rw [Q2i.v_def, ← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt, ← NNReal.coe_lt_one, coe_nnnorm]

lemma Q2i.v_le_one_iff (z : Q2i) : Valued.v z ≤ 1 ↔ ‖QuadraticAlgebra.norm z‖ ≤ 1 := by
  rw [Q2i.v_def, NNReal.sqrt_le_one, ← NNReal.coe_le_one, coe_nnnorm]

/-- `i ∈ ℚ₂(i)`. -/
noncomputable def iQ : Q2i := ⟨0, 1⟩

lemma iQ_sq : iQ ^ 2 = -1 := by
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, iQ, pow_two]

lemma v_iQ_sub_one : Valued.v (iQ - 1) < 1 := by
  rw [Q2i.v_lt_one_iff, Q2i.norm_eq]
  norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, iQ, norm_two_padic]

/-- `ℚ₂(i)` has no square root of `±i`. -/
lemma sq_ne_pm_iQ (y : Q2i) (ε : ℚ_[2]) (hε : ε = 1 ∨ ε = -1) : y ^ 2 ≠ ⟨0, ε⟩ := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hre him
  have hε1 : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hab : (y.re - y.im) * (y.re + y.im) = 0 := by linear_combination hre
  rcases mul_eq_zero.1 hab with h1 | h1
  · have : 2 * y.re ^ 2 = ε := by
      have : y.im = y.re := (sub_eq_zero.1 h1).symm
      rw [this] at him; linear_combination him
    have := congrArg norm this
    rw [norm_mul, norm_pow, norm_two_padic, hε1] at this
    exact norm_sq_ne_two y.re (by linarith)
  · have : -(2 * y.re ^ 2) = ε := by
      have : y.im = -y.re := by linear_combination h1
      rw [this] at him; linear_combination him
    have := congrArg norm this
    rw [norm_neg, norm_mul, norm_pow, norm_two_padic, hε1] at this
    exact norm_sq_ne_two y.re (by linarith)

/-- The `2`-power roots of unity of `ℚ₂(i)` are the fourth roots of unity. -/
lemma pow_four_of_pow_two_pow : ∀ (m : ℕ) (y : Q2i), y ^ 2 ^ m = 1 → y ^ 4 = 1
  | 0, y, h => by rw [pow_zero, pow_one] at h; rw [h, one_pow]
  | 1, y, h => by rw [show y ^ 4 = (y ^ 2 ^ 1) ^ 2 by ring, h, one_pow]
  | 2, y, h => h
  | m + 3, y, h => by
    have h8 := pow_four_of_pow_two_pow (m + 2) (y ^ 2) (by rw [← pow_mul, ← pow_succ']; exact h)
    have : (y ^ 4 - 1) * ((y ^ 2 - iQ) * (y ^ 2 + iQ)) = 0 := by
      linear_combination h8 - (y ^ 4 - 1) * iQ_sq
    rcases mul_eq_zero.1 this with h1 | h1
    · exact sub_eq_zero.1 h1
    · exfalso
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact sq_ne_pm_iQ y 1 (.inl rfl) (sub_eq_zero.1 h2)
      · exact sq_ne_pm_iQ y (-1) (.inr rfl)
          (by rw [eq_neg_of_add_eq_zero_left h2]; ext <;> simp [iQ])

/-- A fourth root of unity `y` of `ℚ₂(i)` has `ȳ y = 1`. -/
lemma star_mul_self_of_pow_four (y : Q2i) (h : y ^ 4 = 1) : star y * y = 1 := by
  have : (y - 1) * (y + 1) * ((y - iQ) * (y + iQ)) = 0 := by
    linear_combination h - (y ^ 2 - 1) * iQ_sq
  rcases mul_eq_zero.1 this with h1 | h1 <;> rcases mul_eq_zero.1 h1 with h2 | h2
  · rw [sub_eq_zero.1 h2]; simp
  · rw [eq_neg_of_add_eq_zero_left h2]; simp
  · rw [sub_eq_zero.1 h2]; ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, iQ]
  · rw [eq_neg_of_add_eq_zero_left h2];
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, iQ]

/-- Complex conjugation `a + b i ↦ a - b i` of `ℚ₂(i)/ℚ₂`. -/
noncomputable def conjQ2i : Q2i ≃ₐ[ℚ_[2]] Q2i where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' x y := by rw [star_mul, mul_comm]
  map_add' := star_add
  commutes' r := by ext <;> simp [QuadraticAlgebra.algebraMap_eq]

lemma conjQ2i_mul_self : conjQ2i * conjQ2i = 1 := by
  ext1 z; exact star_star z

lemma norm_unitPart (x : ℚ_[2]ˣ) :
    ‖(x : ℚ_[2]) * 2 ^ (-(x : ℚ_[2]).valuation)‖ = 1 := by
  rw [norm_mul, Padic.norm_eq_zpow_neg_valuation x.ne_zero,
    show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p_zpow, ← zpow_add₀ (by norm_num)]
  simp

/-- The unit part `x 2^{-v₂(x)} ∈ ℤ₂^×` of `x ∈ ℚ₂^×`. -/
noncomputable def unitPart (x : ℚ_[2]ˣ) : ℤ_[2] :=
  ⟨(x : ℚ_[2]) * 2 ^ (-(x : ℚ_[2]).valuation), (norm_unitPart x).le⟩

lemma unitPart_mul (x y : ℚ_[2]ˣ) : unitPart (x * y) = unitPart x * unitPart y := by
  apply Subtype.ext
  rw [PadicInt.coe_mul]
  simp only [unitPart, Units.val_mul]
  rw [Padic.valuation_mul x.ne_zero y.ne_zero, neg_add, zpow_add₀ two_ne_zero]
  ring

/-- `x ↦ x 2^{-v₂(x)} mod 4`, `ℚ₂^× → (ℤ/4)`. -/
noncomputable def res4 : ℚ_[2]ˣ →* ZMod (2 ^ 2) where
  toFun x := PadicInt.toZModPow 2 (unitPart x)
  map_one' := by
    rw [show unitPart 1 = 1 from Subtype.ext (by simp [unitPart]), map_one]
  map_mul' x y := by rw [unitPart_mul, map_mul]

lemma res4_cases (x : ℚ_[2]ˣ) : res4 x = 1 ∨ res4 x = 3 := by
  have h : res4 x * res4 x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  revert h
  generalize res4 x = a
  generalize res4 x⁻¹ = b
  revert a b; decide

/-- `x ↦ conj^{[x 2^{-v₂(x)} ≡ 3 mod 4]}`, the restriction to `ℚ₂(i)` of `s_e` for
`𝔾̂_m` and `ϖ = 2` (Lubin–Tate: `s_e(2^k u)` acts on `Λ_e` by `[u⁻¹]`). -/
noncomputable def recQ2i : ℚ_[2]ˣ →* Gal(Q2i/ℚ_[2]) where
  toFun x := if res4 x = 1 then 1 else conjQ2i
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul]
    rcases res4_cases x with hx | hx <;> rcases res4_cases y with hy | hy <;>
      simp only [hx, hy] <;>
      simp [conjQ2i_mul_self, show (3 : ZMod (2 ^ 2)) * 3 = 1 by decide,
        show (3 : ZMod (2 ^ 2)) ≠ 1 by decide]

lemma algebraMap_two_ne_zero : algebraMap ℤ ℚ_[2] 2 ≠ 0 := by simp

lemma recQ2i_two : recQ2i (Units.mk0 _ algebraMap_two_ne_zero) = 1 := by
  have h : unitPart (Units.mk0 _ algebraMap_two_ne_zero) = 1 := by
    apply Subtype.ext
    simp only [unitPart, Units.val_mk0, map_ofNat, PadicInt.coe_one]
    rw [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.valuation_p, zpow_neg_one]
    exact mul_inv_cancel₀ (by norm_num)
  show (if PadicInt.toZModPow 2 (unitPart _) = 1 then 1 else conjQ2i) = 1
  rw [h, map_one, if_pos rfl]

lemma recQ2i_neg_one : recQ2i (-1) = conjQ2i := by
  have hv : (-1 : ℚ_[2]).valuation = 0 := by
    have := Padic.valuation_mul (p := 2) (x := -1) (y := -1) (by norm_num) (by norm_num)
    rw [neg_one_mul, neg_neg, Padic.valuation_one] at this
    omega
  have h : unitPart (-1) = -1 := by
    apply Subtype.ext
    simp [unitPart, hv]
  show (if PadicInt.toZModPow 2 (unitPart _) = 1 then 1 else conjQ2i) = conjQ2i
  rw [h, map_neg, map_one, if_neg (by decide)]

end Gaussian

section Model

/-- The torsion point `i - 1 ∈ Λ_{e,2}` of `𝔾̂_m` in `ℚ₂(i)`. -/
noncomputable def ptIQ : multiplicativeInt.law.toFormalGroup.Points Q2i :=
  mkPoint (iQ - 1) v_iQ_sub_one

lemma ptIQ_mem_piPowerTorsion : ptIQ ∈ multiplicativeInt.piPowerTorsion Q2i (2 : ℤ) 2 := by
  rw [multiplicativeInt_mem_piPowerTorsion_iff]
  apply Subtype.ext
  show (1 + (iQ - 1)) ^ 2 ^ 2 = 1
  rw [add_sub_cancel, show (2 : ℕ) ^ 2 = 2 * 2 by norm_num, pow_mul, iQ_sq]
  norm_num

/-- `L_π · K_nr` for `𝔾̂_m`, `ϖ = 2`, inside `ℚ₂(i)`, with `K_nr = ℚ₂`. -/
noncomputable abbrev fieldQ2i : IntermediateField ℚ_[2] Q2i :=
  multiplicativeInt.adjoinPiTorsion Q2i ℚ_[2] (2 : ℤ) ⊔ ⊥

lemma iQ_sub_one_mem : iQ - 1 ∈ multiplicativeInt.adjoinPiTorsion Q2i ℚ_[2] (2 : ℤ) :=
  IntermediateField.subset_adjoin _ _
    ⟨ptIQ, Set.mem_iUnion.2 ⟨2, ptIQ_mem_piPowerTorsion⟩, rfl⟩

/-- `L_π · K_nr = ℚ₂(i)`: `i - 1 ∈ Λ_e`. -/
lemma fieldQ2i_eq_top : fieldQ2i = ⊤ := by
  rw [fieldQ2i, sup_bot_eq, eq_top_iff]
  intro z _
  have hi : iQ ∈ multiplicativeInt.adjoinPiTorsion Q2i ℚ_[2] (2 : ℤ) := by
    simpa using add_mem iQ_sub_one_mem (one_mem _)
  have hz : z = algebraMap ℚ_[2] Q2i z.re + algebraMap ℚ_[2] Q2i z.im * iQ := by
    ext <;> simp [iQ, QuadraticAlgebra.algebraMap_eq]
  rw [hz]
  exact add_mem (IntermediateField.algebraMap_mem _ _)
    (mul_mem (IntermediateField.algebraMap_mem _ _) hi)

/-- `fieldQ2i ≃ ℚ₂(i)`. -/
noncomputable def equivQ2i : fieldQ2i ≃ₐ[ℚ_[2]] Q2i :=
  (IntermediateField.equivOfEq fieldQ2i_eq_top).trans IntermediateField.topEquiv

/-- `s_e : ℚ₂^× → Gal(L_π · K_nr/ℚ₂)` transported from `recQ2i`. -/
noncomputable def recFieldQ2i : ℚ_[2]ˣ →* Gal(fieldQ2i/ℚ_[2]) :=
  (AlgEquiv.autCongr equivQ2i.symm).toMonoidHom.comp recQ2i

lemma coe_recFieldQ2i (x : ℚ_[2]ˣ) (z : fieldQ2i) :
    ((recFieldQ2i x z : fieldQ2i) : Q2i) = recQ2i x (z : Q2i) := rfl

lemma card_quot_two : Nat.card (ℤ ⧸ Ideal.span {(2 : ℤ)}) = 2 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    Nat.card_congr (Int.quotientSpanNatEquivZMod 2).toEquiv, Nat.card_zmod]

/-- A torsion point `x` of `𝔾̂_m` in `ℚ₂(i)` has `(1 + x̄)(1 + x) = 1`. -/
lemma star_one_add_mul_of_mem_piTorsion (x : multiplicativeInt.law.toFormalGroup.Points Q2i)
    (hx : x ∈ multiplicativeInt.piTorsion Q2i (2 : ℤ)) :
    (1 + star ((x.val : Valued.integer Q2i) : Q2i)) * (1 + (x.val : Q2i)) = 1 := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
  rw [multiplicativeInt_mem_piPowerTorsion_iff] at hm
  have hm' : (1 + ((x.val : Valued.integer Q2i) : Q2i)) ^ 2 ^ m = 1 := by
    have := congrArg Subtype.val hm
    push_cast at this
    exact this
  simpa [star_add] using star_mul_self_of_pow_four _ (pow_four_of_pow_two_pow m _ hm')

/-- The model: `s_e` for the Lubin–Tate `𝔾̂_m` (`[a](X) = (1 + X)^a - 1`, `ϖ = 2`,
`e(X) = 2X + X²`) inside `L = ℚ₂(i)` with its ramified valuation
`v(a + b i) = |a² + b²|₂^{1/2}`, `K = ℚ₂`, `K_nr = ⊥`. Here `Λ_e ∩ L = {0, -2, i - 1, -i - 1}`
generates `L`, and `s_e(2^k u)` is complex conjugation exactly when `u ≡ 3 mod 4`: `s_e(-1)`
sends `i - 1` to `[-1](i - 1) = i⁻¹ - 1 = -i - 1` (Hazewinkel (32.2.2), (31.3.2)). The
coefficient ring is `ℤ`, whose units `±1` are those the laws quantify over. -/
noncomputable def sEGaussian :
    multiplicativeInt.LubinTateReciprocity Q2i ℚ_[2] (2 : ℤ) ⊥ algebraMap_two_ne_zero where
  toMonoidHom := recFieldQ2i
  frobenius z hz hv := by
    rw [coe_recFieldQ2i, recQ2i_two, AlgEquiv.one_apply, card_quot_two]
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 hz
    rw [← hr] at hv ⊢
    rw [Q2i.v_le_one_iff, Q2i.norm_eq] at hv
    rw [← map_pow, ← map_sub, Q2i.v_lt_one_iff, Q2i.norm_eq]
    simp only [QuadraticAlgebra.algebraMap_eq] at hv ⊢
    rw [zero_pow two_ne_zero, add_zero, norm_pow] at hv ⊢
    have hr1 : ‖r‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hv
    refine pow_lt_one₀ (norm_nonneg _) ?_ two_ne_zero
    set r' : ℤ_[2] := ⟨r, hr1⟩
    have h0 : PadicInt.toZMod (r' - r' ^ 2) = 0 := by
      rw [map_sub, map_pow]
      generalize PadicInt.toZMod r' = a
      revert a; decide
    have h1 : ‖r' - r' ^ 2‖ < 1 := by
      rw [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod]
      exact h0
    rwa [PadicInt.norm_def] at h1
  uniformizer_torsion z x hx hz := by
    rw [coe_recFieldQ2i, recQ2i_two, AlgEquiv.one_apply, hz]
  unit_unramified u z hz := by
    apply Subtype.ext
    rw [coe_recFieldQ2i]
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 hz
    rw [← hr, AlgEquiv.commutes]
  unit_torsion u z x hx hz := by
    rw [coe_recFieldQ2i, hz]
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [map_one, map_one, AlgEquiv.one_apply, inv_one, Units.val_one, evalSMul_one]
    · have hm : Units.map (algebraMap ℤ ℚ_[2]).toMonoidHom (-1) = -1 := Units.ext (by simp)
      rw [hm, recQ2i_neg_one, inv_neg, inv_one, Units.val_neg, Units.val_one]
      have hv : Valued.v (star ((x.val : Valued.integer Q2i) : Q2i)) ≤ 1 := by
        rw [Q2i.v_le_one_iff, Q2i.norm_eq, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
          zero_mul, add_zero, neg_sq, ← Q2i.norm_eq, ← Q2i.v_le_one_iff]
        exact x.val.2
      rw [multiplicativeInt_evalSMul_neg_one x.val ⟨_, hv⟩
        ((mem_maximalIdeal_iff_v_lt _).1 x.mem)
        (Subtype.ext (by simpa using star_one_add_mul_of_mem_piTorsion x hx))]
      rfl

/-- Every `s_e` for `𝔾̂_m` over `ℤ`, `ϖ = 2`, in `ℚ₂(i)` moves `Λ_e`: `s_e(-1)(i - 1) = -i - 1`
(`[-1](i - 1) = i⁻¹ - 1`), so `s_e(-1) ≠ 1`. -/
theorem LubinTateReciprocity.neg_one_apply_iQ_sub_one
    (s : multiplicativeInt.LubinTateReciprocity Q2i ℚ_[2] (2 : ℤ) ⊥ algebraMap_two_ne_zero)
    (z : fieldQ2i) (hz : (z : Q2i) = iQ - 1) :
    (s.toMonoidHom (-1) z : Q2i) = -iQ - 1 := by
  have hm : Units.map (algebraMap ℤ ℚ_[2]).toMonoidHom (-1) = -1 := Units.ext (by simp)
  have h := s.unit_torsion (-1) z ptIQ (Set.mem_iUnion.2 ⟨2, ptIQ_mem_piPowerTorsion⟩) hz
  rw [hm, inv_neg, inv_one, Units.val_neg, Units.val_one] at h
  have hv : Valued.v (-iQ - 1) ≤ 1 := by
    rw [Q2i.v_le_one_iff, Q2i.norm_eq]
    norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, iQ, norm_two_padic]
  rw [h, multiplicativeInt_evalSMul_neg_one ptIQ.val ⟨-iQ - 1, hv⟩ v_iQ_sub_one
    (Subtype.ext (by
      push_cast
      change (1 + (-iQ - 1)) * (1 + (iQ - 1)) = (1 : Q2i)
      linear_combination (-1 : Q2i) * iQ_sq))]

/-- `s_e(-1) ≠ 1` for every `s_e` of `𝔾̂_m` over `ℤ`, `ϖ = 2`, in `ℚ₂(i)`: the Lubin–Tate half of
`s_e` is not trivial. -/
theorem LubinTateReciprocity.neg_one_ne_one
    (s : multiplicativeInt.LubinTateReciprocity Q2i ℚ_[2] (2 : ℤ) ⊥ algebraMap_two_ne_zero) :
    s.toMonoidHom (-1) ≠ 1 := by
  intro h
  have h1 := s.neg_one_apply_iQ_sub_one ⟨iQ - 1, (le_sup_left : _ ≤ fieldQ2i) iQ_sub_one_mem⟩ rfl
  rw [h, AlgEquiv.one_apply] at h1
  have h2 := congrArg QuadraticAlgebra.im h1
  simp [iQ] at h2
  norm_num at h2

section Padic

attribute [local instance] NormedField.toValued

lemma v_negTwo_padic : Valued.v (-2 : ℚ_[2]) < 1 := by
  show ‖(-2 : ℚ_[2])‖₊ < 1
  rw [nnnorm_neg, ← NNReal.coe_lt_one, coe_nnnorm, norm_two_padic]
  norm_num

/-- `-2 ∈ Λ_{e,1}` for `𝔾̂_m` and `ϖ = 2` in `ℚ₂`: `[2](-2) = (1 - 2)^2 - 1 = 0`. -/
theorem negTwo_mem_piPowerTorsion_one :
    mkPoint (-2 : ℚ_[2]) v_negTwo_padic ∈ multiplicativeInt.piPowerTorsion ℚ_[2] (2 : ℤ) 1 := by
  rw [multiplicativeInt_mem_piPowerTorsion_iff]
  apply Subtype.ext
  show (1 + (-2 : ℚ_[2])) ^ 2 ^ 1 = 1
  norm_num

/-- `-2 ∈ Λ_e` for `𝔾̂_m` and `ϖ = 2` in `ℚ₂`. -/
theorem negTwo_mem_piTorsion :
    mkPoint (-2 : ℚ_[2]) v_negTwo_padic ∈ multiplicativeInt.piTorsion ℚ_[2] (2 : ℤ) :=
  Set.mem_iUnion.2 ⟨1, negTwo_mem_piPowerTorsion_one⟩

/-- `-2 ∉ Λ_{e,0} = {0}`: the point is nonzero. -/
theorem negTwo_not_mem_piPowerTorsion_zero :
    mkPoint (-2 : ℚ_[2]) v_negTwo_padic ∉ multiplicativeInt.piPowerTorsion ℚ_[2] (2 : ℤ) 0 := by
  rw [multiplicativeInt_mem_piPowerTorsion_iff]
  intro h
  have h1 : (1 + (-2 : ℚ_[2])) ^ 2 ^ 0 = 1 := congrArg Subtype.val h
  norm_num at h1

end Padic

end Model

section GaussianNorm

open ComplementaryLemmas.FormalGroup

attribute [local instance] NormedField.toValued

instance : (Valued.v (R := ℚ_[2]) (Γ₀ := ℝ≥0)).HasExtension (Valued.v (R := Q2i) (Γ₀ := ℝ≥0)) where
  val_isEquiv_comap := by
    have h (r : ℚ_[2]) : Valued.v (algebraMap ℚ_[2] Q2i r) = Valued.v r := by
      rw [Q2i.v_def, Q2i.norm_eq, QuadraticAlgebra.algebraMap_eq, zero_pow two_ne_zero, add_zero,
        nnnorm_pow, NNReal.sqrt_sq]
      rfl
    intro x y
    rw [Valuation.comap_apply, Valuation.comap_apply, h, h]

instance : (Valued.v (R := ℚ_[2]) (Γ₀ := ℝ≥0)).IsNontrivial :=
  inferInstanceAs (NormedField.valuation (K := ℚ_[2])).IsNontrivial

instance : Algebra.IsQuadraticExtension ℚ_[2] Q2i where
  finrank_eq_two' := QuadraticAlgebra.finrank_eq_two _ _

lemma Q2i.leftMulMatrix (z : Q2i) :
    Algebra.leftMulMatrix (QuadraticAlgebra.basis (-1 : ℚ_[2]) 0) z =
      !![z.re, -z.im; z.im, z.re] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis]

lemma norm_iQ_sub_one : Algebra.norm ℚ_[2] (iQ - 1) = 2 := by
  rw [Algebra.norm_eq_matrix_det (QuadraticAlgebra.basis (-1 : ℚ_[2]) 0), Q2i.leftMulMatrix,
    Matrix.det_fin_two]
  norm_num [iQ, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

lemma trace_iQ_sub_one : Algebra.trace ℚ_[2] Q2i (iQ - 1) = -2 := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis (-1 : ℚ_[2]) 0), Q2i.leftMulMatrix,
    Matrix.trace_fin_two]
  norm_num [iQ, QuadraticAlgebra.re_one]

/-- `F-Norm(i - 1) = Tr(i - 1) / (1 + N(i - 1)) = -2/3` for the law `F(X, Y) = (X + Y) / (1 + XY)`
and the extension `ℚ₂(i)/ℚ₂`. -/
theorem galoisNorm_tanhLaw_iQ_sub_one :
    (((tanhLaw (Valued.integer ℚ_[2])).galoisNorm (L := Q2i)
      ⟨⟨iQ - 1, v_iQ_sub_one.le⟩, mem_maximalIdeal_iff.2 v_iQ_sub_one⟩).val : ℚ_[2]) = -2 / 3 := by
  have h := FormalGroup.galoisNorm_tanhLaw (K := ℚ_[2]) (L := Q2i)
    (QuadraticAlgebra.finrank_eq_two _ _)
    ⟨⟨iQ - 1, v_iQ_sub_one.le⟩, mem_maximalIdeal_iff.2 v_iQ_sub_one⟩
  rw [norm_iQ_sub_one, trace_iQ_sub_one] at h
  linear_combination h / 3

/-- `F-Norm_{L/K}(x) = x` for `L = K`, here for `K = ℚ₂` and `F(X, Y) = (X + Y) / (1 + XY)`. -/
theorem galoisNorm_tanhLaw_self (x : (tanhLaw (Valued.integer ℚ_[2])).Points ℚ_[2]) :
    (tanhLaw (Valued.integer ℚ_[2])).galoisNorm x = x := by
  refine FormalGroup.IdealPoint.ext ?_
  rw [FormalGroup.galoisNorm_of_algebraMap (K := ℚ_[2]) _ x x rfl, Module.finrank_self,
    FormalGroup.nsmulEval, FormalGroup.nsmulEval]
  exact evalAdd_zero _ (isTopologicallyNilpotent_of_mem x.mem)

end GaussianNorm

end FormalAModule
