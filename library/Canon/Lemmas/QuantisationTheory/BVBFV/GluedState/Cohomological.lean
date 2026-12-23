/-
Fibre integrals between cohomological residual fields.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory
import Canon.Lemmas.FieldTheory.BVBFV.StateRing
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Scaling
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationFree
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Composition
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.State
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphStates

/-!
# Fibre integrals between cohomological spaces

A reduction between the residual fields of two sets of bases of the cohomology is the transition
of the bases, and a fibre integral along it has no lines.

## Main results

* `QuantisationTheory.BVBFV.GluedState.isFibreIntegral_ofBases`: the fibre integral.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

variable {n : ℕ} {ι : Type}

/-- Substitutions with the same images, in any order, agree. -/
theorem comap_eq_of_perm {R : Type*} [CommRing R] [Algebra ℝ R] {G G' : GradedSpace.{0}}
    {L L' : GradedMap G' G 0} (h : ∀ x, (L.apply x).Perm (L'.apply x)) (F : List G.Point → R)
    (l : List G'.Point) : comap L F l = comap L' F l := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [comap_cons, comap_cons]
    refine ((List.Perm.map _ (h x)).sum_eq).trans (congrArg List.sum ?_)
    exact List.map_congr_left fun y _ => ih _

variable {P : PolarisedManifold n} {gf gf' : GaugeFixing P} {c : ResidualBases gf}
  {c' : ResidualBases gf'}
  {N : Bool → (ResidualSpace.ofBases c').Res → (ResidualSpace.ofBases c).Res → ℝ}
  (hN : IsResidualReduction (ResidualSpace.ofBases c) (ResidualSpace.ofBases c') N)
include hN

/-- The reduction on the `A`-fields is the change of the classes. -/
theorem reduction_true_eq (p : Fin (n + 2)) (i : Fin (c'.rank p)) (j : Fin (c.rank p)) :
    N true ⟨p, i⟩ ⟨p, j⟩ = (c.basisA p).repr (c'.basisA p i) j := by
  obtain ⟨ha, h⟩ := classA_reduction_row hN p i
  rw [classA_cycleForm_ofBases] at h
  rw [← h, map_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- The reduction on the `B`-fields is the change of the dual classes. -/
theorem reduction_false_eq (p : Fin (n + 2)) (i : Fin (c'.rank p)) (j : Fin (c.rank p)) :
    N false ⟨p, i⟩ ⟨p, j⟩ = (c.basisB p).repr (c'.basisB p i) j := by
  set y := (c.basisB p).repr (c'.basisB p i)
  -- both rows pair in the same way with the classes of `c'`
  have hdual : ∀ {g : GaugeFixing P} (d : ResidualBases g) (a b : Fin (d.rank p)),
      classPairing P p (n + 1 - p) (d.basisB p a) (d.basisA p b) = if a = b then 1 else 0 :=
    fun {g} d a b => by
      rw [← g.classA_repA _ (d.basisA p b), ← g.classB_repB _ (d.basisB p a), classPairing_apply,
        d.duality]
  have hN' : ∀ k, ∑ l, N false ⟨p, i⟩ ⟨p, l⟩ * (c.basisA p).repr (c'.basisA p k) l =
      if i = k then 1 else 0 := by
    intro k
    have h : ∑ r : (Σ q : Fin (n + 2), Fin (c.rank q)), N true ⟨p, k⟩ r * N false ⟨p, i⟩ r =
        if (⟨p, k⟩ : Σ q : Fin (n + 2), Fin (c'.rank q)) = ⟨p, i⟩ then 1 else 0 :=
      (hN.2.1 ⟨p, k⟩ ⟨p, i⟩).trans (if_congr Iff.rfl rfl rfl)
    rw [Fintype.sum_sigma, Finset.sum_eq_single p (fun q _ hq => Finset.sum_eq_zero fun l _ => by
        rw [hN.1 true ⟨p, k⟩ ⟨q, l⟩ fun e => hq (Fin.ext e), zero_mul])
      fun h' => absurd (Finset.mem_univ p) h'] at h
    simp only [reduction_true_eq hN, mul_comm ((c.basisA p).repr _ _)] at h
    rw [h]
    exact if_congr ⟨fun e => (eq_of_heq (Sigma.mk.inj e).2).symm, fun e => by rw [e]⟩ rfl rfl
  have hy : ∀ k, ∑ l, y l * (c.basisA p).repr (c'.basisA p k) l =
      if i = k then 1 else 0 := by
    intro k
    rw [← hdual c' i k]
    conv_rhs =>
      rw [← (c.basisB p).sum_repr (c'.basisB p i), ← (c.basisA p).sum_repr (c'.basisA p k)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hdual,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  let φ : P.cohomologyA p →ₗ[ℝ] ℝ :=
    ∑ l, (N false ⟨p, i⟩ ⟨p, l⟩ - y l) • (c.basisA p).coord l
  have hφ : φ = 0 := (c'.basisA p).ext fun k => by
    simp [φ, LinearMap.sum_apply, sub_mul, Finset.sum_sub_distrib, hN', hy]
  have h := LinearMap.congr_fun hφ (c.basisA p j)
  simpa [φ, LinearMap.sum_apply, Finsupp.single_apply, sub_eq_zero] using h

/-- The substitution along the reduction is the transition of the bases. -/
theorem perm_componentSubstitution_transition (x : (c'.gaugeData.variables ι).Point) :
    ((componentSubstitution (ResidualSpace.ofBases c) (ResidualSpace.ofBases c') ι N).apply x).Perm
      ((c'.transition ι c).apply x) := by
  rcases x with ⟨⟨b, i, ⟨p, j⟩⟩ | a, v⟩
  swap
  · exact List.Perm.refl _
  have hmem : ∀ r : (ResidualSpace.ofBases c).Res,
      r ∈ (Finset.univ.filter fun r : (ResidualSpace.ofBases c).Res =>
        (ResidualSpace.ofBases c).deg r = (p : ℕ)).toList ↔
      r ∈ List.ofFn fun j' : Fin (c.rank p) => (⟨p, j'⟩ : (ResidualSpace.ofBases c).Res) :=
    fun r => by
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨q, l⟩ := r
    refine ⟨fun e => ?_, ?_⟩
    · obtain rfl : q = p := Fin.ext e
      exact (List.mem_ofFn' _ _).2 ⟨l, rfl⟩
    · intro hl
      obtain ⟨l', hl⟩ := (List.mem_ofFn' _ _).1 hl
      exact congrArg (fun z : (ResidualSpace.ofBases c).Res => (z.1 : ℕ)) hl.symm
  have hnodup : (List.ofFn fun j' : Fin (c.rank p) =>
      (⟨p, j'⟩ : (ResidualSpace.ofBases c).Res)).Nodup :=
    List.nodup_ofFn.2 fun a b e => eq_of_heq (Sigma.mk.inj e).2
  have hset := (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnodup).2 hmem
  refine (List.Perm.of_eq (componentSubstitution_apply (W := ResidualSpace.ofBases c)
    (W' := ResidualSpace.ofBases c') (M := N) b i
    (⟨p, j⟩ : (ResidualSpace.ofBases c').Res) v)).trans ((hset.map _).trans (List.Perm.of_eq ?_))
  cases b
  all_goals
    refine List.map_ofFn.trans (Eq.trans ?_ List.map_ofFn.symm)
    refine congrArg List.ofFn (funext fun l => ?_)
    refine congrArg (Sigma.mk _) ?_
  · exact congrArg (· * (show ℝ from v)) (reduction_false_eq hN p j l)
  · exact congrArg (· * (show ℝ from v)) (reduction_true_eq hN p j l)

variable [Fintype ι]

/-- **The fibre integral along a change of bases is the transition.** -/
theorem isFibreIntegral_ofBases {F : List (c.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (c.gaugeData.variables ι) StateRing)
    {Ψ : List (c'.gaugeData.variables ι).Point → StateRing} {κ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n P.aPart c.gaugeData.deg c'.gaugeData.deg (componentMatrix ι N) L
      F Ψ κ) :
    Ψ = comap (c'.transition ι c) F := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, -, -, -, -, -, -, -, -, -, -, hFg, hΨ, -⟩ := h
  obtain rfl : m = 0 := by
    have h := Fintype.card_congr σ
    have hres : Fintype.card c'.gaugeData.Res = Fintype.card c.gaugeData.Res := by
      exact Fintype.card_congr (resEquiv c c')
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
    rw [hres] at h
    omega
  have hq0 : seriesQuadratic de q (c'.gaugeData.variables ι) = 0 := by
    funext l
    unfold seriesQuadratic
    split
    next r _ _ _ => exact r.elim0
    next => rfl
  erw [hq0, exp_zero', one_mul'] at hFg
  funext l
  refine (Eq.trans ?_ (comap_componentSubstitution hN hF l).symm).trans
    (comap_eq_of_perm (perm_componentSubstitution_transition hN) F l)
  refine PowerSeries.ext fun K => ?_
  obtain ⟨M, hM⟩ := (eventually_coeff_truncatedExpectation hΨ l K).and
    (Filter.eventually_ge_atTop 1) |>.exists
  rw [hM.1]
  show PowerSeries.coeff K (∑ j ∈ Finset.range M, _) = _
  rw [map_sum, Finset.sum_eq_single 0]
  · refine Eq.trans ?_ (congrArg (PowerSeries.coeff K) (comap_map_parameter
      (W := ResidualSpace.ofBases c) (W' := ResidualSpace.ofBases c') de e (componentMatrix ι N)
      F l))
    rw [← hFg]
    simp [wickCoefficient, constantCoefficient, hbarMonomial]
    rfl
  · intro j _ hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Function.iterate_succ_apply']
    simp [seriesContraction]
  · exact fun h0 => absurd (Finset.mem_range.2 hM.2) h0

omit hN

/-- **A glued functional of two cohomological spaces is the value at one of a glued state of
normalised Feynman states of their bases.** -/
theorem exists_isGluedFeynmanState_of_ofBases [hd : DecidableEq ι]
    {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
    {V : ∀ P : PolarisedManifold n, Interaction n P.M ι} {g₁ : GaugeFixing P₁}
    {g₂ : GaugeFixing P₂} {g : GaugeFixing P} {u₁ : ResidualBases g₁} {u₂ : ResidualBases g₂}
    {c : ResidualBases g} {φ : List (c.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (h : IsGluedNormalisedState V G (ResidualSpace.ofBases u₁) (ResidualSpace.ofBases u₂) c φ) :
    ∃ (gf₁ : GaugeFixing P₁) (gf₂ : GaugeFixing P₂) (c₁ : ResidualBases gf₁)
      (c₂ : ResidualBases gf₂) (Φ₁ : List (c₁.gaugeData.variables ι).Point → StateRing)
      (Φ₂ : List (c₂.gaugeData.variables ι).Point → StateRing)
      (Φ : List (c.gaugeData.variables ι).Point → StateRing),
      IsNormalisedFeynmanState (V P₁) c₁ u₁ Φ₁ ∧ IsNormalisedFeynmanState (V P₂) c₂ u₂ Φ₂ ∧
        IsGluedFeynmanState G c₁ c₂ c Φ₁ Φ₂ Φ ∧ IsValueAtOne Φ φ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨gf₁, gf₂, c₁, c₂, M₁, M₂, hM₁, hM₂, b₁, b₂, b, Φ', hb₁, hb₂, hb, hΦ, κ₁, κ₂, ε₁, ε₂, κ₀,
    Ψ₁, Ψ₂, F, Ψ₀, f, hκ₁, hκ₂, hΨ₁, hΨ₂, hF, hΨ₀, hf, rfl⟩ := h
  have key : ∀ {Q : PolarisedManifold n} {gu gd : GaugeFixing Q} {u : ResidualBases gu}
      {d : ResidualBases gd} {M : Bool → d.gaugeData.Res → u.gaugeData.Res → ℝ}
      {Ψ : List (d.gaugeData.variables ι).Point → StateRing} {κ ε : LaurentSeries ℂ},
      IsResidualReduction (ResidualSpace.ofBases u) (ResidualSpace.ofBases d) M →
      (ResidualSpace.ofBases u).IsTorsionFactor ι κ →
      (∃ L, IsFibreIntegral n Q.aPart u.gaugeData.deg d.gaugeData.deg (componentMatrix ι M) L
        ((ResidualSpace.ofBases u).state (V Q)) Ψ ε) →
      ∃ (e : ℤ) (z : ℂ), κ * ε = HahnSeries.single e z ∧
        IsNormalisedFeynmanState (V Q) d u (constantCoefficient z e • Ψ) := by
    intro Q gu gd u d M Ψ κ ε hM hκ hΨ
    have hst : (ResidualSpace.ofBases u).state (V Q) =
        feynmanState (V Q) u.gaugeData Q.orientation Q.boundaryOrientation :=
      MasterEquationFree.state_eq_feynmanState (V Q) _ fun _ _ => rfl
    have hτ : FieldTheoryResults.BVBFV.IsTorsionFactor d (Fintype.card ι) (κ * ε) :=
      (isTorsionFactor_ofBases_iff (c := d) ι).1 (isTorsionFactor_mul_fibreConstant hM hκ hΨ)
    obtain ⟨k, bs, t, hk, ht, he⟩ := hτ
    refine ⟨_, _, he, _, _, ⟨k, bs, t, hk, ht, rfl⟩, ?_⟩
    rw [isFibreIntegral_ofBases hM (F := (ResidualSpace.ofBases u).state (V Q))
      (hst ▸ feynmanState_mem_formalFunctionals (ResidualSpace.ofBases u).deg_le
        (feynmanStateConverges (ResidualSpace.ofBases u) (V Q))) hΨ, hst]
  obtain ⟨e₁, z₁, he₁, hN₁⟩ := key hM₁ hκ₁ hΨ₁
  obtain ⟨e₂, z₂, he₂, hN₂⟩ := key hM₂ hκ₂ hΨ₂
  obtain ⟨e₀, z₀, he₀⟩ : ∃ e z, κ₀ = HahnSeries.single e z := by
    obtain ⟨_, m, de, e, f, σ, q, g, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hΨ₀
    exact ⟨_, _, rfl⟩
  subst he₀
  set b₀ : LaurentPolynomial ℂ := hbarMonomial z₁ e₁ * hbarMonomial z₂ e₂ with hb₀
  have hC : constantCoefficient z₁ e₁ * constantCoefficient z₂ e₂ = PowerSeries.C b₀ :=
    (map_mul PowerSeries.C _ _).symm
  refine ⟨gf₁, gf₂, c₁, c₂, _, _,
    constantCoefficient z₀ e₀ • ((PowerSeries.C b₀ : StateRing) • Ψ₀), hN₁, hN₂,
    ⟨b₁, b₂, b, Φ', hb₁, hb₂, hb, hΦ, _, _, e₀, z₀,
      hC ▸ isCompositeSeamPairing_smul G hF z₁ z₂ e₁ e₂,
      isFibreIntegral_smul hΨ₀ b₀, rfl⟩, ?_⟩
  intro l e
  have hl : (constantCoefficient z₀ e₀ • ((PowerSeries.C b₀ : StateRing) • Ψ₀)) l =
      PowerSeries.C (hbarMonomial z₀ e₀ * b₀) * Ψ₀ l := by
    show PowerSeries.C (hbarMonomial z₀ e₀) * (PowerSeries.C b₀ * Ψ₀ l) = _
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * Ψ₀ l) (map_mul PowerSeries.C _ _).symm)
  have hfac : laurentHom (hbarMonomial z₀ e₀ * b₀) =
      κ₁ * ε₁ * (κ₂ * ε₂) * HahnSeries.single e₀ z₀ := by
    have hone : ∀ (z : ℂ) (m : ℤ), laurentHom (hbarMonomial z m) = HahnSeries.single m z :=
      fun z m => by
        ext p
        show (hbarMonomial z m).coeff p = _
        rw [hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
        simp [HahnSeries.coeff_single, Finsupp.single_apply, eq_comm]
    have hmul : ∀ (x y : ℂ) (m k : ℤ),
        hbarMonomial x m * hbarMonomial y k = hbarMonomial (x * y) (m + k) := fun x y m k => by
      simp only [hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.single_mul_single]
    rw [he₁, he₂, hb₀, hmul, hmul, hone, HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, mul_comm z₀, add_comm e₀]
  rw [hl, Pi.smul_apply, smul_eq_mul, ← hfac]
  exact coeff_finsum_C_mul _ (fun e => (hf l e).1) (fun e => (hf l e).2) e

end QuantisationTheory.BVBFV.GluedState

end
