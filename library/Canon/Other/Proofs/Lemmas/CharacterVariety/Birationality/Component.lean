import Canon.Other.Proofs.CharacterVariety.NonabelianPart
import Canon.Other.Proofs.Lemmas.CharacterVariety.Birationality.BranchedCover
import Canon.Other.Proofs.Lemmas.CharacterVariety.EqualCharacters
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.LiftedIdealPoint
import Canon.Other.Proofs.Lemmas.CharacterVariety.CoordinatePoints
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.RegularPoint
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.NoetherNormalization

/-!
# The component of an analytic arc of irreducible characters

Let the character variety of a group consist of the abelian component and one more. If the
characters near that of an irreducible representation are those of an analytic family in one
parameter, the second component is a curve: a function that vanishes along the family vanishes on
it, and every function is algebraic over the trace of the meridian.

## Main results

* `Canon.CharacterVariety.exists_component_of_family`: the component of the family.
-/

noncomputable section

open Filter Matrix Topology
open scoped MatrixGroups Polynomial commutatorElement

namespace Canon.CharacterVariety

variable {G : Type*} [Group G]

/-- An irreducible representation has the character of no representation with commuting values. -/
theorem IsIrreducible.not_character_eq_of_commute {σ : G →* SL(2, ℂ)} (hσ : IsIrreducible σ) :
    ¬ ∃ ρ : G →* SL(2, ℂ), (∀ g h, ρ g * ρ h = ρ h * ρ g) ∧ character ρ = character σ := by
  rintro ⟨ρ, hρ, hχ⟩
  have hspan := span_range_eq_top_of_isIrreducible hσ
  obtain ⟨A, hA⟩ := exists_conj_eq_of_character_eq (fun g => congrFun hχ g) hspan
  have hcomm : ∀ g h, (σ g).1 * (σ h).1 = (σ h).1 * (σ g).1 := fun g h => by
    have : σ g * σ h = σ h * σ g := by
      rw [← hA, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul, hρ g h, map_mul]
    exact congrArg Subtype.val this
  have hall : ∀ x y : Matrix (Fin 2) (Fin 2) ℂ, x * y = y * x := fun x y => by
    have hx : x ∈ Submodule.span ℂ (Set.range fun g => (σ g).1) := hspan ▸ Submodule.mem_top
    have hy : y ∈ Submodule.span ℂ (Set.range fun g => (σ g).1) := hspan ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h, rfl⟩ := hy
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨g, rfl⟩ := hx; exact hcomm g h
      | zero => simp
      | add a b _ _ ha hb => simp [add_mul, mul_add, ha, hb]
      | smul c a _ ha => simp [ha]
    | zero => simp
    | add a b _ _ ha hb => simp [add_mul, mul_add, ha, hb]
    | smul c a _ ha => simp [ha]
  simpa using congrArg (fun z : Matrix (Fin 2) (Fin 2) ℂ => z 0 0)
    (hall !![0, 1; 0, 0] !![0, 0; 1, 0])

/-- The value of a regular function at the character of a representation. -/
abbrev evalCharacter (ρ : G →* SL(2, ℂ)) : coordinateRing G →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) ⟨character ρ, ρ, rfl⟩).comp (coordinateRing G).val

theorem evalCharacter_congr {ρ σ : G →* SL(2, ℂ)} (h : character ρ = character σ) :
    evalCharacter ρ = evalCharacter σ := by
  ext f
  exact congrArg f.1 (Subtype.ext h)

theorem adjoin_range_regularTraceFunction :
    Algebra.adjoin ℂ (Set.range (regularTraceFunction G)) = ⊤ := by
  refine Subalgebra.map_injective (f := (coordinateRing G).val) Subtype.val_injective ?_
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
  rfl

/-- The traces of a reducible representation are two on commutators. -/
theorem IsReducible.trace_commutator {σ : G →* SL(2, ℂ)} (h : IsReducible σ) (a b : G) :
    character σ ⁅a, b⁆ = 2 := by
  obtain ⟨l, hl⟩ := h.exists_character_eq
  rw [hl, map_commutatorElement, commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)]
  norm_num

/-- Where an analytic family of representations is analytic, so is every regular function on it. -/
theorem analyticOnNhd_evalCharacter {U : Set ℂ} {ρ : ℂ → G →* SL(2, ℂ)}
    (han : ∀ g i j, AnalyticOnNhd ℂ (fun u => (ρ u g).1 i j) U) (f : coordinateRing G) :
    AnalyticOnNhd ℂ (fun u => evalCharacter (ρ u) f) U := by
  obtain ⟨f, hf⟩ := f
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨g, rfl⟩ := hf
    show AnalyticOnNhd ℂ (fun u => (ρ u g).1.trace) U
    simp only [Matrix.trace_fin_two]
    exact (han g 0 0).add (han g 1 1)
  | algebraMap c => exact analyticOnNhd_const
  | add f f' hf hf' h h' => exact h.add h'
  | mul f f' hf hf' h h' => exact h.mul h'

/-- Given the abelian and one other component, irreducible characters lie on the other, and only
on it. -/
theorem exists_component_of_isIrreducible (hG : HasAbelianAndNonabelianComponent G) :
    ∃ Q ∈ componentIdeals G, Q.IsPrime ∧
      (∀ σ : G →* SL(2, ℂ), IsIrreducible σ → ∀ f ∈ Q, evalCharacter σ f = 0) ∧
      ∀ Q' ∈ componentIdeals G, (∃ σ : G →* SL(2, ℂ), IsIrreducible σ ∧
        ∀ f ∈ Q', evalCharacter σ f = 0) → Q' = Q := by
  obtain ⟨P, Q, hPQ, hP, -⟩ := hG
  have hnot : ∀ σ : G →* SL(2, ℂ), IsIrreducible σ → ¬ ∀ f ∈ P, evalCharacter σ f = 0 :=
    fun σ hσ h => hσ.not_character_eq_of_commute ((hP ⟨character σ, σ, rfl⟩).1 h)
  have hQ : Q ∈ componentIdeals G := by simp [hPQ]
  refine ⟨Q, hQ, hQ.1.1, fun σ hσ f hf => ?_, fun Q' hQ' ⟨σ, hσ, h⟩ => ?_⟩
  · obtain ⟨p, hp, hp'⟩ : ∃ p ∈ P, evalCharacter σ p ≠ 0 := by
      simpa only [not_forall, exists_prop] using hnot σ hσ
    have h0 : p * f = 0 := by
      have hmem : p * f ∈ sInf (minimalPrimes (coordinateRing G)) := by
        rw [show minimalPrimes (coordinateRing G) = {P, Q} from hPQ, Submodule.mem_sInf]
        rintro I (rfl | rfl)
        exacts [Ideal.mul_mem_right _ _ hp, Ideal.mul_mem_left _ _ hf]
      have : IsReduced (coordinateRing G) :=
        isReduced_of_injective (coordinateRing G).val Subtype.val_injective
      rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hmem
      exact (mem_nilradical.1 hmem).eq_zero
    have := congrArg (evalCharacter σ) h0
    rw [map_mul, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hp'
  · rcases (by simpa [hPQ] using hQ' : Q' = P ∨ Q' = Q) with rfl | rfl
    exacts [absurd h (hnot σ hσ), rfl]

section Family

variable {μ : G} {U : Set ℂ} {ρ₀ : ℂ → G →* SL(2, ℂ)}

/-- A continuous function with values in a finite set near a point is constant near it. -/
private theorem eventually_eq_of_forall_mem_finset {y : ℂ → ℂ} {z : ℂ} (hy : ContinuousAt y z)
    {s : Finset ℂ} (h : ∀ᶠ u in 𝓝 z, y u ∈ s) : ∀ᶠ u in 𝓝 z, y u = y z := by
  filter_upwards [h, hy.eventually (isOpen_compl_iff.2
    (s.erase (y z)).finite_toSet.isClosed |>.mem_nhds (by simp))] with u hu hu'
  by_contra hne
  exact hu' (Finset.mem_erase.2 ⟨hne, hu⟩)

/-- Analytic functions of one variable whose values fill a neighbourhood in `Fin n → ℂ` are at
most one in number. -/
private theorem le_one_of_forall_eventually_exists {n : ℕ} {r : ℝ} (hr : 0 < r)
    {y : Fin n → ℂ → ℂ} (han : ∀ i, AnalyticOnNhd ℂ (y i) (Metric.ball 0 r))
    (h : ∀ N ∈ 𝓝 (0 : ℂ), ∀ᶠ t in 𝓝 (fun i => y i 0), ∃ u ∈ N, ∀ i, y i u = t i) :
    n ≤ 1 := by
  classical
  by_contra! hn
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  set y₀ := fun i => y i 0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (h (Metric.closedBall 0 (r / 2)) (Metric.closedBall_mem_nhds _ (half_pos hr)))
  have hsub : Metric.closedBall (0 : ℂ) (r / 2) ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (half_lt_self hr)
  have hdist : ∀ z : Fin n → ℂ, (∀ i, ‖z i - y₀ i‖ ≤ δ / 2) → dist z y₀ < δ := fun z hz =>
    ((dist_pi_le_iff (half_pos hδ).le).2 fun i => by simpa [dist_eq_norm] using hz i).trans_lt
      (half_lt_self hδ)
  rcases ((han i₀).sub (analyticOnNhd_const (v := y₀ i₀)))
    |>.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) r).isPreconnected with hzero | hne
  · obtain ⟨u, hu, huy⟩ := hball (y := Function.update y₀ i₀ (y₀ i₀ + (δ / 2 : ℝ)))
      (hdist _ fun i => by
        rcases eq_or_ne i i₀ with rfl | hi
        · simp [Complex.norm_real, abs_of_pos hδ]
        · simp [hi, (half_pos hδ).le])
    have h1 := huy i₀
    have h2 : y i₀ u - y₀ i₀ = 0 := hzero (hsub hu)
    rw [Function.update_self] at h1
    simp only [h1, add_sub_cancel_left, Complex.ofReal_eq_zero] at h2
    linarith
  · have hfin : {u ∈ Metric.closedBall (0 : ℂ) (r / 2) | y i₀ u - y₀ i₀ = 0}.Finite := by
      by_contra hinf
      obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
        (isCompact_closedBall _ _) fun u hu => hu.1
      have hfreq : ∃ᶠ u in 𝓝[≠] z, y i₀ u - y₀ i₀ = 0 :=
        (accPt_iff_frequently_nhdsNE.1 hacc).mono fun u hu => hu.2
      have hin : ∀ᶠ u in 𝓝[≠] z, u ∈ Metric.ball (0 : ℂ) r :=
        mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (hsub hz))
      have hout := disjoint_principal_right.1 (mem_codiscreteWithin.1 hne z (hsub hz))
      obtain ⟨u, hu, h1, h2⟩ := (hfreq.and_eventually (Filter.Eventually.and hout hin)).exists
      exact h1 ⟨h2, fun h => h hu⟩
    refine (infinite_of_mem_nhds (y₀ i₁) (Metric.closedBall_mem_nhds _ (half_pos hδ)))
      ((hfin.image (y i₁)).subset fun t ht => ?_)
    obtain ⟨u, hu, huy⟩ := hball (y := Function.update y₀ i₁ t) (hdist _ fun i => by
      rcases eq_or_ne i i₁ with rfl | hi
      · simpa [dist_eq_norm] using Metric.mem_closedBall.1 ht
      · simp [hi, (half_pos hδ).le])
    refine ⟨u, ⟨hu, ?_⟩, (huy i₁).trans (Function.update_self _ _ _)⟩
    show y i₀ u - y₀ i₀ = 0
    rw [huy i₀, Function.update_of_ne (by simp [i₀, i₁]), sub_self]

/-- A function whose values fill a neighbourhood is not constant. -/
private theorem not_eventually_const_of_forall_eventually_exists {y : Fin 1 → ℂ → ℂ}
    (h : ∀ N ∈ 𝓝 (0 : ℂ), ∀ᶠ t in 𝓝 (fun i => y i 0), ∃ u ∈ N, ∀ i, y i u = t i) :
    ¬ ∀ᶠ u in 𝓝 0, y 0 u = y 0 0 := fun hc => by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h _ hc)
  obtain ⟨u, hu, huy⟩ := hball (y := fun _ => y 0 0 + (δ / 2 : ℝ))
    (((dist_pi_le_iff (half_pos hδ).le).2 fun i => by
      simp [Subsingleton.elim i 0, Complex.norm_real, abs_of_pos hδ]).trans_lt (half_lt_self hδ))
  have hu' : y 0 u = y 0 0 := hu
  have := (huy 0).symm.trans hu'
  simp only [add_eq_left, Complex.ofReal_eq_zero] at this
  linarith

/-- A domain integral over polynomials in at most one variable has no two independent elements. -/
private theorem exists_aevalAeval_eq_zero {K : Type} {R : Type*} [Field K] [CommRing R]
    [IsDomain R] [Algebra K R] {n : ℕ} (hn : n ≤ 1) (g : MvPolynomial (Fin n) K →ₐ[K] R)
    (hinj : Function.Injective g) (hint : g.IsIntegral) (a f : R) :
    ∃ q : K[X][X], q ≠ 0 ∧ Polynomial.aevalAeval a f q = 0 := by
  by_contra! hind
  let _ : Algebra (MvPolynomial (Fin n) K) R := g.toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin n) K) R :=
    IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have : FaithfulSMul (MvPolynomial (Fin n) K) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin n) K) R := ⟨hint⟩
  have htr := lift_trdeg_add_eq K (MvPolynomial (Fin n) K) (A := R)
  rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero] at htr
  simp only [Cardinal.lift_natCast, Cardinal.lift_zero, add_zero, Cardinal.mk_fin] at htr
  have hpair : AlgebraicIndependent K ![a, f] := by
    rw [algebraicIndependent_iff]
    intro q hq
    by_contra hq0
    refine hind ((Polynomial.Bivariate.equivMvPolynomial K).symm q) (by simpa using hq0) ?_
    rw [← hq, show MvPolynomial.aeval ![a, f] = (Polynomial.aevalAeval a f).comp
        (Polynomial.Bivariate.equivMvPolynomial K).symm.toAlgHom from
      MvPolynomial.algHom_ext fun i => by
        fin_cases i <;> simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_0,
          Polynomial.Bivariate.equivMvPolynomial_symm_X_1]]
    rfl
  have h2 := hpair.lift_cardinalMk_le_trdeg
  rw [Cardinal.mk_fin, Cardinal.lift_natCast, ← Cardinal.lift_le.{0}, Cardinal.lift_natCast,
    Cardinal.lift_lift, ← htr] at h2
  have : (2 : ℕ) ≤ n := by exact_mod_cast h2
  omega

/-- A nonzero element of a domain integral over polynomials divides a nonzero polynomial. -/
private theorem exists_dvd_of_isIntegral {K : Type*} {R : Type*} [Field K] [CommRing R]
    [IsDomain R] [Algebra K R] {σ : Type*} (g : MvPolynomial σ K →ₐ[K] R)
    (hinj : Function.Injective g) (hint : g.IsIntegral) {x : R} (hx : x ≠ 0) :
    ∃ p, p ≠ 0 ∧ x ∣ g p := by
  let _ : Algebra (MvPolynomial σ K) R := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial σ K) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  exact (IsIntegral.isAlgebraic (hint x)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hx)

/-- At the start of the family a meridian and an element moving its fixed line generate an
irreducible pair. -/
private theorem exists_trace_commutator_ne_two
    (hμ : (ρ₀ 0 μ).1 = !![1, 1; 0, 1]) (hirr : IsIrreducible (ρ₀ 0)) :
    ∃ g, character (ρ₀ 0) ⁅μ, g⁆ ≠ 2 := by
  obtain ⟨g, hg⟩ : ∃ g, (ρ₀ 0 g).1 1 0 ≠ 0 := by
    by_contra h
    push Not at h
    refine hirr ⟨![1, 0], fun he => by simpa using congrFun he 0, fun g =>
      ⟨(ρ₀ 0 g).1 0 0, ?_⟩⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h g]
  refine ⟨g, fun h => hg ?_⟩
  have hd := (ρ₀ 0 g).2
  rw [Matrix.det_fin_two] at hd
  rw [character, map_commutatorElement, commutatorElement_def, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv, hμ,
    Matrix.adjugate_fin_two_of, Matrix.adjugate_fin_two, Matrix.trace_fin_two] at h
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h
  have : (ρ₀ 0 g).1 1 0 ^ 2 = 0 := by linear_combination h - 2 * hd
  simpa using this

section Noether

variable {Q : Ideal (coordinateRing G)} {n : ℕ}
  {g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] coordinateRing G ⧸ Q} {Y : Fin n → coordinateRing G}
  (hQfam : ∀ f ∈ Q, ∀ᶠ u in 𝓝 0, evalCharacter (ρ₀ u) f = 0)
  (hY : ∀ i, Ideal.Quotient.mk Q (Y i) = g (MvPolynomial.X i))

include hQfam hY

/-- Near the start the coordinates are reached by the family. -/
private theorem eventually_exists_param [Group.FG G] [Q.IsPrime]
    (hinj : Function.Injective g) (hint : g.IsIntegral)
    (hnear : ∃ T : Finset G, ∀ N ∈ 𝓝 (0 : ℂ), ∃ ε > (0 : ℝ), ∀ σ : G →* SL(2, ℂ),
      (∀ g ∈ T, ‖(σ g).1.trace - (ρ₀ 0 g).1.trace‖ < ε) →
        ∃ u ∈ N, u ∈ U ∧ ∃ A : SL(2, ℂ), ∀ g, σ g = A * ρ₀ u g * A⁻¹)
    {N : Set ℂ} (hN : N ∈ 𝓝 0) :
    ∀ᶠ t in 𝓝 (fun i => evalCharacter (ρ₀ 0) (Y i)),
      ∃ u ∈ N, ∀ i, evalCharacter (ρ₀ u) (Y i) = t i := by
  classical
  obtain ⟨T, hT⟩ := hnear
  obtain ⟨ε, hε, hTε⟩ := hT N hN
  have hft : Algebra.FiniteType ℂ (coordinateRing G) := finiteType_coordinateRing_of_fg
  have : Algebra.FiniteType ℂ (coordinateRing G ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ Q) Ideal.Quotient.mk_surjective
  let φ₀ : coordinateRing G ⧸ Q →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ Q (evalCharacter (ρ₀ 0)) fun f hf => (hQfam f hf).self_of_nhds
  have hev : (fun i => φ₀ (g (MvPolynomial.X i))) = fun i => evalCharacter (ρ₀ 0) (Y i) :=
    funext fun i => by rw [← hY i]; rfl
  rw [← hev]
  filter_upwards [eventually_exists_algHom_near g hinj hint φ₀
    (T.image fun h => Ideal.Quotient.mk Q (regularTraceFunction _ h)) hε] with y hy
  obtain ⟨φ, hφy, hφ⟩ := hy
  obtain ⟨⟨χ, σ, rfl⟩, hσ⟩ := exists_character_of_algHom (φ.comp (Ideal.Quotient.mkₐ ℂ Q))
  obtain ⟨u, huN, -, A, hA⟩ := hTε σ fun h hh => by
    have := hφ _ (Finset.mem_image_of_mem _ hh)
    have h1 : φ (Ideal.Quotient.mk Q (regularTraceFunction _ h)) = character σ h :=
      hσ (regularTraceFunction _ h)
    rw [h1] at this
    exact this
  refine ⟨u, huN, fun i => ?_⟩
  have hχ : character σ = character (ρ₀ u) := funext fun h => by
    show (σ h).1.trace = _
    rw [hA h, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
    rfl
  rw [← hφy i, ← evalCharacter_congr hχ, ← hY i]
  exact (hσ (Y i)).symm

/-- The values of a lift of a polynomial in the coordinates. -/
private theorem eventually_eval_eq (p : MvPolynomial (Fin n) ℂ) (f : coordinateRing G)
    (hf : Ideal.Quotient.mk Q f = g p) :
    ∀ᶠ u in 𝓝 0,
      MvPolynomial.eval (fun i => evalCharacter (ρ₀ u) (Y i)) p = evalCharacter (ρ₀ u) f := by
  have hg : g = (Ideal.Quotient.mkₐ ℂ Q).comp (MvPolynomial.aeval Y) :=
    MvPolynomial.algHom_ext fun i => by simpa using (hY i).symm
  have hmem : f - MvPolynomial.aeval Y p ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, hf, hg]
    rfl
  filter_upwards [hQfam _ hmem] with u hu
  rw [map_sub, sub_eq_zero] at hu
  rw [hu, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

/-- A function outside the component vanishes along the family only at isolated points. -/
private theorem mem_of_eventually_eq_zero [Q.IsPrime] (hn : n ≤ 1)
    (hinj : Function.Injective g) (hint : g.IsIntegral)
    (han : ∀ i, AnalyticAt ℂ (fun u => evalCharacter (ρ₀ u) (Y i)) 0)
    (hreach : ∀ N ∈ 𝓝 (0 : ℂ), ∀ᶠ t in 𝓝 (fun i => evalCharacter (ρ₀ 0) (Y i)),
      ∃ u ∈ N, ∀ i, evalCharacter (ρ₀ u) (Y i) = t i)
    {f : coordinateRing G} (hf : ∀ᶠ u in 𝓝 0, evalCharacter (ρ₀ u) f = 0) : f ∈ Q := by
  classical
  by_contra hfQ
  obtain ⟨p, hp0, b, hb⟩ := exists_dvd_of_isIntegral g hinj hint
    (x := Ideal.Quotient.mk Q f) fun h => hfQ (Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hp : ∀ᶠ u in 𝓝 0, MvPolynomial.eval (fun i => evalCharacter (ρ₀ u) (Y i)) p = 0 := by
    filter_upwards [hf, eventually_eval_eq hQfam hY p (f * b) ((map_mul _ _ _).trans hb.symm)]
      with u hu hu'
    rw [hu', map_mul, hu, zero_mul]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · obtain ⟨c, hc⟩ := MvPolynomial.C_surjective (Fin 0) p
    have h := hp.self_of_nhds
    rw [← hc, MvPolynomial.eval_C] at h
    exact hp0 (by rw [← hc, h, map_zero])
  · set p' := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : ℂ[X])) p with hp'
    have hev : ∀ t : ℂ, p'.eval t = MvPolynomial.eval (fun _ => t) p := fun t => by
      rw [hp', ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      simp [MvPolynomial.aeval_def]
    have hp'0 : p' ≠ 0 := fun h => hp0 (MvPolynomial.funext fun x => by
      rw [show x = fun _ => x 0 from funext fun i => congrArg x (Subsingleton.elim i 0), ← hev, h,
        Polynomial.eval_zero, map_zero])
    have hroot : ∀ᶠ u in 𝓝 0, evalCharacter (ρ₀ u) (Y 0) ∈ p'.roots.toFinset := by
      filter_upwards [hp] with u hu
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp'0, Polynomial.IsRoot, hev, ← hu]
      exact congrArg (fun y => MvPolynomial.eval y p)
        (funext fun i => by rw [Subsingleton.elim i 0])
    exact not_eventually_const_of_forall_eventually_exists hreach
      (eventually_eq_of_forall_mem_finset (han 0).continuousAt hroot)

end Noether

/-- The second component is the curve of the family: what vanishes along the family vanishes on
it, and every regular function is algebraic on it over the trace of the meridian. -/
theorem exists_component_of_family [Group.FG G] (hG : HasAbelianAndNonabelianComponent G)
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (han : ∀ g i j, AnalyticOnNhd ℂ (fun u => (ρ₀ u g).1 i j) U)
    (hμ : ∀ u ∈ U, (ρ₀ u μ).1 = !![Complex.exp (u / 2), 1; 0, Complex.exp (-(u / 2))])
    (hirr : IsIrreducible (ρ₀ 0))
    (hnear : ∃ T : Finset G, ∀ N ∈ 𝓝 (0 : ℂ), ∃ ε > (0 : ℝ), ∀ σ : G →* SL(2, ℂ),
      (∀ g ∈ T, ‖(σ g).1.trace - (ρ₀ 0 g).1.trace‖ < ε) →
        ∃ u ∈ N, u ∈ U ∧ ∃ A : SL(2, ℂ), ∀ g, σ g = A * ρ₀ u g * A⁻¹) :
    ∃ Q ∈ componentIdeals G, Q.IsPrime ∧
      (∀ σ : G →* SL(2, ℂ), IsIrreducible σ → ∀ f ∈ Q, evalCharacter σ f = 0) ∧
      (∀ f, f ∈ Q ↔ ∀ᶠ u in 𝓝 0, evalCharacter (ρ₀ u) f = 0) ∧
      ∀ f, ∃ q : ℂ[X][X], q ≠ 0 ∧ Polynomial.aevalAeval (regularTraceFunction _ μ) f q ∈ Q := by
  obtain ⟨Q, hQ, hQp, hirrQ, -⟩ := exists_component_of_isIrreducible hG
  have hμ0 : (ρ₀ 0 μ).1 = !![1, 1; 0, 1] := by simp [hμ 0 h0]
  obtain ⟨g₀, hg₀⟩ := exists_trace_commutator_ne_two hμ0 hirr
  have han' := analyticOnNhd_evalCharacter han
  -- the family is irreducible near `0`, so lies in the component
  have hQfam : ∀ f ∈ Q, ∀ᶠ u in 𝓝 0, evalCharacter (ρ₀ u) f = 0 := fun f hf => by
    filter_upwards [(han' (regularTraceFunction _ ⁅μ, g₀⁆) 0
      h0).continuousAt.eventually_ne hg₀] with u hu
    exact hirrQ _ (fun h => hu (h.trace_commutator μ g₀)) f hf
  have hft : Algebra.FiniteType ℂ (coordinateRing G) := finiteType_coordinateRing_of_fg
  have : Algebra.FiniteType ℂ (coordinateRing G ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ Q) Ideal.Quotient.mk_surjective
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℂ (coordinateRing G ⧸ Q)
  choose Y hY using fun i => Ideal.Quotient.mk_surjective (g (MvPolynomial.X i))
  have hreach := fun N (hN : N ∈ 𝓝 (0 : ℂ)) =>
    eventually_exists_param hQfam hY hinj hint hnear hN
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0
  have hn : n ≤ 1 :=
    le_one_of_forall_eventually_exists hr (fun i => (han' (Y i)).mono hrU) hreach
  refine ⟨Q, hQ, hQp, hirrQ, fun f => ⟨hQfam f, mem_of_eventually_eq_zero hQfam hY hn hinj hint
    (fun i => han' (Y i) 0 h0) hreach⟩, fun f => ?_⟩
  obtain ⟨q, hq0, hq⟩ := exists_aevalAeval_eq_zero hn g hinj hint
    (Ideal.Quotient.mk Q (regularTraceFunction _ μ)) (Ideal.Quotient.mk Q f)
  refine ⟨q, hq0, Ideal.Quotient.eq_zero_iff_mem.1 (Eq.trans ?_ hq)⟩
  exact DFunLike.congr_fun
    (show (Ideal.Quotient.mkₐ ℂ Q).comp (Polynomial.aevalAeval (regularTraceFunction _ μ) f) =
        Polynomial.aevalAeval (Ideal.Quotient.mk Q (regularTraceFunction _ μ))
          (Ideal.Quotient.mk Q f) from
      Polynomial.algHom_ext' (Polynomial.algHom_ext (by simp)) (by simp)) q

end Family

end Canon.CharacterVariety
