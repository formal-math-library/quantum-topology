/-
Algebraic points of real zero sets of rational polynomials.
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Topology.Instances.Rat

/-!
# Algebraic points are dense in zero sets of rational polynomials

A real point is a point over `ℚ(t)(θ)`, with `t` algebraically independent and `θ` a simple root of
a
polynomial over `ℚ(t)`.  The simple root moves continuously with `t`, so the elements of this field
are germs of functions at `t` which take algebraic values at rational arguments, and near every
common real zero of rational polynomials there are zeros in the field of one real algebraic number.

## Main results

* `LowDimensionalTopology.exists_algebraic_zero_near`: algebraic zeros are dense in the common real zero set
  of any set of polynomials with rational coefficients.
* `LowDimensionalTopology.exists_zero_near_aeval_root`: these are rational polynomials in one simple root.
-/

open Filter Topology Polynomial IntermediateField

noncomputable section

namespace LowDimensionalTopology

/-- Near a simple real root the values of a polynomial change sign. -/
theorem exists_sign_change_of_simple_root {p : ℝ[X]} {x : ℝ} (hx : p.eval x = 0)
    (hx' : p.derivative.eval x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, x - ε < a ∧ a < x ∧ x < b ∧ b < x + ε ∧ p.eval a * p.eval b < 0 := by
  have hs := hasDerivAt_iff_tendsto_slope.1 (p.hasDerivAt x)
  set d := p.derivative.eval x
  have hne : ∀ᶠ y in 𝓝[≠] x, 0 < slope (fun y => p.eval y) x y * d :=
    (hs.mul_const d).eventually_const_lt (mul_self_pos.2 hx')
  have hl : ∀ᶠ y in 𝓝[<] x, 0 < slope (fun y => p.eval y) x y * d ∧ x - ε < y :=
    (hne.filter_mono (nhdsWithin_mono _ fun _ h => ne_of_lt h)).and
      (Eventually.filter_mono nhdsWithin_le_nhds (eventually_gt_nhds (by linarith)))
  have hr : ∀ᶠ y in 𝓝[>] x, 0 < slope (fun y => p.eval y) x y * d ∧ y < x + ε :=
    (hne.filter_mono (nhdsWithin_mono _ fun _ h => ne_of_gt h)).and
      (Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (by linarith)))
  obtain ⟨a, ⟨ha, ha'⟩, hax⟩ := (hl.and self_mem_nhdsWithin).exists
  obtain ⟨b, ⟨hb, hb'⟩, hbx⟩ := (hr.and self_mem_nhdsWithin).exists
  refine ⟨a, b, ha', hax, hbx, hb', ?_⟩
  simp only [slope_def_field, hx, sub_zero] at ha hb
  have hneg : p.eval a * d < 0 := by
    have := mul_neg_of_pos_of_neg ha (sub_neg.2 (Set.mem_Iio.1 hax))
    rwa [mul_right_comm, div_mul_cancel₀ _ (sub_ne_zero.2 (ne_of_lt (Set.mem_Iio.1 hax)))] at this
  have hpos : 0 < p.eval b * d := by
    have := mul_pos hb (sub_pos.2 (Set.mem_Ioi.1 hbx))
    rwa [mul_right_comm, div_mul_cancel₀ _ (sub_ne_zero.2 (ne_of_gt (Set.mem_Ioi.1 hbx)))] at this
  nlinarith [mul_neg_of_neg_of_pos hneg hpos, mul_self_pos.2 hx']

/-- Rational functions of an algebraically independent family `t`, as germs of functions at `t`
that converge to their values and are algebraic at algebraic arguments. -/
private theorem exists_germHom {κ : Type*} {t : κ → ℝ} (ht : AlgebraicIndependent ℚ t) :
    ∃ φ : IntermediateField.adjoin ℚ (Set.range t) → (κ → ℝ) → ℝ,
      (∀ a b, φ (a + b) =ᶠ[𝓝 t] φ a + φ b) ∧ (∀ a b, φ (a * b) =ᶠ[𝓝 t] φ a * φ b) ∧
      φ 0 =ᶠ[𝓝 t] 0 ∧ φ 1 =ᶠ[𝓝 t] 1 ∧
      (∀ a, Tendsto (φ a) (𝓝 t) (𝓝 (a : ℝ))) ∧
      ∀ a u, (∀ k, IsAlgebraic ℚ (u k)) → IsAlgebraic ℚ (φ a u) := by
  classical
  have hrep (a : IntermediateField.adjoin ℚ (Set.range t)) :
      ∃ r s : MvPolynomial κ ℚ, MvPolynomial.aeval t s ≠ 0 ∧
        (a : ℝ) = MvPolynomial.aeval t r / MvPolynomial.aeval t s := by
    obtain ⟨r, s, h⟩ := (mem_adjoin_range_iff ℚ t _).1 a.2
    by_cases hs : MvPolynomial.aeval t s = 0
    · exact ⟨0, 1, by simp, by simpa [hs] using h⟩
    · exact ⟨r, s, hs, h⟩
  choose num den hden hval using hrep
  have hcont (p : MvPolynomial κ ℚ) :
      Continuous fun u : κ → ℝ => MvPolynomial.aeval u p := by
    induction p using MvPolynomial.induction_on with
    | C r => simpa using continuous_const
    | add p q hp hq => simpa [Pi.add_def] using hp.add hq
    | mul_X p i hp => simpa [Pi.mul_def] using hp.mul (continuous_apply i)
  have key (a : IntermediateField.adjoin ℚ (Set.range t)) (r s : MvPolynomial κ ℚ)
      (hs : MvPolynomial.aeval t s ≠ 0)
      (h : (a : ℝ) = MvPolynomial.aeval t r / MvPolynomial.aeval t s) :
      (fun u => MvPolynomial.aeval u (num a) / MvPolynomial.aeval u (den a)) =ᶠ[𝓝 t]
        fun u => MvPolynomial.aeval u r / MvPolynomial.aeval u s := by
    have heq : num a * s = r * den a :=
      (algebraicIndependent_iff_injective_aeval.1 ht) (by
        simpa using (div_eq_div_iff (hden a) hs).1 ((hval a).symm.trans h))
    filter_upwards [(hcont (den a)).continuousAt.eventually_ne (hden a),
      (hcont s).continuousAt.eventually_ne hs] with u hu hu'
    rw [div_eq_div_iff hu hu', ← map_mul, ← map_mul, heq]
  refine ⟨fun a u => MvPolynomial.aeval u (num a) / MvPolynomial.aeval u (den a),
    fun a b => ?_, fun a b => ?_, ?_, ?_, fun a => ?_, fun a u hu => ?_⟩
  · refine (key (a + b) (num a * den b + num b * den a) (den a * den b)
      (by simp [hden a, hden b]) ?_).trans ?_
    · simp [hval a, hval b, div_add_div _ _ (hden a) (hden b), mul_comm]
    · filter_upwards [(hcont (den a)).continuousAt.eventually_ne (hden a),
        (hcont (den b)).continuousAt.eventually_ne (hden b)] with u hu hu'
      simp [div_add_div _ _ hu hu', mul_comm]
  · refine (key (a * b) (num a * num b) (den a * den b)
      (by simp [hden a, hden b]) ?_).trans ?_
    · simp [hval a, hval b, div_mul_div_comm]
    · exact Eventually.of_forall fun u => by simp [div_mul_div_comm]
  · exact (key 0 0 1 (by simp) (by simp)).trans (Eventually.of_forall fun u => by simp)
  · exact (key 1 1 1 (by simp) (by simp)).trans (Eventually.of_forall fun u => by simp)
  · rw [hval a]
    exact (hcont (num a)).continuousAt.div (hcont (den a)).continuousAt (hden a)
  · have h (p : MvPolynomial κ ℚ) : MvPolynomial.aeval u p ∈ algebraicClosure ℚ ℝ := by
      induction p using MvPolynomial.induction_on with
      | C r => simpa only [MvPolynomial.aeval_C] using (algebraicClosure ℚ ℝ).algebraMap_mem r
      | add p q hp hq => simpa using add_mem hp hq
      | mul_X p i hp => simpa using mul_mem hp (mem_algebraicClosure_iff'.2 (hu i).isIntegral)
    exact mem_algebraicClosure_iff.1 (div_mem (h _) (h _))

/-- Rational points are algebraic and near every finite family. -/
private theorem exists_algebraic_mem_nhds {κ : Type*} [Finite κ] {t : κ → ℝ} {V : Set (κ → ℝ)}
    (hV : V ∈ 𝓝 t) : ∃ u ∈ V, ∀ k, IsAlgebraic ℚ (u k) := by
  obtain ⟨u, hu⟩ := (DenseRange.piMap fun _ : κ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds hV
  exact ⟨_, hu, fun k => by simpa using isAlgebraic_algebraMap (A := ℝ) (u k)⟩

/-- Algebraic zeros are dense in the common real zero set of rational polynomials. -/
theorem exists_algebraic_zero_near {ι : Type*} [Finite ι] (S : Set (MvPolynomial ι ℚ))
    (z : ι → ℝ) (hz : ∀ f ∈ S, MvPolynomial.aeval z f = 0) {U : Set (ι → ℝ)} (hU : U ∈ 𝓝 z) :
    ∃ w ∈ U, (∀ f ∈ S, MvPolynomial.aeval w f = 0) ∧ ∀ i, IsAlgebraic ℚ (w i) := by
  classical
  obtain ⟨b, -, ⟨hb, hbs⟩, hmax⟩ := exists_maximal_algebraicIndependent (R := ℚ) (∅ : Set ℝ)
    (Set.range z) (Set.empty_subset _) ((algebraicIndependent_empty_iff ℚ ℝ).2
      (algebraMap ℚ ℝ).injective)
  have : Finite b := ((Set.finite_range z).subset hbs).to_subtype
  set t : b → ℝ := Subtype.val
  have hbt : AlgebraicIndependent ℚ t := hb
  set K := IntermediateField.adjoin ℚ (Set.range t)
  have hint : ∀ x ∈ Set.range z, IsIntegral K x := fun x hx => by
    by_cases hxb : x ∈ b
    · exact isIntegral_algebraMap (x := (⟨x, subset_adjoin ℚ _ ⟨⟨x, hxb⟩, rfl⟩⟩ : K))
    · refine IsAlgebraic.isIntegral (IntermediateField.isAlgebraic_adjoin_iff.2 ?_)
      rw [Subtype.range_coe]
      by_contra htr
      have hins := hmax
          ⟨AlgebraicIndepOn.insert hb (by rw [Transcendental, Set.image_id]; exact htr),
        Set.insert_subset hx hbs⟩ (Set.subset_insert x b)
      exact hxb (hins (Set.mem_insert x b))
  set E := IntermediateField.adjoin K (Set.range z)
  have : Finite (Set.range z) := (Set.finite_range z).to_subtype
  have : FiniteDimensional K E := finiteDimensional_adjoin hint
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K E
  have hαi : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hQ (i : ι) : ∃ Q : K[X], Polynomial.aeval (α : ℝ) Q = z i := by
    have hmem : (⟨z i, subset_adjoin K _ ⟨i, rfl⟩⟩ : E) ∈ Algebra.adjoin K {α} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαi.isAlgebraic, hα]
      exact Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨Q, hQ⟩ := hmem
    exact ⟨Q, (Polynomial.aeval_algHom_apply E.val α Q).trans (congrArg Subtype.val hQ)⟩
  choose Q hQ using hQ
  obtain ⟨φ, hadd, hmul, h0, h1, hlim, halg⟩ := exists_germHom hbt
  let Φ : K →+* Germ (𝓝 t) ℝ :=
    { toFun := fun a => (φ a : Germ (𝓝 t) ℝ)
      map_one' := Germ.coe_eq.2 h1
      map_mul' := fun a c => Germ.coe_eq.2 (hmul a c)
      map_zero' := Germ.coe_eq.2 h0
      map_add' := fun a c => Germ.coe_eq.2 (hadd a c) }
  set P := minpoly K (α : ℝ)
  have hαC : IsIntegral K (α : ℝ) := hαi.map E.val
  have hd : 0 < P.natDegree := minpoly.natDegree_pos hαC
  let Pu : (b → ℝ) → ℝ[X] := fun u =>
    X ^ P.natDegree + ∑ j ∈ Finset.range P.natDegree, C (φ (P.coeff j) u) * X ^ j
  have hPu (u) : (Pu u).Monic ∧ (Pu u).natDegree = P.natDegree := by
    have hlt : (∑ j ∈ Finset.range P.natDegree, C (φ (P.coeff j) u) * X ^ j).degree <
        (P.natDegree : WithBot ℕ) := by
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_)
      exact fun j hj => (degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hj))
    exact ⟨monic_X_pow_add hlt, natDegree_eq_of_degree_eq_some
      ((degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow])).trans (degree_X_pow _))⟩
  have heval (u x) : (Pu u).eval x =
      x ^ P.natDegree + ∑ j ∈ Finset.range P.natDegree, φ (P.coeff j) u * x ^ j := by
    simp [Pu, eval_finsetSum]
  have hmap (x : ℝ) : (P.map (algebraMap K ℝ)).eval x =
      x ^ P.natDegree + ∑ j ∈ Finset.range P.natDegree, (P.coeff j : ℝ) * x ^ j := by
    conv_lhs => rw [show P = _ from (minpoly.monic hαC).as_sum]
    simp [IntermediateField.algebraMap_apply, P]
  have hlimx (x : ℝ) : Tendsto (fun u => (Pu u).eval x) (𝓝 t)
      (𝓝 ((P.map (algebraMap K ℝ)).eval x)) := by
    simp_rw [heval, hmap]
    exact tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ => (hlim _).mul_const _)
  have hαroot : (P.map (algebraMap K ℝ)).eval (α : ℝ) = 0 := by
    simp [P, eval_map, ← aeval_def]
  have hαsimple : (P.map (algebraMap K ℝ)).derivative.eval (α : ℝ) ≠ 0 := by
    have h := (minpoly.irreducible hαC).separable.aeval_derivative_ne_zero (x := (α : ℝ))
      (minpoly.aeval K _)
    simpa [P, derivative_map, eval_map, ← aeval_def] using h
  have hnear {ε : ℝ} (hε : 0 < ε) : ∀ᶠ u in 𝓝 t, ∃ r ∈ (Pu u).roots, dist r (α : ℝ) < ε := by
    obtain ⟨a, c, ha, hax, hxc, hc, hsign⟩ := exists_sign_change_of_simple_root hαroot hαsimple hε
    filter_upwards [((hlimx a).mul (hlimx c)).eventually_lt_const hsign] with u hu
    have hcont := (Pu u).continuous.continuousOn (s := Set.Icc a c)
    obtain ⟨r, hr, hr0⟩ : ∃ r ∈ Set.Icc a c, (Pu u).eval r = 0 := by
      rcases mul_neg_iff.1 hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact intermediate_value_Icc' (hax.trans hxc).le hcont ⟨h₂.le, h₁.le⟩
      · exact intermediate_value_Icc (hax.trans hxc).le hcont ⟨h₁.le, h₂.le⟩
    refine ⟨r, mem_roots'.2 ⟨(hPu u).1.ne_zero, hr0⟩, ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  let θ : (b → ℝ) → ℝ := fun u => if h : (Pu u).roots.toFinset.Nonempty then
    ((Pu u).roots.toFinset.exists_min_image (fun r => dist r (α : ℝ)) h).choose else α
  have hθspec {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ u in 𝓝 t, θ u ∈ (Pu u).roots ∧ dist (θ u) (α : ℝ) < ε := by
    filter_upwards [hnear hε] with u hu
    obtain ⟨r, hr, hrd⟩ := hu
    have hne : (Pu u).roots.toFinset.Nonempty := ⟨r, Multiset.mem_toFinset.2 hr⟩
    obtain ⟨h₁, h₂⟩ :=
      ((Pu u).roots.toFinset.exists_min_image (fun r => dist r (α : ℝ)) hne).choose_spec
    simp only [θ, dif_pos hne]
    exact ⟨Multiset.mem_toFinset.1 h₁, (h₂ r (Multiset.mem_toFinset.2 hr)).trans_lt hrd⟩
  have hθlim : Tendsto θ (𝓝 t) (𝓝 (α : ℝ)) :=
    Metric.tendsto_nhds.2 fun ε hε => (hθspec hε).mono fun u hu => hu.2
  have hθ : ∀ᶠ u in 𝓝 t, θ u ∈ (Pu u).roots := (hθspec one_pos).mono fun u hu => hu.1
  let W : (b → ℝ) → ι → ℝ := fun u i =>
    ∑ j ∈ Finset.range ((Q i).natDegree + 1), φ ((Q i).coeff j) u * θ u ^ j
  have hWlim : Tendsto W (𝓝 t) (𝓝 z) := tendsto_pi_nhds.2 fun i => by
    have := tendsto_finsetSum (Finset.range ((Q i).natDegree + 1))
      fun j _ => (hlim ((Q i).coeff j)).mul (hθlim.pow j)
    rw [← hQ i, aeval_eq_sum_range]
    simpa [W, Algebra.smul_def, IntermediateField.algebraMap_apply] using this
  let θg : Germ (𝓝 t) ℝ := (θ : Germ (𝓝 t) ℝ)
  have hkill : eval₂ Φ θg P = 0 := by
    rw [show P = _ from (minpoly.monic hαC).as_sum]
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C]
    show ((θ : Germ (𝓝 t) ℝ) ^ P.natDegree + ∑ j ∈ Finset.range P.natDegree,
      (φ (P.coeff j) : Germ (𝓝 t) ℝ) * (θ : Germ (𝓝 t) ℝ) ^ j) = 0
    rw [← Germ.coe_coeRingHom]
    simp only [← map_pow, ← map_mul, ← map_sum, ← map_add]
    refine Germ.coe_eq.2 (hθ.mono fun u hu => ?_)
    simpa [heval] using (mem_roots'.1 hu).2
  have hW (i : ι) : (fun u => W u i : Germ (𝓝 t) ℝ) = eval₂ Φ θg (Q i) := by
    rw [eval₂_eq_sum_range]
    show _ = ∑ j ∈ Finset.range ((Q i).natDegree + 1),
      (φ ((Q i).coeff j) : Germ (𝓝 t) ℝ) * (θ : Germ (𝓝 t) ℝ) ^ j
    rw [← Germ.coe_coeRingHom]
    simp only [← map_pow, ← map_mul, ← map_sum]
    exact congrArg _ (funext fun u => by simp [W])
  have hzero (f) (hf : f ∈ S) : ∀ᶠ u in 𝓝 t, MvPolynomial.aeval (W u) f = 0 := by
    let F : K[X] := MvPolynomial.aeval Q f
    have hdvd : P ∣ F := minpoly.dvd K _ (by
      have h := MvPolynomial.comp_aeval_apply Q ((Polynomial.aeval (α : ℝ)).restrictScalars ℚ) f
      simpa [F, hQ, hz f hf] using h)
    obtain ⟨C', hC'⟩ := hdvd
    have hF : eval₂RingHom Φ θg F = 0 := by
      simp [hC', hkill]
    have hcomp (g : MvPolynomial ι ℚ) : eval₂RingHom Φ θg (MvPolynomial.aeval Q g) =
        ((fun u => MvPolynomial.aeval (W u) g : (b → ℝ) → ℝ) : Germ (𝓝 t) ℝ) := by
      induction g using MvPolynomial.induction_on with
      | C r => simpa [F, Pi.algebraMap_def] using RingHom.congr_fun (RingHom.ext_rat
          ((eval₂RingHom Φ θg).comp (algebraMap ℚ K[X]))
          ((Germ.coeRingHom (𝓝 t)).comp (algebraMap ℚ ((b → ℝ) → ℝ)))) r
      | add p q hp hq =>
        simp only [map_add, hp, hq]
        exact (Germ.coe_add _ _).symm
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, coe_eval₂RingHom, ← hW, ← Germ.coe_mul]
        exact congrArg _ (funext fun u => by simp)
    exact Germ.coe_eq.1 ((hcomp f).symm.trans hF)
  -- finitely many generators of the ideal suffice
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian (Ideal.span S) :
    (Ideal.span S : Submodule (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)).FG)
  have hzeroI : ∀ f ∈ Ideal.span S, ∀ᶠ u in 𝓝 t, MvPolynomial.aeval (W u) f = 0 := fun f hf =>
    Submodule.span_induction (fun g hg => hzero g hg) (Eventually.of_forall fun u => by simp)
      (fun g g' _ _ hg hg' => by filter_upwards [hg, hg'] with u h h' using by simp [h, h'])
      (fun c g _ hg => by filter_upwards [hg] with u h using by simp [h]) hf
  have hev : ∀ᶠ u in 𝓝 t, W u ∈ U ∧ ∀ g ∈ T, MvPolynomial.aeval (W u) g = 0 :=
    (hWlim.eventually_mem hU).and ((Filter.eventually_all_finset T).2 fun g hg =>
      hzeroI g (hT ▸ Submodule.subset_span hg))
  obtain ⟨u, ⟨⟨huU, huT⟩, huθ⟩, hu⟩ := exists_algebraic_mem_nhds (hev.and hθ)
  refine ⟨W u, huU, fun f hf => ?_, fun i => mem_algebraicClosure_iff.1 ?_⟩
  · have hf' : f ∈ Submodule.span (MvPolynomial ι ℚ) (T : Set (MvPolynomial ι ℚ)) :=
      hT.symm ▸ Ideal.subset_span hf
    exact Submodule.span_induction (fun g hg => huT g hg) (by simp)
      (fun g g' _ _ hg hg' => by simp [hg, hg']) (fun c g _ hg => by simp [hg]) hf'
  · have hθa : θ u ∈ algebraicClosure ℚ ℝ := by
      refine mem_algebraicClosure_iff.2 (IsIntegral.isAlgebraic ?_)
      have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℝ) := algebraicClosure.isAlgebraic ℚ ℝ
      have := Algebra.IsAlgebraic.isIntegral (K := ℚ) (A := algebraicClosure ℚ ℝ)
      refine isIntegral_trans (A := algebraicClosure ℚ ℝ) (θ u) ⟨X ^ P.natDegree +
        ∑ j ∈ Finset.range P.natDegree,
          C ⟨φ (P.coeff j) u, mem_algebraicClosure_iff.2 (halg _ u hu)⟩ * X ^ j, ?_, ?_⟩
      · refine monic_X_pow_add ((degree_sum_le _ _).trans_lt
          ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j hj =>
            (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hj))))
      · simpa [heval, eval₂_finsetSum] using (mem_roots'.1 huθ).2
    exact sum_mem fun j _ => mul_mem (mem_algebraicClosure_iff.2 (halg _ u hu)) (pow_mem hθa _)

/-- Near every common real zero of rational polynomials there is one whose coordinates are rational
polynomials in one real number that is a simple root of a rational polynomial. -/
theorem exists_zero_near_aeval_root {ι : Type*} [Finite ι] (S : Set (MvPolynomial ι ℚ))
    (z : ι → ℝ) (hz : ∀ f ∈ S, MvPolynomial.aeval z f = 0) {U : Set (ι → ℝ)} (hU : U ∈ 𝓝 z) :
    ∃ (p : ℚ[X]) (θ : ℝ) (Q : ι → ℚ[X]),
      aeval θ p = 0 ∧ aeval θ p.derivative ≠ 0 ∧ (fun i => aeval θ (Q i)) ∈ U ∧
        ∀ f ∈ S, MvPolynomial.aeval (fun i => aeval θ (Q i)) f = 0 := by
  obtain ⟨w, hwU, hwS, hw⟩ := exists_algebraic_zero_near S z hz hU
  set E := IntermediateField.adjoin ℚ (Set.range w)
  have : Finite (Set.range w) := (Set.finite_range w).to_subtype
  have : FiniteDimensional ℚ E := finiteDimensional_adjoin fun x hx => by
    obtain ⟨i, rfl⟩ := hx
    exact (hw i).isIntegral
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ E
  have hαi : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hQ (i : ι) : ∃ Q : ℚ[X], Polynomial.aeval (α : ℝ) Q = w i := by
    have hmem : (⟨w i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : E) ∈ Algebra.adjoin ℚ {α} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαi.isAlgebraic, hα]
      exact Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨Q, hQ⟩ := hmem
    exact ⟨Q, (Polynomial.aeval_algHom_apply E.val α Q).trans (congrArg Subtype.val hQ)⟩
  choose Q hQ using hQ
  exact ⟨minpoly ℚ (α : ℝ), α, Q, minpoly.aeval ℚ _,
    (minpoly.irreducible (hαi.map E.val)).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ _),
    by simpa [hQ] using hwU, by simpa [hQ] using hwS⟩

end LowDimensionalTopology

end
