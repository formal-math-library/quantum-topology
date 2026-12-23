/-
The norm is additive on classes forward along one field.
-/
import Canon.Lemmas.CircleFibration.PeriodicLift
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Manifold3.ThurstonNorm.Proofs.CrossingBox
import Canon.Manifold3.ThurstonNorm.Proofs.CrossingCurve
import Canon.Manifold3.ThurstonNorm.Proofs.CrossingEuler
import Canon.Manifold3.ThurstonNorm.Proofs.CrossingTransverse
import Canon.Manifold3.ThurstonNorm.Proofs.FibreEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.DoubleSum

/-!
# The double sum of two cross-sections of one field

Two maps to the circle forward along one field have, after a rotation, transverse levels `S` and
`T`.  Composing each with a staircase of small window and multiplying gives a map that is forward
along the field on the level `-1`, which is `S ∪ T` smoothed along the crossing; a small
perturbation is forward everywhere and keeps that level.  So the fibre of the sum has the sum of
the Euler characteristics of the fibres.

## Main results

* `Circle.windingNumber_mul_exp_comp`, `Circle.exists_forward_same_fibre`
* `Manifold3.exists_eulerChar_add_of_forward`
-/

open scoped Topology Manifold ContDiff Real
open Set Filter Metric

namespace Circle

/-- Turning a map by the exponential of a real function keeps its class. -/
theorem windingNumber_mul_exp_comp {N : Type*} [TopologicalSpace N] {x₀ : N} (g g' : C(N, Circle))
    (f : C(N, ℝ)) (h : ∀ x, g' x = g x * Circle.exp (f x)) (γ : FundamentalGroup N x₀) :
    windingNumber (g' x₀) (FundamentalGroup.map g' x₀ γ) =
      windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) :=
  (windingNumber_eq_of_homotopic_maps ⟨{
    toFun := fun p => g p.2 * Circle.exp ((p.1 : ℝ) * f p.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp [h x] }⟩ γ).symm

section Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- If turning a forward map by the exponential of a function leaves it non-negative along the
field, and positive on a level, a nearby turn is forward everywhere and has the same level. -/
theorem exists_forward_same_fibre {h : M → Circle} {D : M → ℝ} {c : Circle}
    (hh : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (h y : ℂ)) (hD : ContMDiff I 𝓘(ℝ, ℝ) ∞ D)
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hpos : ∀ x, 0 < angularSpeed I h x (v x))
    (hnonneg : ∀ x, 0 ≤ angularSpeed I h x (v x) + realDifferential I D x (v x))
    (hlevel : ∀ x, h x * Circle.exp (D x) = c →
      0 < angularSpeed I h x (v x) + realDifferential I D x (v x)) :
    ∃ f : C(M, ℝ), ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => ((h y * Circle.exp (f y) : Circle) : ℂ)) ∧
      (∀ x, 0 < angularSpeed I (fun y => h y * Circle.exp (f y)) x (v x)) ∧
      (fun y => h y * Circle.exp (f y)) ⁻¹' {c} = (fun y => h y * Circle.exp (D y)) ⁻¹' {c} := by
  have hhc : Continuous h := continuous_induced_rng.2 hh.continuous
  have hGc : Continuous fun y => h y * Circle.exp (D y) :=
    hhc.mul (Circle.exp.continuous.comp hD.continuous)
  have hdc : ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ u →
      Continuous fun x => realDifferential I u x (v x) := fun {u} hu => by
    have h1 : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => realDifferential I u x (v x) := fun x =>
      Manifold.contMDiffAt_mfderiv_apply (hu x) (hv x)
    exact h1.continuous
  let sum : M → ℝ := fun x => angularSpeed I h x (v x) + realDifferential I D x (v x)
  have hsum : Continuous sum := (contMDiff_angularSpeed hh hv).continuous.add (hdc hD)
  -- a cutoff: `0` near the level, `1` near the zeros of the speed
  obtain ⟨κ, hκ0, hκ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
    (isClosed_singleton.preimage hGc) (isClosed_eq hsum continuous_const)
    (s := (fun y => h y * Circle.exp (D y)) ⁻¹' {c}) (t := {x | sum x = 0})
    (disjoint_left.2 fun x h1 h2 => (hlevel x h1).ne' h2)
  let u : M → ℝ := fun x => κ x * D x
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u := κ.contMDiff.mul hD
  let du : M → ℝ := fun x => realDifferential I u x (v x)
  have hzero : ∀ x, sum x = 0 → du x < 0 := fun x hx => by
    have h1 : u =ᶠ[𝓝 x] D := by
      filter_upwards [eventually_nhdsSet_iff_forall.1 hκ1 x hx] with y hy
      simp [u, hy]
    have h2 : du x = realDifferential I D x (v x) := by
      simp only [du, realDifferential, h1.mfderiv_eq]
    simp only [sum] at hx
    linarith [hpos x]
  have hspeedε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, 0 < sum x + -ε * du x := by
    have hC : IsCompact {x | 0 ≤ du x} := (isClosed_le continuous_const (hdc hu)).isCompact
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ {x | 0 ≤ du x}, 0 < sum x + -ε * du x := by
      refine hC.eventually_forall_of_forall_eventually fun y hy => ?_
      refine ((hsum.comp continuous_snd).add
        (continuous_fst.neg.mul ((hdc hu).comp continuous_snd))).continuousAt.eventually_const_lt ?_
      simpa using (hnonneg y).lt_of_ne fun h0 => (hzero y h0.symm).not_ge hy
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with ε hε hε0 x
    rcases le_or_gt 0 (du x) with hx | hx
    · exact hε x hx
    · have := hnonneg x
      nlinarith [mul_pos (show (0 : ℝ) < ε from hε0) (neg_pos.2 hx)]
  obtain ⟨U, hUo, hLU, hU⟩ := eventually_nhdsSet_iff_exists.1 hκ0
  have hlevelε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Uᶜ, h x * Circle.exp (D x + -ε * u x) ≠ c := by
    refine nhdsWithin_le_nhds (hUo.isClosed_compl.isCompact.eventually_forall_of_forall_eventually
      fun y hy => ?_)
    refine ((hhc.comp continuous_snd).mul (Circle.exp.continuous.comp
      ((hD.continuous.comp continuous_snd).add (continuous_fst.neg.mul
        (hu.continuous.comp continuous_snd))))).continuousAt.eventually_ne ?_
    simpa using fun h0 => hy (hLU h0)
  obtain ⟨ε, hεs, hεl⟩ := (hspeedε.and hlevelε).exists
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => D x + -ε * u x :=
    hD.add (contMDiff_const.mul hu)
  refine ⟨⟨fun x => D x + -ε * u x, hf.continuous⟩,
    contMDiff_mul hh (contMDiff_exp_comp hf), fun x => ?_, Set.ext fun x => ?_⟩
  · have h1 := (hD x).mdifferentiableAt (by simp) |>.hasMFDerivAt
    have h2 := ((hu x).mdifferentiableAt (by simp) |>.hasMFDerivAt).const_smul (-ε)
    have h3 : realDifferential I (fun y => D y + -ε * u y) x (v x) =
        realDifferential I D x (v x) + -ε * du x := DFunLike.congr_fun (h1.add h2).mfderiv (v x)
    have h4 := (angularSpeed_mul (hh.of_le (by simp))
      (contMDiff_exp_comp (hf.of_le (by simp))) (x := x) (v x)).trans
      (congrArg (angularSpeed I h x (v x) + ·) (angularSpeed_exp_comp (hf.of_le (by simp)) x (v x)))
    refine (hεs x).trans_eq ?_
    simp only [ContinuousMap.coe_mk]
    rw [h4, h3]
    simp only [sum, add_assoc]
  · by_cases hx : x ∈ U
    · simp [u, hU x hx]
    · simp only [mem_preimage, mem_singleton_iff, ContinuousMap.coe_mk, hεl x hx, false_iff]
      exact fun h0 => hx (hLU h0)

end Perturbation

end Circle

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}

/-- **The fibre of a sum.**  If two classes have maps forward along one field, fibres of the two
classes and of their sum have Euler characteristics `χ`, `η` and `χ + η`, which give the three
norms. -/
theorem exists_eulerChar_add_of_forward (o : Manifold.Orientation (𝓡∂ 3) N) {a b : C(N, Circle)}
    (ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (a y : ℂ))
    (hb : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (b y : ℂ))
    {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hva : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) a x (v x))
    (hvb : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) b x (v x))
    {φ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (a x₀) (FundamentalGroup.map a x₀ γ) = φ γ)
    (hψ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (b x₀) (FundamentalGroup.map b x₀ γ) = ψ γ) :
    ∃ χ η : ℤ, thurstonNormOfHom φ = ((-χ).toNat : ℕ∞) ∧
      thurstonNormOfHom ψ = ((-η).toNat : ℕ∞) ∧
      thurstonNormOfHom (φ * ψ) = ((-(χ + η)).toNat : ℕ∞) ∧
      (0 < χ → Function.Injective φ) ∧ (0 < η → Function.Injective ψ) ∧
      (0 < χ + η → Function.Injective ⇑(φ * ψ)) := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  -- a rotated first map, transverse to the second
  obtain ⟨c, hc⟩ := Circle.exists_transverse_value ha hb fun x _ => ⟨v x, htan x, (hvb x).ne'⟩
  let a' : C(N, Circle) := ⟨fun x => a x * c⁻¹, by fun_prop⟩
  have ha' : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (a' y : ℂ) :=
    Circle.contMDiff_mul ha contMDiff_const
  have hsp : ∀ x X, Circle.angularSpeed (𝓡∂ 3) a' x X = Circle.angularSpeed (𝓡∂ 3) a x X :=
    fun x X => (Circle.angularSpeed_mul (ha.of_le (by simp)) contMDiff_const X).trans
      (by rw [Circle.angularSpeed_const, add_zero])
  have hva' : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) a' x (v x) := fun x => (hsp x _).symm ▸ hva x
  have hφ' : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (a' x₀) (FundamentalGroup.map a' x₀ γ) = φ γ := fun γ =>
    (Circle.windingNumber_mul_exp_comp a a' (ContinuousMap.const N (Complex.arg ((c⁻¹ : Circle) :
        ℂ)))
      (fun x => by
        show a x * c⁻¹ = a x * Circle.exp _
        rw [ContinuousMap.const_apply, Circle.exp_arg]) γ).trans (hφ γ)
  obtain ⟨χ, hχ, hnφ, hiφ⟩ := exists_hasEulerChar_fibre o ha' hv htan hva' hφ' 1
  obtain ⟨η, hη, hnψ, hiψ⟩ := exists_hasEulerChar_fibre o hb hv htan hvb hψ 1
  refine ⟨χ, η, hnφ, hnψ, ?_⟩
  have hK : ∀ x, a' x = 1 → b x = 1 → ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) b x X = 0 ∧
        Circle.angularSpeed (𝓡∂ 3) a' x X ≠ 0 := fun x hxa hxb => by
    obtain ⟨X, h0, h1, h2⟩ := hc x (mul_inv_eq_one.1 hxa) hxb
    exact ⟨X, h0, h1, (hsp x X).symm ▸ h2⟩
  -- the crossing has an Euler characteristic
  have hac : Continuous a' := a'.continuous
  have hbc : Continuous b := b.continuous
  set K : Set N := {x | a' x = 1 ∧ b x = 1}
  have hKone : ∀ {z : Circle}, z = 1 ↔ 0 < (z : ℂ).re ∧ (z : ℂ).im = 0 := fun {z} => by
    refine ⟨fun h => by simp [h], fun ⟨h1, h2⟩ => ?_⟩
    have hn := Circle.normSq_coe z
    rw [Complex.normSq_apply, h2] at hn
    exact Circle.ext (Complex.ext (by simp; nlinarith) (by simp [h2]))
  obtain ⟨cK, hcK⟩ := Canon.exists_hasEulerChar_pairLevel
    (U := {x | 0 < (a' x : ℂ).re} ∩ {x | 0 < (b x : ℂ).re})
    (f := fun x => (a' x : ℂ).im) (g := fun x => (b x : ℂ).im) (C := K)
    ((isOpen_lt continuous_const (Circle.contMDiff_re ha').continuous).inter
      (isOpen_lt continuous_const (Circle.contMDiff_re hb).continuous))
    (Circle.contMDiff_im ha').contMDiffOn (Circle.contMDiff_im hb).contMDiffOn
    (Set.ext fun x => by
      simp only [K, mem_ofPred_eq, mem_inter_iff, hKone]
      tauto)
    (((isClosed_eq hac continuous_const).inter (isClosed_eq hbc continuous_const)).isCompact)
    fun x hx s t => by
      obtain ⟨X, hX0, hXb, hXa⟩ := hK x hx.1 hx.2
      set p : ℝ := t / Circle.angularSpeed (𝓡∂ 3) b x (v x)
      set q : ℝ := (s - p * Circle.angularSpeed (𝓡∂ 3) a' x (v x)) /
        Circle.angularSpeed (𝓡∂ 3) a' x X
      let V : EuclideanSpace ℝ (Fin 3) := v x
      have hexp : ∀ g : N → Circle, Circle.angularSpeed (𝓡∂ 3) g x (p • V + q • X) =
          p * Circle.angularSpeed (𝓡∂ 3) g x V + q * Circle.angularSpeed (𝓡∂ 3) g x X := fun g => by
        simp only [Circle.angularSpeed, map_add, map_smul, smul_eq_mul]; ring
      refine ⟨p • V + q • X, fun hbd => ?_, ?_, ?_⟩
      · have h1 : V 0 = 0 := htan x hbd
        simp [h1, hX0 hbd]
      · refine (Circle.realDifferential_im (ha'.of_le (by simp)) x _).trans ?_
        rw [hx.1, Circle.coe_one, Complex.one_re, one_mul, hexp]
        simp only [q, V, div_mul_cancel₀ _ hXa, add_sub_cancel]
      · refine (Circle.realDifferential_im (hb.of_le (by simp)) x _).trans ?_
        rw [hx.2, Circle.coe_one, Complex.one_re, one_mul, hexp, hXb, mul_zero, add_zero]
        exact div_mul_cancel₀ _ (hvb x).ne'
  -- the box and the window
  obtain ⟨r, hr, hr4, e, he⟩ := Circle.exists_crossing_box ha' hb hv htan hvb hK
  set w : ℝ := r / 2 with hwdef
  have hw : 0 < w := half_pos hr
  have hwr : w < r := half_lt_self hr
  have hw4 : w ≤ 1 / 4 := hwr.le.trans hr4
  let P : ℝ → ℝ := fun t => 2 * π * Canon.stair w (t / (2 * π)) - t
  let Q : ℝ → ℝ := fun t => P (-t)
  have hP : Function.Periodic P (2 * π) := fun t => by
    have := Canon.stair_add_intCast (w := w) (t / (2 * π)) 1
    simp only [P, add_div, div_self Real.two_pi_pos.ne']
    push_cast at this
    rw [this]
    ring
  have hQ : Function.Periodic Q (2 * π) := fun t => by
    simp only [Q, neg_add]
    exact hP.sub_eq (-t)
  have hPs : ContDiff ℝ ∞ P :=
    (contDiff_const.mul ((Canon.contDiff_stair hw hw4).comp (contDiff_id.div_const _))).sub
      contDiff_id
  have hQs : ContDiff ℝ ∞ Q := hPs.comp contDiff_neg
  have hderiv : ∀ t, HasDerivAt P (deriv (Canon.stair w) (t / (2 * π)) - 1) t := fun t => by
    have h := ((((Canon.contDiff_stair hw hw4).differentiable (by simp)) (t / (2 *
        π))).hasDerivAt.comp
      t ((hasDerivAt_id' t).div_const (2 * π))).const_mul (2 * π)
    refine (h.sub (hasDerivAt_id' t)).congr_deriv ?_
    field_simp
  have hderivQ : ∀ t, HasDerivAt Q (-(deriv (Canon.stair w) (-t / (2 * π)) - 1)) t := fun t => by
    exact ((hderiv (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  let D : N → ℝ := fun x => P (Complex.arg (a' x)) - Q (Complex.arg (b x))
  have hD : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ D :=
    (Circle.contMDiff_periodic_arg hP hPs ha').sub (Circle.contMDiff_periodic_arg hQ hQs hb)
  let τ : N → ℝ × ℝ := fun x =>
    (Complex.arg (a' x) / (2 * π), -Complex.arg (b x) / (2 * π))
  have hτ : ∀ x, |(τ x).1| ≤ 1 / 2 ∧ |(τ x).2| ≤ 1 / 2 := fun x => by
    simp only [τ, abs_div, abs_neg, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
    constructor <;> linarith [Complex.abs_arg_le_pi (a' x : ℂ), Complex.abs_arg_le_pi (b x : ℂ)]
  let G : N → Circle := fun x => a' x * b x * Circle.exp (D x)
  have hGexp : ∀ x, G x =
      Circle.exp (2 * π * (Canon.stair w (τ x).1 - Canon.stair w (τ x).2)) := fun x => by
    simp only [G]
    conv_lhs => rw [← Circle.exp_arg (a' x), ← Circle.exp_arg (b x)]
    rw [← Circle.exp_add, ← Circle.exp_add]
    congr 1
    simp only [D, P, Q, τ]
    ring
  set L : Set N := G ⁻¹' {Circle.exp π}
  have hLiff : ∀ x, x ∈ L ↔
      ∃ i : ℤ, Canon.stair w (τ x).1 - Canon.stair w (τ x).2 = i + 1 / 2 := fun x => by
    rw [show x ∈ L ↔ G x = Circle.exp π from Iff.rfl, hGexp, Circle.exp_eq_exp]
    refine exists_congr fun i => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (h.trans (by ring))
  have hrise : ∀ {x : N}, x ∈ L ↔
      |Canon.riseWindow w (τ x).1 - Canon.riseWindow w (τ x).2| = 1 / 2 := fun {x} => by
    have hst : ∀ {t : ℝ}, |t| ≤ 1 / 2 → Canon.stair w t = Canon.riseWindow w t := fun {t} ht => by
      rw [Canon.stair_eq hw hw4 0 (by rw [Int.cast_zero, sub_zero]; linarith)]
      simp
    rw [hLiff, hst (hτ x).1, hst (hτ x).2]
    obtain ⟨ha0, ha1⟩ := Canon.riseWindow_mem_Icc (w := w) (τ x).1
    obtain ⟨hb0, hb1⟩ := Canon.riseWindow_mem_Icc (w := w) (τ x).2
    constructor
    · rintro ⟨i, hi⟩
      have hlo : ((-2 : ℤ) : ℝ) < (i : ℝ) := by push_cast; linarith
      have hhi : (i : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      replace hlo := Int.cast_lt.1 hlo
      replace hhi := Int.cast_lt.1 hhi
      rcases (show i = 0 ∨ i = -1 by omega) with rfl | rfl <;> rw [hi] <;> norm_num
    · intro h
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h with h | h
      · exact ⟨0, by rw [h]; simp⟩
      · exact ⟨-1, by rw [h]; norm_num⟩
  -- the double sum has the sum of the Euler characteristics
  have hτU : ∀ (x : N) (s : ℝ), ‖τ x‖ < s ↔
      |Complex.arg (a' x)| < 2 * π * s ∧ |Complex.arg (b x)| < 2 * π * s := fun x s => by
    simp only [τ, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos, mul_comm s]
  have hzero : ∀ z : Circle, Complex.arg z / (2 * π) = 0 ↔ z = 1 := fun z => by
    rw [div_eq_zero_iff, or_iff_left Real.two_pi_pos.ne']
    exact ⟨fun h => by rw [← Circle.exp_arg z, h, Circle.exp_zero], fun h => by simp [h]⟩
  have hA₁ : ∀ x, a' x = 1 ↔ (τ x).1 = 0 := fun x => (hzero (a' x)).symm
  have hB₁ : ∀ x, b x = 1 ↔ (τ x).2 = 0 := fun x => by
    rw [← hzero (b x)]
    simp only [τ, neg_div, neg_eq_zero]
  have hU₁ : IsOpen {x | ‖τ x‖ < r} := by
    have hc' : 2 * π * r ≤ π := by nlinarith [Real.pi_pos]
    have h := ((Circle.isOpen_setOf_abs_arg_lt hc').preimage hac).inter
      ((Circle.isOpen_setOf_abs_arg_lt hc').preimage hbc)
    rw [show {x | ‖τ x‖ < r} = _ from Set.ext fun x => hτU x r]
    exact h
  have hU₂ : IsOpen {x | w < ‖τ x‖} := by
    have hc' : 2 * π * w < π := by nlinarith [Real.pi_pos]
    have hτle : ∀ x, ‖τ x‖ ≤ w ↔
        |Complex.arg (a' x)| ≤ 2 * π * w ∧ |Complex.arg (b x)| ≤ 2 * π * w := fun x => by
      simp only [τ, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos, mul_comm w]
    rw [show {x | w < ‖τ x‖} = ({x | |Complex.arg (a' x)| ≤ 2 * π * w} ∩
        {x | |Complex.arg (b x)| ≤ 2 * π * w})ᶜ from Set.ext fun x =>
      (not_le.symm.trans (not_congr (hτle x)))]
    exact (((Circle.isClosed_setOf_abs_arg_le hc').preimage hac).inter
      ((Circle.isClosed_setOf_abs_arg_le hc').preimage hbc)).isOpen_compl
  have hoff : ∀ x, w < ‖τ x‖ → ¬(|(τ x).1| ≤ w ∧ |(τ x).2| ≤ w) := fun x hx h =>
    hx.not_ge (max_le h.1 h.2)
  have hEuler : Canon.HasEulerChar L (χ + η) :=
    Canon.HasEulerChar.of_crossing (τ := τ) (A := ⇑a' ⁻¹' {1}) (B := ⇑b ⁻¹' {1})
      (U₁ := {x | ‖τ x‖ < r}) (U₂ := {x | w < ‖τ x‖}) hw hwr
      (isClosed_singleton.preimage hac) (isClosed_singleton.preimage hbc) hU₁ hU₂
      (fun x => (lt_or_ge ‖τ x‖ r).imp id fun h => hwr.trans_le h) (fun _ _ => Iff.rfl) e he
      (fun x _ => hA₁ x) (fun x _ => hB₁ x) (fun _ _ => hrise)
      (fun x hx => by
        rw [hrise, Canon.Sutured.Piece.abs_riseWindow_sub_eq_half_iff hw (hoff x hx)]
        exact or_congr (hA₁ x).symm (hB₁ x).symm)
      (fun x hx hxa hxb => hoff x hx
        ⟨by simp [(hA₁ x).1 hxa, hw.le], by simp [(hB₁ x).1 hxb, hw.le]⟩)
      hcK hχ hη
  -- the speed of `G` is non-negative, and positive on `L`
  have hGs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (G y : ℂ) :=
    Circle.contMDiff_mul (Circle.contMDiff_mul ha' hb) (Circle.contMDiff_exp_comp hD)
  let sa : N → ℝ := fun x => Circle.angularSpeed (𝓡∂ 3) a' x (v x)
  let sb : N → ℝ := fun x => Circle.angularSpeed (𝓡∂ 3) b x (v x)
  let dD : N → ℝ := fun x => Circle.realDifferential (𝓡∂ 3) D x (v x)
  let sG : N → ℝ := fun x => deriv (Canon.stair w) (τ x).1 * sa x +
    deriv (Canon.stair w) (τ x).2 * sb x
  have hdD : ∀ x, dD x = sG x - sa x - sb x := fun x => by
    have hPd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => P (Complex.arg (a' y))) x :=
      (Circle.contMDiff_periodic_arg hP hPs ha' x).mdifferentiableAt (by simp)
    have hQd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => Q (Complex.arg (b y))) x :=
      (Circle.contMDiff_periodic_arg hQ hQs hb x).mdifferentiableAt (by simp)
    have h := (hPd.hasMFDerivAt.sub hQd.hasMFDerivAt).mfderiv
    have h1 := Circle.realDifferential_periodic_arg hP (hPs.differentiable (by simp))
      (ha'.of_le (by simp)) x (v x)
    have h2 := Circle.realDifferential_periodic_arg hQ (hQs.differentiable (by simp))
      (hb.of_le (by simp)) x (v x)
    rw [(hderiv _).deriv] at h1
    rw [(hderivQ _).deriv] at h2
    have h3 : dD x = Circle.realDifferential (𝓡∂ 3) (fun y => P (Complex.arg (a' y))) x (v x) -
        Circle.realDifferential (𝓡∂ 3) (fun y => Q (Complex.arg (b y))) x (v x) :=
      DFunLike.congr_fun h (v x)
    rw [h3, h1, h2]
    simp only [sG, sa, sb, τ]
    ring
  have hsG0 : ∀ x, 0 ≤ sG x := fun x => add_nonneg
    (mul_nonneg (Canon.monotone_stair hw hw4).deriv_nonneg (hva' x).le)
    (mul_nonneg (Canon.monotone_stair hw hw4).deriv_nonneg (hvb x).le)
  have hsGL : ∀ x ∈ L, 0 < sG x := fun x hx => by
    obtain ⟨i, hi⟩ := (hLiff x).1 hx
    have h1 : ∀ n : ℤ, |(τ x).1 - n| < w → 0 < sG x := fun n hn =>
      add_pos_of_pos_of_nonneg (mul_pos (Canon.deriv_stair_pos hw hw4 n hn) (hva' x))
        (mul_nonneg (Canon.monotone_stair hw hw4).deriv_nonneg (hvb x).le)
    have h2 : ∀ n : ℤ, |(τ x).2 - n| < w → 0 < sG x := fun n hn =>
      add_pos_of_nonneg_of_pos (mul_nonneg (Canon.monotone_stair hw hw4).deriv_nonneg (hva' x).le)
        (mul_pos (Canon.deriv_stair_pos hw hw4 n hn) (hvb x))
    rcases Canon.stair_sub_stair_cases hw hw4 hi with ⟨⟨n, hn⟩, -⟩ | ⟨-, n, hn⟩ | ⟨-, n, hn⟩
    · exact h1 n hn
    · exact h1 n (by rw [hn, sub_self, abs_zero]; exact hw)
    · exact h2 n (by rw [hn, sub_self, abs_zero]; exact hw)
  -- the perturbation
  have hab : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => ((a' y * b y : Circle) : ℂ) :=
    Circle.contMDiff_mul ha' hb
  have hspeed : ∀ x, Circle.angularSpeed (𝓡∂ 3) (fun y => a' y * b y) x (v x) = sa x + sb x :=
    fun x => Circle.angularSpeed_mul (ha'.of_le (by simp)) (hb.of_le (by simp)) _
  have hsum0 : ∀ x, sG x =
      Circle.angularSpeed (𝓡∂ 3) (fun y => a' y * b y) x (v x) +
        Circle.realDifferential (𝓡∂ 3) D x (v x) := fun x => by
    rw [hspeed, show Circle.realDifferential (𝓡∂ 3) D x (v x) = dD x from rfl, hdD]
    ring
  obtain ⟨f, hg's, hpos, hlevel⟩ := Circle.exists_forward_same_fibre
    (h := fun y => a' y * b y) hab hD hv (fun x => (hspeed x).symm ▸ add_pos (hva' x) (hvb x))
    (fun x => (hsum0 x) ▸ hsG0 x) (fun x hx => (hsum0 x) ▸ hsGL x hx)
  let g' : C(N, Circle) := ⟨fun x => a' x * b x * Circle.exp (f x), by fun_prop⟩
  have hg'φ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g' x₀) (FundamentalGroup.map g' x₀ γ) = (φ * ψ) γ := fun γ => by
    rw [Circle.windingNumber_mul_exp_comp (a' * b) g' f (fun _ => rfl) γ,
      Circle.windingNumber_mul_apply, hφ', hψ]
    rfl
  obtain ⟨ξ, hξ, hnξ, hiξ⟩ :=
    exists_hasEulerChar_fibre o hg's hv htan hpos hg'φ (Circle.exp π)
  rw [show ⇑g' ⁻¹' {Circle.exp π} = L from hlevel] at hξ
  obtain rfl := hξ.unique hEuler
  exact ⟨hnξ, hiφ, hiψ, hiξ⟩

end Manifold3
