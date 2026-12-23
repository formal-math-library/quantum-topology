/-
Classes of manifolds with torus ends as maps to the circle which are linear on the ends.
-/
import Canon.Lemmas.CassonGordon.SliceCover.CompactRetract
import Canon.Lemmas.Manifold.CircleLattice.Lattice
import Canon.Lemmas.Manifold.CircleValuedRealisation
import Canon.Lemmas.Manifold.FrameHodge.Betti
import Canon.Lemmas.Manifold.PeriodSum
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.EndPush
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Lifting

/-!
# The classes of a manifold with torus ends

The first homology modulo torsion of a manifold with torus ends is free of finite rank: the
manifold deforms into the compact complement of its ends.  Every integral class is that of a
smooth map to the circle which is a monomial in the angles of the torus far out on each end.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.finite_integralH1`: finite generation, with the
  instances `Module.Finite ℤ E.H` and `Module.Free ℤ E.H`.
* `SeibergWitten.TorsionSide.TorusManifold.exists_isWindingHom_monomial`: the maps to the circle.
-/

open scoped Manifold ContDiff Topology
open Set Filter SingularHomology AlgebraicTopology CircleLattice Manifold Module

noncomputable section

namespace CircleLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- A continuous function whose turn is smooth is smooth. -/
theorem contMDiff_of_turn {f : M → ℝ} (hf : Continuous f)
    (h : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => turn (f y)) : ContMDiff I 𝓘(ℝ) ∞ f := by
  intro x
  obtain ⟨g, V, hV, hxV, hg, hturn, -⟩ := exists_angle h (fun y => norm_turn _) x
  choose k hk using fun y => turn_eq_turn_iff.1 (hturn y)
  have hc : ContinuousAt (fun y => f y - g y) x := hf.continuousAt.sub (hg x hxV).continuousAt
  refine ((hg x hxV).add (contMDiffAt_const (c := (k x : ℝ)))).congr_of_eventuallyEq ?_
  filter_upwards [hc (Metric.ball_mem_nhds _ one_pos)] with y hy
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, hk y, hk x] at hy
  have : k y = k x := by
    have h1 : |((k y - k x : ℤ) : ℝ)| < 1 := by simpa using hy
    rw [← Int.cast_abs] at h1
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast h1))
  show f y = g y + (k x : ℝ)
  rw [← this, ← hk y]
  ring

omit [IsManifold I ∞ M] in
/-- The angular form of a composite is the pull-back of the angular form. -/
theorem angularForm_comp_mfderiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {F : M → ℂ} {g : N → M} {x : N}
    (hF : MDifferentiableAt I 𝓘(ℝ, ℂ) F (g x)) (hg : MDifferentiableAt J I g x)
    (v : TangentSpace J x) :
    angularForm I F (g x) ![mfderiv J I g x v] = angularForm J (F ∘ g) x ![v] := by
  show (2 * Real.pi)⁻¹ * (starRingEnd ℂ (F (g x)) * mvfderiv I F (g x) (mfderiv J I g x v)).im =
    (2 * Real.pi)⁻¹ * (starRingEnd ℂ (F (g x)) * mvfderiv J (F ∘ g) x v).im
  exact congrArg (fun z : ℂ => (2 * Real.pi)⁻¹ * (starRingEnd ℂ (F (g x)) * z).im)
    (DFunLike.congr_fun (mfderiv_comp x hF hg) v).symm

omit [IsManifold I ∞ M] in
/-- The angular form of an integral power is the multiple of the angular form. -/
theorem angularForm_zpow {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (h1 : ∀ y, ‖F y‖ = 1)
    (x : M) (m : ℤ) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => F y ^ m) ∧
      angularForm I (fun y => F y ^ m) x = (m : ℝ) • angularForm I F x := by
  have hinv : ∀ y, (F y)⁻¹ = starRingEnd ℂ (F y) := fun y => by
    rw [Complex.inv_eq_conj (h1 y)]
  have hpos : ∀ n : ℕ, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => F y ^ n) ∧
      angularForm I (fun y => F y ^ n) x = (n : ℝ) • angularForm I F x := fun n => by
    induction n with
    | zero => exact ⟨by simpa using contMDiff_const, by simp [angularForm_const]⟩
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · simp only [pow_succ]
        exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (ih.1.prodMk_space hF)
      · simp only [pow_succ]
        rw [angularForm_mul I (ih.1.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))
          (by simp [h1]) (h1 x), ih.2, Nat.cast_succ, add_smul, one_smul]
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using hpos n
  · have hs : (fun y => F y ^ (-(n : ℤ))) = fun y => starRingEnd ℂ (F y ^ n) := funext fun y => by
      rw [zpow_neg, zpow_natCast, ← inv_pow, hinv, map_pow]
    rw [hs]
    refine ⟨Complex.conjCLE.contDiff.comp_contMDiff (hpos n).1, ?_⟩
    rw [angularForm_conj (hpos n).1 fun y => by simp [h1], Pi.neg_apply, (hpos n).2, Int.cast_neg,
      Int.cast_natCast]
    exact (neg_smul _ _).symm

end CircleLattice

namespace SeibergWitten.TorsionSide

attribute [local instance] finrank_real_complex_fact'

/-- **A smooth map of a thickened torus to the circle** is a monomial in the two angles times
the turn of a smooth function. -/
theorem exists_monomial_mul_turn {R : Torus × ℝ → ℂ} (hR : ContMDiff endModel 𝓘(ℝ, ℂ) ∞ R)
    (h1 : ∀ q, ‖R q‖ = 1) :
    ∃ (m n : ℤ) (g : Torus × ℝ → ℝ), ContMDiff endModel 𝓘(ℝ) ∞ g ∧
      ∀ q, R q = (q.1.1 : ℂ) ^ m * (q.1.2 : ℂ) ^ n * turn (g q) := by
  let π : (ℝ × ℝ) × ℝ → Torus × ℝ := Prod.map (Prod.map Circle.exp Circle.exp) id
  have hexp : IsOpenQuotientMap (Circle.exp : ℝ → Circle) :=
    ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
  have hπ : IsOpenQuotientMap π := (hexp.prodMap hexp).prodMap IsOpenQuotientMap.id
  let R' : C(Torus × ℝ, Circle) :=
    ⟨fun q => ⟨R q, mem_sphere_zero_iff_norm.2 (h1 q)⟩, hR.continuous.subtype_mk _⟩
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (R' (π 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (R'.comp ⟨π, hπ.continuous⟩) 0 θ₀ hθ₀
  have hL' : ∀ a, Circle.exp (L a) = R' (π a) := congrFun hL
  -- a translation by a period moves the lift by a constant multiple of `2π`
  have hper : ∀ d : (ℝ × ℝ) × ℝ, (∀ a, π (a + d) = π a) →
      ∃ k : ℤ, ∀ a, L (a + d) = L a + k * (2 * Real.pi) := fun d hd => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (show Circle.exp (L (0 + d)) = Circle.exp (L 0) by
      rw [hL', hL', hd])
    refine ⟨k, fun a => ?_⟩
    have h := Circle.isCoveringMap_exp.const_of_comp (g := fun a => L (a + d) - L a)
      ((L.continuous.comp (continuous_id.add continuous_const)).sub L.continuous)
      (fun a b => by rw [Circle.exp_sub, Circle.exp_sub, hL', hL', hL', hL', hd, hd, div_self',
        div_self']) a 0
    linarith
  have hd₁ : ∀ a, π (a + ((2 * Real.pi, 0), 0)) = π a := fun a =>
    Prod.ext (Prod.ext (Circle.periodic_exp a.1.1) (congrArg Circle.exp (add_zero a.1.2)))
      (add_zero a.2)
  have hd₂ : ∀ a, π (a + ((0, 2 * Real.pi), 0)) = π a := fun a =>
    Prod.ext (Prod.ext (congrArg Circle.exp (add_zero a.1.1)) (Circle.periodic_exp a.1.2))
      (add_zero a.2)
  obtain ⟨m, hm⟩ := hper _ hd₁
  obtain ⟨n, hn⟩ := hper _ hd₂
  let P : (ℝ × ℝ) × ℝ → ℝ := fun a => (L a - m * a.1.1 - n * a.1.2) / (2 * Real.pi)
  have hP₁ : ∀ (u v t : ℝ) (k : ℤ), P ((u + k * (2 * Real.pi), v), t) = P ((u, v), t) := by
    intro u v t k
    have hp : Function.Periodic (fun u => P ((u, v), t)) (2 * Real.pi) := fun u => by
      have := hm ((u, v), t)
      simp only [Prod.mk_add_mk, add_zero] at this
      simp only [P, this]
      ring
    exact hp.int_mul k u
  have hP₂ : ∀ (u v t : ℝ) (k : ℤ), P ((u, v + k * (2 * Real.pi)), t) = P ((u, v), t) := by
    intro u v t k
    have hp : Function.Periodic (fun v => P ((u, v), t)) (2 * Real.pi) := fun v => by
      have := hn ((u, v), t)
      simp only [Prod.mk_add_mk, add_zero] at this
      simp only [P, this]
      ring
    exact hp.int_mul k v
  let g : Torus × ℝ → ℝ := fun q =>
    P ((Complex.arg (q.1.1 : ℂ), Complex.arg (q.1.2 : ℂ)), q.2)
  have hgπ : g ∘ π = P := funext fun a => by
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp a.1.1))
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp a.1.2))
    show P ((Complex.arg (Circle.exp a.1.1 : ℂ), Complex.arg (Circle.exp a.1.2 : ℂ)), a.2) = _
    rw [hi, hj, hP₁, hP₂]
  have hgc : Continuous g := by
    rw [← hπ.continuous_comp_iff, hgπ]
    fun_prop
  have hR' : ∀ q, R q = (q.1.1 : ℂ) ^ m * (q.1.2 : ℂ) ^ n * turn (g q) := fun q => by
    obtain ⟨a, rfl⟩ := hπ.surjective q
    rw [show g (π a) = P a from congrFun hgπ a,
      show R (π a) = (Circle.exp (L a) : ℂ) by rw [hL' a]; rfl,
      show ((π a).1.1 : ℂ) = (Circle.exp a.1.1 : ℂ) from rfl,
      show ((π a).1.2 : ℂ) = (Circle.exp a.1.2 : ℂ) from rfl, turn, Circle.coe_exp,
      Circle.coe_exp, Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [P]
    push_cast
    field_simp
    ring
  have hc₁ : ContMDiff endModel 𝓘(ℝ, ℂ) ∞ fun q : Torus × ℝ => (q.1.1 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_fst)
  have hc₂ : ContMDiff endModel 𝓘(ℝ, ℂ) ∞ fun q : Torus × ℝ => (q.1.2 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_fst)
  refine ⟨m, n, g, contMDiff_of_turn hgc ?_, hR'⟩
  have ht : (fun q => turn (g q)) =
      fun q => R q * ((q.1.1 : ℂ) ^ (-m) * (q.1.2 : ℂ) ^ (-n)) := funext fun q => by
    rw [hR' q, zpow_neg, zpow_neg]
    have := zpow_ne_zero m (Circle.coe_ne_zero q.1.1)
    have := zpow_ne_zero n (Circle.coe_ne_zero q.1.2)
    field_simp
  rw [ht]
  exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hR.prodMk_space
    ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff
      ((angularForm_zpow hc₁ (fun q => Circle.norm_coe _) ((1, 1), 0) (-m)).1.prodMk_space
        (angularForm_zpow hc₂ (fun q => Circle.norm_coe _) ((1, 1), 0) (-n)).1)))

namespace TorusManifold

variable (E : TorusManifold)

/-- A point outside the part of an end above a height has a neighbourhood where a function of
that end which vanishes below the height is zero. -/
theorem eventually_extend_eq_zero (i : Fin E.numEnds) {h : Torus × ℝ → ℝ} {c : ℝ}
    (h0 : ∀ q, q.2 ≤ c → h q = 0) {x : E.carrier}
    (hx : x ∉ E.torusEnd i '' {p | c ≤ p.2}) :
    ∀ᶠ y in 𝓝 x, Function.extend (E.torusEnd i) h 0 y = 0 := by
  filter_upwards [(E.isClosed_image_torusEnd_of_le i (isClosed_Ici.preimage continuous_snd)
    (c := c) fun _ hp => hp).isOpen_compl.mem_nhds hx] with y hy
  by_cases hr : ∃ q, E.torusEnd i q = y
  · obtain ⟨q, rfl⟩ := hr
    rw [(E.isOpenEmbedding_torusEnd i).injective.extend_apply]
    exact h0 q (le_of_not_ge fun hq => hy ⟨q, hq, rfl⟩)
  · rw [Function.extend_apply' _ _ _ hr]
    rfl

/-- A function on an end which vanishes below a height extends smoothly by zero. -/
theorem contMDiff_extend (i : Fin E.numEnds) {h : Torus × ℝ → ℝ} {c : ℝ}
    (hh : ContMDiff endModel 𝓘(ℝ) ∞ h) (h0 : ∀ q, q.2 ≤ c → h q = 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (Function.extend (E.torusEnd i) h 0) := by
  intro x
  by_cases hx : x ∈ range (E.torusEnd i)
  · obtain ⟨p, rfl⟩ := hx
    have hp := E.isLocalDiffeomorph_torusEnd i p
    refine ((hh _).comp _ hp.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hp.localInverse_eventuallyEq_right] with y hy
    have hy' : E.torusEnd i (hp.localInverse y) = y := hy
    conv_lhs => rw [← hy']
    exact (E.isOpenEmbedding_torusEnd i).injective.extend_apply _ _ _
  · exact contMDiffAt_const.congr_of_eventuallyEq (E.eventually_extend_eq_zero i h0 fun hc =>
      hx (image_subset_range _ _ hc))

/-- **Every class is that of a map to the circle which is a monomial far out on each end.** -/
theorem exists_isWindingHom_monomial (α : E.H →+ ℤ) :
    ∃ F : E.carrier → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F ∧ IsWindingHom F (α.comp E.classMap) ∧
      ∀ i, ∃ m n : ℤ, ∀ p : Torus × ℝ, 0 ≤ p.2 →
        F (E.torusEnd i p) = (p.1.1 : ℂ) ^ m * (p.1.2 : ℂ) ^ n := by
  have : LocallyPathConnectedSpace E.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) E.carrier
  have : LocallyCompactSpace E.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) E.carrier
  obtain ⟨F, hF, hw⟩ := exists_contMDiff_isWindingHom (𝓡 3) (α.comp E.classMap)
  choose m n g hg hFg using fun i => exists_monomial_mul_turn
    (hF.comp (E.isLocalDiffeomorph_torusEnd i).contMDiff) (fun q => hw.2.1 (E.torusEnd i q))
  let h : Fin E.numEnds → Torus × ℝ → ℝ := fun i q => Real.smoothTransition (q.2 + 1) * g i q
  have hh : ∀ i, ContMDiff endModel 𝓘(ℝ) ∞ (h i) := fun i =>
    ((Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).comp_contMDiff
      contMDiff_snd).mul (hg i)
  have h0 : ∀ i q, q.2 ≤ -1 → h i q = 0 := fun i q hq => by
    simp [h, Real.smoothTransition.zero_of_nonpos (show q.2 + 1 ≤ 0 by linarith)]
  let f : E.carrier → ℝ := fun x => ∑ i, Function.extend (E.torusEnd i) (h i) 0 x
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f :=
    ContMDiff.sum fun i _ => E.contMDiff_extend i (hh i) (h0 i)
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => turn (-f x) :=
    contDiff_turn.comp_contMDiff hf.neg
  refine ⟨fun x => F x * turn (-f x),
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hF.prodMk_space ht), ?_,
    fun i => ⟨m i, n i, fun p hp => ?_⟩⟩
  · simpa using isWindingHom_mul hw (FrameHodge.isWindingHom_turn hf.neg.continuous)
  · have hfi : f (E.torusEnd i p) = g i p := by
      refine (Finset.sum_eq_single i (fun j _ hj => ?_)
        fun hi => absurd (Finset.mem_univ i) hi).trans ?_
      · exact Function.extend_apply' _ _ _ fun ⟨q, hq⟩ =>
          disjoint_left.1 (E.disjoint_torusEnd hj) ⟨q, hq⟩ ⟨p, rfl⟩
      · rw [(E.isOpenEmbedding_torusEnd i).injective.extend_apply]
        show Real.smoothTransition (p.2 + 1) * g i p = g i p
        rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    show F (E.torusEnd i p) * turn (-f (E.torusEnd i p)) = _
    rw [show F (E.torusEnd i p) = _ from hFg i p, hfi, mul_assoc, ← turn_add, add_neg_cancel,
      show turn 0 = 1 by simp [turn], mul_one]

/-- **The first homology of a manifold with torus ends is finitely generated.** -/
theorem finite_integralH1 : Module.Finite ℤ (integralH1 E.carrier) := by
  classical
  let K : Set E.carrier := (⋃ i, E.torusEnd i '' {p | 0 < p.2})ᶜ
  let push : unitInterval → Torus × ℝ → Torus × ℝ := fun s p =>
    (p.1, p.2 - (s : ℝ) * max p.2 0)
  let G : unitInterval × E.carrier → E.carrier := fun z =>
    if h : ∃ i q, E.torusEnd i q = z.2 then
      E.torusEnd h.choose (push z.1 h.choose_spec.choose)
    else z.2
  have hend : ∀ s i q, G (s, E.torusEnd i q) = E.torusEnd i (push s q) := fun s i q => by
    have h : ∃ j q', E.torusEnd j q' = E.torusEnd i q := ⟨i, q, rfl⟩
    have hj : h.choose = i := by_contra fun hne => disjoint_left.1 (E.disjoint_torusEnd hne)
      ⟨_, h.choose_spec.choose_spec⟩ ⟨q, rfl⟩
    have key : ∀ j q', j = i → E.torusEnd j q' = E.torusEnd i q →
        E.torusEnd j (push s q') = E.torusEnd i (push s q) := fun j q' hj hq => by
      subst hj
      rw [(E.isOpenEmbedding_torusEnd j).injective hq]
    show (dite _ _ _ : E.carrier) = _
    rw [dif_pos h]
    exact key _ _ hj h.choose_spec.choose_spec
  have hout : ∀ s y, y ∉ ⋃ i, E.torusEnd i '' {p | 0 ≤ p.2} → G (s, y) = y := fun s y hy => by
    by_cases h : ∃ i q, E.torusEnd i q = y
    · obtain ⟨i, q, rfl⟩ := h
      have hq : q.2 ≤ 0 := le_of_not_ge fun hq => hy (mem_iUnion.2 ⟨i, q, hq, rfl⟩)
      rw [hend]
      simp [push, max_eq_right hq]
    · show (dite _ _ _ : E.carrier) = _
      rw [dif_neg h]
  have hG : Continuous G := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : ∃ i q, E.torusEnd i q = z.2
    · obtain ⟨i, q, hq⟩ := hz
      rw [show z = Prod.map id (E.torusEnd i) (z.1, q) from Prod.ext rfl hq.symm,
        ← (Topology.IsOpenEmbedding.id.prodMap (E.isOpenEmbedding_torusEnd i)).continuousAt_iff]
      refine Continuous.continuousAt ?_
      rw [show G ∘ Prod.map id (E.torusEnd i) = fun w => E.torusEnd i (push w.1 w.2) from
        funext fun w => hend w.1 i w.2]
      fun_prop
    · refine continuousAt_snd.congr ?_
      have hW : IsOpen (⋃ i, E.torusEnd i '' {p | 0 ≤ p.2})ᶜ :=
        (isClosed_iUnion_of_finite E.isClosed_image_torusEnd).isOpen_compl
      have hz' : z.2 ∈ (⋃ i, E.torusEnd i '' {p | 0 ≤ p.2})ᶜ := fun h => by
        obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 h
        exact hz ⟨i, q, hq⟩
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hW.mem_nhds hz')] with w hw
      exact (hout w.1 w.2 hw).symm
  refine CassonGordon.finite_homology_of_deformation (n := 3) K E.isCompact_compl ⟨G, hG⟩
    (fun x => ?_) (fun x => ?_) 1
  · by_cases hx : ∃ i q, E.torusEnd i q = x
    · obtain ⟨i, q, rfl⟩ := hx
      show G (0, E.torusEnd i q) = _
      rw [hend]
      simp [push]
    · exact dif_neg hx
  · by_cases hx : ∃ i q, E.torusEnd i q = x
    · obtain ⟨i, q, rfl⟩ := hx
      show G (1, E.torusEnd i q) ∈ K
      rw [hend]
      intro hK
      obtain ⟨j, r, hr, hjr⟩ := mem_iUnion.1 hK
      obtain rfl : j = i := by_contra fun hne => disjoint_left.1 (E.disjoint_torusEnd hne)
        ⟨r, hjr⟩ ⟨_, rfl⟩
      rw [(E.isOpenEmbedding_torusEnd j).injective hjr] at hr
      simp [push] at hr
    · show G (1, x) ∈ K
      rw [show G (1, x) = x from dif_neg hx]
      exact fun hK => hx (by
        obtain ⟨j, r, -, hjr⟩ := mem_iUnion.1 hK
        exact ⟨j, r, hjr⟩)

/-- The first homology modulo torsion is finitely generated. -/
instance finite_H : Module.Finite ℤ E.H := by
  have : AddGroup.FG (integralH1 E.carrier) := by
    rw [← Module.Finite.iff_addGroup_fg]
    convert E.finite_integralH1
    exact Subsingleton.elim _ _
  exact Module.Finite.iff_addGroup_fg.2 inferInstance

/-- The first homology modulo torsion is free. -/
instance free_H : Module.Free ℤ E.H :=
  Module.free_of_finite_type_torsion_free'

end TorusManifold

end SeibergWitten.TorsionSide

end
