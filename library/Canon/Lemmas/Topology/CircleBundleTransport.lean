/-
Transport along the base in a locally trivial map to the circle; discs and loops in its fibres.
-/
import Canon.Lemmas.FundamentalGroup.Slice
import Canon.Lemmas.Topology.CircleBundleFibre
import Canon.Lemmas.Topology.CircleLog

/-!
# Transport in a locally trivial map to the circle

Let `p : E → Circle` be locally trivial: every point of the circle has a neighbourhood over which
`p` is the projection of a product.  The pullback of `p` to the line along the exponential is
trivial over every bounded interval (`Bundle.exists_isTransport`).  So a point `x` of `E` together
with a real number `s` such that `p x = exp s` can be moved along the base to any other real
parameter `s'`, keeping its coordinate in the fibre: the result depends continuously on
`(x, s, s')` as long as `s` and `s'` stay in a bounded interval, it lies over `exp s'`, and it is
`x` when `s' = s`.

Consequences, for the fibre `p ⁻¹' {z₀}`:

* a disc in `E` whose boundary lies in the fibre can be pushed into the fibre without moving its
  boundary (the fibres are incompressible);
* the image of the fundamental group of the fibre is the kernel of the map induced by `p`, and
  if the fibre is path-connected the map induced by `p` is surjective.  With the injectivity of
  the inclusion of the fibre (`Bundle.injective_fundamentalGroup_map_val`) this is the exactness
  of the sequence `1 → π₁(fibre) → π₁(E) → π₁(Circle) → 1`.

## Main results

* `Bundle.exists_transport`: the transport over a bounded interval.
* `Bundle.exists_disc_in_fiber`: a disc with boundary in a fibre can be pushed into the fibre,
  keeping its boundary.
* `Bundle.ker_fundamentalGroup_map_eq_range_map_val`,
  `Bundle.surjective_fundamentalGroup_map`: exactness at the total space and at the circle.
-/

open Bundle Metric Set unitInterval

noncomputable section

namespace Bundle

variable {E : Type*} [TopologicalSpace E] {p : E → Circle}

/-- The points `x` of `E` with a source parameter `s` and a target parameter `s'`, both in the
interval `[a, b]`, such that `p x = exp s`. -/
def transportDomain (p : E → Circle) (a b : ℝ) : Set (E × ℝ × ℝ) :=
  {q | p q.1 = Circle.exp q.2.1 ∧ q.2.1 ∈ Icc a b ∧ q.2.2 ∈ Icc a b}

/-- **Transport over a bounded interval.**  For a locally trivial map `p` to the circle and real
numbers `a`, `b` there is a map `T` that moves a point `x` with `p x = exp s` to a point
`T (x, s, s')` over `exp s'`, continuously in `(x, s, s')` for `s`, `s'` in `[a, b]`, and with
`T (x, s, s) = x`: in a trivialisation of the pullback of `p` to `[a, b]`, keep the coordinate
in the fibre. -/
theorem exists_transport (hp : ∀ z : Circle, ∃ e : Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet)
    (a b : ℝ) :
    ∃ T : E × ℝ × ℝ → E, ContinuousOn T (transportDomain p a b) ∧
      (∀ q ∈ transportDomain p a b, p (T q) = Circle.exp q.2.2) ∧
        ∀ x s, p x = Circle.exp s → s ∈ Icc a b → T (x, s, s) = x := by
  rcases lt_or_ge b a with hba | hab
  · have hempty : transportDomain p a b = ∅ := by
      ext q
      simp only [transportDomain, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun _ h _ => absurd (h.1.trans h.2) (not_le.2 hba)
    refine ⟨fun q => q.1, ?_, fun q hq => ?_, fun x s _ hs => ?_⟩
    · rw [hempty]
      exact continuousOn_empty _
    · rw [hempty] at hq
      exact absurd hq (notMem_empty q)
    · exact absurd (hs.1.trans hs.2) (not_le.2 hba)
  have hp' : ∀ w : Circle, ∃ e : Trivialization (p ⁻¹' {(1 : Circle)}) p, w ∈ e.baseSet :=
    fun w => by
      obtain ⟨e, he⟩ := hp w
      obtain ⟨g⟩ := Trivialization.nonempty_homeomorph_fiber hp w 1
      exact ⟨e.transFiberHomeomorph g, he⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hi⟩ := exists_isTransport hp' (c := fun t => Circle.exp t)
    Circle.exp.continuous hab
  refine ⟨fun q => Ψ (Φ (q.1, q.2.1), q.2.2), ?_, fun q hq => (hi _ hq.2.2).1 _,
    fun x s hx hs => (hi s hs).2.2 x hx⟩
  have h1 : ContinuousOn (fun q : E × ℝ × ℝ => (Φ (q.1, q.2.1), q.2.2))
      (transportDomain p a b) :=
    (hΦ.comp (by fun_prop : Continuous fun q : E × ℝ × ℝ => (q.1, q.2.1)).continuousOn
      fun q hq => ⟨hq.2.1, hq.1⟩).prodMk (by fun_prop)
  exact hΨ.comp h1 fun q hq => hq.2.2

/-- A locally trivial map is continuous. -/
theorem continuous_of_trivialization {B : Type*} [TopologicalSpace B] {proj : E → B}
    (hp : ∀ z : B, ∃ e : Trivialization (proj ⁻¹' {z}) proj, z ∈ e.baseSet) : Continuous proj :=
  continuous_iff_continuousAt.2 fun x => by
    obtain ⟨e, he⟩ := hp (proj x)
    exact e.continuousAt_proj (e.mem_source.2 he)

/-- **The fibres of a locally trivial map to the circle are incompressible.**  If `p : E → Circle`
is locally trivial and `D` is a continuous map from the closed unit disc to `E` that sends the
unit circle into the fibre of `p` over `z₀`, then there is a continuous map from the closed unit
disc into that fibre which agrees with `D` on the unit circle. -/
theorem exists_disc_in_fiber
    (hp : ∀ z : Circle, ∃ e : Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) (z₀ : Circle)
    (D : C(closedBall (0 : ℂ) 1, E))
    (hD : ∀ u : closedBall (0 : ℂ) 1, ‖(u : ℂ)‖ = 1 → p (D u) = z₀) :
    ∃ D' : C(closedBall (0 : ℂ) 1, p ⁻¹' {z₀}),
      ∀ u : closedBall (0 : ℂ) 1, ‖(u : ℂ)‖ = 1 → (D' u : E) = D u := by
  have hpc : Continuous p := continuous_of_trivialization hp
  -- lift `p ∘ D` through the exponential
  let f : C(ℂ, Circle) :=
    ⟨fun w => p (D ⟨CircleLog.retract w, CircleLog.retract_mem w⟩),
      hpc.comp (D.continuous.comp (CircleLog.continuous_retract.subtype_mk _))⟩
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (0 : ℂ)
    (Complex.arg (f 0)) (Circle.exp_arg _)
  have hΦ' : ∀ u : closedBall (0 : ℂ) 1, Circle.exp (Φ u) = p (D u) := fun u => by
    have h := congrFun hΦ (u : ℂ)
    simp only [Function.comp_apply] at h
    rw [h]
    change p (D ⟨CircleLog.retract u, _⟩) = p (D u)
    congr 2
    exact Subtype.ext (CircleLog.retract_of_mem u.2)
  -- on the unit circle the lift is constant
  set t₁ : ℝ := Φ 1 with ht₁
  have hone : ‖(1 : ℂ)‖ = 1 := norm_one
  have h1mem : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hz₀ : Circle.exp t₁ = z₀ := by
    rw [← hD ⟨1, h1mem⟩ hone]
    exact hΦ' ⟨1, h1mem⟩
  have hconst : ∀ u : closedBall (0 : ℂ) 1, ‖(u : ℂ)‖ = 1 → Φ u = t₁ := by
    intro u hu
    have hcont : Continuous fun s : ℝ => Φ (Circle.exp s : ℂ) :=
      Φ.continuous.comp (continuous_subtype_val.comp Circle.exp.continuous)
    have hmem : ∀ s : ℝ, ((Circle.exp s : Circle) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun s => by
      simp
    have hexp : ∀ s : ℝ, Circle.exp (Φ (Circle.exp s : ℂ)) = Circle.exp t₁ := fun s => by
      have h := hΦ' ⟨_, hmem s⟩
      rw [hD ⟨_, hmem s⟩ (Circle.norm_coe _)] at h
      rw [hz₀]
      exact h
    have heq := Circle.isCoveringMap_exp.eq_of_comp_eq hcont (continuous_const (y := t₁))
      (funext hexp) 0 (by simp [ht₁])
    have hu' : (Circle.exp (Complex.arg (u : ℂ)) : ℂ) = u := by
      rw [Circle.coe_exp]
      have h := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
      rwa [hu, Complex.ofReal_one, one_mul] at h
    have := congrFun heq (Complex.arg (u : ℂ))
    rwa [hu'] at this
  -- the lift is bounded on the disc
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun w : ℂ => Φ w - t₁) (Φ.continuous.sub continuous_const).continuousOn
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 1 h1mem)
  obtain ⟨T, hT⟩ := exists_transport hp (t₁ - N) (t₁ + N)
  have hmem : ∀ u : closedBall (0 : ℂ) 1, (D u, Φ u, t₁) ∈ transportDomain p (t₁ - N) (t₁ + N) :=
    fun u => by
      have h := hN u u.2
      rw [Real.norm_eq_abs, abs_le] at h
      exact ⟨(hΦ' u).symm, ⟨by linarith [h.1], by linarith [h.2]⟩, by linarith, by linarith⟩
  refine ⟨⟨fun u => ⟨T (D u, Φ u, t₁), ?_⟩, ?_⟩, fun u hu => ?_⟩
  · change p (T (D u, Φ u, t₁)) = z₀
    rw [hT.2.1 _ (hmem u), hz₀]
  · exact (hT.1.comp_continuous (D.continuous.prodMk
      ((Φ.continuous.comp continuous_subtype_val).prodMk continuous_const)) hmem).subtype_mk _
  · change T (D u, Φ u, t₁) = D u
    rw [hconst u hu]
    exact hT.2.2 _ _ ((hD u hu).trans hz₀.symm) ⟨by linarith, by linarith⟩

/-! ### The exact sequence of fundamental groups -/

/-- A map `h` from the square to the circle that takes the value `exp t₁` on the three sides
`s = 0`, `u = 0` and `u = 1` of the square lifts through the exponential to a real function that
is `t₁` on the sides `u = 0` and `u = 1`. -/
theorem exists_lift_square (h : C(I × I, Circle)) (t₁ : ℝ)
    (h0 : ∀ u, h (0, u) = Circle.exp t₁) (hl : ∀ s, h (s, 0) = Circle.exp t₁)
    (hr : ∀ s, h (s, 1) = Circle.exp t₁) :
    ∃ Φ : C(I × I, ℝ), (∀ q, Circle.exp (Φ q) = h q) ∧ (∀ s, Φ (s, 0) = t₁) ∧
      ∀ s, Φ (s, 1) = t₁ := by
  have cov := Circle.isCoveringMap_exp
  let Φ : C(I × I, ℝ) := cov.liftHomotopy h (ContinuousMap.const I t₁) h0
  have hΦ : ∀ q, Circle.exp (Φ q) = h q := fun q =>
    congrFun (cov.liftHomotopy_lifts h (ContinuousMap.const I t₁) h0) q
  have hΦ0 : ∀ u, Φ (0, u) = t₁ := fun u =>
    cov.liftHomotopy_zero h (ContinuousMap.const I t₁) h0 u
  have side : ∀ (c : C(I, I × I)), (∀ s, h (c s) = Circle.exp t₁) → Φ (c 0) = t₁ →
      ∀ s, Φ (c s) = t₁ := by
    intro c hc h0' s
    have heq := cov.eq_of_comp_eq (Φ.continuous.comp c.continuous) (continuous_const (y := t₁))
      (funext fun s => by
        simp only [Function.comp_apply]
        rw [hΦ, hc]) 0 h0'
    exact congrFun heq s
  exact ⟨Φ, hΦ, side ⟨fun s => (s, 0), by fun_prop⟩ hl (hΦ0 0),
    side ⟨fun s => (s, 1), by fun_prop⟩ hr (hΦ0 1)⟩

/-- **Exactness at the total space.**  For a locally trivial map `p : E → Circle` and a base
point `a` of the fibre over `z₀`, a class of loops of `E` is killed by `p` exactly when it is the
class of a loop of the fibre: the kernel of the homomorphism induced by `p` is the image of the
homomorphism induced by the inclusion of the fibre. -/
theorem ker_fundamentalGroup_map_eq_range_map_val
    (hp : ∀ z : Circle, ∃ e : Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) (z₀ : Circle)
    (a : ↥(p ⁻¹' {z₀})) :
    (FundamentalGroup.map (⟨p, continuous_of_trivialization hp⟩ : C(E, Circle)) (a : E)).ker =
      (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' {z₀}), E)) a).range := by
  have hpc : Continuous p := continuous_of_trivialization hp
  ext α
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hα
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath α)
    have hα' : Path.Homotopic.Quotient.mk (γ.map hpc) =
        Path.Homotopic.Quotient.mk (Path.refl (p (a : E))) := hα
    obtain ⟨H⟩ := (Path.Homotopic.Quotient.eq.1 hα').symm
    set t₁ : ℝ := Complex.arg (z₀ : ℂ) with ht₁def
    have hz₀ : Circle.exp t₁ = z₀ := Circle.exp_arg z₀
    have ha : p (a : E) = Circle.exp t₁ := a.2.trans hz₀.symm
    obtain ⟨Φ, hΦ, hΦl, hΦr⟩ := exists_lift_square (H : C(I × I, Circle)) t₁
      (fun u => (H.apply_zero u).trans ha)
      (fun s => (H.source s).trans ha) (fun s => (H.target s).trans ha)
    have hΦ1 : ∀ u, Circle.exp (Φ (1, u)) = p (γ u) := fun u =>
      (hΦ (1, u)).trans (H.apply_one u)
    obtain ⟨N, hN⟩ := (isCompact_univ (X := I × I)).exists_bound_of_continuousOn
      (f := fun q => Φ q - t₁) (Φ.continuous.sub continuous_const).continuousOn
    have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN (0, 0) (mem_univ _))
    obtain ⟨T, hT⟩ := exists_transport hp (t₁ - N) (t₁ + N)
    have ht₁ : t₁ ∈ Icc (t₁ - N) (t₁ + N) := ⟨by linarith, by linarith⟩
    have hΦN : ∀ q : I × I, |Φ q - t₁| ≤ N := fun q => hN q (mem_univ _)
    have hmemΦ : ∀ u : I, Φ (1, u) ∈ Icc (t₁ - N) (t₁ + N) := fun u => by
      have h := abs_le.1 (hΦN (1, u))
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    -- the transported loop, in the fibre
    have hmem₁ : ∀ u : I, (γ u, Φ (1, u), t₁) ∈ transportDomain p (t₁ - N) (t₁ + N) := fun u =>
      ⟨(hΦ1 u).symm, hmemΦ u, ht₁⟩
    have hfix : T ((a : E), t₁, t₁) = a := hT.2.2 _ _ ha ht₁
    let γ' : Path a a :=
      { toFun := fun u => ⟨T (γ u, Φ (1, u), t₁), (hT.2.1 _ (hmem₁ u)).trans hz₀⟩
        continuous_toFun := (hT.1.comp_continuous (γ.continuous.prodMk
          ((Φ.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
            continuous_const)) hmem₁).subtype_mk _
        source' := Subtype.ext (by
          change T (γ 0, Φ (1, 0), t₁) = (a : E)
          rw [γ.source, hΦl 1]
          exact hfix)
        target' := Subtype.ext (by
          change T (γ 1, Φ (1, 1), t₁) = (a : E)
          rw [γ.target, hΦr 1]
          exact hfix) }
    refine ⟨Path.Homotopic.Quotient.mk γ', ?_⟩
    -- the homotopy from the transported loop to the given one
    have hmem₂ : ∀ q : I × I, (γ q.2, Φ (1, q.2), t₁ + (q.1 : ℝ) * (Φ (1, q.2) - t₁)) ∈
        transportDomain p (t₁ - N) (t₁ + N) := fun q => by
      refine ⟨(hΦ1 q.2).symm, hmemΦ q.2, ?_⟩
      have h := abs_le.1 (hΦN (1, q.2))
      have h0 : (0 : ℝ) ≤ q.1 := q.1.2.1
      have h1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
      constructor
      · nlinarith [h.1, h.2]
      · nlinarith [h.1, h.2]
    have hK : Continuous fun q : I × I =>
        T (γ q.2, Φ (1, q.2), t₁ + (q.1 : ℝ) * (Φ (1, q.2) - t₁)) := by
      have hΦc : Continuous fun q : I × I => Φ (1, q.2) :=
        Φ.continuous.comp (continuous_const.prodMk continuous_snd)
      exact hT.1.comp_continuous ((γ.continuous.comp continuous_snd).prodMk
        (hΦc.prodMk (continuous_const.add
          ((continuous_subtype_val.comp continuous_fst).mul (hΦc.sub continuous_const))))) hmem₂
    refine Path.Homotopic.Quotient.eq.2 ⟨?_⟩
    exact
      { toFun := fun q => T (γ q.2, Φ (1, q.2), t₁ + (q.1 : ℝ) * (Φ (1, q.2) - t₁))
        continuous_toFun := hK
        map_zero_left := fun u => by
          change T (γ u, Φ (1, u), t₁ + ((0 : I) : ℝ) * (Φ (1, u) - t₁)) =
            T (γ u, Φ (1, u), t₁)
          rw [Set.Icc.coe_zero, zero_mul, add_zero]
        map_one_left := fun u => by
          change T (γ u, Φ (1, u), t₁ + ((1 : I) : ℝ) * (Φ (1, u) - t₁)) = γ u
          rw [Set.Icc.coe_one, one_mul, add_sub_cancel]
          exact hT.2.2 _ _ (hΦ1 u).symm (hmemΦ u)
        prop' := fun s u hu => by
          rcases hu with rfl | rfl
          · change T (γ 0, Φ (1, 0), t₁ + (s : ℝ) * (Φ (1, 0) - t₁)) =
              T (γ 0, Φ (1, 0), t₁)
            rw [hΦl 1, sub_self, mul_zero, add_zero]
          · change T (γ 1, Φ (1, 1), t₁ + (s : ℝ) * (Φ (1, 1) - t₁)) =
              T (γ 1, Φ (1, 1), t₁)
            rw [hΦr 1, sub_self, mul_zero, add_zero] }
  · rintro ⟨β, rfl⟩
    exact (FundamentalGroup.map_comp_apply (⟨p, hpc⟩ : C(E, Circle))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' {z₀}), E)) a β).symm.trans
      (FundamentalGroup.map_eq_one_of_forall_eq _ (y₀ := z₀) (fun y => y.2) a β)

/-- **Surjectivity onto the fundamental group of the circle.**  For a locally trivial map
`p : E → Circle` with a path-connected fibre over `z₀`, the homomorphism of fundamental groups
induced by `p` is surjective, at every base point `a` of that fibre: every loop of the circle
lifts to a path of `E` that starts at `a` and ends in the fibre, and a path in the fibre closes
it. -/
theorem surjective_fundamentalGroup_map
    (hp : ∀ z : Circle, ∃ e : Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) (z₀ : Circle)
    (hconn : IsPathConnected (p ⁻¹' {z₀})) (a : ↥(p ⁻¹' {z₀})) :
    Function.Surjective
      (FundamentalGroup.map (⟨p, continuous_of_trivialization hp⟩ : C(E, Circle)) (a : E)) := by
  have hpc : Continuous p := continuous_of_trivialization hp
  intro β
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath β)
  set t₁ : ℝ := Complex.arg (z₀ : ℂ) with ht₁def
  have hz₀ : Circle.exp t₁ = z₀ := Circle.exp_arg z₀
  have ha : p (a : E) = Circle.exp t₁ := a.2.trans hz₀.symm
  have cov := Circle.isCoveringMap_exp
  have hδ0 : (δ : C(I, Circle)) 0 = Circle.exp t₁ := δ.source.trans ha
  set δ' : C(I, ℝ) := cov.liftPath (δ : C(I, Circle)) t₁ hδ0 with hδ'def
  have hδ' : ∀ u, Circle.exp (δ' u) = δ u := fun u =>
    congrFun (cov.liftPath_lifts (δ : C(I, Circle)) t₁ hδ0) u
  have hδ'0 : δ' 0 = t₁ := cov.liftPath_zero (δ : C(I, Circle)) t₁ hδ0
  obtain ⟨N, hN⟩ := (isCompact_univ (X := I)).exists_bound_of_continuousOn
    (f := fun u => δ' u - t₁) (δ'.continuous.sub continuous_const).continuousOn
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 (mem_univ _))
  obtain ⟨T, hT⟩ := exists_transport hp (t₁ - N) (t₁ + N)
  have ht₁ : t₁ ∈ Icc (t₁ - N) (t₁ + N) := ⟨by linarith, by linarith⟩
  have hmem : ∀ u : I, ((a : E), t₁, δ' u) ∈ transportDomain p (t₁ - N) (t₁ + N) := fun u => by
    have h := hN u (mem_univ _)
    rw [Real.norm_eq_abs, abs_le] at h
    exact ⟨ha, ht₁, by linarith [h.1], by linarith [h.2]⟩
  have hpT : ∀ u : I, p (T ((a : E), t₁, δ' u)) = δ u := fun u =>
    (hT.2.1 _ (hmem u)).trans (hδ' u)
  -- the transportDomain path, and a path in the fibre that closes it
  have hy : T ((a : E), t₁, δ' 1) ∈ p ⁻¹' {z₀} := by
    change p (T ((a : E), t₁, δ' 1)) = z₀
    rw [hpT 1, δ.target]
    exact a.2
  let γ₀ : Path (a : E) (T ((a : E), t₁, δ' 1)) :=
    { toFun := fun u => T ((a : E), t₁, δ' u)
      continuous_toFun := hT.1.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk δ'.continuous)) hmem
      source' := by
        rw [hδ'0]
        exact hT.2.2 _ _ ha ht₁
      target' := rfl }
  have : PathConnectedSpace ↥(p ⁻¹' {z₀}) := isPathConnected_iff_pathConnectedSpace.1 hconn
  let γ₁ : Path (⟨_, hy⟩ : ↥(p ⁻¹' {z₀})) a := PathConnectedSpace.somePath _ _
  refine ⟨Path.Homotopic.Quotient.mk (γ₀.trans (γ₁.map continuous_subtype_val)), ?_⟩
  have hpath : (γ₀.trans (γ₁.map continuous_subtype_val)).map hpc =
      δ.trans (Path.refl (p (a : E))) := by
    refine Path.ext (funext fun u => ?_)
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs with h
    · exact hpT _
    · exact (γ₁ _).2.trans a.2.symm
  change Path.Homotopic.Quotient.mk ((γ₀.trans (γ₁.map continuous_subtype_val)).map hpc) =
    Path.Homotopic.Quotient.mk δ
  rw [hpath]
  exact Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.transRefl δ⟩
end Bundle
