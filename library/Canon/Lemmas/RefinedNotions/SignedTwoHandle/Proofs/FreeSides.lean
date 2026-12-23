/-
Surgery on a knot of infinite order changes the sides below its tube by free exchanges.
-/
import Canon.Lemmas.Manifold.WindingHomUniverse
import Canon.Lemmas.RefinedNotions.ClosedTwist.InfiniteCore
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.NullSides
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureExchange

/-!
# Sides below the tube of a knot of infinite order

The handlebodies above a side below the tube of a knot, in the manifold after surgery and in the
manifold, differ by an exchange of a parallel of the knot for a meridian.  Let the class of the knot
in the first homology have infinite order.  Then some map to the circle has a degree along the
knot, and it has none along loops that die in the handlebodies of the manifold.  So the parallel
occurs in no winding that comes from these, and the exchange is one of linearly independent circles.

## Main results

* `RefinedNotions.HasInfiniteCore.exists_degree_ne_zero`: the map to the circle.
* `RefinedNotions.inf_windings_le_of_degree_ne_zero`: exchanges of a circle with a degree.
* `RefinedNotions.isFreeExchange_of_isUpperExchange`, `RefinedNotions.isFreeExchange_of_isCarriedSide`:
  the exchange above a side below the tube.
-/

noncomputable section

open Set Function Canon HeegaardFloer FloerAnalysis FloerAnalysis.BDC Bruschlinsky
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.ContactClass
open BasedSurface GaugeAnalysis.KnotExterior AlgebraicTopology
open SingularHomology FloerTheory.NegativeDefinite
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Topology

namespace RefinedNotions

/-- **An exchange of one circle is free** when a class of the surface dies in the other two
handlebodies and has a degree along the old circle. -/
theorem inf_windings_le_of_degree_ne_zero {F : BasedSurface} {V X X' : Body F} {n : ℕ}
    {b b' : Fin n → SimpleClosedCurve (𝓡 2) F} (hX : X.IsCompleteSystem b)
    (hX' : X'.IsCompleteSystem b') {j : Fin n} (hj : ∀ k, k ≠ j → (b k).range = (b' k).range)
    {κ : H1 F} (hκV : ∀ L ∈ V.windings, L κ = 0) (hκX : ∀ L ∈ X'.windings, L κ = 0)
    (hκ : degree (curveMap (b j)) κ ≠ 0) :
    X.windings ⊓ (V.windings ⊔ X'.windings) ≤ X'.windings := by
  have hb : ∀ k, k ≠ j → degree (curveMap (b k)) ∈ X'.windings := fun k hk => by
    rw [hX'.isOfSystem.windings_eq]
    exact degree_mem_windingSpan (isEmbedding_curveMap _)
      ⟨k, (hj k hk).symm.trans (range_curveMap _).symm⟩
  rintro L ⟨hL, hL'⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.1 hL'
  have h0 : L κ = 0 := by rw [← hAB, LinearMap.add_apply, hκV A hA, hκX B hB, add_zero]
  obtain ⟨c, rfl⟩ : ∃ c : Fin n → ℤ, ∑ k, c k • degree (curveMap (b k)) = L := by
    refine (mem_windingSpan_iff fun k => isEmbedding_curveMap (b k)).1 ?_
    exact (congrArg (fun r => windingSpan (range r)) (funext fun k => range_curveMap _)).symm.le
      (hX.isOfSystem.windings_eq.le hL)
  have hc : c j = 0 := by
    rw [LinearMap.sum_apply, Finset.sum_eq_single j (fun k _ hk => by
      rw [LinearMap.smul_apply, hκX _ (hb k hk), smul_zero]) (by simp)] at h0
    exact (smul_eq_zero.1 h0).resolve_right hκ
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : k = j
  · rw [hk, hc, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (hb k hk)

variable {X X₀ : BasedThreeManifold} {C : Knot.Link (𝓡 3) X.carrier 1}

/-- **A knot of infinite order** has a degree for some map to the circle. -/
theorem HasInfiniteCore.exists_degree_ne_zero (hC : HasInfiniteCore C) (T : Knot.Tube C) :
    ∃ c : C(Circle, X.carrier), (∀ t, c (Circle.exp t) = C 0 t) ∧
      ∃ θ : C(X.carrier, Circle), Circle.degree (θ.comp c) ≠ 0 := by
  let c : C(Circle, X.carrier) := ⟨fun u => T 0 ((1 : ℤ) * Complex.arg u, 0),
    (T.continuous_apply_int_mul_arg 0 1).comp (f := fun u : Circle => (u, (0 : ℂ))) (by fun_prop)⟩
  have hc : ∀ r, c (Circle.exp r) = C 0 r := fun r =>
    (T.apply_int_mul_arg_exp 0 1 r 0).trans (by simp [T.core])
  obtain ⟨F, α, hF, hα, hne⟩ := Manifold.exists_isWindingHom_apply_ne_zero (𝓡 3) (hC c hc)
  refine ⟨c, hc, ⟨fun x => ⟨F x, mem_sphere_zero_iff_norm.2 (hα.2.1 x)⟩,
    hF.continuous.subtype_mk _⟩, fun h0 => hne ?_⟩
  obtain ⟨g, hg⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h0
  have h1 : IsWindingHom (fun u => F (c u)) (α.comp (integralH1.map c).toAddMonoidHom) :=
    hα.comp_continuousMap c
  refine DFunLike.congr_fun (eq_zero_of_forall_loop
    (α.comp (integralH1.map c).toAddMonoidHom) fun s hs => ?_) windingOne
  have h2 := h1.2.2 s ((2 * Real.pi)⁻¹ • g.comp s) hs fun p => ?_
  · simpa [hs] using h2
  · refine (congrArg Subtype.val (hg (s p))).trans ?_
    have h3 : 2 * Real.pi * ((2 * Real.pi)⁻¹ • g.comp s) p = g (s p) :=
      mul_inv_cancel_left₀ Real.two_pi_pos.ne' _
    rw [Circle.coe_exp, ← h3]
    push_cast
    rfl

/-- **A parallel of the core** of a tube is homotopic to the core, also when it is moved by a map
that fixes the core. -/
theorem homotopic_of_apply_exp (T : Knot.Tube C) (Φ : C(X.carrier, X.carrier))
    (hΦ : ∀ t, Φ (C 0 t) = C 0 t) {c γ : C(Circle, X.carrier)}
    (hc : ∀ t, c (Circle.exp t) = C 0 t) {y : ℝ} {w : ℂ}
    (hγ : ∀ t, γ (Circle.exp t) = Φ (T 0 (t + y, w))) : c.Homotopic γ := by
  have h := T.continuous_apply_int_mul_arg 0 1
  refine ⟨⟨⟨fun p => Φ (T 0 ((1 : ℤ) * Complex.arg (p.2 * Circle.exp (p.1 * y) : Circle),
    p.1 * w)), ?_⟩, fun u => ?_, fun u => ?_⟩⟩
  · refine Φ.continuous.comp (h.comp (g := fun x : Circle × ℂ => _)
      (f := fun p : unitInterval × Circle => (p.2 * Circle.exp (p.1 * y), (p.1 * w : ℂ))) ?_)
    fun_prop
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    rw [hc, ← hΦ, ← T.core]
    simp [← T.apply_arg_exp 0 t]
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    rw [hγ, ← T.apply_arg_exp, Circle.exp_add]
    simp

section Sides

variable {T : Knot.Tube C} (E : DualTube X X₀ T) {h : X.carrier → ℝ}
  (hh : ∀ x, levelFn T x = 0 → h =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
  (hw : X.basepoint ∉ T.closedTube) (hC : HasInfiniteCore C) {f : Flavour}
  {s₀ : (reversed X₀).SpinClass} {s : (reversed X).SpinClass} {W : BasedSide X}
  (hW : W.IsBelow h T.closedTube)
include E hh hw hC hW

/-- **Sides below the tube of a knot of infinite order.** The handlebodies above such a side, in the
manifold after surgery on the knot and in the manifold, differ by an exchange of linearly
independent circles. -/
theorem isFreeExchange_of_isUpperExchange {n₀ : FloerVertex (reversed X₀) f s₀}
    {n : FloerVertex (reversed X) f s} {u : VertexReading n₀} {v : VertexReading n}
    (hU₀ : n₀.side.carrier = E.toBase ⁻¹' W.carrier) (hn : n.side = turnedSide W)
    {g : Diffeo u.surface v.surface} (hg : ∀ x, v.incl (g x) = E.toBase (u.incl x))
    (h : IsUpperExchange (BodyPair.move g u.pair) v.pair) :
    IsFreeExchange (BodyPair.move g u.pair) v.pair where
  toIsUpperExchange := h
  inf_windings_le := by
    obtain ⟨t, b, b', Φ, -, y, hb, hj, hid, -, hp⟩ :=
      exists_isExchangeSystem_of_toBase E hh hw u v hW hU₀ hn hg
    let j : C(v.surface, X.carrier) := v.incl
    obtain ⟨c, hc, θ, hθ⟩ := hC.exists_degree_ne_zero T
    have hΦ : ∀ r, Φ (C 0 r) = C 0 r := fun r => hid _ (by
      rw [← T.core 0 r, levelFn_apply, GaugeAnalysis.KnotExterior.profile_of_le] <;> norm_num)
    have h1 := homotopic_of_apply_exp T ⟨Φ, Φ.continuous⟩ hΦ hc (y := y)
      (γ := j.comp (curveMap (b (Fin.last t)))) fun r =>
        (congrArg j (curveMap_exp _ r)).trans ((hp _).trans (by
          rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
          rfl))
    have hr : ∀ x, j x ∈ closure n.side.carrier \ n.side.carrier := fun x =>
      isOpen_interior.frontier_eq.subset (v.range_incl.subset (mem_range_self x))
    refine inf_windings_le_of_degree_ne_zero hb.left hb.right hj (κ := cls (θ.comp j))
      (fun L hL => apply_cls_eq_zero (fun x => (hr x).1) θ.continuous.continuousOn (fun _ => rfl)
        (h.lower_eq.symm.trans (v.lower_pair _) ▸ hL))
      (fun L hL => apply_cls_eq_zero (fun x => (hr x).2) θ.continuous.continuousOn (fun _ => rfl)
        (v.upper_pair _ ▸ hL)) ?_
    rw [degree_cls]
    exact Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl θ).comp h1) ▸ hθ

/-- **Carried sides below the tube of a knot of infinite order** differ by an exchange of linearly
independent circles. -/
theorem isFreeExchange_of_isCarriedSide
    {M : ModelTheory bodyPairs (VariableComplex.{0, 0} (ZMod 2))} {R₀ : ComplexReading f s₀ M}
    {R : ComplexReading f s M}
    {hne₀ : ∀ n : FloerVertex (reversed X₀) f s₀, (n.diagram.spinGenerators s₀).Nonempty}
    {hne : ∀ n : FloerVertex (reversed X) f s, (n.diagram.spinGenerators s).Nonempty}
    {i₀ : Σ n : FloerVertex (reversed X₀) f s₀, VertexReading n}
    {i : Σ n : FloerVertex (reversed X) f s, VertexReading n}
    {g : Diffeo i₀.2.surface i.2.surface} (hi : i.1.side = turnedSide W)
    (hg : IsCarriedSide (i₀ := i₀) (i := i) (vertexSteps R₀ hne₀) (vertexSteps R hne) E.toBase
      (@IsUpperExchange) g) : IsFreeExchange (BodyPair.move g i₀.2.pair) i.2.pair :=
  isFreeExchange_of_isUpperExchange E hh hw hC hW (hg.carrier_eq.trans
    (congrArg (fun V : BasedSide (reversed X) => E.toBase ⁻¹' V.carrier) hi)) hi hg.incl_apply
    hg.rel

end Sides

end RefinedNotions

end
