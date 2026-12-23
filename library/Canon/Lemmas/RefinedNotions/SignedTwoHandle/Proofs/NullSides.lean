/-
Surgery on a binding changes the sides below the tube by null-homologous exchanges.
-/
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.NullExchange
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.NullWindings
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.CarriedReadings

/-!
# Sides below the tube of a binding

A side of a based three-manifold below the tube of a binding is one of the manifold after surgery
framed by the pages, and the handlebodies above it differ by an exchange of a meridian of the tube.
The fibration of the surgered manifold winds once along this meridian and not at all along the loops
that die in the two handlebodies of the surgered manifold.  So the exchange is null-homologous.

## Main definition

* `RefinedNotions.HasTubeAngle`: the angle of the tube extends to the surgered manifold.

## Main results

* `RefinedNotions.apply_cls_eq_zero`: windings of a map that extends.
* `RefinedNotions.DualTube.degree_meridian`: windings along a meridian of the tube.
* `RefinedNotions.hasTubeAngle_of_bindingSurgery`, `RefinedNotions.hasTubeAngle_of_isPageFramed`: surgery
  on a binding.
* `RefinedNotions.isNullExchange_of_isUpperExchange`, `RefinedNotions.isNullExchange_of_isCarriedSide`:
  the exchange above a side below the tube.
-/

noncomputable section

open Set Function Canon HeegaardFloer FloerAnalysis FloerAnalysis.BDC Bruschlinsky
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.ContactClass
open BasedSurface GaugeAnalysis.KnotExterior
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Topology unitInterval

namespace RefinedNotions

/-- A function to the circle that is continuous where loops of a surface die has no windings along
them. -/
theorem apply_cls_eq_zero {F : BasedSurface} {M : Type*} [TopologicalSpace M] {i : C(F, M)}
    {A : Set M} (h : ∀ x, i x ∈ A) {θ : M → Circle} (hθ : ContinuousOn θ A) {φ : C(F, Circle)}
    (hφ : ∀ x, φ x = θ (i x)) {L : H1 F →ₗ[ℤ] ℤ} (hL : L ∈ (dyingLoops i h).windings) :
    L (cls φ) = 0 := by
  obtain ⟨x, hx, rfl⟩ := Body.mem_windings.1 hL
  let ψ : C(A, Circle) := ⟨A.restrict θ, hθ.restrict⟩
  obtain rfl : φ = ψ.comp ⟨fun x => ⟨i x, h x⟩, i.continuous.subtype_mk h⟩ := ContinuousMap.ext hφ
  have h1 : FundamentalGroup.map (ψ.comp ⟨fun x => ⟨i x, h x⟩, i.continuous.subtype_mk h⟩) F.point
      x = 1 := by
    have := congrArg (FundamentalGroup.map ψ ⟨i F.point, h F.point⟩) (MonoidHom.mem_ker.1 hx)
    rw [map_one] at this
    rw [← this]
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
    rfl
  exact (congrArg (fun y => Multiplicative.toAdd (Circle.fundamentalGroupEquiv _ y)) h1).trans
    (by rw [map_one]; rfl)

section Meridian

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}

/-- Loops around the core of a tube, moved by a map that keeps the complement of the core, are
homotopic in the surgered manifold. -/
theorem DualTube.homotopic_of_toBase_eq (E : DualTube X X₀ T) {Φ : X.carrier → X.carrier}
    (hΦ : Continuous Φ) (hK : ∀ y ∉ range (K 0), Φ y ∉ range (K 0)) {t a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {γ γ' : C(Circle, X₀.carrier)}
    (hγ : ∀ u : Circle, E.toBase (γ u) = Φ (T 0 (t, a * (u⁻¹ : Circle))))
    (hγ' : ∀ u : Circle, E.toBase (γ' u) = Φ (T 0 (t, b * (u⁻¹ : Circle)))) :
    γ.Homotopic γ' := by
  let r : I → ℝ := fun s => a + s * (b - a)
  have hr : ∀ s, 0 < r s := fun s => by
    show 0 < a + s * (b - a)
    nlinarith [s.2.1, s.2.2, mul_nonneg s.2.1 hb.le, mul_nonneg (sub_nonneg.2 s.2.2) ha.le]
  have hc : Continuous fun p : I × Circle =>
      E.toBase.symm (Φ (T 0 (t, r p.1 * ((p.2⁻¹ : Circle) : ℂ)))) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    refine (DualTube.contMDiffAt_symm E (hK _ fun h => ?_)).continuousAt.comp
      (f := fun p : I × Circle => Φ (T 0 (t, r p.1 * ((p.2⁻¹ : Circle) : ℂ)))) ?_
    · have := T.apply_mem_range_core_iff.1 h
      simp [(hr p.1).ne'] at this
    · refine (hΦ.comp ((T.contMDiff_self 0).continuous.comp ?_)).continuousAt
      fun_prop
  refine ⟨⟨⟨_, hc⟩, fun u => E.toBase.injective ?_, fun u => E.toBase.injective ?_⟩⟩
  · simp [r, hγ]
  · simp [r, hγ']

/-- **The degree along a meridian of the tube** of a map of the surgered manifold to the circle that
is the angle of the tube outside the closed tube. -/
theorem DualTube.degree_meridian (E : DualTube X X₀ T) {θ : C(X₀.carrier, Circle)}
    (hθ : ∀ y t (w : ℂ), E.toBase y = T 0 (t, w) → 1 < ‖w‖ → (θ y : ℂ) = w / ‖w‖)
    {Φ : X.carrier → X.carrier} (hΦ : Continuous Φ) (hi : Injective Φ)
    (hid : ∀ y, levelFn T y ≤ -1 / 4 → Φ y = y) {t : ℝ} {γ : C(Circle, X₀.carrier)}
    (hγ : ∀ u : Circle, E.toBase (γ u) = Φ (T 0 (t, (u⁻¹ : Circle)))) :
    Circle.degree (θ.comp γ) = -1 := by
  have hcore : ∀ s, levelFn T (K 0 s) = -1 := fun s => by
    rw [← T.core 0 s, levelFn_apply, GaugeAnalysis.KnotExterior.profile_of_le (by simp)]
    simp
  have hK : ∀ y ∉ range (K 0), Φ y ∉ range (K 0) := by
    rintro y hy ⟨s, hs⟩
    exact hy ⟨s, hi ((hid _ ((hcore s).trans_le (by norm_num))).trans hs)⟩
  have hloop : ∀ r : ℝ, 0 < r → ∃ δ : C(Circle, X₀.carrier), ∀ u : Circle,
      E.toBase (δ u) = T 0 (t, r * (u⁻¹ : Circle)) := fun r hr => by
    refine ⟨⟨fun u => E.toBase.symm (T 0 (t, r * (u⁻¹ : Circle))), continuous_iff_continuousAt.2
      fun u => (DualTube.contMDiffAt_symm E fun h => ?_).continuousAt.comp
        (f := fun u : Circle => T 0 (t, r * ((u⁻¹ : Circle) : ℂ)))
        ((T.contMDiff_self 0).continuous.comp (by fun_prop)).continuousAt⟩,
      fun u => E.toBase.apply_symm_apply _⟩
    have := T.apply_mem_range_core_iff.1 h
    simp [hr.ne'] at this
  obtain ⟨δ, hδ⟩ := hloop (1 / 2) (by norm_num)
  obtain ⟨ε, hε⟩ := hloop 2 (by norm_num)
  have h1 : γ.Homotopic δ := DualTube.homotopic_of_toBase_eq E hΦ hK (t := t) (a := 1) (b := 1 / 2)
    one_pos (by norm_num) (fun u => by simp [hγ]) fun u => (hδ u).trans (hid _ (by
      rw [levelFn_apply, norm_mul, Circle.norm_coe, GaugeAnalysis.KnotExterior.profile_of_le] <;>
        norm_num)).symm
  have h2 : δ.Homotopic ε := DualTube.homotopic_of_toBase_eq E continuous_id (fun _ h => h) (t := t)
    (by norm_num) two_pos hδ hε
  rw [Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl θ).comp (h1.trans h2)),
    ← Circle.degree_zpow (-1)]
  refine congrArg Circle.degree (ContinuousMap.ext fun u => Circle.ext ?_)
  refine (hθ _ t _ (hε u) (by rw [norm_mul, Circle.norm_coe]; norm_num)).trans ?_
  rw [norm_mul, Circle.norm_coe]
  simp

end Meridian

/-- The angle of the tube of a knot, outside the closed tube, extends to a map of the surgered
manifold to the circle. -/
def HasTubeAngle {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
    {T : Knot.Tube K} (E : DualTube X X₀ T) : Prop :=
  ∃ θ : C(X₀.carrier, Circle), ∀ y t (w : ℂ), E.toBase y = T 0 (t, w) → 1 < ‖w‖ →
    (θ y : ℂ) = w / ‖w‖

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ}

/-- **The fibration of a surgery on a binding** is the angle of the tube outside the closed tube. -/
theorem hasTubeAngle_of_bindingSurgery (S : BindingSurgery X K π) (E : DualTube X S.result S.tube.1)
    (hE : ∀ y, E.toBase y ∉ S.tube.1.closedTube →
      S.cobordism.bordism.outEnd y = S.cylinder (E.toBase y, 1)) : HasTubeAngle E := by
  obtain ⟨h1, h2, h3⟩ := S.isExtended
  refine ⟨⟨fun y => ⟨S.fibration y, mem_sphere_zero_iff_norm.2 (h2 y).1⟩,
    h1.continuous.subtype_mk _⟩, fun y t w hy hw => ?_⟩
  have hT : E.toBase y ∉ S.tube.1.closedTube := fun h => by
    rw [hy, mem_closedTube_iff_levelFn, levelFn_apply, ← not_lt, profile_pos_iff] at h
    nlinarith
  exact (h3 _ hT y (hE y hT)).trans (hy ▸ S.tube.2 0 t w (norm_pos_iff.1 (one_pos.trans hw)))

/-- **The angle of an open book** extends to the manifold surgered along a tube of the binding that
is framed by the pages. -/
theorem hasTubeAngle_of_isPageFramed {X₀ : BasedThreeManifold} {T : Knot.Tube K}
    (E : DualTube X X₀ T) (hB : Manifold3.IsSupportingOpenBook.IsOpenBook X.orientation K π)
    (hT : Manifold3.IsPageFramed K π T) : HasTubeAngle E := by
  have h (x) (hx : x ∉ range (K 0)) := hB.1 x (by rwa [iUnion_range_knot])
  refine ⟨⟨fun y => ⟨dualAngle E π y, mem_sphere_zero_iff_norm.2 (norm_dualAngle E hT
    (fun x hx => (h x hx).2.1) y)⟩, (contMDiff_dualAngle E hT
      fun x hx => (h x hx).1).continuous.subtype_mk _⟩, fun y t w hy hw => ?_⟩
  have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
  exact (dualAngle_of_notMem E fun hy' => hw0 (T.apply_mem_range_core_iff.1
    (hy ▸ (E.toBase_mem_core_iff y).2 hy'))).trans (hy ▸ hT 0 t w hw0)

section Sides

variable (S : BindingSurgery X K π) (E : DualTube X S.result S.tube.1)
  (hE : ∀ y, E.toBase y ∉ S.tube.1.closedTube →
    S.cobordism.bordism.outEnd y = S.cylinder (E.toBase y, 1))
  {h : X.carrier → ℝ} (hh : ∀ x, levelFn S.tube.1 x = 0 → h =ᶠ[𝓝 x] fun y => 1 - levelFn S.tube.1 y)
  (hw : X.basepoint ∉ S.tube.1.closedTube) {f : Flavour} {s₀ : (reversed S.result).SpinClass}
  {s : (reversed X).SpinClass} {W : BasedSide X} (hW : W.IsBelow h S.tube.1.closedTube)
include hE hh hw hW

/-- **Sides below the tube of a binding.** The handlebodies above such a side, in the manifold after
surgery on the binding and in the manifold, differ by a null-homologous exchange. -/
theorem isNullExchange_of_isUpperExchange {n₀ : FloerVertex (reversed S.result) f s₀}
    {n : FloerVertex (reversed X) f s} {u : VertexReading n₀} {v : VertexReading n}
    (hU₀ : n₀.side.carrier = E.toBase ⁻¹' W.carrier) (hn : n.side = turnedSide W)
    {g : Diffeo u.surface v.surface} (hg : ∀ x, v.incl (g x) = E.toBase (u.incl x))
    (h : IsUpperExchange (BodyPair.move g u.pair) v.pair) :
    IsNullExchange (BodyPair.move g u.pair) v.pair := by
  obtain ⟨θ, hθ⟩ := hasTubeAngle_of_bindingSurgery S E hE
  obtain ⟨t, b, b', Φ, x, -, hb, hj, hid, hm, -⟩ :=
    exists_isExchangeSystem_of_toBase E hh hw u v hW hU₀ hn hg
  let j : C(u.surface, S.result.carrier) := u.incl
  let j' : C(v.surface, S.result.carrier) := j.comp ⟨g.symm, g.symm.toDiffeomorph.continuous⟩
  have hj' : ∀ x, E.toBase (j' x) = v.incl x := fun x => (hg _).symm.trans
    (congrArg v.incl (g.toDiffeomorph.apply_symm_apply x))
  have hκ : g.pullback (cls (θ.comp j')) = cls (θ.comp j) :=
    congrArg cls (ContinuousMap.ext fun x => congrArg (fun y => θ (j y))
      (g.toDiffeomorph.symm_apply_apply x))
  have h0 : ∀ {V : Body u.surface} {A : Set S.result.carrier} (hA : ∀ x, j x ∈ A),
      V = dyingLoops j hA → ∀ L ∈ Body.windings (V.map g.loops), L (cls (θ.comp j')) = 0 := by
    rintro _ A hA rfl L hL
    obtain ⟨L₀, hL₀, rfl⟩ := Body.mem_windings_map.1 hL
    exact (congrArg L₀ hκ).trans (apply_cls_eq_zero hA θ.continuous.continuousOn
      (fun _ => rfl) hL₀)
  have hr : ∀ x, j x ∈ closure n₀.side.carrier \ n₀.side.carrier := fun x =>
    isOpen_interior.frontier_eq.subset (u.range_incl.subset (mem_range_self x))
  have hdeg := DualTube.degree_meridian E hθ Φ.continuous Φ.injective hid (t := x)
    (γ := j'.comp (curveMap (b' (Fin.last t)))) fun u => by
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
      refine (hj' _).trans ((congrArg v.incl (curveMap_exp _ φ)).trans ((hm _).trans ?_))
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_neg]
  exact ⟨h, windings_le_sup_of_dual (BodyPair.move g u.pair).exists_lower hb.left hb.right
    hj (h0 (fun x => (hr x).1) (u.lower_pair _)) (h0 (fun x => (hr x).2) (u.upper_pair _))
    (((degree_cls _ _).trans hdeg).symm ▸ isUnit_one.neg)⟩

/-- **Carried sides below the tube of a binding** differ by a null-homologous exchange. -/
theorem isNullExchange_of_isCarriedSide
    {M : ModelTheory bodyPairs (VariableComplex.{0, 0} (ZMod 2))} {R₀ : ComplexReading f s₀ M}
    {R : ComplexReading f s M}
    {hne₀ : ∀ n : FloerVertex (reversed S.result) f s₀, (n.diagram.spinGenerators s₀).Nonempty}
    {hne : ∀ n : FloerVertex (reversed X) f s, (n.diagram.spinGenerators s).Nonempty}
    {i₀ : Σ n : FloerVertex (reversed S.result) f s₀, VertexReading n}
    {i : Σ n : FloerVertex (reversed X) f s, VertexReading n}
    {g : Diffeo i₀.2.surface i.2.surface} (hi : i.1.side = turnedSide W)
    (hg : IsCarriedSide (i₀ := i₀) (i := i) (vertexSteps R₀ hne₀) (vertexSteps R hne) E.toBase
      (@IsUpperExchange) g) : IsNullExchange (BodyPair.move g i₀.2.pair) i.2.pair :=
  isNullExchange_of_isUpperExchange S E hE hh hw hW (hg.carrier_eq.trans
    (congrArg (fun V : BasedSide (reversed X) => E.toBase ⁻¹' V.carrier) hi)) hi hg.incl_apply
    hg.rel

end Sides

end RefinedNotions

end
