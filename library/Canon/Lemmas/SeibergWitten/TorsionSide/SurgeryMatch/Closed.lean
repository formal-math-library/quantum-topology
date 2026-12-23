/-
Lemmas only: the torsions of a surgery, of the cable in the twisted tube and of its braid.
-/
import Canon.Lemmas.Kirby.SurgeryTorsion
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.SeibergWitten.TorsionSide.SurgeryMatch.LinkTorsion

/-!
# The torsions of a surgery with a positive class

Let `g` exhibit `M` as surgery along the parallels of a tube `T` and `c` be a class with the
values `a i ≥ 1` on the meridians `μ i`, which are also its values on the parallels of the tube
twisted once.  The exterior of the cable of `a i` copies in the twisted tube is that of a closed
braid `β`, and a torsion `τM` of `M` along `c` goes with torsions `τA`, `τL` obeying the rules
of the braid, the cable and the surgery.

## Main results

* `Kirby.IsSurgeryExterior.injOn_exterior`: the map is one to one on the exterior.
* `SeibergWitten.TorsionSide.exists_surgery_match`: the torsions.
-/

open scoped Manifold ContDiff Topology LaurentPolynomial
open Set Metric GroupRing MulAction Topology Topology.RelCWComplex SingularHomology
open LaurentPolynomial (T)

noncomputable section

namespace Kirby.IsSurgeryExterior

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {R : Knot.Tube L.toLink} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The map of a surgery is one to one on the exterior. -/
theorem injOn_exterior (hx : IsSurgeryExterior L R M o g) : InjOn g R.exterior := by
  obtain ⟨-, ⟨e, he⟩, -, -⟩ := hx
  intro x hx' y hy h
  have hval : ∀ z (hz : z ∈ R.exterior),
      g z = e.symm (Trace.boundaryMk (attachingMap R)
        (Sum.inl ⟨z, (exterior_attachingMap R).superset hz⟩)) := fun z hz =>
    e.eq_symm_apply.2 (Subtype.ext (he z hz))
  rw [hval x hx', hval y hy] at h
  exact congrArg Subtype.val ((Trace.boundaryMk_inl_eq_inl_iff _).1 (e.symm.injective h))

end Kirby.IsSurgeryExterior

namespace SeibergWitten.TorsionSide

open Knot

/-- **The torsions of a surgery with positive class.** -/
theorem exists_surgery_match {n : ℕ} [NeZero n] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {R : Tube L} {F : Fin n → ℤ}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {o : Manifold.Orientation I M} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hx : Kirby.IsSurgeryExterior ⟨L, F⟩ R M o g)
    {E : Type} [TopologicalSpace E] [AddAction (integralH1 M) E]
    [ContinuousConstSMul (Multiplicative (integralH1 M)) E] {p : C(E, M)}
    (hp : IsMaximalAbelianCovering p) (c : integralH1 M →+ ℤ) (μ : Fin n → C(Circle, M))
    (hμ : ∀ i (z : Circle), μ i z = g (R i (0, (z : ℂ)))) {a : Fin n → ℕ} (ha : ∀ i, 1 ≤ a i)
    (hca : ∀ i, c (integralH1.map (μ i) integralH1.circleGenerator) = (a i : ℤ))
    (hN : (R.twist fun _ => 1).PreservesOrientation (Manifold.sphereOrientation 3))
    (hl : ∀ i, ∑ j, L.linkingMatrix
      (fun l => ((R.twist fun _ => 1).corePair l).sphereLinkingNumber 0 1) i j * (a j : ℤ) =
        (a i : ℤ))
    {K : Type} [Field K] (θ : ℤ[T;T⁻¹] →+* K) (hθ : Function.Injective θ) :
    ∃ (r : ℕ) (β : Braid.BraidGroup (r + 1)) (C : Braid.ClosureTube β) (τA τL τM : K),
      ((R.twist fun _ => 1).cableTube a).SameExterior C.tube ∧
      (∃ (ε : ℤˣ) (k : ℤ),
        τA * (θ (T 1) - 1) = ((ε : ℤ) : K) * θ (T k) * θ (Burau.alexander β)) ∧
      (∃ (ε : ℤˣ) (k : ℤ), τA = ((ε : ℤ) : K) * θ (T k) *
        θ (listDenominator (List.ofFn fun i => List.replicate (a i - 1) (a i : ℤ)).flatten) *
          τL) ∧
      (∃ (ε : ℤˣ) (k : ℤ), τM * θ (listDenominator
        (List.ofFn fun i => -c (integralH1.map (μ i) integralH1.circleGenerator))) =
          ((ε : ℤ) : K) * θ (T k) * τL) ∧
      IsModelTorsion E (θ.comp (Alexander.groupRingHom (AddMonoidHom.toMultiplicative c))) τM := by
  have hl₀ : ∀ i, ∑ j, L.linkingMatrix
      (fun l => ((R.twist fun _ => 1).corePair l).sphereLinkingNumber 0 1) i j * (a j : ℤ) ≠ 0 :=
    fun i => by
      rw [hl i]
      exact_mod_cast (Nat.one_le_iff_ne_zero.1 (ha i))
  obtain ⟨r, β, C, τA, τL, hsame, hA, hcable, hpush⟩ :=
    exists_braid_cable_torsion (R.twist fun _ => 1) hN a ha hl₀ θ hθ
  simp only [hl] at hcable
  set ψ := AddMonoidHom.toMultiplicative c
  set φ := θ.comp (Alexander.groupRingHom ψ) with hφdef
  -- the exterior
  have := hx.t2Space
  have : CompactSpace ↥R.exterior := isCompact_iff_compactSpace.1 R.isClosed_exterior.isCompact
  let h₀ : ↥R.exterior ≃ₜ ↥(g '' R.exterior) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn g R.exterior hx.injOn_exterior)
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hx.continuousOn_exterior) _)
  let h : ↥(g '' R.exterior) ≃ₜ ↥(R.twist fun _ => 1).exterior :=
    h₀.symm.trans (Homeomorph.setCongr (R.exterior_twist _).symm)
  have hq := hp.1.toMultiplicative
  have hL : IsModelTorsion
      (preimageSubMulAction (fun s e => hq.map_smul s (e := e)) (g '' R.exterior)) φ τL := by
    refine hpush ((hq.preimageSubMulAction (fun s e => hq.map_smul s (e := e)) _).homeomorph_comp
      h) ψ fun i Λ s hΛ hs => ?_
    let Λ' : C(ℝ, E) := ⟨fun x => (Λ x).1, by fun_prop⟩
    have hΛ' : ∀ x, p (Λ' x) = μ i (Circle.exp (2 * Real.pi * x)) := fun x => by
      have hy := congrArg (fun y => (h.symm y : M)) (hΛ x)
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply] at hy
      refine hy.trans ?_
      show g ((R.twist fun _ => 1) i (0, _)) = _
      rw [hμ, R.twist_apply_zero]
    have hs' : Λ' 1 = s.toAdd +ᵥ Λ' 0 := congrArg Subtype.val hs
    show Multiplicative.ofAdd (c s.toAdd) = _
    rw [hp.eq_class_of_lift (μ i) hΛ' hs', hca]
  -- the surgery
  choose Λ hΛ hΛt using fun i => hp.exists_lift_circle (μ i)
  let t : Fin n → Multiplicative (integralH1 M) := fun i =>
    Multiplicative.ofAdd (integralH1.map (μ i) integralH1.circleGenerator)
  have hφt : ∀ i, φ (MonoidAlgebra.of ℤ _ (t i)) = θ (T (a i : ℤ)) := fun i => by
    rw [hφdef, RingHom.comp_apply, Alexander.groupRingHom_of]
    show θ (T (c (integralH1.map (μ i) integralH1.circleGenerator))) = _
    rw [hca]
  have hT : ∀ b : ℤ, b ≠ 0 → θ (T b) ≠ 1 := fun b hb => by
    rw [← map_one θ, hθ.ne_iff]
    intro h1
    have := congrArg (fun P : ℤ[T;T⁻¹] => P.coeff b) h1
    simp only [T, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at this
    exact one_ne_zero (this.trans (Finsupp.single_eq_of_ne hb))
  have hne : ∀ i, φ (MonoidAlgebra.of ℤ _ (t i)) ≠ 1 := fun i => by
    rw [hφt]
    exact hT _ (by exact_mod_cast Nat.one_le_iff_ne_zero.1 (ha i))
  refine ⟨r, β, C, τA, τL, τL * ∏ i, (φ (MonoidAlgebra.of ℤ _ (t i)) - 1)⁻¹, hsame, hA, hcable,
    ⟨∏ _i : Fin n, -1, ∑ i, -(a i : ℤ), ?_⟩,
    hx.isModelTorsion hq φ Λ t (fun i x => (hΛ i x).trans (hμ i _)) hΛt hne hL⟩
  have hden : θ (listDenominator
      (List.ofFn fun i => -c (integralH1.map (μ i) integralH1.circleGenerator)) : ℤ[T;T⁻¹]) =
      ∏ i, θ (T (-(a i : ℤ)) - 1) := by
    rw [listDenominator, List.map_ofFn, List.prod_ofFn, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, hca]
    rfl
  have hTsum : θ (T (∑ i, -(a i : ℤ))) = ∏ i, θ (T (-(a i : ℤ))) := by
    rw [← map_prod]
    congr 1
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj,
        LaurentPolynomial.T_add, ih]
  rw [hden, hTsum, Units.coe_prod, Int.cast_prod, mul_assoc, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, mul_comm τL]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hne' : θ (T (a i : ℤ)) - 1 ≠ 0 := sub_ne_zero.2 ((hφt i) ▸ hne i)
  rw [hφt, inv_mul_eq_iff_eq_mul₀ hne', map_sub, map_one, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one]
  have hmul : θ (T (a i : ℤ)) * θ (T (-(a i : ℤ))) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
  linear_combination hmul

end SeibergWitten.TorsionSide
