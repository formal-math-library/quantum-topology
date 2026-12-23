/-
Lemmas only: the torsion of a link exterior from a closed braid with the same exterior as a cable.
-/
import Canon.Lemmas.Alexander.BraidExteriorTorsion.Model
import Canon.Lemmas.CWComplex.TorsionModel.Push
import Canon.Lemmas.Kirby.BraidExterior.MaximalAbelian
import Canon.Lemmas.Kirby.BraidExterior.MeridianClass
import Canon.Lemmas.Kirby.CableSpace.Orientation
import Canon.Lemmas.SeibergWitten.TorsionSide.CableTorsion

/-!
# The torsion of a link exterior along a positive class

Let `a i ≥ 1` be the values of a class on the meridians of a link of the three-sphere.  The
exterior of the cable of `a i` copies is that of a closed braid `β`, so its torsion is
`± t ^ k Δ_β / (t - 1)`, and by the cable rule it is `± t ^ k ∏ (t ^ l i - 1) ^ (a i - 1)` times
one and the same element `τL`, the torsion along the class of every covering with commutative
group of the exterior of the link.

## Main results

* `Knot.Tube.comp_eq_of_meridian_lifts`: classes are seen on the meridians.
* `SeibergWitten.TorsionSide.exists_braid_cable_torsion`: the torsions.
-/

open scoped Manifold ContDiff Topology LaurentPolynomial
open CategoryTheory Set Metric GroupRing MulAction Topology.RelCWComplex SingularHomology
open LaurentPolynomial (T)

noncomputable section

namespace Alexander

/-- The induced maps of group rings compose. -/
theorem groupRingHom_comp_mapDomainRingHom {G H : Type*} [Group G] [Group H]
    (ψ : H →* Multiplicative ℤ) (θ : G →* H) :
    (groupRingHom ψ).comp (MonoidAlgebra.mapDomainRingHom ℤ θ) = groupRingHom (ψ.comp θ) :=
  MonoidAlgebra.ringHom_ext (fun r => by simp [groupRingHom, tpow])
    fun g => by simp [groupRingHom, tpow]

end Alexander

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (N : Tube L)
  {F G : Type} [TopologicalSpace F] [CommGroup G] [MulAction G F] {q : F → ↥N.exterior}

/-- **Classes are seen on the meridians**: a homomorphism which is `a i` on the translations of
the lifts of the meridians is the class with the values `a i`, through the map of the maximal
abelian covering. -/
theorem comp_eq_of_meridian_lifts (hq : IsQuotientCoveringMap q G) (ψ : G →* Multiplicative ℤ)
    (a : Fin n → ℤ) (hψ : ∀ i (Λ : C(ℝ, F)) (g : G),
      (∀ x, q (Λ x) = N.exteriorMeridian i (Circle.exp (2 * Real.pi * x))) →
      Λ 1 = g • Λ 0 → ψ g = Multiplicative.ofAdd (a i))
    {κ : integralH1 ↥N.exterior →+ ℤ} (hκ : ∀ i, κ (N.meridianH1 i) = a i)
    (θ : Multiplicative (integralH1 ↥N.exterior) →* G)
    (hθ : ∀ (γ : C(Circle, ↥N.exterior)) (Λ : C(ℝ, F)) (g : G),
      (∀ x, q (Λ x) = γ (Circle.exp (2 * Real.pi * x))) → Λ 1 = g • Λ 0 →
      θ (Multiplicative.ofAdd (integralH1.map γ integralH1.circleGenerator)) = g) :
    ψ.comp θ = AddMonoidHom.toMultiplicative κ := by
  have h : MonoidHom.toAdditiveLeft (ψ.comp θ) = κ :=
    (N.existsUnique_hom_meridianH1 a).unique (fun i => by
      obtain ⟨Λ, hΛ⟩ := hq.exists_lift_of_contractibleSpace
        ((N.exteriorMeridian i).comp ⟨fun x => Circle.exp (2 * Real.pi * x), by fun_prop⟩)
      obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 (show q (Λ 1) = q (Λ 0) by simp [hΛ])
      show (ψ (θ (Multiplicative.ofAdd
        (integralH1.map (N.exteriorMeridian i) integralH1.circleGenerator)))).toAdd = a i
      rw [hθ _ Λ g hΛ hg.symm, hψ i Λ g hΛ hg.symm]
      rfl) hκ
  rw [← h]
  rfl

end Knot.Tube

namespace SeibergWitten.TorsionSide

open Knot

/-- A unit of `ℤ[t, t⁻¹]` is a signed power of `t`, also in a field containing them. -/
theorem exists_eq_sign_mul_T {K : Type*} [CommRing K] (θ : ℤ[T;T⁻¹] →+* K) (u : ℤ[T;T⁻¹]ˣ) :
    ∃ (ε : ℤˣ) (k : ℤ), θ u = ((ε : ℤ) : K) * θ (T k) := by
  obtain ⟨k, hk | hk⟩ := LaurentPolynomial.int_isUnit_iff.1 u.isUnit
  · exact ⟨1, k, by simp [hk]⟩
  · exact ⟨-1, k, by simp [hk]⟩

/-- **The torsions of a cable, of its braid and of the link.**  For values `a i ≥ 1` on the
meridians with all `l i = ∑ j, lk i j * a j` not zero, the exterior of the cable is that of the
closure of a braid `β`, and there are `τA`, `τL` obeying the rule of the braid and the cable rule
such that `τL` is the torsion along the class of every covering of the exterior of the link. -/
theorem exists_braid_cable_torsion {n : ℕ} [NeZero n]
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (N : Tube L)
    (hN : N.PreservesOrientation (Manifold.sphereOrientation 3)) (a : Fin n → ℕ)
    (ha : ∀ i, 1 ≤ a i)
    (hl : ∀ i,
      ∑ j, L.linkingMatrix (fun l => (N.corePair l).sphereLinkingNumber 0 1) i j * (a j : ℤ) ≠ 0)
    {K : Type} [Field K] (θ : ℤ[T;T⁻¹] →+* K) (hθ : Function.Injective θ) :
    ∃ (s : ℕ) (β : Braid.BraidGroup (s + 1)) (C : Braid.ClosureTube β) (τA τL : K),
      (N.cableTube a).SameExterior C.tube ∧
      (∃ (ε : ℤˣ) (k : ℤ),
        τA * (θ (T 1) - 1) = ((ε : ℤ) : K) * θ (T k) * θ (Burau.alexander β)) ∧
      (∃ (ε : ℤˣ) (k : ℤ), τA = ((ε : ℤ) : K) * θ (T k) *
        θ (listDenominator (List.ofFn fun i => List.replicate (a i - 1)
          (∑ j, L.linkingMatrix (fun l => (N.corePair l).sphereLinkingNumber 0 1) i j *
            (a j : ℤ))).flatten) * τL) ∧
      ∀ {F G : Type} [TopologicalSpace F] [CommGroup G] [MulAction G F]
        [ContinuousConstSMul G F] {q : F → ↥N.exterior} (_ : IsQuotientCoveringMap q G)
        (ψ : G →* Multiplicative ℤ),
        (∀ i (Λ : C(ℝ, F)) (g : G),
          (∀ x, q (Λ x) = N.exteriorMeridian i (Circle.exp (2 * Real.pi * x))) →
          Λ 1 = g • Λ 0 → ψ g = Multiplicative.ofAdd ((a i : ℕ) : ℤ)) →
        IsModelTorsion F (θ.comp (Alexander.groupRingHom ψ)) τL := by
  classical
  -- the link
  obtain ⟨_, E, _, _, p, hp⟩ := N.exists_isMaximalAbelianCovering_exterior
  have hpq := hp.1.toMultiplicative
  have := hpq.toContinuousConstSMul
  obtain ⟨κ, hκ, -⟩ := N.existsUnique_hom_meridianH1 fun i => (a i : ℤ)
  obtain ⟨_, _⟩ := N.exists_finite_cwComplex_exterior
  obtain ⟨τL, hτL⟩ := exists_isModelTorsion_of_cwComplex hpq
    (θ.comp (Alexander.groupRingHom (AddMonoidHom.toMultiplicative κ)))
  have hpush : ∀ {F G : Type} [TopologicalSpace F] [CommGroup G] [MulAction G F]
      [ContinuousConstSMul G F] {q : F → ↥N.exterior} (_ : IsQuotientCoveringMap q G)
      (ψ : G →* Multiplicative ℤ),
      (∀ i (Λ : C(ℝ, F)) (g : G),
        (∀ x, q (Λ x) = N.exteriorMeridian i (Circle.exp (2 * Real.pi * x))) →
        Λ 1 = g • Λ 0 → ψ g = Multiplicative.ofAdd ((a i : ℕ) : ℤ)) →
      IsModelTorsion F (θ.comp (Alexander.groupRingHom ψ)) τL := by
    intro F G _ _ _ _ q hq ψ hψ
    obtain ⟨η, Φ, hΦ, hη, hev⟩ := hp.exists_equivariant_lift hq
    refine IsModelTorsion.push hpq hq η Φ hΦ (fun g x => hη g x) ?_
    rwa [RingHom.comp_assoc, Alexander.groupRingHom_comp_mapDomainRingHom,
      N.comp_eq_of_meridian_lifts hq ψ _ hψ hκ η hev]
  -- the cable
  have : NeZero (∑ i, a i) := ⟨fun h => by
    have := (Finset.sum_eq_zero_iff.1 h) 0 (Finset.mem_univ _)
    have := ha 0
    omega⟩
  have hT := hN.cableTube a
  obtain ⟨_, E', _, _, p', hp'⟩ := (N.cableTube a).exists_isMaximalAbelianCovering_exterior
  have hq := hp'.1.toMultiplicative
  have := hq.toContinuousConstSMul
  have := hp'.2.1
  obtain ⟨κ', hκ', -⟩ := (N.cableTube a).existsUnique_hom_meridianH1 fun _ => (1 : ℤ)
  let ψ : Multiplicative (integralH1 ↥(N.cableTube a).exterior) →* Multiplicative ℤ :=
    AddMonoidHom.toMultiplicative κ'
  have hexp : ∀ x : ℝ, (Circle.exp (2 * Real.pi * x) : ℂ) =
      Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) := fun x => Circle.coe_exp _
  -- the class on the meridians of the cable
  have hone : ∀ k (Λ : C(ℝ, E')) (g : Multiplicative (integralH1 ↥(N.cableTube a).exterior)),
      (∀ x, (p' (Λ x) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        N.cableTube a k (0, Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I))) →
      Λ 1 = g • Λ 0 → ψ g = Multiplicative.ofAdd 1 := by
    intro k Λ g hΛ hg
    rw [← hκ' k]
    exact congrArg (fun c => Multiplicative.ofAdd (κ' c)) (hp'.eq_class_of_lift
      ((N.cableTube a).exteriorMeridian k) (fun x => Subtype.ext ((hΛ x).trans (by
        rw [← hexp]; rfl))) hg)
  -- the braid
  obtain ⟨s, w, f, B, NB, hw, hB, hNB, hsame⟩ :=
    Braid.exists_isClosedBraidFrom_sameExterior (N.cableTube a) hT
  obtain ⟨e, h, hh, -⟩ := hsame.exists_homeomorph
  obtain ⟨u, hu⟩ := Alexander.exists_isModelTorsion_exterior_of_isClosedBraidFrom hw hB NB hq h ψ
    (fun i => by
      obtain ⟨Λ, hΛ, hΛ1⟩ := hp'.exists_lift_circle
        ((h.symm : C(↥NB.exterior, ↥(N.cableTube a).exterior)).comp (NB.exteriorMeridian i))
      obtain ⟨x, γ, c, hc, hm⟩ := NB.exists_meridian_translation_of_circle hNB h hq.continuous
        Λ (Multiplicative.ofAdd (integralH1.map ((h.symm :
          C(↥NB.exterior, ↥(N.cableTube a).exterior)).comp (NB.exteriorMeridian i))
            integralH1.circleGenerator)) (fun x => by
          have := congrArg h (hΛ x)
          rw [ContinuousMap.comp_apply] at this
          refine (congrArg Subtype.val (this.trans (h.apply_symm_apply _))).trans ?_
          show NB i (0, (Circle.exp (2 * Real.pi * x) : ℂ)) = _
          rw [hexp]
          push_cast
          rfl) hΛ1
      refine ⟨x, _, γ, c, hc, hm, ?_⟩
      show Multiplicative.ofAdd (κ' (integralH1.map _ _)) = _
      rw [integralH1.map_comp_apply, ← Tube.meridianH1, ← hh i, ← integralH1.map_comp_apply,
        show (h.symm : C(↥NB.exterior, ↥(N.cableTube a).exterior)).comp
          (h : C(↥(N.cableTube a).exterior, ↥NB.exterior)) = ContinuousMap.id _ from
            ContinuousMap.ext h.symm_apply_apply,
        integralH1.map_id, LinearMap.id_apply, hκ'])
    θ hθ
  -- the preimage of the exterior of the link
  have hsub : N.exterior ⊆ (N.cableTube a).exterior := fun x hx =>
    N.exterior_cableTube a ▸ Or.inl hx
  set S : Set ↥(N.cableTube a).exterior := Subtype.val ⁻¹' N.exterior
  obtain ⟨ι, hι⟩ := Tube.exists_homeomorph_preimage_val hsub
  have hqS := (hq.preimageSubMulAction (fun g x => hq.map_smul g (e := x)) S).homeomorph_comp ι
  have hL := hpush hqS
    (ψ : Multiplicative (integralH1 ↥(N.cableTube a).exterior) →* Multiplicative ℤ)
    (fun i Λ g hΛ hg => by
      let Λ' : C(ℝ, E') := ⟨fun x => (Λ x).1, by fun_prop⟩
      have hΛ' : ∀ x, (p' (Λ' x) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          N i (0, Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)) := fun x => by
        refine ((hι _).symm.trans (congrArg Subtype.val (hΛ x))).trans ?_
        show N i (0, (Circle.exp (2 * Real.pi * x) : ℂ)) = _
        rw [hexp]
      have hg' : Λ' 1 = g • Λ' 0 := congrArg Subtype.val hg
      have hper : ∀ x, Λ' (x + 1) = g • Λ' x := hq.forall_add_one_eq_smul hg' fun x => Subtype.ext
        (by rw [hΛ', hΛ', ← hexp, ← hexp, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi,
          mul_one])
      choose R r hR hr using fun j : Fin (a i) => hq.exists_monodromy
        (((N.cableTube a).exteriorMeridian (finSigmaFinEquiv ⟨i, j⟩)).comp
          ⟨fun x => Circle.exp (2 * Real.pi * x), by fun_prop⟩) fun x => by
            simp [mul_add, Circle.exp_add]
      have hR' : ∀ j x, (p' (R j x) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          N.cableTube a (finSigmaFinEquiv ⟨i, j⟩)
            (0, Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)) := fun j x => by
        rw [hR j x, ← hexp]
        rfl
      rw [N.monodromy_meridian_eq_prod a hq i hΛ' hper hR' hr, map_prod,
        Finset.prod_congr rfl fun j _ => hone _ (R j) (r j) (hR' j) (by simpa using hr j 0)]
      exact Multiplicative.toAdd.injective (by simp))
  -- the two rules
  obtain ⟨ε, k, hcable⟩ := exists_cable_rule N hN a ha hq ψ
    (fun k Λ g hΛ hg => hone k Λ g hΛ (by simpa using hg 0)) hl θ hθ hu hL
  obtain ⟨ε', k', hu'⟩ := exists_eq_sign_mul_T θ u
  refine ⟨s, _, ⟨_, B, Braid.ClosedBraid.isClosure_of_isClosedBraid ⟨f, hB⟩, NB, hNB⟩, _, τL, hsame,
    ⟨ε', k', ?_⟩, ⟨ε, k, hcable⟩, hpush⟩
  have hT1 : θ (T 1) ≠ 1 := by
    rw [← map_one θ, hθ.ne_iff, ← LaurentPolynomial.T_zero]
    exact LaurentPolynomial.T_injective.ne one_ne_zero
  rw [div_mul_cancel₀ _ (sub_ne_zero.2 hT1), hu']

end SeibergWitten.TorsionSide
