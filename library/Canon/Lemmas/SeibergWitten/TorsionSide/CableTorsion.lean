/-
The cable rule of the torsion in the three-sphere.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.Kirby.CableSpace.Classes
import Canon.Lemmas.CWComplex.TorsionModel.Unique
import Canon.Lemmas.Kirby.CableSpace.Torsion
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.SeibergWitten.TorsionSide.Expanded

/-!
# The cable rule

Let `ψ` send the meridians of the cable of `a i` copies of each component of a link of the
three-sphere to `t`.  Then it sends the meridian of the `i`-th component to `t ^ a i` and its
parallel to `t ^ l i`, `l i = ∑ j, lk i j * a j` with the linking matrix of the tube, and the
torsion of the exterior of the cable is, up to a unit, `∏ (t ^ l i - 1) ^ (a i - 1)` times that
of the exterior of the link: the hypothesis `hcable` of
`Burau.exists_aeval_conwayPolynomial_mul_eq_of_torsion`, with the list of exponents `l i`, each
`a i - 1` times.

## Main results

* `Knot.Tube.toAdd_parallel_eq`: the classes.
* `SeibergWitten.TorsionSide.exists_cable_rule`: the rule.
-/

open scoped Manifold ContDiff Topology LaurentPolynomial
open CategoryTheory Set Metric GroupRing MulAction Topology.RelCWComplex
open LaurentPolynomial (T)

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (N : Tube L)
  (a : Fin n → ℕ) {F G : Type} [TopologicalSpace F] [CommGroup G] [MulAction G F]
  [ContinuousConstSMul G F] {q : F → ↥(N.cableTube a).exterior}

omit [ContinuousConstSMul G F] in
/-- **The classes**: a homomorphism that is `t` on the meridians of the cable is `t ^ l i` on the
parallel of the `i`-th component. -/
theorem toAdd_parallel_eq (hN : N.PreservesOrientation (Manifold.sphereOrientation 3))
    (hq : IsQuotientCoveringMap q G) (ψ : G →* Multiplicative ℤ)
    (hψ : ∀ (k : Fin (∑ i, a i)) (Λ : C(ℝ, F)) (g : G),
      (∀ x, (q (Λ x) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        N.cableTube a k (0, Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I))) →
      (∀ x, Λ (x + 1) = g • Λ x) → ψ g = Multiplicative.ofAdd 1)
    {Λ : Fin n → C(ℝ, F)} {z : Fin n → G}
    (hΛ : ∀ i x, (q (Λ i x) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      N i (2 * Real.pi * x, 1))
    (hz : ∀ i x, Λ i (x + 1) = z i • Λ i x) (i : Fin n) :
    (ψ (z i)).toAdd =
      ∑ j, L.linkingMatrix (fun l => (N.corePair l).sphereLinkingNumber 0 1) i j * (a j : ℤ) := by
  have hsub : N.exterior ⊆ (N.cableTube a).exterior := fun x hx =>
    N.exterior_cableTube a ▸ Or.inl hx
  let S : Set ↥(N.cableTube a).exterior := Subtype.val ⁻¹' N.exterior
  let _ := hq.mulActionPreimage S
  have := hq.continuousConstSMul_preimage S
  obtain ⟨e, he⟩ := exists_homeomorph_preimage_val hsub
  have hq' := (hq.restrictPreimage S).homeomorph_comp e
  have hexp : ∀ x : ℝ, ‖Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)‖ = 1 := fun x =>
    Complex.norm_exp_ofReal_mul_I _
  -- the meridians of the components and of the copies
  let μ : ∀ j, C(ℝ, ↥N.exterior) := fun j =>
    ⟨fun x => ⟨N j (0, Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)),
      N.apply_mem_exterior_iff.2 (hexp x).ge⟩,
      ((N.continuous j).comp (by fun_prop)).subtype_mk _⟩
  choose R r hR hr using fun j => hq'.exists_monodromy (μ j) fun x => Subtype.ext (by
    show N j (0, _) = N j (0, _)
    rw [show (2 * Real.pi * (x + 1)) = 2 * Real.pi * x + 2 * Real.pi by ring]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
  have hr' : ∀ j x, (R j (x + 1)).1 = r j • (R j x).1 := fun j x =>
    congrArg Subtype.val (hr j x)
  have hR' : ∀ j x, (q (R j x).1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      N j (0, Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)) := fun j x =>
    (he _).symm.trans (congrArg Subtype.val (hR j x))
  have hmer : ∀ j, (ψ (r j)).toAdd = (a j : ℤ) := fun j => by
    let f : ∀ l : Fin (a j), C(ℝ, ↥(N.cableTube a).exterior) := fun l =>
      ⟨fun x => ⟨N.cableTube a (finSigmaFinEquiv ⟨j, l⟩)
          (0, Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)),
        (N.cableTube a).apply_mem_exterior_iff.2 (hexp x).ge⟩,
        (((N.cableTube a).continuous _).comp (by fun_prop)).subtype_mk _⟩
    choose C c hC hc using fun l => hq.exists_monodromy (f l) fun x => Subtype.ext (by
      show N.cableTube a _ (0, _) = N.cableTube a _ (0, _)
      rw [show (2 * Real.pi * (x + 1)) = 2 * Real.pi * x + 2 * Real.pi by ring]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
    rw [N.monodromy_meridian_eq_prod a hq j (Λ := ⟨fun x => (R j x).1, by fun_prop⟩)
      (hR' j) (hr' j) (N := C) (fun l x => congrArg Subtype.val (hC l x)) hc, map_prod, toAdd_prod]
    rw [Finset.sum_congr rfl fun l _ => congrArg Multiplicative.toAdd
      (hψ _ (C l) (c l) (fun x => congrArg Subtype.val (hC l x)) (hc l))]
    simp
  -- the parallels
  have hmem : ∀ j x, Λ j x ∈ q ⁻¹' S := fun j x => by
    show (q (Λ j x) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ N.exterior
    rw [hΛ]
    exact N.apply_mem_exterior_iff.2 (by simp)
  let Λ' : ∀ j, C(ℝ, ↥(q ⁻¹' S)) := fun j =>
    ⟨fun x => ⟨Λ j x, hmem j x⟩, (Λ j).continuous.subtype_mk (hmem j)⟩
  have hμ : ∀ j x, ((e ∘ S.restrictPreimage q) (R j x) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      N j (0, Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)) := fun j x =>
    congrArg Subtype.val (hR j x)
  have hpar : ∀ j x, ((e ∘ S.restrictPreimage q) (Λ' j x) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = N j (2 * Real.pi * x, 1) := fun j x =>
    (he _).trans (hΛ j x)
  have hper : ∀ j x, Λ' j (x + 1) = z j • Λ' j x := fun j x => Subtype.ext (hz j x)
  have hp := N.monodromy_parallel_eq_prod_zpow hN hq' hμ hr hpar hper i
  rw [hp, map_prod, toAdd_prod]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zpow, toAdd_zpow, hmer, smul_eq_mul]

end Knot.Tube

namespace SeibergWitten.TorsionSide

open Knot

theorem listDenominator_flatten (ls : List (List ℤ)) :
    (listDenominator ls.flatten : ℤ[T;T⁻¹]) = (ls.map listDenominator).prod := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [List.flatten_cons, listDenominator_append, List.map_cons, List.prod_cons,
      ih]

/-- **The cable rule.**  In a field with `ℤ[t, t⁻¹]` inside, along `ψ` that is `t` on the
meridians of the cable, any torsions of the exteriors of cable and link have quotient
`± t ^ k ∏ (t ^ l i - 1) ^ (a i - 1)`, when no `l i` is zero. -/
theorem exists_cable_rule {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (N : Tube L) (hN : N.PreservesOrientation (Manifold.sphereOrientation 3)) (a : Fin n → ℕ)
    (ha : ∀ i, 1 ≤ a i) {F G : Type} [TopologicalSpace F] [CommGroup G] [MulAction G F]
    [ContinuousConstSMul G F] {q : F → ↥(N.cableTube a).exterior}
    (hq : IsQuotientCoveringMap q G) (ψ : G →* Multiplicative ℤ)
    (hψ : ∀ (k : Fin (∑ i, a i)) (Λ : C(ℝ, F)) (g : G),
      (∀ x, (q (Λ x) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        N.cableTube a k (0, Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I))) →
      (∀ x, Λ (x + 1) = g • Λ x) → ψ g = Multiplicative.ofAdd 1)
    (hl : ∀ i,
      ∑ j, L.linkingMatrix (fun l => (N.corePair l).sphereLinkingNumber 0 1) i j * (a j : ℤ) ≠ 0)
    {K : Type} [Field K] (θ : ℤ[T;T⁻¹] →+* K) (hθ : Function.Injective θ) {τA τL : K}
    (hA : IsModelTorsion F (θ.comp (Alexander.groupRingHom ψ)) τA)
    (hL : IsModelTorsion (preimageSubMulAction (fun g e => hq.map_smul g (e := e))
        (Subtype.val ⁻¹' N.exterior : Set ↥(N.cableTube a).exterior))
      (θ.comp (Alexander.groupRingHom ψ)) τL) :
    ∃ (ε : ℤˣ) (k : ℤ), τA = ((ε : ℤ) : K) * θ (T k) *
      θ (listDenominator (List.ofFn fun i => List.replicate (a i - 1)
        (∑ j, L.linkingMatrix (fun l => (N.corePair l).sphereLinkingNumber 0 1) i j *
          (a j : ℤ))).flatten) * τL := by
  set φ := θ.comp (Alexander.groupRingHom ψ)
  obtain ⟨Q, N₁, b, g₁, ε₁, hi₁, hs₁, ⟨m, hm⟩, rfl⟩ := hL
  obtain ⟨z, hz, N', m', U, d, g, hgi, hgs, hm', hτ⟩ :=
    N.exists_cableExteriorModel a hq hi₁ hs₁ b m hm
  choose Λ hΛ hΛz using hz
  have hzl : ∀ i, φ (MonoidAlgebra.of ℤ G (z i)) = θ (T (∑ j,
      L.linkingMatrix (fun l => (N.corePair l).sphereLinkingNumber 0 1) i j * (a j : ℤ))) :=
    fun i => by
      rw [RingHom.comp_apply, Alexander.groupRingHom_of,
        N.toAdd_parallel_eq a hN hq ψ hψ hΛ hΛz i]
  obtain ⟨ε, hε⟩ := hτ φ fun i => by
    rw [hzl, ← map_one θ, hθ.ne_iff]
    intro h
    have := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff
      (∑ j, L.linkingMatrix (fun l => (N.corePair l).sphereLinkingNumber 0 1) i j * (a j : ℤ))) h
    simp only [T, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at this
    exact one_ne_zero (this.trans (Finsupp.single_eq_of_ne (hl i)))
  obtain ⟨v, hv⟩ := IsModelTorsion.exists_unit_eq (Alexander.groupRingHom ψ) θ hA
    (⟨U, N', d, g, 1, hgi, hgs, ⟨m', hm'⟩, rfl⟩ : IsModelTorsion F φ _)
  obtain ⟨k, hk⟩ := LaurentPolynomial.int_isUnit_iff.1 v.isUnit
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, θ v = ((σ : ℤ) : K) * θ (T k) := by
    rcases hk with hk | hk
    · exact ⟨1, by simp [hk]⟩
    · exact ⟨-1, by simp [hk]⟩
  refine ⟨σ * ε * ε₁, k, hv.trans ?_⟩
  rw [hσ, hε, listDenominator_flatten, List.map_ofFn, List.prod_ofFn, map_prod]
  have hfac : ∀ i, θ (listDenominator (List.replicate (a i - 1) (∑ j,
      L.linkingMatrix (fun l => (N.corePair l).sphereLinkingNumber 0 1) i j * (a j : ℤ))) :
      ℤ[T;T⁻¹]) = (φ (MonoidAlgebra.of ℤ G (z i)) - 1) ^ ((a i : ℤ) - 1) := fun i => by
    rw [hzl, listDenominator, List.map_replicate, List.prod_replicate, map_pow, map_sub, map_one,
      show ((a i : ℤ) - 1) = ((a i - 1 : ℕ) : ℤ) by have := ha i; omega, zpow_natCast]
    rfl
  have hu : ((ε₁ : ℤ) : K) * ((ε₁ : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  set t := Torsion.acyclicTorsion (ExtendScalars.complex φ Q) fun j => ExtendScalars.basis φ (b j)
  simp only [Function.comp_apply, hfac, Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one,
    one_mul]
  linear_combination -(((σ : ℤ) : K) * θ (T k) * ((ε : ℤ) : K) *
    (∏ i, (φ (MonoidAlgebra.of ℤ G (z i)) - 1) ^ ((a i : ℤ) - 1)) * t) * hu

end SeibergWitten.TorsionSide
