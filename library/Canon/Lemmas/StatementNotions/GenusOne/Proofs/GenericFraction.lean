/-
Elements of the quantised character variety of the torus that are fractions at the regular pairs.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Generation
import Canon.Lemmas.StatementNotions.GenusOne.Proofs.CentralFraction
import Canon.Lemmas.StatementNotions.GenusOne.RegularOrbit

/-!
# Generic fractions in the quantised character variety of the torus

Let an element of the quantised character variety of the torus be a fraction of functions on the
commuting pairs at each component whose general member has a regular first point.  The denominators
form a stable ideal, and the regular pairs have closed orbits, so a denominator can be taken
invariant.  As the character variety is normal, the element agrees with a function there.

## Main results

* `StatementNotions.GenusOne.exists_mul_eq_of_forall_minimalPrimes`
-/

open AffineGroup ChainFactorization ClassicalCharacterVariety QuantumGroup ShortProofs
open ShortProofs.GoodLocus StatementNotions.CommutingPairs StatementNotions.QuantumReduction
open HopfAlgebra hiding Points pointMatrix pointMatrix_mul

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}
  {FrS : CoordinateRing (ClassicalFunctions G) 1 →ₐ[ℂ] quantumCharacterVariety D 1}

/-- The product with a value of the quantum Frobenius of a closed surface. -/
theorem val_frobenius_mul (hb : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D 1 Fr)
    (hS : ∀ (f : FramedRing (ClassicalFunctions G) 1)
      (hf : RepRing.mk (ClassicalFunctions G) 1 f ∈ CoordinateRing (ClassicalFunctions G) 1),
      (FrS ⟨_, hf⟩).1 = Submodule.Quotient.mk (Fr f))
    (s : CoordinateRing (ClassicalFunctions G) 1) (z : quantumCharacterVariety D 1) :
    (FrS s * z).1 = repAction hb hFr (SmallHopf.range_le_center hb hFr) s.1 z.1 := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨f, rfl⟩ : ∃ f, RepRing.mk (ClassicalFunctions G) 1 f = s := Ideal.Quotient.mk_surjective s
  exact congrArg (quantumCharacterVariety.mulRight z) (hS f hs)

/-- **Invariant coefficients**: a relation between elements whose coefficients are functions gives
one with invariant functions, and a coefficient that does not vanish at a closed orbit stays so. -/
theorem exists_sum_frobenius_mul_eq_zero (hq : G.IsFrobeniusOrder q)
    (hb : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hFr : IsFrobeniusMap D 1 Fr)
    (hS : ∀ (f : FramedRing (ClassicalFunctions G) 1)
      (hf : RepRing.mk (ClassicalFunctions G) 1 f ∈ CoordinateRing (ClassicalFunctions G) 1),
      (FrS ⟨_, hf⟩).1 = Submodule.Quotient.mk (Fr f))
    {ρ : ClassicalCharacterVariety.Representation (ClassicalFunctions G) 1}
    (hρ : IsClosedOrbit isAlgebraCoaction_repComodule ρ.eval) {n : Type*} [Fintype n]
    (z : n → quantumCharacterVariety D 1) {a : n → RepRing (ClassicalFunctions G) 1} {i : n}
    (ha : ρ.eval (a i) ≠ 0)
    (h : ∑ j, repAction hb hFr (SmallHopf.range_le_center hb hFr) (a j) (z j).1 = 0) :
    ∃ f : n → CoordinateRing (ClassicalFunctions G) 1, ρ.eval (f i) ≠ 0 ∧
      ∑ j, FrS (f j) * z j = 0 := by
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  have : Algebra.FiniteType ℂ (RepRing (ClassicalFunctions G) 1) := finiteType_repRing
  let P := repComodule (ClassicalFunctions G) 1
  have hP : P.IsAlgebraCoaction := isAlgebraCoaction_repComodule
  let ψ := repAction hb hFr (SmallHopf.range_le_center hb hFr)
  have key {μ : ClassicalFunctions G →ₗ[ℂ] ℂ} (hμ : μ 1 = 1)
      {a : n → RepRing (ClassicalFunctions G) 1} (h : ∑ j, ψ (a j) (z j).1 = 0) :
      ∑ j, ψ (P.reynolds μ (a j)) (z j).1 = 0 :=
    (sum_repAction_reynolds hb hFr (SmallHopf.range_le_center hb hFr) hq hμ (fun j _ => (z j).2)
      (h ▸ zero_mem _)).trans h
  let J : Ideal (RepRing (ClassicalFunctions G) 1) :=
    { carrier := {c | ∃ a : n → RepRing _ 1, a i = c ∧ ∑ j, ψ (a j) (z j).1 = 0}
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, by simp [Finset.sum_add_distrib, ha, hb]⟩
      zero_mem' := ⟨0, rfl, by simp⟩
      smul_mem' := by
        rintro c _ ⟨a, rfl, ha⟩
        exact ⟨c • a, rfl, by simp [← map_sum, ha]⟩ }
  obtain ⟨_, ⟨c, rfl, hc⟩, hc1⟩ := AzumayaFibre.exists_orbitMap_eq_one hP hρ (J := J) (by
      rintro g _ ⟨a, rfl, ha⟩
      refine ⟨fun j => hP.point g.hom (a j), rfl, ?_⟩
      simp_rw [hP.point_apply]
      exact key (map_one g.hom) ha) (s := (ρ.eval (a i))⁻¹ • a i)
    (J.smul_of_tower_mem _ ⟨a, rfl, h⟩) (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ha])
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_classicalFunctions G
  refine ⟨fun j => ⟨P.reynolds μ (c j), mem_invariants_iff.1 (P.reynolds_mem_invariants hμ _)⟩, ?_,
    Subtype.ext ?_⟩
  · rw [← apply_orbitMap_linear hP, hc1, hμ.map_one]
    exact one_ne_zero
  · refine Eq.trans ?_ (key hμ.map_one hc)
    exact (map_sum (Submodule.subtype (invariantsModulo D 1)) _ _).trans
      (Finset.sum_congr rfl fun j _ => val_frobenius_mul hb hFr hS _ _)

/-- **Invariant denominators**: if the product of an element with a function that does not vanish at
a closed orbit is a function, then this function can be taken invariant. -/
theorem exists_frobenius_mul_eq_of_isClosedOrbit (hq : G.IsFrobeniusOrder q)
    (hb : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hFr : IsFrobeniusMap D 1 Fr)
    (hS : ∀ (f : FramedRing (ClassicalFunctions G) 1)
      (hf : RepRing.mk (ClassicalFunctions G) 1 f ∈ CoordinateRing (ClassicalFunctions G) 1),
      (FrS ⟨_, hf⟩).1 = Submodule.Quotient.mk (Fr f))
    {z : quantumCharacterVariety D 1}
    {ρ : ClassicalCharacterVariety.Representation (ClassicalFunctions G) 1}
    (hρ : IsClosedOrbit isAlgebraCoaction_repComodule ρ.eval)
    {a b : RepRing (ClassicalFunctions G) 1} (ha : ρ.eval a ≠ 0)
    (h : repAction hb hFr (SmallHopf.range_le_center hb hFr) a z.1 =
      repAction hb hFr (SmallHopf.range_le_center hb hFr) b (Submodule.Quotient.mk 1)) :
    ∃ f b' : CoordinateRing (ClassicalFunctions G) 1, ρ.eval f ≠ 0 ∧ FrS f * z = FrS b' := by
  obtain ⟨f, hf, hfz⟩ := exists_sum_frobenius_mul_eq_zero hq hb hFr hS hρ ![z, 1] (a := ![a, -b])
    (i := 0) ha (by
      rw [Fin.sum_univ_two]
      change repAction hb hFr _ a z.1 + repAction hb hFr _ (-b) (Submodule.Quotient.mk 1) = 0
      rw [h, map_neg, LinearMap.neg_apply, add_neg_cancel])
  refine ⟨f 0, -f 1, hf, ?_⟩
  rw [Fin.sum_univ_two] at hfz
  rw [map_neg, ← add_eq_zero_iff_eq_neg, ← mul_one (FrS (f 1))]
  exact hfz

/-- **Generic fractions are functions**: if the product of an element with a function outside each
minimal prime over the relations that does not contain the discriminant is a function, then the
element agrees with an invariant function outside the zeros of such a function. -/
theorem exists_mul_eq_of_forall_minimalPrimes (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D 1 Fr)
    (hS : ∀ (f : FramedRing (ClassicalFunctions G) 1)
      (hf : RepRing.mk (ClassicalFunctions G) 1 f ∈ CoordinateRing (ClassicalFunctions G) 1),
      (FrS ⟨_, hf⟩).1 = Submodule.Quotient.mk (Fr f))
    {X Y ι : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup Y]
    [Finite ι] {R : RootDatum ι X Y} [R.IsReduced]
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ X} (F : RootDecomposition φ₀ R)
    {Δ : ClassicalFunctions G} (hΔ : Δ ∈ SatakeCategory.classFunctions ℂ (ClassicalFunctions G))
    (hr : ∀ τ, (torusPoints φ₀ τ).hom Δ ≠ 0 → ∀ i, characterValue (R.root i) τ ≠ 1)
    (hs : ∀ x : Points ℂ (ClassicalFunctions G) ℂ, x.hom Δ ≠ 0 →
      ∃ g τ, x = g * torusPoints φ₀ τ * g⁻¹)
    {z : quantumCharacterVariety D 1} {x : moduliAlgebra D 1} (hx : Submodule.Quotient.mk x = z.1)
    (h : ∀ p ∈ (relationIdeal (ClassicalFunctions G) 1).minimalPrimes,
      (universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom Δ ∉ p →
        ∃ a ∉ p, ∃ b, Fr a * x - Fr b ∈ momentIdeal D 1) :
    ∃ (f : FramedRing (ClassicalFunctions G) 1)
      (hf : RepRing.mk (ClassicalFunctions G) 1 f ∈ CoordinateRing (ClassicalFunctions G) 1)
      (c : CoordinateRing (ClassicalFunctions G) 1),
      (∀ p ∈ (relationIdeal (ClassicalFunctions G) 1).minimalPrimes,
        (universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom Δ ∉ p → f ∉ p) ∧
      FrS ⟨_, hf⟩ * z = FrS ⟨_, hf⟩ * FrS c := by
  have hq := hGq.isFrobeniusOrder
  have hb := hD.bicharacter_nsmul_left hGq.isFrobeniusOrder
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  have : Algebra.FiniteType ℂ (RepRing (ClassicalFunctions G) 1) := finiteType_repRing
  -- the invariant denominators
  let d : Ideal (CoordinateRing (ClassicalFunctions G) 1) :=
    { carrier := {s | ∃ r, FrS s * z = FrS r}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {s t} ⟨r, hr⟩ ⟨r', hr'⟩ =>
        ⟨r + r', by rw [map_add, map_add, add_mul, hr, hr']⟩
      smul_mem' := fun c s ⟨r, hr⟩ =>
        ⟨c * r, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, hr]⟩ }
  -- avoid the components with a regular first point
  have := Algebra.FiniteType.isNoetherianRing ℂ (RepRing (ClassicalFunctions G) 1)
  let S : Set (Ideal (RepRing (ClassicalFunctions G) 1)) :=
    {p | p ∈ minimalPrimes _ ∧ (repPoint (ClassicalFunctions G) 1 (.inl 0)).hom Δ ∉ p}
  have hS' : S.Finite := (minimalPrimes.finite_of_isNoetherianRing _).subset fun p hp => hp.1
  let v := (CoordinateRing (ClassicalFunctions G) 1).val.toRingHom
  have hd : ¬ (d : Set (CoordinateRing (ClassicalFunctions G) 1)) ⊆ ⋃ p ∈ S, p.comap v := by
    rw [Ideal.subset_union_prime_finite hS' ⊥ ⊥ fun p hp _ _ => (hp.1.1.1).comap v]
    rintro ⟨p, ⟨hp, hΔp⟩, hle⟩
    have := hp.1.1
    obtain ⟨a, ha, b, hab⟩ := h (p.comap (Ideal.Quotient.mk (relationIdeal _ 1)))
      (by rw [Ideal.minimalPrimes_eq_comap]; exact ⟨p, hp, rfl⟩) hΔp
    obtain ⟨ρ, hρ, hρp, hρa⟩ := exists_isClosedOrbit_apply_ne_zero F hr hs hΔ hΔp
      (a := RepRing.mk _ 1 a) ha
    obtain ⟨f, b', hf, hfb⟩ := exists_frobenius_mul_eq_of_isClosedOrbit hq hb hFr hS (z := z) hρ hρa
      (b := RepRing.mk _ 1 b) (by
        refine (congrArg (Fr a • ·) hx.symm).trans (((Submodule.Quotient.eq _).2 hab).trans ?_)
        exact congrArg Submodule.Quotient.mk (mul_one (Fr b)).symm)
    exact hf (hρp _ (hle ⟨b', hfb⟩))
  obtain ⟨⟨s, hs⟩, ⟨r, hr⟩, hsS⟩ := Set.not_subset.1 hd
  obtain ⟨f, rfl⟩ : ∃ f, RepRing.mk (ClassicalFunctions G) 1 f = s := Ideal.Quotient.mk_surjective s
  obtain ⟨c, hc⟩ := exists_frobenius_mul_eq hGq hD ⟨Fr, hFr, hS⟩ hr
  refine ⟨f, hs, c, fun p hp hΔp hfp => hsS ?_, hc⟩
  rw [Ideal.minimalPrimes_eq_comap] at hp
  obtain ⟨p, hp, rfl⟩ := hp
  exact Set.mem_biUnion (x := p) ⟨hp, hΔp⟩ hfp

end StatementNotions.GenusOne

end
