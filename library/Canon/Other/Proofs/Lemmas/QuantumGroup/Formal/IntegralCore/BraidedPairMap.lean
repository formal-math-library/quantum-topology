import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedPair
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.MixedCompletion

/-!
# Operators in two neighbouring legs of the braided core

Let an operator act in two neighbouring legs by a map that expands each transmuted pair within its
total weight by multiples of `(q; q)` of indices tending to infinity, and each pair of a second
family by members of its lattice, the weights in the first leg having finite fibres. An element of
both lattices then goes to the sum of its weight components in the first of the two legs, and each
of them is in both. So the operator preserves the completion that keeps track of the two lattices.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Lemma 7.10 and Section 8.7.

## Main results

* `Canon.FormalQuantumGroup.map_mem_mixedCompletion_of_pair`: the criterion.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {n : ℕ}
  {ι : Type*} {e : ι → FormalQuantumGroup D.a d} {wt : ι → I →₀ ℤ} {s : ι → PowerSeries ℂ}
  {p q : Fin n}

/-- A term of total weight of the pair gives, put into the two legs, a term of the tensor. -/
theorem pairEmbedding_term_mem (hpq : p ≠ q) (hq : (q : ℕ) = p + 1) (J : Fin n → ι) {ν : ℕ}
    {t : RootPower D.a d 2}
    (h1 : t ∈ parameterSpan (totalWeightBasis (n := 2) e wt (wt (J p) + wt (J q))))
    (h2 : ∃ y ∈ dilatation (totalWeightBasis (n := 2) e wt (wt (J p) + wt (J q)))
      (fun M ↦ ∏ i, s (M.1 i)), (s (J p) * s (J q)) • t = rootPochhammer ℂ ν • y) :
    pairEmbedding e wt hpq J t ∈ parameterSpan (braidedBasis e wt (n := n)) ∧
      ∃ y ∈ dilatation (braidedBasis e wt (n := n)) (fun J ↦ ∏ i, s (J i)),
        (∏ i, s (J i)) • pairEmbedding e wt hpq J t = rootPochhammer ℂ ν • y := by
  classical
  refine ⟨map_mem_parameterSpan (pairEmbedding e wt hpq J) (fun M ↦ ?_) h1, ?_⟩
  · rw [totalWeightBasis, pairEmbedding_braidedBasis hpq hq J M.1 M.2]
    exact Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨y, hy, hy'⟩ := h2
  set c := ∏ i ∈ Finset.univ \ {p, q}, s (J i) with hc
  have hsplit : ∀ (J' : Fin n → ι), (∀ i, i ≠ p → i ≠ q → J' i = J i) →
      ∏ i, s (J' i) = c * (s (J' p) * s (J' q)) := fun J' hJ' ↦ by
    rw [← Finset.prod_sdiff (Finset.subset_univ {p, q}), Finset.prod_pair hpq, hc]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [hJ' i hi.2.1 hi.2.2]
  refine ⟨c • pairEmbedding e wt hpq J y, ?_, ?_⟩
  · refine (Submodule.span_le (p := (dilatation _ _).comap
      ((c • pairEmbedding e wt hpq J).restrictScalars rootCyclotomicRing))).2 ?_ hy
    rintro _ ⟨M, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      LinearMap.smul_apply, map_smul, totalWeightBasis,
      pairEmbedding_braidedBasis hpq hq J M.1 M.2, smul_smul]
    set J' : Fin n → ι := fun i ↦ if i = p then M.1 0 else if i = q then M.1 1 else J i
    rw [mul_comm _ c, show c * ∏ i, s (M.1 i) = ∏ i, s (J' i) by
      rw [hsplit J' fun i h h' ↦ by simp [J', h, h'], Fin.prod_univ_two]
      simp [J', hpq.symm]]
    exact smul_mem_dilatation (braidedBasis e wt) (fun J ↦ ∏ i, s (J i)) J'
  · rw [hsplit J fun _ _ _ ↦ rfl, mul_smul, ← map_smul, hy', map_smul, smul_comm]

omit [Fintype I] [DecidableEq I] in
/-- The sum of a finite family. -/
theorem hasAdicSum_sum_univ {S : Type*} [Fintype S] (g : S → RootPower D.a d n) :
    HasAdicSum (PowerSeries.X : PowerSeries ℂ) g (∑ i, g i) := fun _ ↦
  ⟨Finset.univ, fun s hs ↦ ⟨0, by simp [Finset.univ_subset_iff.1 hs]⟩⟩

/-- Expansions of the pairs give one of a combination of the tensors. -/
theorem hasAdicSum_pairEmbedding_terms (hpq : p ≠ q) (hq : (q : ℕ) = p + 1)
    (f : RootPower D.a d n →ₗ[PowerSeries ℂ] RootPower D.a d n)
    (f₂ : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2)
    (hf : ∀ (u : Fin n → RootPower D.a d 1) z, u p = 1 → u q = 1 →
      f (legTensor D.a d n u * rootPlace D.a d (pairLeg hpq) z) =
        legTensor D.a d n u * rootPlace D.a d (pairLeg hpq) (f₂ z))
    (hK : ∀ z (τ : I →₀ ℤ), f₂ (z * legTensor D.a d 2 fun _ ↦ rootLeg D.a d 0 (K D.a d τ)) =
      f₂ z * legTensor D.a d 2 fun _ ↦ rootLeg D.a d 0 (K D.a d τ))
    {P : Type*} {t : (Fin 2 → ι) → P → RootPower D.a d 2}
    (ht : ∀ J, HasAdicSum (PowerSeries.X : PowerSeries ℂ) (t J) (f₂ (braidedBasis e wt J)))
    (F : (Fin n → ι) →₀ PowerSeries ℂ) :
    HasAdicSum (PowerSeries.X : PowerSeries ℂ)
      (fun a : F.support × P ↦ F a.1.1 • pairEmbedding e wt hpq a.1.1 (t ![a.1.1 p, a.1.1 q] a.2))
      (f (Finsupp.linearCombination (PowerSeries ℂ) (braidedBasis e wt) F)) := by
  refine HasAdicSum.of_rows (g := fun J : F.support ↦ F J.1 • f (braidedBasis e wt J.1))
    (fun J ↦ ?_) (fun _ ↦ ⟨Finset.univ, fun i hi ↦ absurd (Finset.mem_univ i) hi⟩) ?_
  · have := ((ht ![J.1 p, J.1 q]).map (pairEmbedding e wt hpq J.1)).smul (F J.1)
    rwa [← map_pairEmbedding hpq J.1 f f₂ hf hK,
      pairEmbedding_braidedBasis_self hpq hq J.1] at this
  · have e₁ : f (Finsupp.linearCombination (PowerSeries ℂ) (braidedBasis e wt) F) =
        ∑ J : F.support, F J.1 • f (braidedBasis e wt J.1) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, ← Finset.sum_coe_sort]
      simp only [map_smul]
    rw [e₁]
    exact hasAdicSum_sum_univ _

omit [Fintype I] [DecidableEq I] in
/-- The fibres of the weights of the terms of a combination are finite. -/
theorem finite_fibre_terms {ι' P : Type*} {β : (Fin 2 → ι') → P → I →₀ ℤ}
    (hβ : ∀ J g, {x | β J x = g}.Finite) (S : Finset (Fin n → ι')) (g : Fin 1 → I →₀ ℤ) :
    {a : S × P | (fun _ : Fin 1 ↦ β ![a.1.1 p, a.1.1 q] a.2) = g}.Finite :=
  (Set.finite_univ.prod (Set.finite_iUnion fun J : S ↦ hβ ![J.1 p, J.1 q] (g 0))).subset
    fun a ha ↦ ⟨trivial, Set.mem_iUnion.2 ⟨a.1, congrFun ha 0⟩⟩

/-- A multiple of a term in the core by a coefficient is in the step of the larger index. -/
theorem smul_pairEmbedding_term_mem (hs : ∀ i, s i ∈ rootCyclotomicRing)
    (he : LinearIndependent (PowerSeries ℂ) (braidedBasis e wt (n := n)))
    (hpq : p ≠ q) (hq : (q : ℕ) = p + 1) (J : Fin n → ι) (k : ℕ) {ν : ℕ}
    {t : RootPower D.a d 2} {b c : PowerSeries ℂ} (hb : b ∈ parameterHom.range)
    (hc : c ∈ rootCyclotomicRing) (hbc : b = c * ∏ i, s (J i))
    (h1 : t ∈ parameterSpan (totalWeightBasis (n := 2) e wt (∑ i, wt (![J p, J q] i))))
    (h2 : ∃ y ∈ dilatation (totalWeightBasis (n := 2) e wt (∑ i, wt (![J p, J q] i)))
      (fun M ↦ ∏ i, s (M.1 i)), (∏ i, s (![J p, J q] i)) • t = rootPochhammer ℂ ν • y) :
    ∃ z ∈ braidedCore e wt s n, rootPochhammer ℂ (max k ν) • z =
      rootPochhammer ℂ k • b • pairEmbedding e wt hpq J t := by
  have e₁ : ∑ i, wt (![J p, J q] i) = wt (J p) + wt (J q) := by simp [Fin.sum_univ_two]
  have e₂ : ∏ i, s (![J p, J q] i) = s (J p) * s (J q) := by simp [Fin.prod_univ_two]
  rw [e₁] at h1 h2
  rw [e₂] at h2
  obtain ⟨h1', h2'⟩ := pairEmbedding_term_mem hpq hq J h1 h2
  obtain ⟨z, hz, hz'⟩ := exists_smul_eq_of_expansion_term he
    (fun J ↦ Subring.prod_mem _ fun i _ ↦ hs (J i)) hb hc hbc h1' h2'
  obtain ⟨v, hv, hv'⟩ := rootPochhammer_smul_smul_mem
    (fun j _ h ↦ rootPochhammer_smul_mem_braidedCore j h) k ν hz
  exact ⟨v, hv, by rw [hv', hz']⟩

omit [DecidableEq I] in
/-- An element with an expansion in the later steps of a stable lattice and one in a second
subgroup, both with weights of finite fibres in a leg, is in the completion along the later
steps. -/
theorem mem_laterMixedSteps_of_components (hD : D.IsFiniteType)
    {L U : AddSubgroup (RootPower D.a d n)}
    (hL : ∀ (g : ℤ[T;T⁻¹]) (v : RootPower D.a d n), v ∈ L → parameterHom g • v ∈ L) (k : ℕ)
    {j : Fin n} {A B : Type*} {a : A → RootPower D.a d n} {b : B → RootPower D.a d n}
    {e : A → ℕ} {μ : A → I →₀ ℤ} {μ' : B → I →₀ ℤ}
    (ha : ∀ x, ∃ z ∈ L, rootPochhammer ℂ (max k (e x)) • z = a x) (hb : ∀ x, b x ∈ U)
    (hμ : ∀ x, IsLegWeight D d j (μ x) (a x)) (hμ' : ∀ x, IsLegWeight D d j (μ' x) (b x))
    (hfin : ∀ g : Fin 1 → I →₀ ℤ, {x | (fun _ : Fin 1 ↦ μ x) = g}.Finite)
    (hfin' : ∀ g : Fin 1 → I →₀ ℤ, {x | (fun _ : Fin 1 ↦ μ' x) = g}.Finite)
    (he : ∀ N, {x | e x ≤ N}.Finite) {x : RootPower D.a d n}
    (hs : HasAdicSum (PowerSeries.X : PowerSeries ℂ) a x)
    (hs' : HasAdicSum (PowerSeries.X : PowerSeries ℂ) b x) :
    x ∈ filtrationCompletion (PowerSeries.X : PowerSeries ℂ)
      fun i ↦ mixedStep L U (max k i) := by
  let W : ℕ → AddSubgroup (RootPower D.a d n) := fun i ↦
    L.map (DistribSMul.toAddMonoidHom _ (rootPochhammer ℂ (max k i)))
  have hW : Antitone W := fun i i' hii ↦ by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨g, hg⟩ := qPochhammer_dvd_qPochhammer (T 2 : ℤ[T;T⁻¹]) (max_le_max (le_refl k) hii)
    refine ⟨parameterHom g • v, hL g v hv, ?_⟩
    simp only [DistribSMul.toAddMonoidHom_apply, smul_smul, rootPochhammer_eq_parameterHom, hg,
      map_mul]
  have haW : ∀ x, a x ∈ W (e x) := fun x ↦
    let ⟨z, hz, hz'⟩ := ha x
    ⟨z, hz, hz'⟩
  obtain ⟨S, z, M, hM, hz, hsum⟩ := exists_hasAdicSum_components (σ := fun _ : Fin 1 ↦ j)
    (ν := fun x _ ↦ μ x) (ν' := fun x _ ↦ μ x) (ν'' := fun x _ ↦ μ' x) hD hW haW haW hb
    (fun x _ ↦ hμ x) (fun x _ ↦ hμ x) (fun x _ ↦ hμ' x) hfin hfin hfin'
    (fun N ↦ ((he N).image fun x ↦ fun _ : Fin 1 ↦ μ x).subset fun g hg ↦
      let ⟨⟨x, hx, hx'⟩, _⟩ := hg
      ⟨x, hx', hx⟩) hs hs hs'
  exact mem_filtrationCompletion_of_hasAdicSum (F := fun i ↦ mixedStep L U (max k i)) hM
    (fun g ↦ ⟨(hz g).1, (hz g).2⟩) hsum

variable (hD : D.IsFiniteType) (hs : ∀ i, s i ∈ rootCyclotomicRing)
  (he : LinearIndependent (PowerSeries ℂ) (braidedBasis e wt (n := n)))

include hD hs he in
/-- An operator acting in two neighbouring legs by a map that expands the pairs of both families
takes the completion of the braided core that keeps track of the second lattice into itself. -/
theorem map_mem_mixedCompletion_of_pair (hpq : p ≠ q) (hq : (q : ℕ) = p + 1)
    (f : RootPower D.a d n →ₗ[PowerSeries ℂ] RootPower D.a d n)
    (f₂ : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2)
    (hf : ∀ (u : Fin n → RootPower D.a d 1) z, u p = 1 → u q = 1 →
      f (legTensor D.a d n u * rootPlace D.a d (pairLeg hpq) z) =
        legTensor D.a d n u * rootPlace D.a d (pairLeg hpq) (f₂ z))
    (hK : ∀ z (τ : I →₀ ℤ), f₂ (z * legTensor D.a d 2 fun _ ↦ rootLeg D.a d 0 (K D.a d τ)) =
      f₂ z * legTensor D.a d 2 fun _ ↦ rootLeg D.a d 0 (K D.a d τ))
    {P : Type*} {ν : P → ℕ} (hν : ∀ j, {x | ν x ≤ j}.Finite)
    {β : (Fin 2 → ι) → P → I →₀ ℤ} (hβ : ∀ J g, {x | β J x = g}.Finite)
    (hexp : ∀ J : Fin 2 → ι,
      HasWeightExpansion e wt s ν (β J) (∑ i, wt (J i)) (∏ i, s (J i))
        (f₂ (braidedBasis e wt J)))
    {κ : Type*} {m : κ → FormalQuantumGroup D.a d} {Q : Type*}
    {β' : (Fin 2 → κ) → Q → I →₀ ℤ} (hβ' : ∀ M g, {x | β' M x = g}.Finite)
    (hexpU : ∀ M : Fin 2 → κ, ∃ t : Q → RootPower D.a d 2,
      HasAdicSum (PowerSeries.X : PowerSeries ℂ) t
          (f₂ (braidedBasis m (0 : κ → I →₀ ℤ) M)) ∧
        ∀ x, IsLegWeight D d (0 : Fin 2) (β' M x) (t x) ∧
          t x ∈ parameterSpan (braidedBasis m (0 : κ → I →₀ ℤ) (n := 2)))
    {x : RootPower D.a d n}
    (hx : x ∈ mixedCompletion (braidedCore e wt s n)
      (parameterSpan (braidedBasis m (0 : κ → I →₀ ℤ) (n := n))).toAddSubgroup) :
    f x ∈ mixedCompletion (braidedCore e wt s n)
      (parameterSpan (braidedBasis m (0 : κ → I →₀ ℤ) (n := n))).toAddSubgroup := by
  classical
  refine map_mem_filtrationCompletion_of_forall (exists_dvd_of_mem_mixedStep _ _)
    (exists_dvd_of_mem_mixedStep _ _) f (fun k y hy ↦ ?_) hx
  obtain ⟨⟨u, hu, rfl⟩, hyU⟩ := mem_mixedStep.1 hy
  choose t ht _ ht' using hexp
  choose t₂ ht₂ ht₂' using hexpU
  obtain ⟨F, hF, hFc⟩ := exists_coeff_of_mem_integralPart he hu
  obtain ⟨G₀, hG₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hyU
  set G := G₀.mapRange (Subtype.val : ↥parameterHom.range → PowerSeries ℂ) rfl with hG'
  have hG : Finsupp.linearCombination (PowerSeries ℂ) (braidedBasis m (0 : κ → I →₀ ℤ) (n := n)) G =
      rootPochhammer ℂ k • u := by
    rw [← hG₀, Finsupp.linearCombination_apply, hG']
    refine (Finsupp.sum_mapRange_index
      fun i ↦ zero_smul (PowerSeries ℂ) (braidedBasis m (0 : κ → I →₀ ℤ) i)).trans ?_
    rfl
  have hT₁ : ∀ a : F.support × P, rootPochhammer ℂ k • F a.1.1 •
      pairEmbedding e wt hpq a.1.1 (t ![a.1.1 p, a.1.1 q] a.2) ∈
        (braidedCore e wt s n).map
          (DistribSMul.toAddMonoidHom _ (rootPochhammer ℂ (max k (ν a.2)))) := fun a ↦ by
    obtain ⟨hb, c, hc, hbc⟩ := hFc a.1.1
    obtain ⟨h1, h2⟩ := (ht' ![a.1.1 p, a.1.1 q] a.2).2
    obtain ⟨z, hz, hz'⟩ := smul_pairEmbedding_term_mem hs he hpq hq a.1.1 k hb hc hbc h1 h2
    exact ⟨z, hz, hz'⟩
  have hT₂ : ∀ a : G.support × Q, G a.1.1 •
      pairEmbedding m 0 hpq a.1.1 (t₂ ![a.1.1 p, a.1.1 q] a.2) ∈
        (parameterSpan (braidedBasis m (0 : κ → I →₀ ℤ) (n := n))).toAddSubgroup := fun a ↦ by
    have e₁ : G a.1.1 = (G₀ a.1.1 : PowerSeries ℂ) := Finsupp.mapRange_apply
    rw [e₁]
    exact (parameterSpan _).smul_mem (G₀ a.1.1) (map_mem_parameterSpan (pairEmbedding m 0 hpq a.1.1)
      (fun M ↦ by
        rw [pairEmbedding_braidedBasis hpq hq _ M (by simp)]
        exact Submodule.subset_span ⟨_, rfl⟩) (ht₂' ![a.1.1 p, a.1.1 q] a.2).2)
  have hw₁ : ∀ (a : F.support × P) (_ : Fin 1), IsLegWeight D d p (β ![a.1.1 p, a.1.1 q] a.2)
      (rootPochhammer ℂ k • F a.1.1 •
        pairEmbedding e wt hpq a.1.1 (t ![a.1.1 p, a.1.1 q] a.2)) := fun a _ ↦
    ((isLegWeight_pairEmbedding hpq a.1.1 (ht' ![a.1.1 p, a.1.1 q] a.2).1).smul _).smul _
  have hw₂ : ∀ (a : G.support × Q) (_ : Fin 1), IsLegWeight D d p (β' ![a.1.1 p, a.1.1 q] a.2)
      (G a.1.1 • pairEmbedding m 0 hpq a.1.1 (t₂ ![a.1.1 p, a.1.1 q] a.2)) := fun a _ ↦
    (isLegWeight_pairEmbedding hpq a.1.1 (ht₂' ![a.1.1 p, a.1.1 q] a.2).1).smul _
  have hs₁ : HasAdicSum (PowerSeries.X : PowerSeries ℂ) _ (f (rootPochhammer ℂ k • u)) :=
    (map_smul f (rootPochhammer ℂ k) u).symm ▸
      (hF ▸ (hasAdicSum_pairEmbedding_terms hpq hq f f₂ hf hK ht F)).smul (rootPochhammer ℂ k)
  have hs₂ : HasAdicSum (PowerSeries.X : PowerSeries ℂ) _ (f (rootPochhammer ℂ k • u)) :=
    hG ▸ hasAdicSum_pairEmbedding_terms hpq hq f f₂ hf hK ht₂ G
  exact mem_laterMixedSteps_of_components hD
    (fun g _ hv ↦ parameterHom_smul_mem_integralPart g hv) k
    (fun a ↦ let ⟨z, hz, hz'⟩ := hT₁ a; ⟨z, hz, hz'⟩) hT₂ (fun a ↦ hw₁ a 0) (fun a ↦ hw₂ a 0)
    (finite_fibre_terms hβ _) (finite_fibre_terms hβ' _)
    (fun N ↦ (Set.finite_univ.prod (hν N)).subset fun a ha ↦ ⟨trivial, ha⟩) hs₁ hs₂

end Canon.FormalQuantumGroup

end
