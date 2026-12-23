/-
Homology modulo a prime of a cyclic covering of prime power degree, counted.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.ModFiniteness
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.FiltrationCard

/-!
# Cyclic coverings of prime power degree, counted modulo the prime

Let `π : E → Y` be a connected covering whose fibres are the orbits of a homeomorphism `G` of
order `q = p ^ a` without fixed points, and let `H₁(Y)` be infinite cyclic, detected by a degree
`d`.  Then `H₁(E) / p` has at most `p` elements, every class of `E` has degree divisible by `q`,
and if `H₂(Y)` has `n` generators, `H₂(E) / p` has at most `p ^ (n q)` elements.

## Main results

* `FarTopology.CG.exists_finset_cycles_mod_of_span`: the base.
* `FarTopology.CG.card_homology_two_mod_le`: degree two.
* `FarTopology.CG.degree_dvd_and_card_homology_one_mod_le`: degree one.
-/

open CategoryTheory AlgebraicTopology CassonGordon

noncomputable section

namespace FarTopology.CG

/-- The total coefficient of a chain of points. -/
def pointTotal (X : Type) [TopologicalSpace X] : (singularChainComplexB ℤ X).X 0 →ₗ[ℤ] ℤ :=
  (Finsupp.linearCombination ℤ fun _ => (1 : ℤ)) ∘ₗ (chainEquiv X 0).toLinearMap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The total coefficient of the chain of a point is one. -/
theorem pointTotal_ofSimplex (s : C(stdSimplex ℝ (Fin 1), X)) :
    pointTotal X (singularChainComplexB.ofSimplex ℤ 0 s) = 1 := by
  rw [pointTotal, LinearMap.comp_apply, LinearEquiv.coe_coe, chainEquiv_ofSimplex,
    Finsupp.linearCombination_single, smul_eq_mul, one_mul]

/-- Maps keep the total coefficient. -/
theorem pointTotal_chainPush (f : C(X, Y)) (c : (singularChainComplexB ℤ X).X 0) :
    pointTotal Y (chainPush f 0 c) = pointTotal X c := by
  rw [pointTotal, pointTotal, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, chainEquiv_chainPush, Finsupp.linearCombination_mapDomain]
  rfl

/-- Boundaries have total coefficient zero. -/
theorem pointTotal_chainD (c : (singularChainComplexB ℤ X).X 1) :
    pointTotal X (chainD X 0 c) = 0 := by
  have h : pointTotal X ∘ₗ ((singularChainComplexB ℤ X).d 1 0).hom = 0 := by
    refine singularChainComplexB.linearMap_ext ℤ fun s => ?_
    rw [LinearMap.comp_apply, singularChainComplexB.d_ofSimplex, Fin.sum_univ_two]
    simp [pointTotal_ofSimplex]
  exact LinearMap.congr_fun h c

variable {p : ℕ} [Fact p.Prime]

/-- **Counting cycles modulo `p` from generators.**  If the homology of degree `k` has no
`p`-torsion and that of degree `k + 1` has `n` generators, there are at most `p ^ n` cycles modulo
`p` of degree `k + 1`, up to boundaries and multiples of `p`. -/
theorem exists_finset_cycles_mod_of_span (k : ℕ)
    (htf : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X), p • x = 0 → x = 0)
    {n : ℕ} (g : Fin n → ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))
    (hg : ∀ x, ∃ c : Fin n → ℤ, x = ∑ i, c i • g i) :
    ∃ s : Finset ((singularChainComplexB ℤ X).X (k + 1)), s.card ≤ p ^ n ∧
      ∀ c b, chainD X k c = p • b →
        ∃ y ∈ s, ∃ e f, c = y + chainD X (k + 1) e + p • f := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let e₀ := singularHomologyEquivB X k ℤ
  let e₁ := singularHomologyEquivB X (k + 1) ℤ
  choose ζ hζ hζ' using fun i => exists_cycleClass ℤ (k + 1) (e₁ (g i))
  refine ⟨Finset.univ.image fun c : Fin n → Fin p => ∑ i, ((c i : ℕ) : ℤ) • ζ i,
    Finset.card_image_le.trans (by simp), fun c b hc => ?_⟩
  have hb : IsCycle ℤ (singularChainComplexB ℤ X) k b := by
    cases k with
    | zero => exact isCycle_zero ℤ b
    | succ k =>
      refine (isCycle_succ_iff ℤ k b).2 (eq_zero_of_nsmul_chain_eq_zero hp _ ?_)
      change p • chainD X k b = 0
      rw [← map_nsmul, ← hc, chainD_chainD]
  have hbp : p • cycleClass ℤ (singularChainComplexB ℤ X) k b = 0 := by
    rw [← natCast_zsmul, ← (cycleClass_zsmul _ k p b hb).2, natCast_zsmul, ← hc]
    exact cycleClass_d ℤ k c
  obtain ⟨w, hw⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ k b hb (e₀.symm.injective (by
    rw [map_zero]
    exact htf _ (by rw [← map_nsmul, hbp, map_zero])))
  have hcyc : IsCycle ℤ (singularChainComplexB ℤ X) (k + 1) (c - p • w) := by
    refine (isCycle_succ_iff ℤ k _).2 ?_
    change chainD X k _ = 0
    rw [map_sub, map_nsmul, hc, show chainD X k w = b from hw, sub_self]
  obtain ⟨a, ha⟩ := hg (e₁.symm (cycleClass ℤ _ (k + 1) (c - p • w)))
  -- the cycle `∑ aᵢ ζᵢ`
  have hsum : ∀ s : Finset (Fin n), IsCycle ℤ (singularChainComplexB ℤ X) (k + 1)
      (∑ i ∈ s, a i • ζ i) ∧ cycleClass ℤ _ (k + 1) (∑ i ∈ s, a i • ζ i) =
        ∑ i ∈ s, a i • e₁ (g i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact ⟨IsCycle.zero ℤ _, cycleClass_zero ℤ (k + 1)⟩
    | insert i s hi ih =>
      obtain ⟨h₁, h₁'⟩ := cycleClass_zsmul _ (k + 1) (a i) (ζ i) (hζ i)
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact ⟨h₁.add ℤ _ ih.1, by rw [cycleClass_add ℤ _ _ _ h₁ ih.1, h₁', ih.2, hζ']⟩
  obtain ⟨d, hd⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ (k + 1)
    (c - p • w - ∑ i, a i • ζ i) (hcyc.sub ℤ _ (hsum _).1) (by
      rw [cycleClass_sub ℤ _ _ _ hcyc (hsum _).1, (hsum _).2,
        ← e₁.apply_symm_apply (cycleClass ℤ _ (k + 1) (c - p • w)), ha, map_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => map_zsmul e₁ _ _)
  have hpos : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let r : Fin n → Fin p := fun i => ⟨(a i % p).toNat, by
    have := Int.emod_lt_of_pos (a i) hpos
    have := Int.emod_nonneg (a i) hpos.ne'
    omega⟩
  refine ⟨_, Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩, d,
    w + ∑ i, (a i / p) • ζ i, ?_⟩
  have hsplit : ∑ i, a i • ζ i =
      ∑ i, ((r i : ℕ) : ℤ) • ζ i + p • ∑ i, (a i / p) • ζ i := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← natCast_zsmul (G := (singularChainComplexB ℤ X).X (k + 1)) ((a i / p) • ζ i), ← mul_zsmul,
      ← add_zsmul, show ((r i : ℕ) : ℤ) = a i % p from
        Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'), Int.emod_add_mul_ediv]
  rw [show chainD X (k + 1) d = c - p • w - ∑ i, a i • ζ i from hd, hsplit, smul_add]
  abel

/-- **From cycles modulo `p` to homology modulo `p`**, keeping the count. -/
theorem exists_finset_homology_mod_card (k : ℕ) {N : ℕ}
    (hs : ∃ s : Finset ((singularChainComplexB ℤ X).X (k + 1)), s.card ≤ N ∧
      ∀ c b, chainD X k c = p • b → ∃ y ∈ s, ∃ e f, c = y + chainD X (k + 1) e + p • f) :
    ∃ s : Finset (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)), s.card ≤ N ∧ ∀ x, ∃ y ∈ s, ∃ v, x = y + p • v := by
  classical
  obtain ⟨s, hcard, hs⟩ := hs
  obtain ⟨t, ht⟩ := exists_finset_homology_mod_of_cycles (X := X) (p := p) k ⟨s, hs⟩
  -- classes modulo `p` are determined by their representative chains modulo `p`
  let e₁ := singularHomologyEquivB X (k + 1) ℤ
  choose ζ hζ hζ' using fun z => exists_cycleClass ℤ (k + 1) (e₁ z)
  choose y hy e f hf using fun z => hs (ζ z) 0 (by
    rw [smul_zero]
    exact (isCycle_succ_iff ℤ k _).1 (hζ z))
  have hkey : ∀ z z', y z = y z' → ∃ v, z = z' + p • v := by
    intro z z' h
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hsub : ζ z - ζ z' = chainD X (k + 1) (e z - e z') + p • (f z - f z') := by
      rw [map_sub, smul_sub, hf z, hf z', h]
      abel
    have hff : IsCycle ℤ (singularChainComplexB ℤ X) (k + 1) (f z - f z') := by
      refine (isCycle_succ_iff ℤ k _).2 (eq_zero_of_nsmul_chain_eq_zero hp _ ?_)
      change p • chainD X k (f z - f z') = 0
      rw [← map_nsmul, eq_sub_iff_add_eq'.2 hsub.symm, map_sub, map_sub, chainD_chainD, sub_zero]
      exact sub_eq_zero.2 (((isCycle_succ_iff ℤ k _).1 (hζ z)).trans
        ((isCycle_succ_iff ℤ k _).1 (hζ z')).symm)
    refine ⟨e₁.symm (cycleClass ℤ _ (k + 1) (f z - f z')), e₁.injective ?_⟩
    have hd : IsCycle ℤ (singularChainComplexB ℤ X) (k + 1) (chainD X (k + 1) (e z - e z')) :=
      isCycle_d ℤ (k + 1) _
    have hd0 : cycleClass ℤ (singularChainComplexB ℤ X) (k + 1)
        (chainD X (k + 1) (e z - e z')) = 0 := cycleClass_d ℤ (k + 1) _
    have hpf : IsCycle ℤ (singularChainComplexB ℤ X) (k + 1) (p • (f z - f z')) := by
      rw [← natCast_zsmul]
      exact hff.zsmul (k + 1) p
    rw [map_add, map_nsmul, e₁.apply_symm_apply, ← hζ' z, ← hζ' z',
      eq_add_of_sub_eq' hsub, cycleClass_add ℤ _ _ _ (hζ z') (hd.add ℤ _ hpf),
      cycleClass_add ℤ _ _ _ hd hpf, hd0, zero_add, ← natCast_zsmul,
      (cycleClass_zsmul _ _ _ _ hff).2, natCast_zsmul]
  refine ⟨(t.image y).image fun c => if h : ∃ z, y z = c then h.choose else 0, ?_, fun x => ?_⟩
  · refine Finset.card_image_le.trans ((Finset.card_le_card ?_).trans hcard)
    intro c hc
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hc
    exact hy z
  · obtain ⟨z, hz, v, rfl⟩ := ht x
    have h : ∃ z', y z' = y z := ⟨z, rfl⟩
    refine ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_image_of_mem y hz, rfl⟩, ?_⟩
    obtain ⟨w, hw⟩ := hkey z h.choose h.choose_spec.symm
    refine ⟨v + w, ?_⟩
    rw [dif_pos h, smul_add]
    nth_rewrite 1 [hw]
    abel

variable {E : Type} [TopologicalSpace E] {π : C(E, Y)} (G : E ≃ₜ E) {a : ℕ}
  (hπ : IsCoveringMap π) (hsurj : Function.Surjective π) (hπG : ∀ x, π (G x) = π x)
  (hfib : ∀ x y, π x = π y → ∃ i : ℕ, y = (G ^ i) x) (hG : G ^ p ^ a = 1)
  (hfree : ∀ x i, 0 < i → i < p ^ a → (G ^ i) x ≠ x)

include hπG in
omit [Fact p.Prime] in
/-- The projection forgets the deck transformation. -/
theorem chainPush_chainAct (k : ℕ) (x : (singularChainComplexB ℤ E).X k) :
    chainPush π k (chainAct E k G x) = chainPush π k x := by
  change chainPush π k (chainPush (G : C(E, E)) k x) = chainPush π k x
  rw [← chainPush_comp]
  congr 2
  ext y
  exact hπG y

include hπ hsurj hπG hfib hG hfree in
/-- The kernel of a power of the deck transformation minus one, modulo `p`. -/
theorem exists_eq_chainAct_sub_of_pow_eq (k : ℕ) {i : ℕ} (hi : i < p ^ a)
    {x y : (singularChainComplexB ℤ E).X k} (h : ((chainAct E k G - 1) ^ i) x = p • y) :
    ∃ u v, x = (chainAct E k G - 1) u + p • v :=
  exists_eq_of_sub_one_pow_apply_eq_nsmul _ (chainAct_pow_eq_one hG k)
    (fun z => eq_zero_of_nsmul_chain_eq_zero (Fact.out : p.Prime).ne_zero z)
    (exists_eq_chainAct_sub_of_norm_eq_zero G hπ hsurj hπG hfib
      (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) k)
    (fun z hz => exists_eq_norm_of_chainAct_eq G (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hG
      hfree k z (sub_eq_zero.1 hz)) hi h

include hπ hsurj hπG hfib hG hfree in
/-- **Degree two.**  If `H₁(Y)` has no `p`-torsion and `H₂(Y)` has `n` generators, `H₂(E) / p`
has at most `p ^ (n q)` elements. -/
theorem card_homology_two_mod_le
    (htf : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of Y), p • x = 0 → x = 0)
    {n : ℕ} (g : Fin n → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y))
    (hg : ∀ x, ∃ c : Fin n → ℤ, x = ∑ i, c i • g i) :
    ∃ s : Finset (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)),
      s.card ≤ p ^ (n * p ^ a) ∧ ∀ x, ∃ y ∈ s, ∃ v, x = y + p • v := by
  obtain ⟨sB, hcard, hB⟩ := exists_finset_cycles_mod_of_span 1 htf g hg
  rw [pow_mul]
  exact exists_finset_homology_mod_card 1 (exists_finset_cycles_mod_card_pow (chainD E 2)
    (chainD E 1) (chainD_chainD 1) (chainD Y 2) (chainD Y 1) (chainPush π 3) (chainPush π 2)
    (chainPush π 1) (chainPush_chainD π 2) (chainPush_chainD π 1) (chainAct E 3 G)
    (chainAct E 2 G) (chainAct E 1 G) (chainD_chainAct G 2) (chainD_chainAct G 1)
    (chainPush_chainAct G hπG 1) (chainAct_pow_eq_one hG _)
    (chainPush_surjective_of_isCoveringMap hπ hsurj _)
    (chainPush_surjective_of_isCoveringMap hπ hsurj _)
    (fun x hx => exists_eq_chainAct_sub_of_chainPush_eq_zero G hπ hsurj hπG hfib 2 x hx)
    (fun {_} hi {_ _} h => exists_eq_chainAct_sub_of_pow_eq G hπ hsurj hπG hfib hG hfree 1 hi h)
    sB hcard hB)

include hπ hsurj hπG hfib hG hfree in
/-- **Degree one.**  If `H₁(Y)` is infinite cyclic by the degree `d` and `E` is path connected,
every class of `E` has degree divisible by `q` and `H₁(E) / p` has at most `p` elements. -/
theorem degree_dvd_and_card_homology_one_mod_le [PathConnectedSpace E]
    (d : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of Y) →+ ℤ) (hd : Function.Bijective d) :
    (∀ x, ((p ^ a : ℕ) : ℤ) ∣ d ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom π)).hom x)) ∧
      ∃ s : Finset (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)),
        s.card ≤ p ∧ ∀ x, ∃ y ∈ s, ∃ v, x = y + p • v := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hq : p ^ a ≠ 0 := pow_ne_zero _ hp
  let e := singularHomologyEquivB Y 1 ℤ
  obtain ⟨g, hg⟩ := hd.2 1
  obtain ⟨ζ, hζ, hζ'⟩ := exists_cycleClass ℤ 1 (e g)
  -- a lift of the generating loop, with boundary `(t - 1) y`
  obtain ⟨u, hu⟩ := chainPush_surjective_of_isCoveringMap hπ hsurj 1 ζ
  obtain ⟨y, hy⟩ := exists_eq_chainAct_sub_of_chainPush_eq_zero G hπ hsurj hπG hfib 0
    (chainD E 0 u) (by rw [chainPush_chainD, hu]; exact (isCycle_succ_iff ℤ 0 ζ).1 hζ)
  -- every cycle of the base is a multiple of the loop up to boundaries
  have hcycle : ∀ c, chainD Y 0 c = 0 → ∃ w,
      c = d (e.symm (cycleClass ℤ (singularChainComplexB ℤ Y) 1 c)) • ζ + chainD Y 1 w := by
    intro c hc
    have hc' : IsCycle ℤ (singularChainComplexB ℤ Y) 1 c := (isCycle_succ_iff ℤ 0 c).2 hc
    obtain ⟨h₁, h₁'⟩ := cycleClass_zsmul _ 1
      (d (e.symm (cycleClass ℤ (singularChainComplexB ℤ Y) 1 c))) ζ hζ
    obtain ⟨w, hw⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ 1 _ (hc'.sub ℤ 1 h₁) (by
      rw [cycleClass_sub ℤ 1 _ _ hc' h₁, h₁', hζ', ← map_zsmul, sub_eq_zero]
      conv_lhs => rw [← e.apply_symm_apply (cycleClass ℤ (singularChainComplexB ℤ Y) 1 c)]
      refine congrArg e (hd.1 ?_)
      rw [map_zsmul, hg, zsmul_one, Int.cast_id])
    exact ⟨w, by rw [show chainD Y 1 w = _ from hw, add_sub_cancel]⟩
  -- the degree of a lifted chain with boundary `(t - 1) x₀`
  have hdeg : ∀ (c : (singularChainComplexB ℤ E).X 1) (x₀ : (singularChainComplexB ℤ E).X 0),
      chainD E 0 c = chainAct E 0 G x₀ - x₀ →
        ∃ k : ℤ, (∃ w, chainPush π 1 c = k • ζ + chainD Y 1 w) ∧
          k = d (e.symm (cycleClass ℤ (singularChainComplexB ℤ Y) 1 (chainPush π 1 c))) ∧
          ((p ^ a : ℕ) : ℤ) ∣ pointTotal E x₀ - k * pointTotal E y := by
    intro c x₀ hc
    have hc0 : chainD Y 0 (chainPush π 1 c) = 0 := by
      rw [← chainPush_chainD, hc, map_sub, chainPush_chainAct G hπG, sub_self]
    obtain ⟨w, hw⟩ := hcycle _ hc0
    refine ⟨_, ⟨w, hw⟩, rfl, ?_⟩
    set k := d (e.symm (cycleClass ℤ (singularChainComplexB ℤ Y) 1 (chainPush π 1 c)))
    obtain ⟨W, rfl⟩ := chainPush_surjective_of_isCoveringMap hπ hsurj 2 w
    obtain ⟨x, hx⟩ := exists_eq_chainAct_sub_of_chainPush_eq_zero G hπ hsurj hπG hfib 1
      (c - k • u - chainD E 1 W) (by
        rw [map_sub, map_sub, map_zsmul, hu, chainPush_chainD, hw]
        abel)
    have h1 : chainAct E 0 G (x₀ - k • y - chainD E 0 x) = x₀ - k • y - chainD E 0 x := by
      have h := congrArg (chainD E 0) hx
      rw [map_sub, map_sub, map_sub, map_zsmul, chainD_chainD, sub_zero, hc, hy,
        chainD_chainAct, zsmul_sub, ← map_zsmul] at h
      rw [map_sub, map_sub, ← sub_eq_zero, ← sub_eq_zero.2 h]
      abel
    obtain ⟨z, hz⟩ := exists_eq_norm_of_chainAct_eq G hq hG hfree 0 _ h1
    refine ⟨pointTotal E z, ?_⟩
    have hpow : ∀ (i : ℕ) (v : (singularChainComplexB ℤ E).X 0),
        pointTotal E ((chainAct E 0 G ^ i) v) = pointTotal E v := by
      intro i v
      rw [← map_pow]
      exact pointTotal_chainPush _ v
    have h2 := congrArg (pointTotal E) hz
    rw [map_sub, map_sub, map_zsmul, pointTotal_chainD, sub_zero, smul_eq_mul, CyclicTower.norm,
      CyclicTower.sum_apply, map_sum, Finset.sum_congr rfl fun i _ => hpow i z, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at h2
    exact h2
  -- an open lift of a generator
  obtain ⟨x₁⟩ : Nonempty E := PathConnectedSpace.nonempty
  obtain ⟨μ, hμ⟩ := exists_chainD_eq_point_sub x₁ (G x₁)
  rw [← show chainAct E 0 G (singularChainComplexB.ofSimplex ℤ 0 (ContinuousMap.const _ x₁)) =
      singularChainComplexB.ofSimplex ℤ 0 (ContinuousMap.const _ (G x₁)) from
    chainPush_point (G : C(E, E)) x₁] at hμ
  obtain ⟨k₁, ⟨w₁, hw₁⟩, -, hk₁⟩ := hdeg μ _ hμ
  rw [pointTotal_ofSimplex] at hk₁
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨c, hc, hcx⟩ := exists_cycleClass ℤ 1 (singularHomologyEquivB E 1 ℤ x)
    obtain ⟨k, -, hk, hdvd⟩ := hdeg c 0 (by
      rw [map_zero, sub_zero]
      exact (isCycle_succ_iff ℤ 0 c).1 hc)
    have hkd : k = d ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom π)).hom x) := by
      rw [hk]
      refine congrArg d (e.symm_apply_eq.2 ?_)
      rw [singularHomologyEquivB_map, ← hcx, homologyMap_cycleClass ℤ _ 1 c hc]
      rfl
    rw [← hkd]
    rw [map_zero, zero_sub, dvd_neg] at hdvd
    obtain ⟨t, ht⟩ := hk₁
    exact IsCoprime.dvd_of_dvd_mul_right ⟨t, k₁, by linarith⟩ hdvd
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · -- one sheet
      obtain ⟨s, hs, hB⟩ := exists_finset_cycles_mod_of_span (X := Y) (p := p) (n := 1) 0
        (fun x hx => by
          let z := singularHomologyZeroLinearEquiv (ModuleCat.of ℤ ℤ) Y
          have h := congrArg z hx
          rw [map_nsmul, map_zero] at h
          exact z.map_eq_zero_iff.1 ((smul_eq_zero.1 h).resolve_left hp))
        (fun _ => g) fun x => ⟨fun _ => d x, hd.1 (by simp [hg])⟩
      rw [pow_one] at hs
      refine exists_finset_homology_mod_card 0 ?_
      obtain ⟨s', hs', hB'⟩ := exists_finset_cycles_mod_card_pow (chainD E 1) (chainD E 0)
        (chainD_chainD 0) (chainD Y 1) (chainD Y 0) (chainPush π 2) (chainPush π 1)
        (chainPush π 0) (chainPush_chainD π 1) (chainPush_chainD π 0) (chainAct E 2 G)
        (chainAct E 1 G) (chainAct E 0 G) (chainD_chainAct G 1) (chainD_chainAct G 0)
        (chainPush_chainAct G hπG 0) (chainAct_pow_eq_one hG _)
        (chainPush_surjective_of_isCoveringMap hπ hsurj _)
        (chainPush_surjective_of_isCoveringMap hπ hsurj _)
        (fun x hx => exists_eq_chainAct_sub_of_chainPush_eq_zero G hπ hsurj hπG hfib 1 x hx)
        (fun {_} hi {_ _} h => exists_eq_chainAct_sub_of_pow_eq G hπ hsurj hπG hfib hG hfree 0 hi h)
        s hs hB
      exact ⟨s', by simpa using hs', hB'⟩
    have hpq : (p : ℤ) ∣ ((p ^ a : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p ha.ne'
    refine exists_finset_homology_mod_card 0 (exists_finset_cycles_mod_card_le_prime (chainD E 1)
      (chainD E 0) (chainD_chainD 0) (chainD Y 1) (chainD Y 0) (chainPush π 2) (chainPush π 1)
      (chainPush π 0) (chainPush_chainD π 1) (chainPush_chainD π 0) (chainAct E 2 G)
      (chainAct E 1 G) (chainAct E 0 G) (chainD_chainAct G 1) (chainD_chainAct G 0)
      (chainPush_chainAct G hπG 0) (chainAct_pow_eq_one hG _)
      (chainPush_surjective_of_isCoveringMap hπ hsurj _)
      (chainPush_surjective_of_isCoveringMap hπ hsurj _)
      (fun x hx => exists_eq_chainAct_sub_of_chainPush_eq_zero G hπ hsurj hπG hfib 1 x hx)
      (fun {_} hi {_ _} h => exists_eq_chainAct_sub_of_pow_eq G hπ hsurj hπG hfib hG hfree 0 hi h)
      ((Int.castAddHom (ZMod p)).comp (pointTotal E)) (fun x => ?_) (fun x => ?_) hμ ?_
      fun c b hc => ?_)
    · exact congrArg (Int.cast : ℤ → ZMod p) (pointTotal_chainPush _ x)
    · simp [pointTotal_chainD]
    · simp [pointTotal_ofSimplex]
    · obtain ⟨t, ht⟩ := hpq.trans hk₁
      -- a cycle modulo `p` of the base is a cycle plus a multiple of `p`
      let z := singularHomologyZeroLinearEquiv (ModuleCat.of ℤ ℤ) Y
      have hbp : p • cycleClass ℤ (singularChainComplexB ℤ Y) 0 b = 0 := by
        rw [← natCast_zsmul, ← (cycleClass_zsmul _ 0 p b (isCycle_zero ℤ b)).2, natCast_zsmul,
          ← hc]
        exact cycleClass_d ℤ 0 c
      have htors : (singularHomologyEquivB Y 0 ℤ).symm
          (cycleClass ℤ (singularChainComplexB ℤ Y) 0 b) = 0 := by
        have h := congrArg z ((map_nsmul (singularHomologyEquivB Y 0 ℤ).symm _ _).symm.trans
          ((congrArg (singularHomologyEquivB Y 0 ℤ).symm hbp).trans (map_zero _)))
        rw [map_nsmul, map_zero] at h
        exact z.map_eq_zero_iff.1 ((smul_eq_zero.1 h).resolve_left hp)
      obtain ⟨w, hw⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ 0 b (isCycle_zero ℤ b)
        ((singularHomologyEquivB Y 0 ℤ).symm.map_eq_zero_iff.1 htors)
      obtain ⟨v, hv⟩ := hcycle (c - p • w) (by
        rw [map_sub, map_nsmul, hc, show chainD Y 0 w = b from hw, sub_self])
      set k := d (e.symm (cycleClass ℤ (singularChainComplexB ℤ Y) 1 (c - p • w)))
      refine ⟨k * pointTotal E y, v - (k * pointTotal E y) • w₁,
        w + (k * t) • ζ, ?_⟩
      rw [hw₁, zsmul_add, map_sub, map_zsmul, eq_add_of_sub_eq hv, nsmul_add,
        ← natCast_zsmul (G := (singularChainComplexB ℤ Y).X 1) ((k * t) • ζ), ← mul_zsmul,
        ← mul_zsmul]
      have hkk : k = k * pointTotal E y * k₁ + p * (k * t) := by linear_combination k * ht
      conv_lhs => rw [hkk]
      rw [add_zsmul]
      abel

end FarTopology.CG

end
