/-
The cup pairing with the coboundary of a linking cochain.
-/
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Pairings with coboundaries of linking cochains

Let `e` be a cochain of an oriented closed 3-manifold which is a cocycle off a compact set `K`,
in an open set `N` on which the value on one 1-chain detects cohomology.  On `N` the cup pairing
with `δ e` is then `c` times this value.  For two disjoint such sets the Leibniz rule on a
fundamental cycle equates the right constant of the first times the value of the second cochain
on its chain with the left constant of the second times the value of the first.  So two constants
agree as soon as a third set links both, and no local orientation has to be computed.

## Main results

* `TopologicalFour.SolvableAlgebraic.exists_cupPairing_coboundary_eq_mul`: the right constant.
* `TopologicalFour.SolvableAlgebraic.cupPairing_coboundary_eq_left`: the two sides.
* `TopologicalFour.SolvableAlgebraic.exists_cupPairing_coboundary_ne_zero`: it is not zero when
  the cochain has a nonzero value on a boundary away from `N`.
-/

open Set AlgebraicTopology AlgebraicTopology.Oriented

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

/-- A linear map which kills the zeros of a functional on a subspace is a multiple of it there. -/
theorem exists_eq_mul {V : Type*} [AddCommGroup V] [Module ℚ V] (P : Submodule ℚ V)
    (f v : V →ₗ[ℚ] ℚ) (h : ∀ u ∈ P, v u = 0 → f u = 0) :
    ∃ c : ℚ, ∀ u ∈ P, f u = c * v u := by
  by_cases h0 : ∀ u ∈ P, v u = 0
  · exact ⟨0, fun u hu => by rw [h u hu (h0 u hu), zero_mul]⟩
  · push Not at h0
    obtain ⟨w, hw, hvw⟩ := h0
    refine ⟨f w / v w, fun u hu => ?_⟩
    have := h (u - (v u / v w) • w) (P.sub_mem hu (P.smul_mem _ hw))
      (by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hvw, sub_self])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    rw [this]
    field_simp

variable {M : Type} [TopologicalSpace M]

/-- The value of a cochain on a chain, linear in the cochain. -/
def valueAt {k : ℕ} (z : singularChain M k) : singularCochain M ℚ k →ₗ[ℚ] ℚ where
  toFun φ := Finsupp.linearCombination ℤ φ z
  map_add' φ ψ := linearCombination_add_cochain φ ψ z
  map_smul' r φ := linearCombination_smul_cochain r φ z

theorem valueAt_apply {k : ℕ} (z : singularChain M k) (φ : singularCochain M ℚ k) :
    valueAt z φ = Finsupp.linearCombination ℤ φ z :=
  rfl

variable {O : singularChain M 3 → M → Prop} {N K : Set M} {e : singularCochain M ℚ 1}

/-- The coboundary of a cochain which is a cocycle off a compact set has compact support. -/
theorem coboundary_mem_compactSupportCocycles (hK : IsCompact K) (hKN : K ⊆ N)
    (he : IsVanishingOn (singularCoboundary ℚ M ℚ 1 e) Kᶜ) :
    singularCoboundary ℚ M ℚ 1 e ∈ compactSupportCocycles N 2 :=
  mem_compactSupportCocycles.2 ⟨⟨K, hK, hKN, he⟩, singularCoboundary_singularCoboundary 1 e⟩

variable [T2Space M]

/-- **The right constant.**  Where one value detects cohomology, the pairing with `δ e` is a
multiple of it. -/
theorem exists_cupPairing_coboundary_eq_mul (hO : IsOrientation O) (hN : IsOpen N)
    (hK : IsCompact K) (hKN : K ⊆ N) (he : IsVanishingOn (singularCoboundary ℚ M ℚ 1 e) Kᶜ)
    (l : singularChain M 1)
    (hdet : ∀ u ∈ cocyclesOn N 1, valueAt l u = 0 → u ∈ coboundariesOn N 1) :
    ∃ c : ℚ, ∀ u ∈ cocyclesOn N 1,
      cupPairing O N u (singularCoboundary ℚ M ℚ 1 e) = c * valueAt l u := by
  obtain ⟨ζ, hζN, hζ⟩ := exists_isOrientedFundamentalChain_mem hO hK hN hKN
  have hφ := coboundary_mem_compactSupportCocycles hK hKN he
  set f : singularCochain M ℚ 1 →ₗ[ℚ] ℚ := (valueAt ζ).comp
    ((cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3).flip (singularCoboundary ℚ M ℚ 1 e)) with hf
  have hfu : ∀ u ∈ cocyclesOn N 1,
      f u = cupPairing O N u (singularCoboundary ℚ M ℚ 1 e) := fun u hu =>
    (cupPairing_eq hO hN rfl hu (mem_compactSupportCocycles.1 hφ).2 hK hKN he hζN hζ).symm
  obtain ⟨c, hc⟩ := exists_eq_mul (cocyclesOn N 1) f (valueAt l) fun u hu h0 => by
    rw [hfu u hu]
    exact cupPairing_eq_zero_of_mem_coboundariesOn hO hN rfl (hdet u hu h0) hφ
  exact ⟨c, fun u hu => by rw [← hfu u hu, hc u hu]⟩

omit [T2Space M] in
/-- **The left constant.**  On a fundamental chain `ζ` of `K` in `N` also the product with `δ e`
on the left is a multiple of the value that detects cohomology. -/
theorem exists_cup_left_eq_mul (he : IsVanishingOn (singularCoboundary ℚ M ℚ 1 e) Kᶜ)
    (l : singularChain M 1)
    (hdet : ∀ u ∈ cocyclesOn N 1, valueAt l u = 0 → u ∈ coboundariesOn N 1)
    {ζ : singularChain M 3} (hζN : ζ ∈ singularChainsIn M N 3)
    (hζ : IsOrientedFundamentalChain O K ζ) :
    ∃ c : ℚ, ∀ u ∈ cocyclesOn N 1, valueAt ζ (cochainCupAux (LinearMap.mul ℚ ℚ) 2 1 3
      (singularCoboundary ℚ M ℚ 1 e) u) = c * valueAt l u := by
  refine exists_eq_mul (cocyclesOn N 1) ((valueAt ζ).comp
    (cochainCupAux (LinearMap.mul ℚ ℚ) 2 1 3 (singularCoboundary ℚ M ℚ 1 e))) (valueAt l)
    fun u hu h0 => ?_
  obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 (hdet u hu h0)
  have h1 := (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) 2 3
    (singularCoboundary ℚ M ℚ 1 e) hβ).linearCombination_eq_zero hζN
  have h2 := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
    (show 3 = 2 + 0 + 1 from rfl) (singularCoboundary ℚ M ℚ 1 e) β ζ
  rw [singularCoboundary_singularCoboundary, map_zero, LinearMap.zero_apply,
    linearCombination_zero_cochain, zero_add,
    (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) 0 (3 - 1) β
      he).linearCombination_eq_zero hζ.1] at h2
  rw [map_sub, linearCombination_sub_cochain, sub_eq_zero] at h1
  rw [LinearMap.comp_apply, valueAt_apply, h1]
  simpa using h2.symm

/-- **The two sides.**  For disjoint open sets `N` and `N'` the right pairing of `e'` with `δ e`
on `N` is the left product of `δ e'` with `e` on `N'`, as the manifold has no boundary. -/
theorem cupPairing_coboundary_eq_left [CompactSpace M] (hO : IsOrientation O) {N' K' : Set M}
    {e' : singularCochain M ℚ 1} (hN : IsOpen N) (hK : IsCompact K)
    (hK' : IsCompact K') (hKN : K ⊆ N) (hKN' : K' ⊆ N') (hd : Disjoint N N')
    (he : IsVanishingOn (singularCoboundary ℚ M ℚ 1 e) Kᶜ)
    (he' : IsVanishingOn (singularCoboundary ℚ M ℚ 1 e') K'ᶜ)
    {ζ' : singularChain M 3} (hζN' : ζ' ∈ singularChainsIn M N' 3)
    (hζ' : IsOrientedFundamentalChain O K' ζ') :
    cupPairing O N e' (singularCoboundary ℚ M ℚ 1 e) =
      valueAt ζ' (cochainCupAux (LinearMap.mul ℚ ℚ) 2 1 3
        (singularCoboundary ℚ M ℚ 1 e') e) := by
  obtain ⟨ζ, hζN, hζ⟩ := exists_isOrientedFundamentalChain_mem hO hK hN hKN
  have hcoc : e' ∈ cocyclesOn N 1 := mem_cocyclesOn.2 (he'.mono fun x hx hxK =>
    hd.ne_of_mem hx (hKN' hxK) rfl)
  rw [cupPairing_eq hO hN rfl hcoc (singularCoboundary_singularCoboundary 1 e) hK hKN he hζN hζ]
  -- the two chains together are a fundamental chain of the union
  have hζu : IsOrientedFundamentalChain O (K ∪ K') (ζ + ζ') := by
    have hfar : ζ' ∈ singularChainsIn M Kᶜ 3 :=
      singularChainsIn_mono (fun x hx hxK => hd.ne_of_mem (hKN hxK) hx rfl) 3 hζN'
    have hfar' : ζ ∈ singularChainsIn M K'ᶜ 3 :=
      singularChainsIn_mono (fun x hx hxK => hd.ne_of_mem hx (hKN' hxK) rfl) 3 hζN
    have h1 := hζ.add_of_mem hO hfar
    have h2 := hζ'.add_of_mem hO hfar'
    rw [add_comm] at h2
    refine ⟨(mem_singularChainsIn_iff _).2 fun σ hσ t => ?_,
      fun x hx => hx.elim (h1.2 x) (h2.2 x)⟩
    rintro (ht | ht)
    · exact (mem_singularChainsIn_iff _).1 h1.1 σ hσ t ht
    · exact (mem_singularChainsIn_iff _).1 h2.1 σ hσ t ht
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO (isCompact_univ (X := M))
  have hdz : singularChainBoundary M 3 z = 0 := by
    have h : singularChainBoundary M 3 z ∈ singularChainsIn M (univ : Set M)ᶜ (3 - 1) := hz.1
    exact eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) h h
  have hall : ∀ {k : ℕ} (w : singularChain M k), w ∈ singularChainsIn M (univ : Set M) k :=
    fun w => (mem_singularChainsIn_iff w).2 fun _ _ _ => mem_univ _
  obtain ⟨w, -, u, hu, hwu⟩ := (hz.mono (subset_univ (K ∪ K'))).exists_boundary_eq_of_mem hO
    (hK.union hK') isOpen_univ (subset_univ _) hζu (hall z) (hall _)
  set A := cochainCupAux (LinearMap.mul ℚ ℚ) 2 1 3 (singularCoboundary ℚ M ℚ 1 e') e with hA
  set B := cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 e' (singularCoboundary ℚ M ℚ 1 e) with hB
  have hleib : ∀ c : singularChain M 3, valueAt c (A - B) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 e' e)
        (singularChainBoundary M 3 c) := fun c => by
    have h := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
      (show 3 = 1 + 1 + 1 from rfl) e' e c
    rw [pow_one, neg_smul, one_smul, ← sub_eq_add_neg] at h
    rw [map_sub]
    exact h.symm
  have h0 : valueAt z (A - B) = 0 := by rw [hleib, hdz, map_zero]
  have hw : valueAt (singularChainBoundary M (3 + 1) w) (A - B) = 0 := by
    rw [hleib, singularChainBoundary_succ_singularChainBoundary, map_zero]
  have hu' : valueAt u (A - B) = 0 := by
    have hu'' := singularChainsIn_mono (Set.inter_subset_right) 3 hu
    rw [map_sub, valueAt_apply, valueAt_apply,
      (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) 1 3 e
        (he'.mono (Set.compl_subset_compl.2 subset_union_right))).linearCombination_eq_zero hu'',
      (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) 1 3 e'
        (he.mono (Set.compl_subset_compl.2 subset_union_left))).linearCombination_eq_zero hu'',
      sub_zero]
  simp only [valueAt_apply, hwu, map_sub] at hw
  simp only [valueAt_apply] at h0 hu'
  rw [linearCombination_sub_cochain] at h0 hu'
  rw [map_add, map_add] at hw
  have hA0 : Finsupp.linearCombination ℤ A ζ = 0 :=
    (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) 1 3 e
      (he'.mono fun x hx hxK => hd.ne_of_mem hx (hKN' hxK) rfl)).linearCombination_eq_zero hζN
  have hB0 : Finsupp.linearCombination ℤ B ζ' = 0 :=
    (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) 1 3 e'
      (he.mono fun x hx hxK => hd.ne_of_mem (hKN hxK) hx rfl)).linearCombination_eq_zero hζN'
  rw [valueAt_apply]
  linarith

/-- **The constant is not zero.**  If `e` has a nonzero value on a boundary carried by the
complement of `N`, some cocycle of `N` pairs nontrivially with `δ e`. -/
theorem exists_cupPairing_coboundary_ne_zero (hO : IsOrientation O) (hN : IsOpen N)
    (hK : IsCompact K) (hKN : K ⊆ N) (he : IsVanishingOn (singularCoboundary ℚ M ℚ 1 e) Kᶜ)
    {d : singularChain M 2} (hd : singularChainBoundary M 2 d ∈ singularChainsIn M Nᶜ 1)
    (hval : valueAt (singularChainBoundary M 2 d) e ≠ 0) :
    ∃ u ∈ cocyclesOn N 1, cupPairing O N u (singularCoboundary ℚ M ℚ 1 e) ≠ 0 := by
  have hφ := coboundary_mem_compactSupportCocycles hK hKN he
  have hnot : singularCoboundary ℚ M ℚ 1 e ∉ compactSupportCoboundaries N 2 := by
    intro hmem
    obtain ⟨η, ⟨K₂, -, hK₂N, hηK⟩, hη⟩ := mem_compactSupportCoboundaries_succ.1 hmem
    refine hval ?_
    have h1 : valueAt (singularChainBoundary M 2 d) η = 0 :=
      hηK.linearCombination_eq_zero (singularChainsIn_mono (compl_subset_compl.2 hK₂N) 1 hd)
    have h2 : valueAt (singularChainBoundary M 2 d) (e - η) = 0 :=
      (linearCombination_singularCoboundary_eq (R := ℚ) 1 (e - η) d).symm.trans
        (by rw [map_sub, hη, sub_self, linearCombination_zero_cochain])
    rwa [map_sub, h1, sub_zero] at h2
  obtain ⟨f, hf, hfker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  obtain ⟨u, hu, huf⟩ := (isPoincareDualityOn_of_isOpen hO (by norm_num) hN).exists_cupPairing_eq
    (j := 1) (q := 2) rfl f fun φ hφ' => by
      have := Submodule.mem_map_of_mem (f := f) hφ'
      rwa [hfker, Submodule.mem_bot] at this
  exact ⟨u, hu, by rw [huf _ hφ]; exact hf⟩

end TopologicalFour.SolvableAlgebraic
