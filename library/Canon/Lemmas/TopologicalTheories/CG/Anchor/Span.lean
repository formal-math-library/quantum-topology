/-
The caps of twisted cocycles with compact support span twisted homology.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.Transfer
import Canon.Lemmas.CassonGordon.Twisted.Cover
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen
import Canon.Lemmas.Duality.PairingCohomology
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Homology

/-!
# The caps span twisted homology

Let the cocycle `a` of an oriented 4-manifold have as cover the quotient covering of a group.  A
rational cocycle with compact support upstairs pushes down to a twisted one, whose cap is the
image of the cap upstairs.  A rational functional on twisted homology killing these caps gives a
cocycle upstairs orthogonal to all cocycles with compact support, so a coboundary by Poincaré
duality: it kills the images of all cycles, and these span.

## Main definitions

* `FarTopology.CG.Anchor.pushCochain hp K b φ`: the push down.

## Main results

* `FarTopology.CG.Anchor.linearCombination_pushCochain_single`: its values on the images of
  simplices.
* `FarTopology.CG.Anchor.exists_compactCocycle_cap_eq`: its cap.
* `FarTopology.CG.Anchor.span_capClass_eq_top`: the caps span.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set CassonGordon
open scoped LaurentPolynomial
open Knot.IsTwistedIntersectionMatrix
open Knot.CassonGordon (twistedBoundary multiplier coverMap pushTwisted_single IsCocycleCover
  toMap_reindex_vertex twistedBoundary_coverMap mem_span_image_cycles)

noncomputable section

namespace FarTopology.CG.Anchor

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {G : Type*} [AddGroup G]
  [AddAction G E] {m : ℕ} {a : singularCochain X (ZMod m × ℤ) 1} {p : E → ↥(univ : Set X)}
  (hp : IsAddQuotientCoveringMap p G) {b : E → ZMod m × ℤ}

/-- The push down of a rational cochain: the sum over the lifts that meet `K`, weighted by the
monomials of the opposites of the values of `b`. -/
def pushCochain (K : Set E) (b : E → ZMod m × ℤ) (φ : singularCochain E ℚ 2) :
    singularCochain X ℂ[T;T⁻¹] 2 := fun σ =>
  ∑ᶠ σ' ∈ liftsMeeting hp K σ,
    (φ σ' : ℂ) • monomial (-b (toMap σ' (stdSimplex.vertex 0)))

/-- The values of `b` at the vertices of a lift. -/
theorem value_vertex (hb : IsCocycleCover a (coverProj hp) b) {n : ℕ}
    {σ' : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌} (i j : Fin (n + 1)) :
    b (toMap σ' (stdSimplex.vertex i)) +
        a (reindex ![i, j] (singularSimplexMap n (coverProj hp) σ')) =
      b (toMap σ' (stdSimplex.vertex j)) := by
  have h := hb.edge (reindex ![i, j] σ')
  rw [toMap_reindex_vertex, toMap_reindex_vertex] at h
  exact h

/-- The push down vanishes off the image of `K`. -/
theorem pushCochain_mem_relativeCochains (K : Set E) (φ : singularCochain E ℚ 2) :
    pushCochain hp K b φ ∈ relativeCochains ℤ X ℂ[T;T⁻¹] (coverProj hp '' K)ᶜ 2 :=
  mem_relativeCochains_iff_forall.2 fun σ hσ => by
    rw [pushCochain, liftsMeeting_eq_empty_of_forall_notMem hp hσ, finsum_mem_empty]

/-- **The value of the push down on the image of a simplex** is the sum of the values of the
cochain at its translates, with their monomials. -/
theorem linearCombination_pushCochain_single {θ : G → ZMod m × ℤ}
    (hbt : ∀ g e, b (g +ᵥ e) = θ g + b e) {K L : Set E} {φ : singularCochain E ℚ 2}
    (hφK : IsVanishingOn φ Kᶜ) {S : Finset G}
    (hS : ∀ g ∉ S, IsVanishingOn (singularCochainMap ℚ ℚ 2 (translate hp g) φ) L)
    {ρ : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌} (hρ : ∀ t, toMap ρ t ∈ L) :
    Finsupp.linearCombination ℂ[T;T⁻¹] (pushCochain hp K b φ)
        (coverMap (coverProj hp) b 2 (Finsupp.single ρ 1)) =
      ∑ g ∈ S, (φ (singularSimplexMap 2 (translate hp g) ρ) : ℂ) • monomial (-θ g) := by
  classical
  have hf : ∀ g, singularSimplexMap 2 (coverProj hp) (singularSimplexMap 2 (translate hp g) ρ) =
      singularSimplexMap 2 (coverProj hp) ρ := fun g => ext_toMap fun t => coverProj_vadd hp g _
  have hinj : Function.Injective fun g => singularSimplexMap 2 (translate hp g) ρ := fun g h e =>
    hp.isCancelVAdd.right_cancel' _ _ _ (congrArg (fun τ => toMap τ (stdSimplex.vertex 0)) e)
  rw [coverMap, pushTwisted_single, one_smul, Finsupp.linearCombination_single, smul_eq_mul,
    pushCochain, finsum_mem_eq_sum_of_inter_support_eq (t := S.image fun g =>
      singularSimplexMap 2 (translate hp g) ρ) _ (Set.ext fun σ' => ?_),
    Finset.sum_image fun i _ j _ h => hinj h, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [toMap_singularSimplexMap, ContinuousMap.comp_apply,
      show ∀ y : E, translate hp g y = g +ᵥ y from fun _ => rfl, hbt, mul_smul_comm, ← monomial_add]
    congr 2
    abel
  · simp only [mem_inter_iff, Function.mem_support, Finset.coe_image, mem_image]
    refine and_congr_left fun hne => ⟨fun ⟨hσ', t, ht⟩ => ?_, ?_⟩
    · obtain ⟨g, hg : g +ᵥ toMap ρ t = toMap σ' t⟩ :=
        hp.apply_eq_iff_mem_orbit.1 (Subtype.ext (congrArg (fun τ => toMap τ t) hσ'))
      have he := lift_simplex_unique hp ((hf g).trans hσ'.symm) (t₀ := t) hg
      refine ⟨g, Finset.mem_coe.2 (by_contra fun hgS => hne ?_), he⟩
      rw [show φ σ' = 0 from he ▸ hS g hgS ρ hρ, Rat.cast_zero, zero_smul]
    · rintro ⟨g, -, rfl⟩
      refine ⟨hf g, ?_⟩
      by_contra hc
      refine hne ?_
      rw [hφK _ fun t ht => hc ⟨t, ht⟩, Rat.cast_zero, zero_smul]

variable [T2Space X]

/-- The push down of a cocycle is a twisted cocycle. -/
theorem twistedCoboundary_pushCochain (hb : IsCocycleCover a (coverProj hp) b) {K : Set E}
    (hK : IsCompact K) {φ : singularCochain E ℚ 2} (hφK : IsVanishingOn φ Kᶜ)
    (hφ : singularCoboundary ℚ E ℚ 2 φ = 0) :
    twistedCoboundary a (pushCochain hp K b φ) = 0 := by
  funext σ
  let Φ : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌ → ℂ[T;T⁻¹] := fun τ =>
    (φ τ : ℂ) • monomial (-b (toMap τ (stdSimplex.vertex 0)))
  have h : ∀ i : Fin 4, pushCochain hp K b φ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
      ∑ᶠ σ' ∈ liftsMeeting hp K σ, Φ ((TopCat.toSSet.obj (TopCat.of E)).δ i σ') := fun i =>
    (finsum_liftsMeeting_map hp (SimplexCategory.δ i) Φ
      (fun ρ hρ => by simp [Φ, hφK ρ hρ]) σ fun _ => mem_univ _).symm
  simp only [twistedCoboundary, h,
    finsum_mem_eq_finite_toFinset_sum _ (finite_liftsMeeting hp hK σ), Finset.mul_sum,
    Finset.smul_sum, Pi.zero_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun σ' hσ' => ?_
  have hσ := ((Set.Finite.mem_toFinset _).1 hσ').1
  have hd := congrFun hφ σ'
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_four] at hd
  have hv : ∀ i : Fin 3, toMap ((TopCat.toSSet.obj (TopCat.of E)).δ i.succ σ')
      (stdSimplex.vertex 0) = toMap σ' (stdSimplex.vertex 0) := fun i => by
    rw [δ_eq_reindex, toMap_reindex_vertex, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i)]
  have h1 : monomial (a ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 3).op σ)) *
        monomial (-b (toMap ((TopCat.toSSet.obj (TopCat.of E)).δ 0 σ') (stdSimplex.vertex 0))) =
      monomial (-b (toMap σ' (stdSimplex.vertex 0))) := by
    rw [δ_eq_reindex, toMap_reindex_vertex, ← value_vertex hp hb 0 ((0 : Fin 4).succAbove 0), hσ,
      ← monomial_add, map_eq_reindex]
    congr 1
    have e : ((frontFace 1 3).toOrderHom : Fin 2 → Fin 4) = ![0, (0 : Fin 4).succAbove 0] := by
      funext i; fin_cases i <;> rfl
    rw [e]
    abel
  simp only [Φ, hv, mul_smul_comm, h1]
  refine (congrArg _ (Fin.sum_univ_three _)).trans ?_
  have hd' : (φ ((TopCat.toSSet.obj (TopCat.of E)).δ 0 σ') : ℂ) -
      φ ((TopCat.toSSet.obj (TopCat.of E)).δ (Fin.succ 0) σ') +
      φ ((TopCat.toSSet.obj (TopCat.of E)).δ (Fin.succ 1) σ') -
      φ ((TopCat.toSSet.obj (TopCat.of E)).δ (Fin.succ 2) σ') = 0 := by
    simp only [Pi.zero_apply] at hd
    norm_num at hd
    simp only [show (Fin.succ 0 : Fin 4) = 1 from rfl, show (Fin.succ 1 : Fin 4) = 2 from rfl,
      show (Fin.succ 2 : Fin 4) = 3 from rfl]
    exact_mod_cast (by linear_combination hd :
      φ ((TopCat.toSSet.obj (TopCat.of E)).δ 0 σ') -
        φ ((TopCat.toSSet.obj (TopCat.of E)).δ 1 σ') +
        φ ((TopCat.toSSet.obj (TopCat.of E)).δ 2 σ') -
        φ ((TopCat.toSSet.obj (TopCat.of E)).δ 3 σ') = 0)
  have h2 := congrArg (fun c : ℂ => c • monomial (-b (toMap σ' (stdSimplex.vertex 0)))) hd'
  simp only [add_smul, sub_smul, zero_smul] at h2
  rw [← h2]
  simp [pow_succ, sub_eq_add_neg]
  abel

/-- The cap of the push down is the image of the cap upstairs. -/
theorem twistedCap_pushCochain (hb : IsCocycleCover a (coverProj hp) b) {K : Set E}
    (hK : IsCompact K) {φ : singularCochain E ℚ 2} (hφK : IsVanishingOn φ Kᶜ)
    (z : singularChain X 4) :
    twistedCap a z (pushCochain hp K b φ) =
      Finsupp.linearCombination ℤ (fun τ =>
        (φ ((TopCat.toSSet.obj (TopCat.of E)).map (backFace 2 4).op τ) : ℂ) •
          coverMap (coverProj hp) b 2
            (Finsupp.single ((TopCat.toSSet.obj (TopCat.of E)).map (frontFace 2 4).op τ) 1))
        (liftChain hp K z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp [twistedCap]
  | add f g hf hg =>
    simp only [twistedCap, map_add] at hf hg ⊢
    rw [hf, hg]
  | single σ j =>
    rw [← Finsupp.smul_single_one σ j, map_zsmul (liftChain hp K), map_zsmul, twistedCap,
      map_zsmul, Finsupp.linearCombination_single, one_smul, liftChain,
      Finsupp.linearCombination_single, one_smul]
    congr 1
    have hF := finite_liftsMeeting hp hK σ
    rw [show pushCochain hp K b φ ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 2 4).op σ) =
        ∑ σ' ∈ hF.toFinset, (φ ((TopCat.toSSet.obj (TopCat.of E)).map (backFace 2 4).op σ') : ℂ) •
          monomial (-b (toMap ((TopCat.toSSet.obj (TopCat.of E)).map (backFace 2 4).op σ')
            (stdSimplex.vertex 0))) by
      rw [← finsum_mem_eq_finite_toFinset_sum _ hF]
      exact (finsum_liftsMeeting_map hp (backFace 2 4)
        (fun τ => (φ τ : ℂ) • monomial (-b (toMap τ (stdSimplex.vertex 0))))
        (fun ρ hρ => by simp [hφK ρ hρ]) σ fun _ => mem_univ _).symm,
      finsum_mem_eq_finite_toFinset_sum _ hF, map_sum, Finset.mul_sum]
    rw [show conjugate (∑ σ' ∈ hF.toFinset, _) = _ from
      map_sum ((LaurentPolynomial.invert (R := ℂ)).toRingHom.comp
        (AddMonoidAlgebra.mapRingHom ℤ (starRingEnd ℂ))) _ _, Finsupp.single_finsetSum]
    refine Finset.sum_congr rfl fun σ' hσ' => ?_
    have hσ := ((Set.Finite.mem_toFinset _).1 hσ').1
    rw [Finsupp.linearCombination_single, one_smul, coverMap, pushTwisted_single, one_smul,
      Finsupp.smul_single]
    congr 1
    · rw [← hσ]
      exact (NatTrans.naturality_apply (TopCat.toSSet.map (TopCat.ofHom (coverProj hp)))
        (frontFace 2 4).op σ').symm
    · change conjugate (monomial _ * ((φ _ : ℂ) • monomial _)) = _
      rw [LaurentPolynomial.smul_eq_C_mul, conjugate_mul, conjugate_mul, conjugate_monomial,
        conjugate_monomial, conjugate_C, map_ratCast, neg_neg, mul_left_comm,
        ← monomial_add, ← LaurentPolynomial.smul_eq_C_mul]
      congr 2
      simp only [δ_eq_reindex, map_eq_reindex, reindex_reindex, toMap_reindex_vertex]
      rw [← value_vertex hp hb ((frontFace 2 4).toOrderHom 0) ((backFace 2 4).toOrderHom 0), hσ,
        show ((frontFace 2 4).toOrderHom : Fin 3 → Fin 5) ∘ (1 : Fin 3).succAbove =
          ![(frontFace 2 4).toOrderHom 0, (backFace 2 4).toOrderHom 0] by
          funext i; fin_cases i <;> rfl]
      abel

variable {O : singularChain X 4 → X → Prop}

/-- A cocycle with compact support upstairs gives one downstairs, with the cap of its lift. -/
theorem exists_compactCocycle_cap_eq (hO : IsOrientation O)
    (hb : IsCocycleCover a (coverProj hp) b) {φ : singularCochain E ℚ 2}
    (hφ : φ ∈ compactSupportCocycles (univ : Set E) 2) :
    ∃ (x : CompactCocycle O a) (K : Set E), IsCompact K ∧ IsVanishingOn φ Kᶜ ∧
      x.carrier = coverProj hp '' K ∧
      twistedCap a x.chain x.toCochain = Finsupp.linearCombination ℤ (fun τ =>
        (φ ((TopCat.toSSet.obj (TopCat.of E)).map (backFace 2 4).op τ) : ℂ) •
          coverMap (coverProj hp) b 2
            (Finsupp.single ((TopCat.toSSet.obj (TopCat.of E)).map (frontFace 2 4).op τ) 1))
        (liftChain hp K x.chain) := by
  obtain ⟨⟨K, hK, -, hφK⟩, hδ⟩ := hφ
  have hKc : IsCompact (coverProj hp '' K) := hK.image (coverProj hp).continuous
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO hKc
  exact ⟨⟨_, _, z, hKc, pushCochain_mem_relativeCochains hp K φ,
    twistedCoboundary_pushCochain hp hb hK hφK hδ, hz⟩, K, hK, hφK, rfl,
    twistedCap_pushCochain hp hb hK hφK z⟩

/-- **The caps of twisted cocycles with compact support span twisted homology.** -/
theorem span_capClass_eq_top [NeZero m] (hO : IsOrientation O)
    (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1) (hb : IsCocycleCover a (coverProj hp) b) :
    Submodule.span ℂ[T;T⁻¹] (range fun x : CompactCocycle O a => x.capClass ha) = ⊤ := by
  classical
  have := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
  set N := Submodule.span ℂ[T;T⁻¹] (range fun x : CompactCocycle O a => x.capClass ha)
  have : T2Space E := IsCoveringMap.t2Space
    (p := p) hp.isCoveringMap
  have hOE : IsOrientation (pullbackOrientation (coverProj hp) O) :=
    hO.pullback (isLocalHomeomorph_coverProj hp isOpen_univ)
  obtain ⟨e, he⟩ := LinearMap.exists_comp_subtype_eq_of_free (twistedBoundary (multiplier a) 2)
    (N.mkQ.comp (Submodule.mkQ _))
  have he' : ∀ c (hc : c ∈ LinearMap.ker (twistedBoundary (multiplier a) 2)),
      e c = Submodule.Quotient.mk (Submodule.Subquotient.mk hc : TwistedHomology a) :=
    fun c hc => LinearMap.congr_fun he ⟨c, hc⟩
  -- the images of the cycles lie in the span
  have key : ∀ y, singularChainBoundary E 2 y = 0 → e (coverMap (coverProj hp) b 2 y) = 0 :=
    fun y hy => by
      refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ?_
      let v : singularCochain E ℚ 2 := fun τ =>
        f (e (coverMap (coverProj hp) b 2 (Finsupp.single τ 1)))
      have hval : ∀ w : singularChain E 2, Finsupp.linearCombination ℤ v w =
          f (e (coverMap (coverProj hp) b 2 w)) := fun w => by
        induction w using Finsupp.induction_linear with
        | zero => simp
        | add g g' hg hg' => simp only [map_add, hg, hg']
        | single τ j =>
          rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one τ j]
          simp only [map_zsmul, v]
      have hv : singularCoboundary ℚ E ℚ 2 v = 0 := funext fun τ => by
        rw [show singularCoboundary ℚ E ℚ 2 v τ =
            Finsupp.linearCombination ℤ (singularCoboundary ℚ E ℚ 2 v) (Finsupp.single τ 1) by
            rw [Finsupp.linearCombination_single, one_smul],
          linearCombination_singularCoboundary_eq, hval,
          ← twistedBoundary_coverMap hb 3]
        have hc := twistedBoundary_two_three ha
          (coverMap (coverProj hp) b 3 (Finsupp.single τ 1))
        rw [he' _ hc, show (Submodule.Subquotient.mk hc : TwistedHomology a) = 0 from
          (Submodule.Subquotient.mk_eq_zero_iff _).2 ⟨_, rfl⟩]
        simp
      have hvc : v ∈ cocyclesOn (univ : Set E) 2 := by
        rw [cocyclesOn_univ]
        exact hv
      have hvb := (Oriented.isPoincareDualityOn_univ hOE (by norm_num)).mem_coboundariesOn hvc
        fun q hq φ hφ => by
        obtain rfl : q = 2 := by omega
        obtain ⟨x, K, hK, hφK, hxK, hcap⟩ := exists_compactCocycle_cap_eq hp hO hb hφ
        rw [Oriented.cupPairing_eq hOE isOpen_univ hq hvc hφ.2 hK (subset_univ _) hφK
          ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
          (isOrientedFundamentalChain_liftChain hp hO isOpen_univ hK
            ((mem_singularChainsIn_iff x.chain).2 fun _ _ _ => mem_univ _)
            (hxK ▸ x.isFundamental))]
        have h0 : e (twistedCap a x.chain x.toCochain) = 0 := by
          rw [he' _ (x.twistedBoundary_cap ha), Submodule.Quotient.mk_eq_zero]
          exact Submodule.subset_span ⟨x, rfl⟩
        rw [hcap] at h0
        refine Eq.trans ?_ ((congrArg f h0).trans f.map_zero)
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zsmul]
        refine Finset.sum_congr rfl fun τ _ => ?_
        congr 1
        rw [Rat.cast_smul_eq_qsmul, LinearMap.map_smul_of_tower e, map_smul, smul_eq_mul,
          cochainCupAux_apply, LinearMap.mul_apply', mul_comm]
      rw [coboundariesOn_univ] at hvb
      obtain ⟨η, hη⟩ : v ∈ LinearMap.range (singularCoboundary ℚ E ℚ 1) := hvb
      rw [← hval, ← hη, linearCombination_singularCoboundary_eq, hy, map_zero]
  refine top_le_iff.1 fun c _ => ?_
  obtain ⟨c, hc, rfl⟩ := Submodule.Subquotient.exists_mk c
  rw [← Submodule.Quotient.mk_eq_zero, ← he' c hc]
  exact (Submodule.span_le (p := LinearMap.ker e)).2
    (by rintro _ ⟨y, hy, rfl⟩; exact key y hy) (mem_span_image_cycles hb hc)

end FarTopology.CG.Anchor
