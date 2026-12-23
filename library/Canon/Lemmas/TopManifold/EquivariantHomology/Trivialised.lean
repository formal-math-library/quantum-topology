/-
Chains of a covering on which the coefficients are trivial, as twisted chains.
-/
import Canon.Lemmas.TopologicalTheories.Rho.ClassCocycles
import Canon.Lemmas.RelativeCohomology.CupCommMixed
import Canon.Lemmas.TopManifold.EquivariantHomology.ClosedDuality

/-!
# Chains of a covering that trivialises the coefficients

Let a system of coefficients on `V` with values in a group `Γ` be trivial on a covering `p : E → V`:
on the edges of `E` it is a quotient `u(x) u(y)⁻¹`.  A simplex of `E` gives a simplex of the
covering of `V` with the group `Γ`, on the sheet `u(x)⁻¹` of its vertex `x`.  This is a map of chain
complexes.

A cocycle of `E` with compact support has a transfer, a twisted cocycle of `V`.  If the cocycle is
dual to a cycle of `E`, then the cap product of a fundamental cycle of `V` with the transfer is the
image of this cycle up to a boundary.  The values of the transfer on the chains of `E` collect the
values of the cocycle on the translates.

## Main definitions

* `TopManifold.EquivariantHomology.coverMap R p u n`: the map of chains.

## Main results

* `TopManifold.EquivariantHomology.coverBoundary_coverMap`: it commutes with the boundary.
* `TopManifold.EquivariantHomology.capProduct_sub_smul_coverMap_mem`: the cap product with the
  transfer of a dual cocycle.
* `TopManifold.EquivariantHomology.linearCombination_coverMap_of_twistedLiftSum`: the values of a
  transfer.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing SingularSimplex CassonGordon
open TopManifold.IsEquivariantL2Signature FarTopology.Rho TopologicalFour
open TopologicalFour.InfiniteRank

noncomputable section

namespace TopManifold.EquivariantHomology

variable {E V : Type} [TopologicalSpace E] [TopologicalSpace V] {Γ : Type} [Group Γ]
  {a : singularCochain V Γ 1} {n : ℕ}

section CoverMap

variable (R : Type) [CommRing R] (p : C(E, V)) (u : E → Γ)

/-- The chains of a covering `p : E → V` on which the coefficients are trivialised by `u`, as chains
of the covering of `V` with the group `Γ`: a simplex lies on the sheet of the inverse of the value
of `u` at its vertex `0`. -/
def coverMap (n : ℕ) : singularChain E n →ₗ[ℤ] CoverChain R V Γ n :=
  Finsupp.linearCombination ℤ fun s => Finsupp.single (singularSimplexMap n p s)
    (MonoidAlgebra.single (u (toMap s (stdSimplex.vertex 0)))⁻¹ 1)

variable {R p u}

/-- The chain of a simplex. -/
theorem coverMap_single (s : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) (m : ℤ) :
    coverMap R p u n (Finsupp.single s m) = m • Finsupp.single (singularSimplexMap n p s)
      (MonoidAlgebra.single (u (toMap s (stdSimplex.vertex 0)))⁻¹ 1) := by
  rw [coverMap, Finsupp.linearCombination_single]

variable (hu : ∀ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌, a (singularSimplexMap 1 p e) =
  u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹)
include hu

/-- The element of an edge of the image of a simplex. -/
theorem edgeValue_singularSimplexMap {i j : Fin (n + 1)} (h : i ≤ j)
    (s : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) : edgeValue a i j h (singularSimplexMap n p s) =
      u (toMap s (stdSimplex.vertex i)) * (u (toMap s (stdSimplex.vertex j)))⁻¹ := by
  rw [edgeValue]
  refine (congrArg a (NatTrans.naturality_apply (TopCat.toSSet.map (TopCat.ofHom p))
    (SimplexCategory.mkOfLe i j h).op s).symm).trans ((hu _).trans ?_)
  rw [toMap_map_op_apply, toMap_map_op_apply, stdSimplex.map_vertex, stdSimplex.map_vertex]
  rfl

/-- **The map of chains commutes with the boundary.** -/
theorem coverBoundary_coverMap (c : singularChain E (n + 1)) :
    coverBoundary R a n (coverMap R p u (n + 1) c) =
      coverMap R p u n (singularChainBoundary E (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | single s m =>
    rw [← Finsupp.smul_single_one s m]
    simp only [map_zsmul]
    congr 1
    rw [singularChainBoundary_single_succ, map_sum, Fin.sum_univ_succ, coverMap_single, one_smul,
      coverBoundary, Finsupp.linearCombination_single, simplexBoundary,
      edgeValue_singularSimplexMap hu, smul_add, Finset.smul_sum]
    simp only [map_zsmul, coverMap_single, one_smul, ← δ_singularSimplexMap, Twisted.toMap_δ_vertex]
    congr 1
    · rw [Finsupp.smul_single, smul_eq_mul, MonoidAlgebra.single_mul_single, one_mul,
        inv_mul_cancel_left]
      simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one, Fin.succ_succAbove_zero]

end CoverMap

/-- **The cap product of a boundary** with a cocycle is a boundary. -/
theorem capProduct_singularChainBoundary_mem (ha : IsGroupCocycle a)
    {φ : singularCochain V (MonoidAlgebra ℂ Γ) 2} (hφ : equivariantCoboundary a φ = 0)
    (w : singularChain V 5) :
    capProduct a (singularChainBoundary V 5 w) φ ∈ LinearMap.range (coverBoundary ℂ a 2) :=
  ⟨capChain a 2 3 5 w φ, by
    have h := coverBoundary_capChain ha (p := 2) (q := 2) w hφ
    rw [neg_one_sq, one_smul] at h
    exact h.symm⟩

section Transfer

variable {G : Type*} [AddGroup G] [AddAction G E] {U : Set V} {p : E → ↥U}
  (hp : IsAddQuotientCoveringMap p G) {u : E → Γ} {K : Set E} [T2Space V]
  (hu : ∀ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌, a (singularSimplexMap 1 (coverProj hp) e) =
    u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹)
include hu

/-- **The cap product with a transfer**, for a simplex that lifts: the sum of the cap products with
its lifts. -/
theorem capProduct_single_of_twistedLiftSum (hK : IsCompact K) {α : singularCochain E ℚ 2}
    (hα : IsVanishingOn α Kᶜ) {Φ : singularCochain V (MonoidAlgebra ℂ Γ) 2}
    (hΦ : ∀ σ, (∀ t, toMap σ t ∈ U) → Φ σ = twistedLiftSum hp u K α σ)
    {σ : (TopCat.toSSet.obj (TopCat.of V)) _⦋4⦌} (hσ : ∀ t, toMap σ t ∈ U) :
    capProduct a (Finsupp.single σ 1) Φ = ∑ s ∈ (finite_liftsMeeting hp hK σ).toFinset,
      α ((TopCat.toSSet.obj (TopCat.of E)).map (frontFace 2 4).op s) • coverMap ℂ (coverProj hp) u 2
        (Finsupp.single ((TopCat.toSSet.obj (TopCat.of E)).map (backFace 2 4).op s) 1) := by
  have hF := finite_liftsMeeting hp hK σ
  rw [capProduct, Finsupp.linearCombination_single, one_smul,
    hΦ _ (AlgebraicTopology.forall_toMap_map_mem _ hσ), twistedLiftSum_map hp _ hα hσ,
    finsum_mem_eq_finite_toFinset_sum _ hF,
    show adjointElement (∑ s ∈ hF.toFinset, _) = _ from map_sum adjointAddHom _ _, Finset.sum_mul,
    Finsupp.single_finsetSum]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain rfl := (hF.mem_toFinset.1 hs).1
  rw [coverMap_single, one_smul, Finsupp.smul_single, edgeValue_singularSimplexMap hu,
    adjointAddHom_apply, adjointElement_single, map_ratCast, MonoidAlgebra.single_mul_single,
    mul_one, toMap_map_op_apply, stdSimplex.map_vertex]
  congr 1
  rw [MonoidAlgebra.smul_single, Rat.smul_def, mul_one]
  exact congrArg (MonoidAlgebra.single · _) (inv_mul_cancel_left _ _)

/-- **The cap product with the transfer of a dual cocycle** is the cycle, up to the factor of the
chain and a boundary. -/
theorem capProduct_sub_smul_coverMap_mem [T2Space E] {O : singularChain ↥U 4 → ↥U → Prop}
    (hO : IsOrientation O) (ha : IsGroupCocycle a) {z : singularChain V 4} {r : ℚ}
    (hz : ∀ L : Set ↥U, IsCompact L → ∀ ω : singularCochain V ℚ 4,
      singularCoboundary ℚ V ℚ 4 ω = 0 → IsVanishingOn ω (Subtype.val '' L)ᶜ →
        ∀ zL, IsOrientedFundamentalChain O L zL → Finsupp.linearCombination ℤ ω z =
          r * Finsupp.linearCombination ℤ
            (singularCochainMap ℚ ℚ 4 ⟨Subtype.val, continuous_subtype_val⟩ ω) zL)
    (hK : IsCompact K) {α : singularCochain E ℚ 2} (hαK : IsVanishingOn α Kᶜ)
    (hα : singularCoboundary ℚ E ℚ 2 α = 0) {c : singularChain E 2}
    (hc : ∀ v : singularCochain E ℚ 2, singularCoboundary ℚ E ℚ 2 v = 0 →
      Finsupp.linearCombination ℤ v c =
        Oriented.cupPairing (pullbackOrientation ⟨p, hp.continuous⟩ O) Set.univ v α)
    {Φ : singularCochain V (MonoidAlgebra ℂ Γ) 2} (hΦ0 : equivariantCoboundary a Φ = 0)
    (hΦK : Φ ∈ vanishingCochains (coverProj hp '' K)ᶜ 2)
    (hΦ : ∀ σ, (∀ t, toMap σ t ∈ U) → Φ σ = twistedLiftSum hp u K α σ) :
    capProduct a z Φ - r • coverMap ℂ (coverProj hp) u 2 c ∈
      LinearMap.range (coverBoundary ℂ a 2) := by
  by_contra hx
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := (LinearMap.range (coverBoundary ℂ a 2)).restrictScalars ℚ) hx inferInstance
  have hf0 : ∀ x ∈ LinearMap.range (coverBoundary ℂ a 2), f x = 0 := fun x hx =>
    (Submodule.mem_bot ℚ).1 (hf ▸ Submodule.mem_map_of_mem hx)
  -- the functional on the chains of the covering space
  let v : singularCochain E ℚ 2 := fun τ => f (coverMap ℂ (coverProj hp) u 2 (Finsupp.single τ 1))
  have hval : ∀ w : singularChain E 2,
      Finsupp.linearCombination ℤ v w = f (coverMap ℂ (coverProj hp) u 2 w) := fun w => by
    induction w using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add g g' hg hg' => simp only [map_add, hg, hg']
    | single τ j =>
      rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one τ j, map_zsmul, map_zsmul]
  have hv : singularCoboundary ℚ E ℚ 2 v = 0 := funext fun τ => by
    rw [show singularCoboundary ℚ E ℚ 2 v τ =
        Finsupp.linearCombination ℤ (singularCoboundary ℚ E ℚ 2 v) (Finsupp.single τ 1) by
        rw [Finsupp.linearCombination_single, one_smul],
      linearCombination_singularCoboundary_eq, hval, ← coverBoundary_coverMap hu]
    exact hf0 _ ⟨_, rfl⟩
  -- the functional on the cap products
  let ω : singularCochain V ℚ 4 := fun σ => f (capProduct a (Finsupp.single σ 1) Φ)
  have hωval : ∀ w : singularChain V 4,
      Finsupp.linearCombination ℤ ω w = f (capProduct a w Φ) := fun w => by
    induction w using Finsupp.induction_linear with
    | zero => simp [capProduct]
    | add g g' hg hg' =>
      simp only [capProduct, map_add] at hg hg' ⊢
      rw [hg, hg']
    | single τ j =>
      rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one τ j, capProduct, map_zsmul,
        map_zsmul]
      rfl
  have hω : singularCoboundary ℚ V ℚ 4 ω = 0 := funext fun τ => by
    rw [show singularCoboundary ℚ V ℚ 4 ω τ =
        Finsupp.linearCombination ℤ (singularCoboundary ℚ V ℚ 4 ω) (Finsupp.single τ 1) by
        rw [Finsupp.linearCombination_single, one_smul],
      linearCombination_singularCoboundary_eq, hωval]
    exact hf0 _ (capProduct_singularChainBoundary_mem ha hΦ0 _)
  have hL : IsCompact (p '' K) := hK.image hp.continuous
  have hωK : IsVanishingOn ω (Subtype.val '' (p '' K))ᶜ := fun σ hσ => by
    have h0 : Φ ((TopCat.toSSet.obj (TopCat.of V)).map (frontFace 2 4).op σ) = 0 :=
      mem_relativeCochains_iff_forall.1 hΦK _ (AlgebraicTopology.forall_toMap_map_mem _ fun t ht =>
        hσ t (by rwa [Set.image_image]))
    simp [ω, capProduct, h0]
  obtain ⟨zL, hzL⟩ := exists_isOrientedFundamentalChain hO hL
  have h1 := hz _ hL ω hω hωK zL hzL
  -- the functional on a lifted chain
  have hp' := MixedLemmas.HalfSolvable.isAddQuotientCoveringMap_univ hp
  have h2 : singularCochainMap ℚ ℚ 4 ⟨Subtype.val, continuous_subtype_val⟩ ω =
      liftSum hp' K (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 α v) := by
    rw [← singularCochainMap_liftSum hp]
    refine funext fun τ => ?_
    have hτ : ∀ t, toMap (singularSimplexMap 4
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, V)) τ) t ∈ U := fun t => (toMap τ t).2
    refine (congrArg f (capProduct_single_of_twistedLiftSum hp hu hK hαK hΦ hτ)).trans ?_
    rw [map_sum]
    refine Eq.trans ?_ (finsum_mem_eq_finite_toFinset_sum _ (finite_liftsMeeting hp hK _)).symm
    exact Finset.sum_congr rfl fun s _ => by
      rw [map_smul, cochainCupAux_apply, LinearMap.mul_apply', smul_eq_mul]
  have hE : IsOrientation (pullbackOrientation ⟨p, hp.continuous⟩ O) :=
    hO.pullback hp.isCoveringMap.isLocalHomeomorph
  have hzK : IsOrientedFundamentalChain (pullbackOrientation ⟨p, hp.continuous⟩ O) K
      (liftChain hp' K zL) :=
    isOrientedFundamentalChain_liftChain hp' hO isOpen_univ hK
      ((mem_singularChainsIn_iff _).2 fun _ _ _ => Set.mem_univ _) hzL
  have h3 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 α v)
      (liftChain hp' K zL) = Finsupp.linearCombination ℤ v c := by
    rw [hc v hv, Oriented.cupPairing_eq hE isOpen_univ rfl (by rw [cocyclesOn_univ]; exact hv) hα hK
      (Set.subset_univ _) hαK ((mem_singularChainsIn_iff _).2 fun _ _ _ => Set.mem_univ _) hzK]
    have hm := cochainCupAux_sub_mem_relativeCoboundaries_right (LinearMap.mul ℚ ℚ) hv
      (T := Kᶜ) (ψ := α) ⟨mem_relativeCochains_iff_isVanishingOn.2 hαK, hα⟩
    rw [show (LinearMap.mul ℚ ℚ).flip = LinearMap.mul ℚ ℚ from
      LinearMap.ext fun x => LinearMap.ext fun y => mul_comm y x, pow_mul, neg_one_sq, one_pow,
      one_smul] at hm
    obtain ⟨θ, hθ, h⟩ := mem_relativeCoboundaries_iff.1 hm
    refine (sub_eq_zero.1 ((linearCombination_sub_cochain _ _ _).symm.trans ?_)).symm
    rw [← h, linearCombination_singularCoboundaryTo]
    exact linearCombination_eq_zero_of_mem_relativeCochains hθ hzK.1
  refine hfx ?_
  rw [map_sub, map_smul, ← hωval, h1, h2, linearCombination_liftSum hp' hK, h3, hval, smul_eq_mul,
    sub_self]

omit hu in
/-- **The values of a transfer** on the chains of the covering space: the sum over the covering
transformations `g` of the values of the cochain on the translates, each with the inverse of the
group element by which `g` changes the trivialisation. -/
theorem linearCombination_coverMap_of_twistedLiftSum (hK : IsCompact K)
    {α : singularCochain E ℚ n} (hα : IsVanishingOn α Kᶜ)
    {Φ : singularCochain V (MonoidAlgebra ℂ Γ) n}
    (hΦ : ∀ σ, (∀ t, toMap σ t ∈ U) → Φ σ = twistedLiftSum hp u K α σ) {h : G → Γ}
    (hh : ∀ g e, (u (g +ᵥ e))⁻¹ * u e = h g) (d : singularChain E n) :
    (Function.support fun g =>
        Finsupp.linearCombination ℤ α (singularChainPush n (translate hp g) d)).Finite ∧
      Finsupp.linearCombination (MonoidAlgebra ℂ Γ) Φ (coverMap ℂ (coverProj hp) u n d) =
        ∑ᶠ g, MonoidAlgebra.single (h g)⁻¹ ((Finsupp.linearCombination ℤ α
          (singularChainPush n (translate hp g) d) : ℚ) : ℂ) := by
  have := hp.isCancelVAdd
  have hfin : ∀ s, (Function.support fun g =>
      α (singularSimplexMap n (translate hp g) s)).Finite := fun s => by
    refine ((finite_liftsMeeting hp hK (singularSimplexMap n (coverProj hp) s)).preimage
      (f := fun g => singularSimplexMap n (translate hp g) s) fun g _ g' _ h => ?_).subset
        fun g hg => ⟨?_, ?_⟩
    · have h' := congrArg (fun τ => toMap τ (stdSimplex.vertex 0)) h
      simp only [toMap_singularSimplexMap] at h'
      exact IsCancelVAdd.right_cancel _ _ _ h'
    · exact ext_toMap fun t => by
        simp only [toMap_singularSimplexMap]
        exact coverProj_vadd hp g _
    · by_contra hc
      exact hg (hα _ fun t ht => hc ⟨t, ht⟩)
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d d' hd hd' =>
    simp only [map_add, Rat.cast_add, MonoidAlgebra.single_add]
    refine ⟨(hd.1.union hd'.1).subset (Function.support_add _ _), ?_⟩
    rw [hd.2, hd'.2, finsum_add_distrib]
    · exact hd.1.subset fun g hg hc => hg (by simp only [hc]; simp)
    · exact hd'.1.subset fun g hg hc => hg (by simp only [hc]; simp)
  | single s m =>
    simp only [singularChainPush_single, Finsupp.linearCombination_single, coverMap_single,
      map_zsmul]
    refine ⟨(hfin s).subset fun g hg => right_ne_zero_of_smul hg, ?_⟩
    have hs : Φ (singularSimplexMap n (coverProj hp) s) = ∑ᶠ g : G,
        MonoidAlgebra.single (u (g +ᵥ toMap s (stdSimplex.vertex 0)))
          ((α (singularSimplexMap n (translate hp g) s) : ℚ) : ℂ) := by
      rw [hΦ (singularSimplexMap n (coverProj hp) s) fun t => (p (toMap s t)).2, twistedLiftSum]
      refine (finsum_liftsMeeting_eq hp rfl fun s' hs' => ?_).trans (finsum_congr fun g => ?_)
      · rw [hα _ hs', Rat.cast_zero, MonoidAlgebra.single_zero]
      · rw [toMap_singularSimplexMap]
        rfl
    rw [hs, smul_finsum' _ ((hfin s).subset fun g hg hc => hg (by simp only [hc]; simp)),
      smul_finsum']
    · refine finsum_congr fun g => ?_
      rw [smul_eq_mul, MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.smul_single, ← hh g
        (toMap s (stdSimplex.vertex 0)), mul_inv_rev, inv_inv, zsmul_eq_mul, zsmul_eq_mul,
        Rat.cast_mul, Rat.cast_intCast]
    · exact (hfin s).subset fun g hg hc => hg (by simp only [hc]; simp)

end Transfer

end TopManifold.EquivariantHomology

end
