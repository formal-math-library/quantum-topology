/-
Cocycles of the covering of an end which extend with bounded height.
-/
import Canon.Lemmas.Duality.Oriented.EndPages
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverEnd

/-!
# Extending cocycles from the covering of an end

Let `E` be an infinite cyclic covering of an oriented 4-manifold with an end `β : ℝ × V → X`, with
cycles `l i` and dual cocycles `α i` as in `IsCoverLagrangian`.  A 2-cocycle `b` with compact
support on the covering of `V` which is orthogonal to all primitives of sums of translates of the
`α i` is, far down the end, the restriction of a 2-cocycle of `E` of bounded height which vanishes
on the translates of the `l i`.

Both steps are Poincaré duality for `E`.  The coboundary of the spreading of `b` over the end has
compact support and is orthogonal to the 1-cocycles of `E`.  So the spreading can be changed by a
cochain with compact support to a cocycle `ω`.  If no cocycle with compact support had the values of
`ω` on the translates of the `l i`, a combination of the values would tell them apart; the
same combination of the translates of the `α i` would be a coboundary `dξ`, and `b` would not be
orthogonal to `ξ`.

## Main results

* `MixedLemmas.HalfSolvable.IsCoverLagrangian.exists_extension`.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Opposite Set Simplicial Topology

noncomputable section

namespace MixedLemmas.HalfSolvable

attribute [local instance] LineCover.addAction

/-- A compact set misses the low slices of an end. -/
theorem exists_slice_notMem {V M : Type} [TopologicalSpace V] [TopologicalSpace M]
    {β : C(ℝ × V, M)} (hβ : IsOpenEmbedding β) (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ)))
    {L : Set M} (hL : IsCompact L) : ∃ s < 0, ∀ v, β (s, v) ∉ L := by
  obtain ⟨a, ha⟩ := exists_subset_compl_end hβ hclosed hL
  obtain ⟨s, hs⟩ := exists_lt (min a 0)
  exact ⟨s, hs.trans_le (min_le_right _ _), fun v hv =>
    ha hv ⟨(s, v), ⟨hs.trans_le (min_le_left _ _), mem_univ v⟩, rfl⟩⟩

/-- **Prescribed values.**  There is a cocycle with compact support with given values on the
translates of the `l i`, if the values satisfy the relations between the translates of the dual
cocycles. -/
theorem IsCoverLagrangian.exists_eq {E X : Type} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace X] [T2Space X] [AddAction ℤ E] {p : E → X}
    {hp : IsAddQuotientCoveringMap p ℤ} {θ : C(E, ℝ)} (hθ : IsTurnHeight θ)
    {O : singularChain X 4 → X → Prop} (hO : IsOrientation O) {L : Set X}
    {z : singularChain X 4} (hz : IsOrientedFundamentalChain O L z) {m : ℕ}
    {α : Fin m → singularCochain E ℚ 2} {l : Fin m → singularChain E 2}
    (h : IsCoverLagrangian hp O L α l) {a : Fin m → ℤ →₀ ℚ}
    (ha : ∀ (c : Fin m → ℤ → ℚ) ξ,
      singularCoboundary ℚ E ℚ 1 ξ = ∑ i, translateSum hp (c i) (α i) →
        ∑ i, Finsupp.linearCombination ℚ (c i) (a i) = 0) :
    ∃ τ ∈ compactSupportCocycles univ 2, ∀ i k,
      Finsupp.linearCombination ℤ τ (singularChainPush 2 (deck hp (-k)) (l i)) = a i k := by
  -- the families which occur as values
  let S : Submodule ℚ (Fin m → ℤ →₀ ℚ) :=
    { carrier := {x | ∃ τ ∈ compactSupportCocycles univ 2, ∀ i k,
        Finsupp.linearCombination ℤ τ (singularChainPush 2 (deck hp (-k)) (l i)) = x i k}
      zero_mem' := ⟨0, Submodule.zero_mem _, fun i k => linearCombination_zero_cochain _⟩
      add_mem' := by
        rintro x y ⟨τ, hτ, hx⟩ ⟨τ', hτ', hy⟩
        exact ⟨τ + τ', Submodule.add_mem _ hτ hτ', fun i k => by
          rw [linearCombination_add_cochain, hx, hy]
          rfl⟩
      smul_mem' := by
        rintro r x ⟨τ, hτ, hx⟩
        exact ⟨r • τ, Submodule.smul_mem _ r hτ, fun i k => by
          rw [linearCombination_smul_cochain, hx]
          rfl⟩ }
  by_contra hno
  obtain ⟨e, he, hS⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (p := S) (x := a) hno inferInstance
  obtain ⟨c, hc⟩ := exists_eq_sum_linearCombination (e.restrictScalars ℤ)
  obtain ⟨K, hK, hL, hα⟩ := h.support
  have hb := (hK.image θ.continuous).isBounded
  have hOE := hO.pullback (p := proj hp) hp.isCoveringMap.isLocalHomeomorph
  have hA : ∀ i, translateSum hp (c i) (α i) ∈ cocyclesOn univ 2 := fun i => by
    rw [cocyclesOn_univ]
    exact hθ.singularCoboundary_translateSum_eq_zero hp hb (hα i) (h.cocycle i) (c i)
  have h1 := (Oriented.isPoincareDualityOn_univ hOE four_ne_zero).mem_coboundariesOn
    (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => hA i) fun q hq φ hφ => by
      obtain rfl : q = 2 := by omega
      obtain ⟨K', Z, hK', hKu, hφK, hZ, hZK⟩ :=
        Oriented.exists_isOrientedFundamentalChain_of_mem_compactSupportCochains hOE isOpen_univ
          hφ.1
      have hpair := fun (ψ : singularCochain E ℚ 2) (hψ : ψ ∈ cocyclesOn univ 2) =>
        Oriented.cupPairing_eq hOE isOpen_univ rfl hψ hφ.2 hK' hKu hφK hZ hZK
      obtain ⟨v, hv, -⟩ := hθ.exists_values hp (hK'.image θ.continuous).isBounded hφK
      let x : Fin m → ℤ →₀ ℚ := fun i => (v (l i)).equivMapDomain (Equiv.neg ℤ)
      have hx : ∀ i k, Finsupp.linearCombination ℤ φ
          (singularChainPush 2 (deck hp (-k)) (l i)) = x i k := fun i k => (hv (l i) (-k)).symm
      have h0 : e x = 0 := (Submodule.mem_bot ℚ).1 (hS ▸ Submodule.mem_map_of_mem ⟨φ, hφ, hx⟩)
      rw [hpair _ (Submodule.sum_mem _ fun i _ => hA i), map_sum, LinearMap.sum_apply,
        ← Finsupp.bilinearCombination_apply (S := ℤ) ℤ, map_sum, LinearMap.sum_apply]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((hc x).symm.trans h0)
      rw [Finsupp.bilinearCombination_apply, ← hpair _ (hA i)]
      exact hθ.cupPairing_translateSum hp hz (h.cocycle i) hK (hα i) hL hO (h.dual i) hφ (hx i)
        (c i)
  obtain ⟨ξ, hξ⟩ := mem_coboundariesOn_succ.1 h1
  rw [isVanishingOn_univ_iff, sub_eq_zero] at hξ
  exact he ((hc a).trans (ha c ξ hξ.symm))

section Extension

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] [T2Space X] {β : C(ℝ × V, X)}
  {f : C(X, Circle)} {p : C(V, Circle)} (hf : ∀ s v, f (β (s, v)) = p v)
  {O : singularChain X 4 → X → Prop} (hO : IsOrientation O) (hβ : IsOpenEmbedding β)
  (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ)))
  {L : Set X} (hL : β '' ({0} ×ˢ univ) ⊆ L) {z : singularChain X 4}
  (hz : IsOrientedFundamentalChain O L z) {U : Set X} (hU : Disjoint (β '' (Iic 0 ×ˢ univ)) U)
  {e : singularChain X 3} (he : e ∈ singularChainsIn X U 3) {c₀ : singularChain V 3}
  (hzc : singularChainBoundary X 4 z = singularChainPush 3 (End.slice β (-1)) c₀ + e)

include hO hβ hclosed hL hz hU he hzc in
/-- A cocycle with compact support on the covering of `V` which is orthogonal to the restrictions
of the cocycles of the covering space is the restriction of a cocycle of bounded height. -/
theorem exists_cover_extension [T2Space V] {b : singularCochain (LineCover p) ℚ 2}
    (hb : b ∈ compactSupportCocycles univ 2)
    (hbψ : ∀ ψ, singularCoboundary ℚ (LineCover f) ℚ 1 ψ = 0 →
      Finsupp.linearCombination ℤ (transfer (LineCover.isAddQuotientCoveringMap p)
        (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3
          (singularCochainMap ℚ ℚ 1 (End.slice (LineCover.endMap hf) (-1)) ψ) b)) c₀ = 0) :
    ∃ (Ψ η : singularCochain (LineCover f) ℚ 2) (K : Set (LineCover f)),
      Bornology.IsBounded (LineCover.height f '' K) ∧
      K ⊆ (fun x : LineCover f => x.1.1) ⁻¹' (β '' (Iic 0 ×ˢ univ)) ∧ IsVanishingOn Ψ Kᶜ ∧
      η ∈ compactSupportCochains univ 2 ∧
      singularCoboundary ℚ (LineCover f) ℚ 2 (Ψ - η) = 0 ∧
      ∀ s < 0, singularCochainMap ℚ ℚ 2 (End.slice (LineCover.endMap hf) s) Ψ = b := by
  obtain ⟨⟨K, hK, -, hbK⟩, hbd⟩ := hb
  have hp := LineCover.isAddQuotientCoveringMap f
  have hβ' := LineCover.isOpenEmbedding_endMap hf hβ
  have hclosed' : ∀ a : ℝ, IsClosed (LineCover.endMap hf '' (Iic a ×ˢ univ)) := fun a => by
    rw [LineCover.endMap_image_prod_univ]
    exact (hclosed a).preimage (proj hp).continuous
  obtain ⟨χ, hχd, hχ, hχS⟩ := End.exists_spread hβ' hbd
  set C : Set (LineCover f) := LineCover.endMap hf '' (Iic 0 ×ˢ K) with hC
  have hCcl : IsClosed C := End.isClosed_image_Iic_prod hβ' hclosed' hK.isClosed 0
  have hCe : C ⊆ (fun x : LineCover f => x.1.1) ⁻¹' (β '' (Iic 0 ×ˢ univ)) := by
    rw [← LineCover.endMap_image_prod_univ hf]
    exact image_mono (prod_mono_right (subset_univ K))
  have hχC : IsVanishingOn χ Cᶜ := (hχS K hbK).mono (compl_subset_compl.2 (by
    rintro _ ⟨⟨⟨t, v⟩, ⟨ht, -⟩, rfl⟩, ⟨t', v'⟩, ⟨-, hv'⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hβ'.injective he)
    exact ⟨(t', v'), ⟨le_of_lt (mem_Iio.1 ht), hv'⟩, rfl⟩))
  obtain ⟨Ψ, hΨd, hΨb, hΨC⟩ := exists_isVanishingOn_coboundary_union (R := ℚ) (End.isOpen_band hβ')
    hCcl.isOpen_compl χ hχd (hχC.singularCoboundary ℚ)
  have hΨC' : IsVanishingOn Ψ Cᶜ := by
    have h := hΨC.add hχC
    rwa [sub_add_cancel] at h
  have hΨs : ∀ s < 0, singularCochainMap ℚ ℚ 2 (End.slice (LineCover.endMap hf) s) Ψ = b := by
    intro s hs
    refine End.singularCochainMap_slice_of_spread ?_ hs
    rw [← hχ, ← sub_eq_zero, ← map_sub]
    funext σ
    exact hΨb _ fun t => ⟨_, (SingularSimplex.toMap σ t).2, rfl⟩
  have hCb : Bornology.IsBounded (LineCover.height f '' C) := by
    refine (hK.image (LineCover.height p).continuous).isBounded.subset ?_
    rintro _ ⟨_, ⟨⟨t, v⟩, ⟨-, hv⟩, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩
  -- the coboundary has compact support
  set K₁ : Set (LineCover f) := LineCover.endMap hf '' ({0} ×ˢ K)
  have hK₁ : IsCompact K₁ := (isCompact_singleton.prod hK).image (LineCover.endMap hf).continuous
  have hΨK₁ : IsVanishingOn (singularCoboundary ℚ (LineCover f) ℚ 2 Ψ) K₁ᶜ := by
    refine hΨd.mono fun x hx => or_iff_not_imp_right.2 fun hxC => ?_
    obtain ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩ := not_not.1 hxC
    exact ⟨(t, v), ⟨lt_of_le_of_ne ht fun h => hx ⟨(t, v), ⟨h, hv⟩, rfl⟩, mem_univ v⟩, rfl⟩
  have hL : (fun z : LineCover f => z.1.1) '' K₁ ⊆ L := by
    rintro _ ⟨_, ⟨⟨t, v⟩, ⟨ht, -⟩, rfl⟩, rfl⟩
    exact hL ⟨(t, v.1.1), ⟨ht, mem_univ _⟩, rfl⟩
  have hcob : singularCoboundary ℚ (LineCover f) ℚ 2 Ψ ∈ compactSupportCoboundaries univ 3 := by
    refine Oriented.mem_compactSupportCoboundaries_of_forall_cupPairing (j := 1)
      (hO.pullback (p := proj hp) hp.isCoveringMap.isLocalHomeomorph) four_ne_zero isOpen_univ rfl
      ⟨⟨K₁, hK₁, subset_univ _, hΨK₁⟩, singularCoboundary_sq_apply _ _ _ _ _⟩ fun ψ hψ => ?_
    rw [cocyclesOn_univ] at hψ
    have hψ' : singularCoboundary ℚ (LineCover f) ℚ 1 (-ψ) = 0 := by
      rw [map_neg, LinearMap.mem_ker.1 hψ, neg_zero]
    have hd := singularCoboundary_cochainCupAux (R := ℚ) (LinearMap.mul ℚ ℚ) 1 2 (-ψ) Ψ
    rw [hψ', map_zero, LinearMap.zero_apply, zero_add, pow_one, neg_one_smul,
      ← LinearMap.neg_apply, ← map_neg (cochainCupAux _ _ _ _), neg_neg] at hd
    have hψΨ := IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) 1 3 (-ψ) hΨC'
    rw [cupPairing_eq_transfer hp hO rfl hψ (singularCoboundary_sq_apply _ _ _ _ _) hK₁ hΨK₁ hL hz,
      ← hd, linearCombination_transfer_singularCoboundary hf he hzc hCb hψΨ
        (hψΨ.mono fun x hx hxC => disjoint_left.1 hU (hCe hxC) hx),
      singularCochainMap_cochainCupAux, hΨs _ (by norm_num), hbψ _ hψ']
  obtain ⟨η, hη, hηd⟩ := mem_compactSupportCoboundaries_succ.1 hcob
  exact ⟨Ψ, η, C, hCb, hCe, hΨC', hη, by rw [map_sub, hηd, sub_self], hΨs⟩

end Extension

/-- **Extension with bounded height.**  A cocycle with compact support on the covering of `V` which
is orthogonal to the primitives is, far down the end, the restriction of a cocycle of bounded height
which vanishes on the translates of the `l i`. -/
theorem IsCoverLagrangian.exists_extension {V X Y : Type} [TopologicalSpace V] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space V] [CompactSpace V] [PreconnectedSpace V] [Nonempty V] [T2Space Y]
    {β : C(ℝ × V, X)} {f : C(X, Circle)} {p : C(V, Circle)} (hf : ∀ s v, f (β (s, v)) = p v)
    {j : C(X, Y)} (hj : IsOpenEmbedding j) {O : singularChain Y 4 → Y → Prop} (hO : IsOrientation O)
    (hβ : IsOpenEmbedding β) (hclosed : ∀ a : ℝ, IsClosed (j.comp β '' (Iic a ×ˢ univ)))
    (hcpt : IsCompact (End.band (j.comp β))ᶜ) {O' : singularChain V 3 → V → Prop}
    (hO' : IsOrientation O') {z₀ : singularChain V 3} (hz₀ : IsOrientedFundamentalChain O' univ z₀)
    {m : ℕ} {α : Fin m → singularCochain (LineCover f) ℚ 2}
    {l : Fin m → singularChain (LineCover f) 2}
    (h : IsCoverLagrangian (LineCover.isAddQuotientCoveringMap f) (pullbackOrientation j O)
      (End.band β)ᶜ α l)
    {b : singularCochain (LineCover p) ℚ 2} (hb : b ∈ compactSupportCocycles univ 2)
    (hbξ : ∀ ξ, IsTranslatePrimitive (LineCover.isAddQuotientCoveringMap f) α ξ → ∀ s < 0,
      Finsupp.linearCombination ℤ (transfer (LineCover.isAddQuotientCoveringMap p)
        (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3
          (singularCochainMap ℚ ℚ 1 (End.slice (LineCover.endMap hf) s) ξ) b)) z₀ = 0) :
    ∃ (ω : singularCochain (LineCover f) ℚ 2) (K : Set (LineCover f)) (s : ℝ), s < 0 ∧
      singularCoboundary ℚ (LineCover f) ℚ 2 ω = 0 ∧
      Bornology.IsBounded (LineCover.height f '' K) ∧ IsVanishingOn ω Kᶜ ∧
      (∀ i k, Finsupp.linearCombination ℤ ω (singularChainPush 2
        (deck (LineCover.isAddQuotientCoveringMap f) k) (l i)) = 0) ∧
      singularCochainMap ℚ ℚ 2 (End.slice (LineCover.endMap hf) s) ω = b := by
  have := hj.isEmbedding.t2Space
  have hOX := hO.pullback hj.isLocalHomeomorph
  have hp := LineCover.isAddQuotientCoveringMap f
  have hθ := LineCover.isTurnHeight_height f
  have hβ' := LineCover.isOpenEmbedding_endMap hf hβ
  have hclosedX : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ)) := fun a => by
    rw [← preimage_image_eq (β '' _) hj.injective, ← image_comp]
    exact (hclosed a).preimage j.continuous
  have hclosed' : ∀ a : ℝ, IsClosed (LineCover.endMap hf '' (Iic a ×ˢ univ)) := fun a => by
    rw [LineCover.endMap_image_prod_univ]
    exact (hclosedX a).preimage (proj hp).continuous
  obtain ⟨z, c₀, μ, hz, hc₀, hzc, -, hμz⟩ :=
    exists_core_chain (β := j.comp β) (hj.comp hβ) hO' hO three_ne_zero hclosed hcpt
  have hzc' := hzc.trans (singularChainPush_comp 3 j (End.slice β (-1)) c₀)
  have hbξ' : ∀ ξ, IsTranslatePrimitive hp α ξ → ∀ s < 0,
      Finsupp.linearCombination ℤ (transfer (LineCover.isAddQuotientCoveringMap p)
        (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3
          (singularCochainMap ℚ ℚ 1 (End.slice (LineCover.endMap hf) s) ξ) b)) c₀ = 0 := by
    intro ξ hξ s hs
    obtain ⟨⟨K, hK, -, hbK⟩, hbd⟩ := id hb
    rw [hμz _ ?_ z₀ hz₀, hbξ ξ hξ s hs, mul_zero]
    exact LineCover.singularCoboundary_transfer_cochainCupAux (h.singularCoboundary_slice hf hξ hs)
      hbd (hK.image (LineCover.height p).continuous).isBounded hbK
  -- fundamental chains off the end, which avoid the rest of `Y`
  have key : ∀ C : Set (LineCover f), IsCompact C → ∃ (L U : Set X) (z' : singularChain X 4)
      (e : singularChain X 3), IsOrientedFundamentalChain (pullbackOrientation j O) L z' ∧
        e ∈ singularChainsIn X U 3 ∧
        singularChainBoundary X 4 z' = singularChainPush 3 (End.slice β (-1)) c₀ + e ∧
        β '' ({0} ×ˢ univ) ⊆ L ∧ Disjoint (β '' (Iic 0 ×ˢ univ)) U ∧
        (∀ x ∈ C, x.1.1 ∉ U) ∧ ∀ x ∈ C, x.1.1 ∉ End.band β → x.1.1 ∈ L := by
    intro C hC
    have hCj : IsCompact ((fun x : LineCover f => j x.1.1) '' C) := hC.image (by fun_prop)
    set N := ((fun x : LineCover f => j x.1.1) '' C ∪ j.comp β '' (Iic 0 ×ˢ univ))ᶜ with hN
    have hjN : (range j)ᶜ ⊆ N := compl_subset_compl.2 (union_subset
      (image_subset_iff.2 fun x _ => mem_range_self _)
      (image_subset_iff.2 fun x _ => mem_range_self _))
    obtain ⟨z', e, he, hz', hze⟩ := exists_isOrientedFundamentalChain_diff hj hO
      (hCj.isClosed.union (hclosed 0)).isOpen_compl hjN hz hzc'
    have hband : ∀ x, x ∉ End.band β → j x ∉ End.band (j.comp β) := by
      rintro x hx ⟨y, hy, hyx⟩
      exact hx ⟨y, hy, hj.injective hyx⟩
    refine ⟨_, _, z', e, hz', he, hze, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨⟨t, v⟩, ⟨ht, -⟩, rfl⟩
      refine ⟨hband _ ?_, fun h => h (Or.inr ⟨(t, v), ⟨le_of_eq ht, mem_univ _⟩, rfl⟩)⟩
      rintro ⟨⟨t', v'⟩, ⟨ht', -⟩, h⟩
      exact (mem_Iio.1 ht').ne ((Prod.ext_iff.1 (hβ.injective h)).1.trans ht)
    · refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ h
      exact h (Or.inr ⟨x, hx, rfl⟩)
    · exact fun x hx h => h (Or.inl ⟨x, hx, rfl⟩)
    · exact fun x hx h => ⟨hband _ h, fun h' => h' (Or.inl ⟨x, hx, rfl⟩)⟩
  obtain ⟨L₁, U₁, z₁, e₁, hz₁, he₁, hze₁, hL₁, hU₁, -⟩ := key ∅ isCompact_empty
  obtain ⟨Ψ, η, K, hK, hKβ, hΨK, ⟨L, hL, -, hηL⟩, hd, hΨs⟩ := exists_cover_extension hf hOX hβ
    hclosedX hL₁ hz₁ hU₁ he₁ hze₁ hb fun ψ hψ => hbξ' ψ ⟨0, hψ.trans (Finset.sum_eq_zero fun i _ =>
      funext fun σ => finsum_eq_zero_of_forall_eq_zero fun k => zero_mul _).symm⟩ _ (by norm_num)
  set ω := Ψ - η
  have hKL : Bornology.IsBounded (LineCover.height f '' (K ∪ L)) := by
    rw [image_union]
    exact hK.union (hL.image (LineCover.height f).continuous).isBounded
  have hωK : IsVanishingOn ω (K ∪ L)ᶜ :=
    (hΨK.mono (compl_subset_compl.2 subset_union_left)).sub
      (hηL.mono (compl_subset_compl.2 subset_union_right))
  obtain ⟨τ, ⟨⟨L', hL', -, hτL⟩, hτd⟩, hτ⟩ : ∃ τ ∈ compactSupportCocycles univ 2, ∀ i k,
      Finsupp.linearCombination ℤ τ (singularChainPush 2 (deck hp (-k)) (l i)) =
        Finsupp.linearCombination ℤ ω (singularChainPush 2 (deck hp (-k)) (l i)) := by
    obtain ⟨v, hv, -⟩ := hθ.exists_values hp hKL hωK
    let a : Fin m → ℤ →₀ ℚ := fun i => (v (l i)).equivMapDomain (Equiv.neg ℤ)
    have ha : ∀ i k, Finsupp.linearCombination ℤ ω
        (singularChainPush 2 (deck hp (-k)) (l i)) = a i k := fun i k => (hv (l i) (-k)).symm
    simp only [ha]
    obtain ⟨K₀, hK₀, hK₀L, hα⟩ := h.support
    obtain ⟨L₂, U₂, z₂, e₂, hz₂, he₂, hze₂, -, hU₂, hLU, hL₂⟩ := key (K₀ ∪ L) (hK₀.union hL)
    have h' : IsCoverLagrangian hp (pullbackOrientation j O) L₂ α l :=
      { h with support := ⟨K₀, hK₀, image_subset_iff.2 fun x hx =>
          hL₂ x (Or.inl hx) (hK₀L ⟨x, hx, rfl⟩), hα⟩ }
    refine h'.exists_eq hθ hOX hz₂ fun c ξ hξ => ?_
    have hξω := IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) 1 3 ξ hωK
    have hKU : (fun x : LineCover f => x.1.1) ⁻¹' U₂ ⊆ (K ∪ L)ᶜ := fun x hx =>
      not_or.2 ⟨fun hxK => disjoint_left.1 hU₂ (hKβ hxK) hx, fun hxL => hLU x (Or.inr hxL) hx⟩
    rw [← h'.linearCombination_transfer_slice hf hOX hz₂ he₂ hze₂ hξ hd hKL hωK (hξω.mono hKU) ha]
    obtain ⟨s, hs, hsL⟩ := exists_slice_notMem hβ' hclosed' hL
    have hslice : ∀ s, transfer (LineCover.isAddQuotientCoveringMap p) (singularCochainMap ℚ ℚ 3
        (End.slice (LineCover.endMap hf) s) (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 ξ ω)) =
        singularCochainMap ℚ ℚ 3 (End.slice β s)
          (transfer hp (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 ξ ω)) := fun s =>
      transfer_singularCochainMap hp _ (fun _ => rfl) (fun _ _ => rfl) _
    have hcl : transfer hp (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 ξ ω) ∈
        cocyclesOn (End.band β) 3 := by
      have hd' := singularCoboundary_cochainCupAux (R := ℚ) (LinearMap.mul ℚ ℚ) 1 2 ξ ω
      rw [hd, map_zero, smul_zero, add_zero] at hd'
      have h1 := mem_cocyclesOn.1 (h.mem_cocyclesOn_band hf ⟨c, hξ⟩)
      rw [End.band, LineCover.endMap_image_prod_univ, ← compl_compl (_ ⁻¹' _)] at h1
      have h2 := isVanishingOn_transfer hp
        (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) 2 4 ω h1) (L := (End.band β)ᶜ)
        (image_subset_iff.2 subset_rfl)
      rw [compl_compl] at h2
      rw [mem_cocyclesOn, hθ.singularCoboundary_transfer hp hKL hξω, hd']
      exact h2
    have hη : singularCochainMap ℚ ℚ 2 (End.slice (LineCover.endMap hf) s) η = 0 :=
      funext fun σ => hηL _ fun t => hsL _
    rw [hslice, linearCombination_singularCochainMap_eq,
      linearCombination_push_slice hcl hc₀ (by norm_num) hs,
      ← linearCombination_singularCochainMap_eq (R := ℚ), ← hslice,
      singularCochainMap_cochainCupAux, map_sub, hΨs s hs, hη, sub_zero, hbξ' ξ ⟨c, hξ⟩ s hs]
  obtain ⟨s, hs, hsL⟩ := exists_slice_notMem hβ' hclosed' (hL.union hL')
  refine ⟨ω - τ, K ∪ L ∪ L', s, hs, ?_, ?_, ?_, fun i k => ?_, ?_⟩
  · rw [map_sub, hd, LinearMap.mem_ker.1 hτd, sub_zero]
  · rw [image_union]
    exact hKL.union (hL'.image (LineCover.height f).continuous).isBounded
  · exact (hωK.mono (compl_subset_compl.2 subset_union_left)).sub
      (hτL.mono (compl_subset_compl.2 subset_union_right))
  · rw [linearCombination_sub_cochain, ← neg_neg k, hτ, sub_self]
  · rw [map_sub, map_sub, hΨs s hs, sub_sub]
    refine sub_eq_self.2 (funext fun σ => ?_)
    let σ' := singularSimplexMap 2 (End.slice (LineCover.endMap hf) s) σ
    exact (congrArg₂ (· + ·) (hηL σ' fun t ht => hsL _ (Or.inl ht))
      (hτL σ' fun t ht => hsL _ (Or.inr ht))).trans (add_zero 0)

end MixedLemmas.HalfSolvable
