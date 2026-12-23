/-
Spheres bound balls in quotients by covering actions of discrete groups.
-/
import Canon.Lemmas.Manifold3.MappingTorusFibre
import Canon.Manifold3.Irreducible
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Covering.Quotient

/-!
# Quotient coverings and irreducibility

Let `p : E → M` be the quotient map of a connected noncompact Hausdorff space by the covering
action of a group `G`, with `M` Hausdorff.  If every bicollared 2-sphere of `E` bounds a ball,
then so does every bicollared 2-sphere of `M`.

The bicollar lifts, and the lifted sphere bounds a ball.  The translates of its interior by the
elements other than the identity are disjoint from it: the boundary spheres are disjoint, and an
element that maps a relatively compact set into itself has finite order, because only finitely
many elements move a compact set so that it meets itself; hence it would map the boundary sphere
onto itself.

## Main results

* `Manifold3.finite_setOf_image_inter_nonempty`: a covering action with Hausdorff quotient is
  properly discontinuous.
* `Manifold3.isOfFinOrder_of_image_subset`: an element mapping a relatively compact nonempty set
  into itself has finite order.
* `Manifold3.IsIrreducible.of_isQuotientCoveringMap`: irreducibility descends.
-/

open Topology Metric Set Pointwise

namespace Manifold3

variable {E M G : Type*} [TopologicalSpace E] [TopologicalSpace M] [Group G] [MulAction G E]
  {p : E → M}

/-- A covering action with Hausdorff quotient is properly discontinuous: only finitely many
elements move a compact set so that it meets itself. -/
theorem finite_setOf_image_inter_nonempty [T2Space M] (hp : IsQuotientCoveringMap p G)
    {K : Set E} (hK : IsCompact K) : {q : G | ((q • ·) '' K ∩ K).Nonempty}.Finite := by
  have hc : Continuous p := hp.toIsQuotientMap.continuous
  have hloc : ∀ ab : E × E, ∃ U : Set (E × E), IsOpen U ∧ ab ∈ U ∧
      {q : G | ∃ c ∈ U, q • c.1 = c.2}.Subsingleton := by
    rintro ⟨a, b⟩
    by_cases hab : p a = p b
    · obtain ⟨q, hq⟩ := hp.apply_eq_iff_mem_orbit.1 hab.symm
      have hq' : q • a = b := hq
      obtain ⟨U, hU, hdisj⟩ := hp.disjoint b
      obtain ⟨V, hVU, hVo, hbV⟩ := mem_nhds_iff.1 hU
      have := hp.toContinuousConstSMul
      refine ⟨((q • ·) ⁻¹' V) ×ˢ V,
        (hVo.preimage (continuous_const_smul q)).prod hVo,
        ⟨show q • a ∈ V by rw [hq']; exact hbV, hbV⟩, ?_⟩
      have key : ∀ r : G, (∃ c ∈ ((q • ·) ⁻¹' V) ×ˢ V, r • c.1 = c.2) → r = q := by
        rintro r ⟨c, ⟨hc1, hc2⟩, hrc⟩
        have h : r * q⁻¹ = 1 := hdisj _ ⟨c.2, ⟨q • c.1, hVU hc1, by
          simp only [← mul_smul, inv_mul_cancel_right, hrc]⟩, hVU hc2⟩
        exact mul_inv_eq_one.1 h
      intro r hr r' hr'
      rw [key r hr, key r' hr']
    · obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
      refine ⟨(p ⁻¹' U) ×ˢ (p ⁻¹' V), (hU.preimage hc).prod (hV.preimage hc), ⟨haU, hbV⟩, ?_⟩
      rintro r ⟨c, ⟨hc1, hc2⟩, hrc⟩
      exfalso
      refine Set.disjoint_left.1 hUV hc1 ?_
      show p c.1 ∈ V
      rw [← hp.map_smul r, hrc]
      exact hc2
  choose U hUo hmem hsub using hloc
  obtain ⟨t, ht⟩ := (hK.prod hK).elim_finite_subcover U hUo
    fun ab _ => mem_iUnion.2 ⟨ab, hmem ab⟩
  refine ((t.finite_toSet).biUnion fun ab _ => (hsub ab).finite).subset ?_
  rintro q ⟨_, ⟨x, hx, rfl⟩, hqx⟩
  have := ht (show (x, q • x) ∈ K ×ˢ K from ⟨hx, hqx⟩)
  simp only [mem_iUnion] at this
  obtain ⟨ab, hab, hxU⟩ := this
  simp only [mem_iUnion]
  exact ⟨ab, hab, (x, q • x), hxU, rfl⟩

/-- An element of a covering action with Hausdorff quotient that maps a nonempty relatively
compact set into itself has finite order. -/
theorem isOfFinOrder_of_image_subset [T2Space M] (hp : IsQuotientCoveringMap p G) {D K : Set E}
    (hK : IsCompact K) (hDK : D ⊆ K) (hne : D.Nonempty) {q : G} (h : (q • ·) '' D ⊆ D) :
    IsOfFinOrder q := by
  by_contra hq
  obtain ⟨x, hx⟩ := hne
  have hmem : ∀ n : ℕ, q ^ n • x ∈ D := by
    intro n
    induction n with
    | zero => rwa [pow_zero, one_smul]
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact h ⟨_, ih, rfl⟩
  refine Set.infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.2 hq) ?_
  refine (finite_setOf_image_inter_nonempty hp hK).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨_, ⟨x, hDK hx, rfl⟩, hDK (hmem n)⟩

omit [TopologicalSpace E] in
/-- A homeomorphism of finite order that maps a set into itself maps it onto itself. -/
theorem image_smul_eq_of_isOfFinOrder {D : Set E} {q : G} (hq : IsOfFinOrder q)
    (h : (q • ·) '' D ⊆ D) : (q • ·) '' D = D := by
  refine h.antisymm fun x hx => ?_
  obtain ⟨n, hn, hqn⟩ := isOfFinOrder_iff_pow_eq_one.1 hq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have hmem : ∀ j : ℕ, q ^ j • x ∈ D := by
    intro j
    induction j with
    | zero => rwa [pow_zero, one_smul]
    | succ j ih =>
      rw [pow_succ', mul_smul]
      exact h ⟨_, ih, rfl⟩
  refine ⟨q ^ k • x, hmem k, ?_⟩
  show q • q ^ k • x = x
  rw [← mul_smul, ← pow_succ', show k + 1 = 0 + k + 1 by ring, hqn, one_smul]

/-- Irreducibility descends along a quotient covering by a connected noncompact Hausdorff
space. -/
theorem IsIrreducible.of_isQuotientCoveringMap [T2Space E] [PreconnectedSpace E]
    [NoncompactSpace E] [T2Space M] (hp : IsQuotientCoveringMap p G) (hE : IsIrreducible E) :
    IsIrreducible M := by
  intro c hc
  have hsc := simplyConnectedSpace_sphere_prod_real
  have hlpc := locallyPathConnectedSpace_sphere_prod_real
  have := hp.toContinuousConstSMul
  have cov : IsCoveringMap p := hp.isCoveringMap
  let a₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ :=
    (⟨EuclideanSpace.single 0 1, by simp⟩, 0)
  obtain ⟨e₀, he₀⟩ := hp.surjective (c a₀)
  obtain ⟨c', ⟨-, hc'⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts ⟨c, hc.continuous⟩ a₀ e₀ he₀
  have hc'p : ∀ a, p (c' a) = c a := fun a => congrFun hc' a
  have hc'emb : IsOpenEmbedding c' := by
    refine cov.isLocalHomeomorph.isOpenEmbedding_of_comp ?_ c'.continuous
    have : p ∘ c' = c := hc'
    rw [this]
    exact hc
  obtain ⟨f, hf, hfo, hfS⟩ := hE c' hc'emb
  have hfc : Continuous f := hf.continuous
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  set D := f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} with hD
  set S := f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} with hS
  have hne : D.Nonempty := ⟨f ⟨0, by simp⟩, ⟨0, by simp⟩, by simp, rfl⟩
  have hDK : D ⊆ range f := image_subset_range _ _
  have hK : IsCompact (range f) := isCompact_range hfc
  -- a nontrivial element moves the lifted sphere off itself
  have hmove : ∀ q : G, q ≠ 1 → ∀ x ∈ S, q • x ∉ S := by
    intro q hq x hx hx'
    rw [hfS] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hx'
    have hb' : c' (b, 0) = q • c' (a, 0) := hb
    have h2 : c (b, 0) = c (a, 0) := by rw [← hc'p, ← hc'p, hb', hp.map_smul]
    have h3 : b = a := (Prod.ext_iff.1 (hc.injective h2)).1
    subst h3
    obtain ⟨U, hU, hdisj⟩ := hp.disjoint (c' (b, 0))
    exact hq (hdisj q ⟨_, ⟨_, mem_of_mem_nhds hU, rfl⟩, by
      show q • c' (b, 0) ∈ U
      rw [← hb']
      exact mem_of_mem_nhds hU⟩)
  -- a translate of the open ball inside itself is that of the identity
  have hsub : ∀ q : G, q ≠ 1 → ¬ (q • ·) '' D ⊆ D := by
    intro q hq h
    have hqD : (q • ·) '' D = D :=
      image_smul_eq_of_isOfFinOrder (isOfFinOrder_of_image_subset hp hK hDK hne h) h
    have hcl : closure D = range f :=
      (closure_minimal hDK hK.isClosed).antisymm (range_subset_closure_image hfc)
    have hqK : (q • ·) '' range f = range f := by
      rw [← hcl]
      exact ((Homeomorph.smul q).image_closure D).trans (congrArg closure hqD)
    have hx : f ⟨EuclideanSpace.single 0 1, by simp⟩ ∈ S :=
      ⟨_, by show ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1; simp, rfl⟩
    have hr : range f = D ∪ S := range_eq_image_union_image f
    rcases hr ▸ hqK ▸ mem_image_of_mem (q • ·) (mem_range_self
      (f := f) ⟨EuclideanSpace.single 0 1, by simp⟩) with h' | h'
    · obtain ⟨y, hy, hye⟩ := hqD.symm.subset h'
      have hyS : y ∈ S := MulAction.injective q hye ▸ hx
      obtain ⟨u, hu, hu'⟩ := hy
      obtain ⟨v, hv, hv'⟩ := hyS
      exact ne_of_lt hu (hf.injective (hu'.trans hv'.symm) ▸ hv)
    · exact hmove q hq _ hx h'
  have hdisj : ∀ q : G, q ≠ 1 → Disjoint (range f) ((q • ·) '' range f) := by
    intro q hq
    refine disjoint_range_image_of_homeomorph hf hfo (Homeomorph.smul q) ?_ ?_ (hsub q hq) ?_
    · rw [Set.disjoint_left]
      rintro _ hx ⟨y, hy, rfl⟩
      exact hmove q hq y hy hx
    · intro huniv
      refine noncompact_univ E ((hK.union (hK.image (continuous_const_smul q))).of_isClosed_subset
        isClosed_univ ?_)
      rw [← huniv]
      exact union_subset_union hDK (image_mono hDK)
    · intro h
      refine hsub q⁻¹ (inv_ne_one.2 hq) ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := h hx
      have hyx' : q • y = x := hyx
      show q⁻¹ • x ∈ D
      rwa [← hyx', inv_smul_smul]
  have hinj : Function.Injective (p ∘ f) := by
    intro x y hxy
    obtain ⟨q, hq⟩ := hp.apply_eq_iff_mem_orbit.1 (show p (f x) = p (f y) from hxy)
    have hq' : q • f y = f x := hq
    by_cases h1 : q = 1
    · rw [h1, one_smul] at hq'
      exact hf.injective hq'.symm
    · exact absurd ⟨f y, mem_range_self y, hq'⟩
        (Set.disjoint_left.1 (hdisj q h1) (mem_range_self x))
  refine ⟨p ∘ f, (Continuous.isClosedEmbedding
    (hp.toIsQuotientMap.continuous.comp hfc) hinj).isEmbedding, ?_, ?_⟩
  · rw [image_comp]
    exact cov.isLocalHomeomorph.isOpenMap _ hfo
  · rw [image_comp, ← hS, hfS, ← range_comp]
    exact congrArg range (funext fun x => hc'p (x, 0))

end Manifold3
