/-
Orderings of families of unordered tuples of distinct points.
-/
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Orderings of unordered tuples depending on a parameter

Over the tuples of distinct points of a Hausdorff space the quotient map from the product is a
covering map.  So a continuous family of such tuples over a simply connected, locally path
connected space has a continuous ordering, two orderings over a connected space differ by one
permutation, and where the family extends continuously over a further point to a tuple that may
have coincident points, each entry of an ordering has a limit there.

## Main results

* `SymmetricProductSpace.isCoveringMapOn_mk`: the covering.
* `SymmetricProductSpace.exists_continuousOn_ordering`: orderings on convex sets.
* `SymmetricProductSpace.exists_perm_of_ordering`: uniqueness up to a permutation.
* `SymmetricProductSpace.exists_tendsto_ordering`: the limits of the entries.
-/

open Topology Set Filter

namespace SymmetricProductSpace

universe u

variable {S : Type u} [TopologicalSpace S] {d : ℕ}

/-- The quotient map from the product is closed. -/
theorem isClosedMap_mk : IsClosedMap (mk : (Fin d → S) → SymmetricProductSpace S d) := fun C hC => by
  rw [← isQuotientMap_mk.isClosed_preimage, preimage_image_mk]
  exact isClosed_iUnion_of_finite fun σ => hC.preimage (continuous_pi fun i => continuous_apply (σ i))

variable [T2Space S]

/-- Over the tuples of distinct points the quotient map is a covering map. -/
theorem isCoveringMapOn_mk :
    IsCoveringMapOn (mk : (Fin d → S) → SymmetricProductSpace S d) {s | (points s).Nodup} := by
  refine isClosedMap_mk.isCoveringMapOn_of_isLocalHomeomorphOn (fun s hs => ?_)
    (IsLocalHomeomorphOn.mk _ _ fun p hp => ?_)
  · obtain ⟨p, rfl⟩ := mk_surjective s
    refine (finite_range fun σ : Equiv.Perm (Fin d) => p ∘ σ).subset fun q hq => ?_
    obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff p q).1 (Eq.symm hq)
    exact ⟨σ, hσ.symm⟩
  · obtain ⟨U, hU, hpU, hinj⟩ := exists_isOpen_injOn_mk (nodup_points_mk.1 hp)
    have : Nonempty (Fin d → S) := ⟨p⟩
    exact ⟨OpenPartialHomeomorph.ofContinuousOpen (hinj.toPartialEquiv mk U)
      mk.continuous.continuousOn isOpenMap_mk hU, hpU, fun _ _ => rfl⟩

/-- A continuous family of tuples of distinct points over a convex set has a continuous ordering,
with any given ordering at one point. -/
theorem exists_continuousOn_ordering {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Set V} (hA : Convex ℝ A) {F : V → SymmetricProductSpace S d} (hF : ContinuousOn F A)
    (hn : ∀ a ∈ A, (points (F a)).Nodup) {a₀ : V} (ha₀ : a₀ ∈ A) {p₀ : Fin d → S}
    (hp₀ : mk p₀ = F a₀) :
    ∃ T : V → Fin d → S, ContinuousOn T A ∧ T a₀ = p₀ ∧ ∀ a ∈ A, mk (T a) = F a := by
  classical
  have : ContractibleSpace A := hA.contractibleSpace ⟨a₀, ha₀⟩
  have : LocallyPathConnectedSpace A := hA.locallyPathConnectedSpace
  have : SimplyConnectedSpace A := SimplyConnectedSpace.ofContractible _
  obtain ⟨T, ⟨h0, hT⟩, -⟩ := isCoveringMapOn_mk.existsUnique_continuousMap_lifts
    ⟨fun a : A => F a, hF.domRestrict⟩ (a₀ := ⟨a₀, ha₀⟩) (e₀ := p₀) hp₀ fun a => hn a a.2
  refine ⟨fun v => if h : v ∈ A then T ⟨v, h⟩ else p₀, ?_, by simp [ha₀, h0], fun a ha => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert T.continuous using 1
    funext a
    simp [Set.domRestrict]
  · simp only [dif_pos ha]
    exact congrFun hT ⟨a, ha⟩

/-- Two continuous orderings of one family of tuples of distinct points over a preconnected set
differ by one permutation of the entries. -/
theorem exists_perm_of_ordering {A : Type*} [TopologicalSpace A] {s : Set A}
    (hs : IsPreconnected s) {T T' : A → Fin d → S} (hT : ContinuousOn T s)
    (hT' : ContinuousOn T' s) (hn : ∀ a ∈ s, Function.Injective (T a))
    (h : ∀ a ∈ s, mk (T' a) = mk (T a)) :
    ∃ σ : Equiv.Perm (Fin d), ∀ a ∈ s, T' a = T a ∘ σ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact ⟨1, fun a ha => ha.elim⟩
  obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 (h a₀ ha₀).symm
  refine ⟨σ, fun a ha => funext fun i => ?_⟩
  -- the index in `T` of the `i`th entry of `T'` is locally constant
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  choose τ hτ using fun b : s => (mk_eq_mk_iff _ _).1 (h b b.2).symm
  have hc : IsLocallyConstant fun b : s => τ b i := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro b
    have h1 : ∀ j, j ≠ τ b i → ∀ᶠ c : s in 𝓝 b, T' c i ≠ T c j := fun j hj => by
      refine (isClosed_eq ((continuous_apply i).comp hT'.domRestrict)
        ((continuous_apply j).comp hT.domRestrict)).isOpen_compl.mem_nhds ?_
      show T' b i ≠ T b j
      rw [hτ b]
      exact fun e => hj (hn b b.2 e).symm
    filter_upwards [(eventually_all (ι := {j // j ≠ τ b i})).2 fun j => h1 j j.2] with c hc
    by_contra hne
    exact hc ⟨τ c i, hne⟩ (congrFun (hτ c) i)
  have := hc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨a₀, ha₀⟩
  rw [congrFun (hτ ⟨a, ha⟩) i]
  show T a (τ _ i) = T a (σ i)
  rw [this]
  congr 1
  refine hn a₀ ha₀ ?_
  exact (congrFun (hτ ⟨a₀, ha₀⟩) i).symm.trans (congrFun hσ i)

/-- Where a family of tuples has a limit through a filter with arbitrarily small connected sets,
so does each entry of an ordering, and the limits form the limit tuple. -/
theorem exists_tendsto_ordering {A : Type*} [TopologicalSpace A] {l : Filter A} [l.NeBot]
    {s : Set A} (hl : s ∈ l) (hconn : ∀ t ∈ l, ∃ t' ∈ l, t' ⊆ t ∧ IsPreconnected t')
    {T : A → Fin d → S} (hT : ContinuousOn T s) {x : SymmetricProductSpace S d}
    (hx : Tendsto (fun a => mk (T a)) l (𝓝 x)) :
    ∃ p : Fin d → S, mk p = x ∧ ∀ i, Tendsto (fun a => T a i) l (𝓝 (p i)) := by
  classical
  obtain ⟨p₀, hp₀⟩ := mk_surjective x
  obtain ⟨W, hW, hdisj⟩ := (finite_range p₀).t2_separation
  -- in every family of open sets around the points each entry settles in one of them
  have key : ∀ O : S → Set S, (∀ b ∈ range p₀, IsOpen (O b) ∧ b ∈ O b) →
      ∃ t ∈ l, t ⊆ s ∧ ∀ i, ∃ b ∈ range p₀, ∀ a ∈ t, T a i ∈ O b ∩ W b := fun O hO => by
    let U : Set S := ⋃ b ∈ range p₀, O b ∩ W b
    have hU : IsOpen U := isOpen_biUnion fun b hb => (hO b hb).1.inter (hW b).2
    have hev : ∀ᶠ a in l, ∀ i, T a i ∈ U := by
      refine (hx.eventually ((isOpen_setOf_forall_mem hU).mem_nhds fun z hz => ?_)).mono
        fun a ha i => ha _ (mem_points_mk.2 ⟨i, rfl⟩)
      rw [← hp₀, mem_points_mk] at hz
      obtain ⟨j, rfl⟩ := hz
      exact mem_biUnion (mem_range_self j) ⟨(hO _ (mem_range_self j)).2, (hW _).1⟩
    obtain ⟨t, ht, hts, htc⟩ := hconn _ (inter_mem hl hev)
    refine ⟨t, ht, hts.trans inter_subset_left, fun i => ?_⟩
    obtain ⟨a₀, ha₀⟩ := Filter.nonempty_of_mem ht
    obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 ((hts ha₀).2 i)
    refine ⟨b, hb, fun a ha => ?_⟩
    by_contra hnot
    have himg : IsPreconnected ((fun a => T a i) '' t) :=
      htc.image _ ((continuous_apply i).comp_continuousOn (hT.mono (hts.trans inter_subset_left)))
    let U' : Set S := ⋃ c ∈ range p₀ \ {b}, O c ∩ W c
    have hdis : Disjoint (O b ∩ W b) U' := disjoint_iUnion₂_right.2 fun c hc =>
      (hdisj hb hc.1 fun e => hc.2 e.symm).mono inter_subset_right inter_subset_right
    have hcov : (fun a => T a i) '' t ⊆ (O b ∩ W b) ∪ U' := by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨c, hc, hac⟩ := mem_iUnion₂.1 ((hts ha).2 i)
      rcases eq_or_ne c b with rfl | hne
      · exact .inl hac
      · exact .inr (mem_biUnion ⟨hc, hne⟩ hac)
    exact hnot (himg.subset_left_of_subset_union ((hO b hb).1.inter (hW b).2)
      (isOpen_biUnion fun c hc => (hO c hc.1).1.inter (hW c).2) hdis hcov
      ⟨_, ⟨a₀, ha₀, rfl⟩, hab⟩ ⟨a, ha, rfl⟩)
  obtain ⟨t₁, ht₁, -, h₁⟩ := key (fun _ => univ) fun _ _ => ⟨isOpen_univ, mem_univ _⟩
  choose p hp hpt using h₁
  have hlim : ∀ i, Tendsto (fun a => T a i) l (𝓝 (p i)) := fun i => by
    refine (nhds_basis_opens (p i)).tendsto_right_iff.2 fun O' ⟨hmem, hO'⟩ => ?_
    obtain ⟨t, ht, -, h⟩ := key (fun c => if c = p i then O' else univ) fun c _ => by
      split_ifs with h
      · exact ⟨hO', h ▸ hmem⟩
      · exact ⟨isOpen_univ, mem_univ _⟩
    obtain ⟨b, hb, hbt⟩ := h i
    obtain ⟨a, ha, ha'⟩ := Filter.nonempty_of_mem (inter_mem ht ht₁)
    have hbp : b = p i := by
      by_contra hne
      exact disjoint_left.1 (hdisj hb (hp i) hne) (hbt a ha).2 (hpt i a ha').2
    subst hbp
    filter_upwards [ht] with a ha
    simpa using (hbt a ha).1
  refine ⟨p, tendsto_nhds_unique ?_ hx, hlim⟩
  exact (mk.continuous.tendsto _).comp (tendsto_pi_nhds.2 hlim)

end SymmetricProductSpace
