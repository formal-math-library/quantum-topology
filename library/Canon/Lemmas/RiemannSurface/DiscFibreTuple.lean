/-
The fibres of a branched cover of the disc, pushed to the symmetric product.
-/
import Canon.Lemmas.RiemannSurface.DiscBranchedCover
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# The tuple of the values over a point of the disc

A branched cover `f` of the closed disc of degree `d` and a map `u` of its source to a space give
a continuous map of the disc to the `d`-fold symmetric product: over a point, the values of `u` at
the preimages, each counted with its local degree.  Over a point with simple preimages alone these
are the values at the preimages, and the points of the tuple are always exactly the values of `u`
on the fibre.

## Main results

* `DiscBranchedCover.IsDiscMap.exists_fibreTuple`: the map and its two descriptions.
-/

open Complex Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscBranchedCover

/-- The values on a finite type are the sum of the single values. -/
theorem map_univ_eq_sum {γ : Type*} [Fintype γ] {α : Type*} (g : γ → α) :
    (Finset.univ : Finset γ).val.map g = ∑ x, {g x} :=
  (Multiset.sum_map_singleton _).symm.trans (congrArg Multiset.sum (Multiset.map_map _ _ _))

/-- The values over a sigma type are the sums of the values over the parts. -/
theorem map_univ_sigma {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)] {α : Type*}
    (g : (Σ i, β i) → α) :
    (Finset.univ : Finset (Σ i, β i)).val.map g =
      ∑ i, (Finset.univ : Finset (β i)).val.map fun j => g ⟨i, j⟩ := by
  simp only [map_univ_eq_sum, Fintype.sum_sigma]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {S : Type*} [TopologicalSpace S] {f : X → ℂ}

namespace IsDiscMap

variable (hf : IsDiscMap f) (hnc : IsNowhereConstant f)
include hf hnc

omit [CompactSpace X] in
/-- A point near which infinitely many values are simple: the number of nearby preimages is its
local degree, a function fixed once and for all. -/
theorem exists_localDegree : ∃ n : X → ℕ, (∀ q, 0 < n q ∧ (IsSimplePoint f q → n q = 1)) ∧
    ∀ q, ∀ N ∈ 𝓝 q, ∃ U ⊆ N, IsOpen U ∧ q ∈ U ∧ (∀ p ∈ U, f p = f q → p = q) ∧
      ∀ᶠ w in 𝓝 (f q), ‖w‖ ≤ 1 → w ≠ f q →
        {p ∈ U | f p = w}.ncard = n q ∧ ∀ p ∈ U, f p = w → IsSimplePoint f p := by
  choose n hn0 hn using fun q => hf.exists_local_fibres hnc q
  refine ⟨n, fun q => ⟨hn0 q, fun hq => hf.exists_local_fibres_simple hq (hn0 q) (hn q)⟩,
    fun q N hN => ?_⟩
  obtain ⟨U, h1, h2, h3, h4, -, h5⟩ := hn q N hN
  exact ⟨U, h1, h2, h3, h4, h5⟩

/-- Around one point of the disc: separated neighbourhoods of its preimages, inside given ones,
containing every nearby fibre. -/
theorem exists_fibre_neighbourhoods {n : X → ℕ}
    (hn : ∀ q, ∀ N ∈ 𝓝 q, ∃ U ⊆ N, IsOpen U ∧ q ∈ U ∧ (∀ p ∈ U, f p = f q → p = q) ∧
      ∀ᶠ w in 𝓝 (f q), ‖w‖ ≤ 1 → w ≠ f q →
        {p ∈ U | f p = w}.ncard = n q ∧ ∀ p ∈ U, f p = w → IsSimplePoint f p)
    (w₀ : ℂ) {N : X → Set X} (hN : ∀ q, f q = w₀ → N q ∈ 𝓝 q) :
    ∃ U : X → Set X, (∀ q, f q = w₀ → U q ⊆ N q ∧ ∀ p, f p = w₀ → q ≠ p → Disjoint (U q) (U p)) ∧
      ∀ᶠ w in 𝓝 w₀, ‖w‖ ≤ 1 → w ≠ w₀ → (∀ p, f p = w → IsSimplePoint f p) ∧
        (∀ q, f q = w₀ → {p ∈ U q | f p = w}.ncard = n q) ∧
        ∀ p, f p = w → ∃ q, f q = w₀ ∧ p ∈ U q := by
  have hfin := hf.finite_fibre hnc w₀
  obtain ⟨O, hO, hdisj⟩ := hfin.t2_separation
  choose! U hUs hUo hqU _ hev using fun q (hq : f q = w₀) =>
    hn q (N q ∩ O q) (inter_mem (hN q hq) ((hO q).2.mem_nhds (hO q).1))
  refine ⟨U, fun q hq => ⟨(hUs q hq).trans inter_subset_left, fun p hp hne =>
    (hdisj hq hp hne).mono (fun r hr => (hUs q hq hr).2) fun r hr => (hUs p hp hr).2⟩, ?_⟩
  have hclosed : IsClosed (f '' (⋃ q ∈ f ⁻¹' {w₀}, U q)ᶜ) :=
    (((isOpen_biUnion fun q hq => hUo q hq).isClosed_compl).isCompact.image hf.continuous).isClosed
  have hnot : w₀ ∉ f '' (⋃ q ∈ f ⁻¹' {w₀}, U q)ᶜ := by
    rintro ⟨q, hq, hqw⟩
    exact hq (mem_biUnion (show q ∈ f ⁻¹' {w₀} from hqw) (hqU q hqw))
  have h2 : ∀ᶠ w in 𝓝 w₀, ∀ q ∈ f ⁻¹' {w₀}, ‖w‖ ≤ 1 → w ≠ w₀ →
      {p ∈ U q | f p = w}.ncard = n q ∧ ∀ p ∈ U q, f p = w → IsSimplePoint f p := by
    refine (eventually_all_finite hfin).2 fun q (hq : f q = w₀) => ?_
    have := hev q hq
    rwa [hq] at this
  filter_upwards [hclosed.isOpen_compl.mem_nhds hnot, h2] with w hw hw' hle hne
  have hin : ∀ p, f p = w → ∃ q, f q = w₀ ∧ p ∈ U q := fun p hp => by
    by_contra hcon
    push Not at hcon
    refine hw ⟨p, fun hp' => ?_, hp⟩
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 hp'
    exact hcon q hq hpq
  exact ⟨fun p hp => let ⟨q, hq, hpq⟩ := hin p hp; (hw' q hq hle hne).2 p hpq hp,
    fun q hq => (hw' q hq hle hne).1, hin⟩

/-- **The tuple over a point.**  For a branched cover of degree `d` of the closed disc and a
continuous map `u` of the source, a continuous map `F` of the disc to the symmetric product whose
points over `w` are the values of `u` on the fibre, each preimage once where all are simple. -/
theorem exists_fibreTuple {d : ℕ}
    (hd : ∀ w : ℂ, ‖w‖ ≤ 1 →
      (∀ q, f q = w → IsSimplePoint f q) → (f ⁻¹' {w}).ncard = d)
    {u : X → S} (hu : Continuous u) :
    ∃ F : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      (∀ w a, a ∈ SymmetricProductSpace.points (F w) ↔ ∃ q, f q = w ∧ u q = a) ∧
      ∀ w : closedBall (0 : ℂ) 1, (∀ q, f q = w → IsSimplePoint f q) →
        SymmetricProductSpace.points (F w) = (hf.finite_fibre hnc w).toFinset.val.map u := by
  classical
  obtain ⟨n, hn1, hn⟩ := hf.exists_localDegree hnc
  set s : ℂ → Finset X := fun w => (hf.finite_fibre hnc w).toFinset
  have hs : ∀ w q, q ∈ s w ↔ f q = w := fun w q => by simp [s]
  have hsum : ∀ w : ℂ, ‖w‖ ≤ 1 → ∑ q ∈ s w, n q = d := by
    intro w₀ hw₀
    obtain ⟨U, hU, hev⟩ := hf.exists_fibre_neighbourhoods hnc hn w₀ (N := fun _ => univ)
      fun _ _ => univ_mem
    obtain ⟨w, hw, hle, hne⟩ := exists_ne_of_eventually hw₀ hev
    obtain ⟨hsimp, hcard, hin⟩ := hw hle hne
    rw [← hd w hle hsimp]
    have hspl : f ⁻¹' {w} = ⋃ q ∈ s w₀, {p ∈ U q | f p = w} := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq, exists_prop, hs]
      exact ⟨fun hp => let ⟨q, hq, hpq⟩ := hin p hp; ⟨q, hq, hpq, hp⟩,
        fun ⟨_, _, _, hp⟩ => hp⟩
    rw [hspl, show (⋃ q ∈ s w₀, {p ∈ U q | f p = w}) =
        ⋃ q : {x // x ∈ s w₀}, {p ∈ U q.1 | f p = w} by simp [iUnion_subtype],
      ncard_iUnion_of_finite (ι := {x // x ∈ s w₀}) (s := fun q => {p ∈ U q.1 | f p = w})
      (fun q => (hf.finite_fibre hnc w).subset fun p hp => hp.2)
      fun q r hqr => ((hU q ((hs _ _).1 q.2)).2 r ((hs _ _).1 r.2)
        (Subtype.coe_ne_coe.2 hqr)).mono (fun p hp => hp.1) fun p hp => hp.1,
      finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort (s w₀) n]
    exact Finset.sum_congr rfl fun q _ => (hcard q ((hs _ _).1 q.2)).symm
  let M : closedBall (0 : ℂ) 1 → Multiset S :=
    fun w => ∑ q ∈ s w, Multiset.replicate (n q) (u q)
  have hMcard : ∀ w, Multiset.card (M w) = d := fun w => by
    simp only [M, Multiset.card_sum, Multiset.card_replicate]
    exact hsum w (mem_closedBall_zero_iff.1 w.2)
  let F : closedBall (0 : ℂ) 1 → SymmetricProductSpace S d := fun w =>
    (show Sym S d from ⟨M w, hMcard w⟩)
  have hpts : ∀ w, SymmetricProductSpace.points (F w) = M w := fun _ => rfl
  have hsimpleM : ∀ w : closedBall (0 : ℂ) 1, (∀ q, f q = w → IsSimplePoint f q) →
      M w = (s w).val.map u := fun w hw => by
    rw [← Multiset.sum_map_singleton ((s w).val.map u), Multiset.map_map]
    exact Finset.sum_congr rfl fun q hq => by
      rw [(hn1 q).2 (hw q ((hs _ _).1 hq))]
      rfl
  refine ⟨⟨F, continuous_iff_continuousAt.2 fun w₀ => ?_⟩, fun w a => ?_, fun w hw => ?_⟩
  · intro W hW
    -- an ordering of the tuple over `w₀`
    have hcard : Fintype.card (Σ q : {x // x ∈ s (w₀ : ℂ)}, Fin (n q.1)) = d := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Finset.sum_coe_sort (s (w₀ : ℂ)) n]
      exact hsum w₀ (mem_closedBall_zero_iff.1 w₀.2)
    let e : Fin d ≃ Σ q : s w₀, Fin (n q) := (Fintype.equivFinOfCardEq hcard).symm
    have hmk : ∀ g : (Σ q : {x // x ∈ s (w₀ : ℂ)}, Fin (n q.1)) → S,
        SymmetricProductSpace.points (SymmetricProductSpace.mk (g ∘ e)) =
          ∑ q : {x // x ∈ s (w₀ : ℂ)}, (Finset.univ : Finset (Fin (n q.1))).val.map fun i => g ⟨q, i⟩ := fun g => by
      rw [SymmetricProductSpace.points_mk, ← Fin.univ_val_map, ← Multiset.map_map, ←
        map_univ_sigma g]
      exact congrArg (Multiset.map g) (congrArg Finset.val (Finset.map_univ_equiv e))
    set p₀ : Fin d → S := (fun a : Σ q : {x // x ∈ s (w₀ : ℂ)}, Fin (n q.1) => u a.1.1) ∘ e with hp₀
    have hF₀ : SymmetricProductSpace.mk p₀ = F w₀ := SymmetricProductSpace.ext (by
      rw [hp₀, hmk, hpts]
      simp only [M, Multiset.map_const']
      rw [← Finset.sum_coe_sort (s (w₀ : ℂ))]
      simp)
    have hW' : (SymmetricProductSpace.mk : (Fin d → S) → _) ⁻¹' W ∈ 𝓝 p₀ :=
      SymmetricProductSpace.mk.continuous.continuousAt.preimage_mem_nhds (by rwa [hF₀])
    rw [nhds_pi, Filter.mem_pi'] at hW'
    obtain ⟨I, O, hO, hsub⟩ := hW'
    set N : X → Set X := fun q =>
      {r | ∀ k, (e k).1.1 = q → u r ∈ O k} with hNdef
    have hN : ∀ q, f q = w₀ → N q ∈ 𝓝 q := fun q _ => by
      show ∀ᶠ r in 𝓝 q, ∀ k, (e k).1.1 = q → u r ∈ O k
      refine eventually_all.2 fun k => ?_
      by_cases hk : (e k).1.1 = q
      · have hOk : O k ∈ 𝓝 (u q) := by
          have := hO k
          rwa [hp₀, Function.comp_apply, hk] at this
        exact (hu.continuousAt.eventually hOk).mono fun r hr _ => hr
      · exact Eventually.of_forall fun r h => absurd h hk
    obtain ⟨U, hU, hev⟩ := hf.exists_fibre_neighbourhoods hnc hn w₀ hN
    refine mem_map.2 ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with w hw
    by_cases hne : (w : ℂ) = w₀
    · show F w ∈ W
      rw [(Subtype.ext hne : w = w₀)]
      exact mem_of_mem_nhds hW
    obtain ⟨hsimp, hcardU, hin⟩ := hw (mem_closedBall_zero_iff.1 w.2) hne
    have hfinU : ∀ q : {x // x ∈ s (w₀ : ℂ)}, {p ∈ U q.1 | f p = w}.Finite := fun q =>
      (hf.finite_fibre hnc w).subset fun p hp => hp.2
    have hcU : ∀ q : {x // x ∈ s (w₀ : ℂ)}, (hfinU q).toFinset.card = n q := fun q => by
      rw [← ncard_eq_toFinset_card _ (hfinU q)]
      exact hcardU q ((hs _ _).1 q.2)
    let g : (Σ q : {x // x ∈ s (w₀ : ℂ)}, Fin (n q.1)) → X := fun a =>
      ((hfinU a.1).toFinset.equivFinOfCardEq (hcU a.1)).symm a.2
    have hg : ∀ a, g a ∈ U a.1 ∧ f (g a) = w := fun a =>
      (hfinU a.1).mem_toFinset.1 (((hfinU a.1).toFinset.equivFinOfCardEq (hcU a.1)).symm a.2).2
    have hFw : SymmetricProductSpace.mk ((u ∘ g) ∘ e) = F w := SymmetricProductSpace.ext (by
      rw [hmk, hpts, hsimpleM w hsimp]
      have hsplit : (s w).val = ∑ q : {x // x ∈ s (w₀ : ℂ)}, ((hfinU q).toFinset).val := by
        have hdis : ((Finset.univ : Finset {x // x ∈ s (w₀ : ℂ)}) : Set {x // x ∈ s (w₀ : ℂ)}).PairwiseDisjoint
            fun q => (hfinU q).toFinset := fun q _ r _ hqr => by
          rw [Function.onFun, Finite.disjoint_toFinset]
          exact ((hU q ((hs _ _).1 q.2)).2 r ((hs _ _).1 r.2)
            (Subtype.coe_ne_coe.2 hqr)).mono (fun p hp => hp.1) fun p hp => hp.1
        have : s w = Finset.univ.disjiUnion (fun q : {x // x ∈ s (w₀ : ℂ)} => (hfinU q).toFinset) hdis := by
          ext p
          simp only [hs, Finset.mem_disjiUnion, Finset.mem_univ, true_and, Finite.mem_toFinset,
            mem_ofPred_eq]
          exact ⟨fun hp => let ⟨q, hq, hpq⟩ := hin p hp; ⟨⟨q, (hs _ _).2 hq⟩, hpq, hp⟩,
            fun ⟨_, _, hp⟩ => hp⟩
        rw [this, Finset.disjiUnion_val]
        rfl
      rw [hsplit, ← Multiset.coe_mapAddMonoidHom, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      show (Finset.univ.val.map fun i => u (g ⟨q, i⟩)) = (hfinU q).toFinset.val.map u
      have himg : (Finset.univ : Finset (Fin (n q.1))).map
          ((((hfinU q).toFinset.equivFinOfCardEq (hcU q)).symm.toEmbedding).trans
            (Function.Embedding.subtype _)) = (hfinU q).toFinset := by
        rw [← Finset.map_map, Finset.map_univ_equiv]
        exact Finset.attach_map_val
      conv_rhs => rw [← himg, Finset.map_val, Multiset.map_map]
      rfl)
    show F w ∈ W
    rw [← hFw]
    refine hsub fun k _ => ?_
    exact (hU _ ((hs _ _).1 (e k).1.2)).1 (hg (e k)).1 k rfl
  · show a ∈ M w ↔ _
    simp only [M, Multiset.mem_sum, Multiset.mem_replicate, hs]
    exact ⟨fun ⟨q, hq, _, ha⟩ => ⟨q, hq, ha.symm⟩,
      fun ⟨q, hq, ha⟩ => ⟨q, hq, (hn1 q).1.ne', ha.symm⟩⟩
  · exact hsimpleM w hw

end IsDiscMap

end DiscBranchedCover

end
