/-
Contraction of loops of diffeomorphisms of a compact surface which fix half discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.BoundaryStraighten

/-!
# Loops of diffeomorphisms that fix half discs contract

On a compact surface with boundary let `K` be a set that can be squeezed into any neighbourhood of
some boundary points. If loops of compactly supported diffeomorphisms of the interior contract, then
so do loops of diffeomorphisms of the surface that fix `K` and twist no boundary circle.

## Main definitions and results

* `StatementNotions.OpenModuli.IsSqueezable`.
* `StatementNotions.OpenModuli.homotopicRel_refl`.
-/

open Set Filter Topology Function Manifold
open StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

section Interior

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Nontrivial P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [CompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {j : N → M}

/-- A loop of a compact manifold which is the identity near the complement of an open part contracts
there if loops of the part contract. -/
theorem exists_homotopicRel_refl (hinj : Injective j) (hj : IsLocalDiffeomorph J I ∞ j)
    (hloops : Move.LoopsContract J N) {f : Move I P M} (hf : f.IsLoop) {W : Set M} (hW : IsOpen W)
    (hjW : (range j)ᶜ ⊆ W) (hfW : ∀ p, ∀ x ∈ W, f.toFun (p, x) = x) :
    ∃ U : Set M, IsOpen U ∧ (range j)ᶜ ⊆ U ∧ HomotopicRel U f (Move.refl I P M) := by
  have hout : ∀ p x, x ∉ Wᶜ → f.toFun (p, x) = x := fun p x hx => hfW p x (not_notMem.1 hx)
  have hWj : Wᶜ ⊆ range j := compl_subset_comm.1 hjW
  obtain ⟨g, hg, -⟩ := Move.exists_restrict hinj hj f hW.isClosed_compl.isCompact hWj hout
  obtain ⟨R, hR⟩ := hf
  obtain ⟨G, hG0, hG1, R', hR'⟩ := hloops P g ⟨R, fun p y hp => hinj (by rw [hg, hR p _ hp])⟩
  obtain ⟨D, hD, hDG⟩ := G.exists_support
  obtain ⟨F, hF, hFoff, hFD⟩ := Move.exists_implant hinj hj G
  refine ⟨(j '' D)ᶜ, (hD.image hj.contMDiff.continuous).isClosed.isOpen_compl,
    compl_subset_compl.2 (image_subset_range j D), F, fun p x => ?_, fun p x => ?_,
    ⟨R', fun t p x hp => ?_⟩, fun t p x hx => hFD D hDG (t, p) x hx⟩
  · by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      rw [hF, hG0, hg]
    · rw [hFoff _ x hx, hfW p x (hjW hx)]
  · by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      rw [hF, hG1]
      rfl
    · exact hFoff _ x hx
  · by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      rw [hF, hR' t p y hp]
    · exact hFoff _ x hx

end Interior

/-- A set can be squeezed, inside itself, into every neighbourhood of some of its inner points. -/
structure IsSqueezable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (K X : Set S) : Prop where
  /-- The points are inner points of the set. -/
  mem_nhds : ∀ x ∈ X, K ∈ 𝓝 x
  /-- The set is carried into every neighbourhood of the points. -/
  exists_move : ∀ U, IsOpen U → X ⊆ U → ∃ ψ : Move (𝓡∂ 2) ℝ S, (∀ x, ψ.toFun (0, x) = x) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ψ.toFun (s, x) ∈ K) ∧ ∀ x ∈ K, ψ.toFun (1, x) ∈ U

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Nontrivial P]
  {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]
  {ι : Type*} [Finite ι] {c : ι → EuclideanHalfSpace 1 × Circle → S}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {j : N → S}

/-- **Loops that fix half discs contract.** -/
theorem homotopicRel_refl
    (hc : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (c i))
    (hinj : ∀ i, Injective (c i)) (hdisj : Pairwise (Disjoint on fun i => range (c i)))
    (hcover : ∀ x ∈ (𝓡∂ 2).boundary S, ∃ i y, c i (halfLineMk 0, y) = x)
    (hjinj : Injective j) (hj : IsLocalDiffeomorph J (𝓡∂ 2) ∞ j)
    (hrange : range j = ((𝓡∂ 2).boundary S)ᶜ) (hloops : Move.LoopsContract J N)
    {K X : Set S} (hKX : IsSqueezable K X) (hX : X ⊆ (𝓡∂ 2).boundary S)
    {f : Move (𝓡∂ 2) P S} (hf : f.IsLoop) (hK : ∀ p, ∀ x ∈ K, f.toFun (p, x) = x)
    (hdeg : ∀ i, NoTwist f (c i)) : HomotopicRel K f (Move.refl (𝓡∂ 2) P S) := by
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  -- the points whose half lines lie in `K`
  set A : Set S := {x | x ∈ K ∧ ∀ i t y, c i (t, y) = x →
    ∀ t', halfLineCoord t' ≤ halfLineCoord t → c i (t', y) ∈ K} with hA
  have hsat : ∀ i t y, c i (t, y) ∈ A → ∀ t', halfLineCoord t' ≤ halfLineCoord t →
      c i (t', y) ∈ A := fun i t y h t' ht => by
    refine ⟨h.2 i t y rfl t' ht, fun i' s y' e s' hs => ?_⟩
    obtain rfl : i' = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) (mem_range_self (s, y')) (e ▸ mem_range_self (t', y))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj _ e)
    exact h.2 i' t _ rfl s' (hs.trans ht)
  have hAX : X ⊆ interior A := fun x hx => by
    obtain ⟨i, y₀, rfl⟩ := hcover x (hX hx)
    rw [mem_interior_iff_mem_nhds, ← (hc i).isLocalHomeomorph.map_nhds_eq, mem_map]
    filter_upwards [eventually_forall_le
      ((hc i).contMDiff.continuous.continuousAt (hKX.mem_nhds _ hx))] with z hz
    refine ⟨hz z.1 le_rfl, fun i' s y' e s' hs => ?_⟩
    obtain rfl : i' = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) (mem_range_self (s, y')) (e ▸ mem_range_self z)
    obtain rfl := hinj _ e
    exact hz s' hs
  -- straighten near the boundary, and squeeze `K` into the part that stays fixed
  obtain ⟨g, hfg, ε, hε, hg⟩ := exists_homotopicRel_eq_self_near_ends hc hinj hdisj hf hdeg
    (fun p x hx => hK p x hx.1) hsat
  obtain ⟨ψ, hψ0, hψK, hψ1⟩ := hKX.exists_move (interior A) isOpen_interior hAX
  have hfg' : HomotopicRel K f (conj ψ 1 g) := (homotopicRel_conj hf hK ψ hψ0 hψK).trans
    ((hfg.conj ψ 1).mono fun x hx => (interior_subset (hψ1 x hx) : ψ.toFun (1, x) ∈ A))
  -- what is left is a loop of the interior
  set W : Set S := {x | ψ.toFun (1, x) ∈ ⋃ i, c i '' {z | halfLineCoord z.1 < ε}} with hW
  have hWo : IsOpen W := (isOpen_iUnion fun i => (hc i).isLocalHomeomorph.isOpenMap _
    (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)).preimage
      (ψ.contMDiff_toFun.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨U, hU, hUj, hgU⟩ := exists_homotopicRel_refl hjinj hj hloops hfg'.isLoop_right hWo
    (fun x hx => by
      rw [hrange, compl_compl] at hx
      obtain ⟨i, y, hy⟩ := hcover (ψ.toFun (1, x))
        ((((member ψ 1).isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)).1 hx)
      exact mem_iUnion.2 ⟨i, (halfLineMk 0, y), by rwa [mem_ofPred_eq, hzero], hy⟩)
    (fun p x hx => by
      obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 hx
      rw [conj_toFun, ← hzx, hg i p z hz, hzx, ψ.left_inv])
  rw [hrange, compl_compl] at hUj
  obtain ⟨ψ', hψ0', hψK', hψ1'⟩ := hKX.exists_move U hU (hX.trans hUj)
  refine hfg'.trans ((homotopicRel_conj hfg'.isLoop_right (fun p x hx => hfg'.right_eq p hx) ψ' hψ0'
    hψK').trans (((hgU.conj ψ' 1).mono fun x hx => hψ1' x hx).congr_right fun p x => ?_))
  rw [conj_toFun]
  exact (ψ'.left_inv 1 x).symm

end StatementNotions.OpenModuli
