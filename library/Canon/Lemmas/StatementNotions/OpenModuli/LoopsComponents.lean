/-
Contraction of loops of diffeomorphisms of a surface which fix half discs.
-/
import Canon.Lemmas.Bordism.CompactSurfaceDiffeomorph
import Canon.Lemmas.StableMappingClass.EarleEells.LoopsContract
import Canon.Lemmas.StableMappingClass.EarleEells.SurfaceModel
import Canon.Lemmas.StatementNotions.OpenModuli.BoundaryCollars
import Canon.Lemmas.StatementNotions.OpenModuli.LoopsRelative
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.ClosedType

/-!
# Loops of diffeomorphisms of surfaces with several components

Loops of compactly supported diffeomorphisms of a manifold contract if those of its finitely many
parts do. So the contraction of loops that fix half discs of a surface needs no connectedness.

## Main results

* `StatementNotions.OpenModuli.loopsContract_of_parts`.
* `StatementNotions.OpenModuli.homotopicRel_refl_of_boundary`.
-/

open Set Function Topology Manifold TopologicalSpace
open StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

section Parts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [T2Space M] in
/-- A loop preserves the clopen parts. -/
theorem toFun_mem_of_isClopen [Nontrivial P] {f : Move I P M} (hf : f.IsLoop) {U : Set M}
    (hU : IsClopen U) {x : M} (hx : x ∈ U) (p : P) : f.toFun (p, x) ∈ U := by
  obtain ⟨R, hR⟩ := hf
  obtain ⟨p₀, hp₀⟩ := NormedSpace.exists_lt_norm ℝ P R
  have h : {p | f.toFun (p, x) ∈ U} = univ :=
    IsClopen.eq_univ (hU.preimage (f.contMDiff_toFun.continuous.comp
      (continuous_id.prodMk continuous_const))) ⟨p₀, by
        rw [mem_ofPred_eq, hR p₀ x hp₀.le]
        exact hx⟩
  exact eq_univ_iff_forall.1 h p

omit [T2Space M] in
/-- The part of a loop on a clopen set. -/
theorem exists_part [Nontrivial P] {f : Move I P M} (hf : f.IsLoop) {U : Set M} (hU : IsClopen U) :
    ∃ g : Move I P M, (∀ p, ∀ x ∈ U, g.toFun (p, x) = f.toFun (p, x)) ∧
      ∀ p, ∀ x ∉ U, g.toFun (p, x) = x := by
  classical
  have hsm : ∀ k : P × M → M, ContMDiff (𝓘(ℝ, P).prod I) I ∞ k →
      ContMDiff (𝓘(ℝ, P).prod I) I ∞ fun q => if q.2 ∈ U then k q else q.2 := fun k hk q => by
    by_cases hq : q.2 ∈ U
    · refine (hk q).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hU.2.mem_nhds hq)] with q' hq'
      exact if_pos hq'
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hU.1.isOpen_compl.mem_nhds hq)] with q' hq'
      exact if_neg hq'
  have hf' : f.symm.IsLoop := by
    obtain ⟨R, hR⟩ := hf
    exact ⟨R, fun p x hp => invFun_eq_of_toFun_eq f (hR p x hp)⟩
  obtain ⟨K, hK, hfK⟩ := f.exists_support
  refine ⟨⟨fun q => if q.2 ∈ U then f.toFun q else q.2, fun q => if q.2 ∈ U then f.invFun q else q.2,
    hsm _ f.contMDiff_toFun, hsm _ f.contMDiff_invFun, fun p x => ?_, fun p x => ?_, K, hK,
    fun p x hx => ?_⟩, fun p x hx => if_pos hx, fun p x hx => if_neg hx⟩
  · by_cases hx : x ∈ U
    · simp only [hx, if_true, toFun_mem_of_isClopen hf hU hx p, f.left_inv]
    · simp only [hx, if_false]
  · by_cases hx : x ∈ U
    · have h : f.invFun (p, x) ∈ U := toFun_mem_of_isClopen hf' hU hx p
      simp only [hx, if_true, h, f.right_inv]
    · simp only [hx, if_false]
  · simp only [hfK p x hx, ite_self]

variable {ι : Type*} [Finite ι] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : ι → Type*}
  [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H' (N i)]

/-- **Loops of a manifold contract if those of its parts do.** -/
theorem loopsContract_of_parts {j : ∀ i, N i → M} (hinj : ∀ i, Injective (j i))
    (hj : ∀ i, IsLocalDiffeomorph J I ∞ (j i)) (hdisj : Pairwise (Disjoint on fun i => range (j i)))
    (hcover : ∀ x, ∃ i, x ∈ range (j i)) (h : ∀ i, Move.LoopsContract J (N i)) :
    Move.LoopsContract I M := by
  classical
  have := Fintype.ofFinite ι
  intro P _ _ _ _ f hf
  have hoff : ∀ {i k}, i ≠ k → ∀ {x}, x ∈ range (j i) → x ∉ range (j k) := fun hik x hx hx' =>
    Set.disjoint_left.1 (hdisj hik) hx hx'
  have hclopen : ∀ i, IsClopen (range (j i)) := fun i => ⟨⟨by
    have hc : (range (j i))ᶜ = ⋃ k ∈ {k | k ≠ i}, range (j k) := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, exists_prop, mem_ofPred_eq]
      refine ⟨fun hx => ?_, fun ⟨k, hk, hx⟩ => hoff hk hx⟩
      obtain ⟨k, hk⟩ := hcover x
      exact ⟨k, fun e => hx (e ▸ hk), hk⟩
    rw [hc]
    exact isOpen_biUnion fun k _ => (hj k).isOpen_range⟩, (hj i).isOpen_range⟩
  suffices key : ∀ s : Finset ι, ∃ F : Move I (ℝ × P) M,
      (∀ i ∈ s, ∀ p, ∀ x ∈ range (j i), F.toFun ((0, p), x) = f.toFun (p, x)) ∧
      (∀ i ∉ s, ∀ q, ∀ x ∈ range (j i), F.toFun (q, x) = x) ∧
      (∀ p x, F.toFun ((1, p), x) = x) ∧ (∃ R : ℝ, ∀ t p x, R ≤ ‖p‖ → F.toFun ((t, p), x) = x) ∧
      ∀ i q, ∀ x ∈ range (j i), F.toFun (q, x) ∈ range (j i) by
    obtain ⟨F, h0, -, h1, hR, -⟩ := key Finset.univ
    exact ⟨F, fun p x => by
      obtain ⟨i, hi⟩ := hcover x
      exact h0 i (Finset.mem_univ i) p x hi, h1, hR⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Move.refl I (ℝ × P) M, by simp, fun _ _ _ _ _ => rfl, fun _ _ => rfl,
      ⟨0, fun _ _ _ _ => rfl⟩, fun _ _ _ hx => hx⟩
  | insert i s hi ih =>
    obtain ⟨F, hF0, hFoff, hF1, ⟨R, hR⟩, hFmem⟩ := ih
    obtain ⟨g, hgU, hgoff⟩ := exists_part hf (hclopen i)
    obtain ⟨K, hK, hgK⟩ := g.exists_support
    obtain ⟨k, hk, -⟩ := Move.exists_restrict (hinj i) (hj i) g (K := K ∩ range (j i))
      (hK.inter_right (hclopen i).1) inter_subset_right fun p x hx => by
        by_cases hxi : x ∈ range (j i)
        · exact hgK p x fun hxK => hx ⟨hxK, hxi⟩
        · exact hgoff p x hxi
    obtain ⟨R₀, hR₀⟩ := hf
    obtain ⟨G, hG0, hG1, R', hR'⟩ := h i P k ⟨R₀, fun p y hp => hinj i (by
      rw [hk, hgU p _ (mem_range_self y), hR₀ p _ hp])⟩
    obtain ⟨G', hG', hG'off, -⟩ := Move.exists_implant (hinj i) (hj i) G
    have hval : ∀ q x, (G'.mul F).toFun (q, x) = G'.toFun (q, F.toFun (q, x)) := fun _ _ => rfl
    refine ⟨G'.mul F, fun i' hi' p x hx => ?_, fun i' hi' q x hx => ?_, fun p x => ?_,
      ⟨max R R', fun t p x hp => ?_⟩, fun i' q x hx => ?_⟩
    · rw [hval]
      rcases Finset.mem_insert.1 hi' with rfl | hs
      · rw [hFoff _ hi _ x hx]
        obtain ⟨y, rfl⟩ := hx
        rw [hG', hG0, hk, hgU p _ (mem_range_self y)]
      · have hne : i' ≠ i := fun e => hi (e ▸ hs)
        rw [hG'off _ _ (hoff hne (hFmem i' _ x hx)), hF0 i' hs p x hx]
    · rw [Finset.mem_insert, not_or] at hi'
      rw [hval, hFoff i' hi'.2 q x hx, hG'off _ _ (hoff hi'.1 hx)]
    · rw [hval, hF1]
      by_cases hx : x ∈ range (j i)
      · obtain ⟨y, rfl⟩ := hx
        rw [hG', hG1]
        rfl
      · exact hG'off _ _ hx
    · rw [hval, hR t p x (le_of_max_le_left hp)]
      by_cases hx : x ∈ range (j i)
      · obtain ⟨y, rfl⟩ := hx
        rw [hG', hR' t p y (le_of_max_le_right hp)]
      · exact hG'off _ _ hx
    · rw [hval]
      have hFx := hFmem i' q x hx
      rcases eq_or_ne i' i with rfl | hne
      · obtain ⟨y, hy⟩ := hFx
        rw [← hy, hG']
        exact mem_range_self _
      · rwa [hG'off _ _ (hoff hne hFx)]

end Parts

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- A compact connected oriented surface with boundary has a type, with a boundary circle. -/
theorem exists_isOfType [ConnectedSpace S] (o : Orientation (𝓡∂ 2) S)
    (hb : ((𝓡∂ 2).boundary S).Nonempty) : ∃ g r, 1 ≤ r ∧ Surface.IsOfType S g r 0 := by
  obtain ⟨L, W, e, -⟩ := BordismB.exists_bordism_diffeomorph_of_compact o
  have : ConnectedSpace W.carrier :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  have h := (BordismB.isOfType_carrier_of_connectedSpace W
    (ConnectedComponents.mk x)).of_homeomorph e.toHomeomorph
  refine ⟨_, _, Nat.one_le_iff_ne_zero.2 fun h0 => ?_, h⟩
  rw [h0] at h
  obtain ⟨y, hy⟩ := hb
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint y).1
    ((Surface.isPlanarAt_iff_isInteriorPoint (I := 𝓡∂ 2) finrank_euclideanSpace_fin).1
      (h.isPlanarAt_of_closed y)) hy

/-- Loops of the interior of a compact oriented surface contract if all its components have
boundary. -/
theorem loopsContract_interior (o : Orientation (𝓡∂ 2) S)
    (hb : ∀ x : S, (connectedComponent x ∩ (𝓡∂ 2).boundary S).Nonempty) :
    Move.LoopsContract (𝓡∂ 2)
      (⟨(𝓡∂ 2).interior S, (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)⟩ : Opens S) := by
  set U : Opens S := ⟨(𝓡∂ 2).interior S, (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)⟩ with hU
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have hfin : Finite (ConnectedComponents S) := finite_of_compact_of_discrete
  let C : ConnectedComponents S → Opens S := fun i =>
    ⟨connectedComponent (Quot.out i), isOpen_connectedComponent⟩
  have hC : ∀ i x, x ∈ C i ↔ (x : ConnectedComponents S) = i := fun i x => by
    have h1 : ((Quot.out i : S) : ConnectedComponents S) = i := Quot.out_eq i
    conv_rhs => rw [← h1, ConnectedComponents.coe_eq_coe']
    rfl
  have : ∀ i, CompactSpace (C i) := fun i =>
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ∀ i, ConnectedSpace (C i) := fun i =>
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hbd : ∀ i (x : C i), (𝓡∂ 2).IsBoundaryPoint x ↔ (𝓡∂ 2).IsBoundaryPoint (x : S) :=
    fun i x => (isLocalDiffeomorph_subtype_val (n := ∞) (C i) x).isBoundaryPoint_iff (by simp)
  have hmodel : ∀ i, ∃ (D : GateData) (j : D.Point → C i), Injective j ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ j ∧ range j = ((𝓡∂ 2).boundary (C i))ᶜ ∧
      Move.LoopsContract 𝓘(ℝ, ℂ) D.Point := fun i => by
    obtain ⟨x, hx, hxb⟩ := hb (Quot.out i)
    obtain ⟨g, r, hr, hS⟩ := exists_isOfType (o.restrictOpens (C i)) ⟨⟨x, hx⟩, (hbd i _).2 hxb⟩
    obtain ⟨D, j, ⟨_⟩, _, hD, hjinj, hj, hrange⟩ :=
      exists_gateData_of_isOfType (o.restrictOpens (C i)) hr hS
    exact ⟨D, j, hjinj, hj, hrange, D.loopsContract hD⟩
  choose D j hjinj hj hrange hD using hmodel
  have hmem : ∀ i y, (j i y : S) ∈ U := fun i y =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h =>
      (hrange i ▸ mem_range_self y : j i y ∈ ((𝓡∂ 2).boundary (C i))ᶜ) ((hbd i _).2 h)
  refine loopsContract_of_parts (N := fun i => (D i).Point)
    (j := fun i y => (⟨(j i y : S), hmem i y⟩ : U)) (fun i y y' h => ?_) (fun i y => ?_)
    (fun i k hik => ?_) (fun x => ?_) hD
  · exact hjinj i (Subtype.ext (congrArg (fun u : U => (u : S)) h))
  · exact isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (isLocalDiffeomorph_subtype_val U _)
      (IsLocalDiffeomorphAt.comp (𝓡∂ 2) S (hj i y) (isLocalDiffeomorph_subtype_val (C i) _))
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨y', h⟩
    have h1 : (j k y' : S) = j i y := congrArg Subtype.val h
    exact hik (((hC i _).1 (j i y).2).symm.trans (by rw [← h1]; exact (hC k _).1 (j k y').2))
  · set i : ConnectedComponents S := ((x : S) :)
    have hx : (⟨(x : S), (hC i _).2 rfl⟩ : C i) ∈ range (j i) := by
      rw [hrange]
      exact fun h => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 x.2 ((hbd i _).1 h)
    obtain ⟨y, hy⟩ := hx
    exact ⟨i, y, Subtype.ext (congrArg (fun u : C i => (u : S)) hy)⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Nontrivial P]

/-- **Loops that fix half discs of a surface contract.** -/
theorem homotopicRel_refl_of_boundary (o : Orientation (𝓡∂ 2) S)
    (hb : ∀ x : S, (connectedComponent x ∩ (𝓡∂ 2).boundary S).Nonempty) {K X : Set S}
    (hKX : IsSqueezable K X) (hX : X ⊆ (𝓡∂ 2).boundary S) {f : Move (𝓡∂ 2) P S} (hf : f.IsLoop)
    (hK : ∀ p, ∀ x ∈ K, f.toFun (p, x) = x)
    (hdeg : ∀ c : EuclideanHalfSpace 1 × Circle → S,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c → Injective c → NoTwist f c) :
    HomotopicRel K f (Move.refl (𝓡∂ 2) P S) := by
  obtain ⟨c, hc, hinj, hdisj, hcover⟩ := exists_circle_collars o
  have := finite_connectedComponents_boundary (S := S)
  exact homotopicRel_refl hc hinj hdisj hcover Subtype.val_injective
    (isLocalDiffeomorph_subtype_val _)
    (by rw [Subtype.range_coe, ModelWithCorners.compl_boundary]; rfl) (loopsContract_interior o hb)
    hKX hX hf hK fun i => hdeg (c i) (hc i) (hinj i)

end StatementNotions.OpenModuli
