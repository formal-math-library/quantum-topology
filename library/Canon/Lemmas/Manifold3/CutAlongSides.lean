/-
The sides of a piece in a simply connected space that is cut along a two-sided set.
-/
import Canon.Lemmas.Covering.BandRetract
import Canon.Lemmas.Covering.Separation
import Canon.Lemmas.Covering.WallFamily
import Mathlib.Topology.TietzeExtension

/-!
# The sides of a piece in a simply connected space

Let `b : B × ℝ → E` be a product neighbourhood in a simply connected space `E` whose closed band
`b (B × [-1, 1])` is closed, let `N` be what is left when the open band is taken away, and `W` a
component of `N`.  Each component of the rest `E ∖ W` lies beyond one end `b (C × {±1})` of the
band over one component `C` of `B`, and its closure adds this end alone.  So the closures of the
sides of `W` are disjoint, each band lies in one of them, and when the components of `B` are
absolute extensors `W` is a retract of `E`, hence simply connected.

For two disjoint connected closed sets `W` and `W'` every point is on the side of `W` where `W'`
is or on the side of `W'` where `W` is.  So of four points at most one piece sees all four in
different places.

## Main results

* `Manifold3.CutSides.exists_end`: the end of a side.
* `Manifold3.CutSides.disjoint_closure`: the closures of two sides are disjoint.
* `Manifold3.CutSides.band_subset_closure`: a band lies in the closure of one side.
* `Manifold3.CutSides.isRetractOf`: a piece is a retract.
* `Manifold3.CutSides.exists_two_same_side`: four points and two pieces.
-/

open Set Filter Topology

universe u v

namespace Manifold3.CutSides

section TwoPieces

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
  {W W' : Set X}

omit [PreconnectedSpace X] in
/-- A point of the closure of a component of the complement of a closed set is in the component
or in the set. -/
theorem closure_component_subset (hW : IsClosed W) (z : X) :
    closure (connectedComponentIn Wᶜ z) ⊆ connectedComponentIn Wᶜ z ∪ W := fun y hy => by
  by_cases hyW : y ∈ W
  · exact Or.inr hyW
  obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 hy _ (hW.isOpen_compl.connectedComponentIn (x := y))
    (mem_connectedComponentIn hyW)
  left
  rw [connectedComponentIn_eq hv', ← connectedComponentIn_eq hv]
  exact mem_connectedComponentIn hyW

/-- The closure of a component of the complement of a nonempty closed set meets the set. -/
theorem closure_component_inter_nonempty (hW : IsClosed W) (hne : W.Nonempty) {z : X}
    (hz : z ∉ W) : (closure (connectedComponentIn Wᶜ z) ∩ W).Nonempty := by
  by_contra h
  have hcl : IsClosed (connectedComponentIn Wᶜ z) := isClosed_of_closure_subset fun y hy =>
    (closure_component_subset hW z hy).resolve_right fun hyW => h ⟨y, hy, hyW⟩
  obtain ⟨w, hw⟩ := hne
  have huniv := IsClopen.eq_univ ⟨hcl, hW.isOpen_compl.connectedComponentIn⟩
    ⟨z, mem_connectedComponentIn hz⟩
  exact connectedComponentIn_subset Wᶜ z
    (show w ∈ connectedComponentIn Wᶜ z by rw [huniv]; trivial) hw

/-- For disjoint closed connected sets, a point is on the side of one where the other is, or on
the side of the other where the one is. -/
theorem mem_side_or_mem_side (hW : IsClosed W) (hWc : IsPreconnected W)
    (hW'c : IsPreconnected W') (hd : Disjoint W W') {w w' : X} (hw : w ∈ W) (hw' : w' ∈ W')
    (x : X) : x ∈ connectedComponentIn Wᶜ w' ∨ x ∈ connectedComponentIn W'ᶜ w := by
  by_cases hxW : x ∈ W
  · exact Or.inr (hWc.subset_connectedComponentIn hw hd.subset_compl_right hxW)
  by_cases hxΩ : x ∈ connectedComponentIn Wᶜ w'
  · exact Or.inl hxΩ
  obtain ⟨y, hy, hyW⟩ := closure_component_inter_nonempty hW ⟨w, hw⟩ hxW
  set K := connectedComponentIn Wᶜ x
  have hKW' : K ⊆ W'ᶜ := fun v hv hvW' => hxΩ <| by
    have hv' : v ∈ connectedComponentIn Wᶜ w' :=
      hW'c.subset_connectedComponentIn hw' hd.symm.subset_compl_right hvW'
    rw [connectedComponentIn_eq hv', ← connectedComponentIn_eq hv]
    exact mem_connectedComponentIn hxW
  have hKy : IsPreconnected (K ∪ {y}) := isPreconnected_connectedComponentIn.subset_closure
    subset_union_left (union_subset subset_closure (singleton_subset_iff.2 hy))
  refine Or.inr ((hKy.union y (Or.inr rfl) hyW hWc).subset_connectedComponentIn
    (Or.inr hw) ?_ (Or.inl (Or.inl (mem_connectedComponentIn hxW))))
  exact union_subset (union_subset hKW' (singleton_subset_iff.2 (disjoint_left.1 hd hyW)))
    hd.subset_compl_right

/-- **Four points and two pieces.** Two of any four points are on one side of `W`, or two of
them are on one side of `W'`. -/
theorem exists_two_same_side (hW : IsClosed W) (hWc : IsPreconnected W)
    (hW'c : IsPreconnected W') (hd : Disjoint W W') {w w' : X} (hw : w ∈ W) (hw' : w' ∈ W')
    (x : Fin 4 → X) :
    ∃ i j, i ≠ j ∧
      ((x i ∈ connectedComponentIn Wᶜ w' ∧ x j ∈ connectedComponentIn Wᶜ w') ∨
        (x i ∈ connectedComponentIn W'ᶜ w ∧ x j ∈ connectedComponentIn W'ᶜ w)) := by
  have h := fun i => mem_side_or_mem_side hW hWc hW'c hd hw hw' (x i)
  rcases h 0 with a | a <;> rcases h 1 with b | b <;> rcases h 2 with c | c
  all_goals first
    | exact ⟨0, 1, by decide, Or.inl ⟨a, b⟩⟩
    | exact ⟨0, 1, by decide, Or.inr ⟨a, b⟩⟩
    | exact ⟨0, 2, by decide, Or.inl ⟨a, c⟩⟩
    | exact ⟨0, 2, by decide, Or.inr ⟨a, c⟩⟩
    | exact ⟨1, 2, by decide, Or.inl ⟨b, c⟩⟩
    | exact ⟨1, 2, by decide, Or.inr ⟨b, c⟩⟩

end TwoPieces

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {b : B × ℝ → E}
  (hb : IsOpenEmbedding b) (hcl : IsClosed (b '' {q | q.2 ∈ Icc (-1 : ℝ) 1}))
  {N : Set E} (hN : N = (b '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)

include hb in
/-- The set cut along is locally path connected when the space is. -/
theorem locallyPathConnectedSpace_base [LocallyPathConnectedSpace E] :
    LocallyPathConnectedSpace B := by
  have := hb.locallyPathConnectedSpace
  exact (isOpenMap_fst.isQuotientMap continuous_fst
    (fun s => ⟨(s, (0 : ℝ)), rfl⟩ : Function.Surjective (Prod.fst : B × ℝ → B))
    ).locallyPathConnectedSpace

include hb hcl in
/-- A closed part of the closed band is closed. -/
theorem isClosed_image_band {A : Set (B × ℝ)} (hA : IsClosed A)
    (hAb : ∀ q ∈ A, q.2 ∈ Icc (-1 : ℝ) 1) : IsClosed (b '' A) := by
  obtain ⟨K, hK, rfl⟩ := hb.isInducing.isClosed_iff.1 hA
  convert hK.inter hcl using 1
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq, q, hAb q hq, rfl⟩
  · rintro ⟨hy, q, -, rfl⟩
    exact ⟨q, hy, rfl⟩

include hb hN in
/-- The points of the neighbourhood that are left. -/
theorem apply_mem_iff (q : B × ℝ) : b q ∈ N ↔ q.2 ∉ Ioo (-1 : ℝ) 1 := by
  rw [hN, mem_compl_iff, hb.injective.mem_set_image]
  rfl

include hb hN in
/-- A component of what is left is closed. -/
theorem isClosed_piece (w : E) : IsClosed (connectedComponentIn N w) := by
  have hNc : IsClosed N := hN ▸
    (hb.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  by_cases hw : w ∈ N
  · rw [connectedComponentIn_eq_image hw]
    exact hNc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hw]
    exact isClosed_empty

omit [TopologicalSpace E] in
include hN in
/-- The open band misses what is left. -/
theorem openBand_subset_compl (s : B) :
    b '' (connectedComponent s ×ˢ Ioo (-1 : ℝ) 1) ⊆ Nᶜ := by
  rw [hN, compl_compl]
  exact image_mono fun q hq => hq.2

/-- The band over a component of the set cut along and an interval is connected. -/
theorem isPreconnected_band (hb' : Continuous b) (s : B) {J : Set ℝ} (hJ : IsPreconnected J) :
    IsPreconnected (b '' (connectedComponent s ×ˢ J)) :=
  (isPreconnected_connectedComponent.prod hJ).image b hb'.continuousOn

include hb hN in
/-- An end of a band that meets a piece lies in it. -/
theorem end_subset {w : E} {x : B} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hx : b (x, σ) ∈ connectedComponentIn N w) :
    b '' (connectedComponent x ×ˢ {σ}) ⊆ connectedComponentIn N w := by
  rw [connectedComponentIn_eq hx]
  refine (isPreconnected_band hb.continuous x isPreconnected_singleton).subset_connectedComponentIn
    ⟨(x, σ), ⟨mem_connectedComponent, rfl⟩, rfl⟩ ?_
  rintro _ ⟨⟨y, t⟩, ⟨-, rfl⟩, rfl⟩
  rw [apply_mem_iff hb hN]
  rcases hσ with rfl | rfl <;> simp

include hb hcl hN in
/-- A point of a piece is interior to it, or it is on an end of a band and has a neighbourhood in
the piece and that open band. -/
theorem mem_nhds_or_exists_end [LocallyPathConnectedSpace E] {w y : E}
    (hy : y ∈ connectedComponentIn N w) :
    connectedComponentIn N w ∈ 𝓝 y ∨
      ∃ x : B, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ b (x, σ) = y ∧
        connectedComponentIn N w ∪ b '' (connectedComponent x ×ˢ Ioo (-1 : ℝ) 1) ∈ 𝓝 y := by
  have hyN : y ∈ N := connectedComponentIn_subset _ _ hy
  rw [connectedComponentIn_eq hy]
  by_cases hyb : y ∈ b '' {q | q.2 ∈ Icc (-1 : ℝ) 1}
  · obtain ⟨⟨x, t⟩, ht, rfl⟩ := hyb
    have ht' : t = 1 ∨ t = -1 := by
      have h := (apply_mem_iff hb hN (x, t)).1 hyN
      simp only [mem_ofPred_eq, mem_Icc] at ht
      simp only [mem_Ioo, not_and_or, not_lt] at h
      rcases h with h | h
      · exact Or.inr (le_antisymm h ht.1)
      · exact Or.inl (le_antisymm ht.2 h)
    refine Or.inr ⟨x, t, ht', rfl, ?_⟩
    have hB := locallyPathConnectedSpace_base hb
    refine mem_of_superset ((hb.isOpenMap _ (isOpen_connectedComponent.prod
      (isOpen_lt continuous_const (continuous_const_mul t)))).mem_nhds
      ⟨(x, t), ⟨mem_connectedComponent, show (0 : ℝ) < t * t by rcases ht' with rfl | rfl <;>
        norm_num⟩, rfl⟩) ?_
    rintro _ ⟨⟨x', t'⟩, ⟨hx', ht0⟩, rfl⟩
    by_cases hin : t' ∈ Ioo (-1 : ℝ) 1
    · exact Or.inr ⟨(x', t'), ⟨hx', hin⟩, rfl⟩
    refine Or.inl ?_
    simp only [mem_ofPred_eq] at ht0
    simp only [mem_Ioo, not_and_or, not_lt] at hin
    rcases ht' with rfl | rfl
    · refine (isPreconnected_band hb.continuous x (J := Ici 1) isPreconnected_Ici
        ).subset_connectedComponentIn ⟨(x, 1), ⟨mem_connectedComponent, self_mem_Ici⟩, rfl⟩ ?_
        ⟨(x', t'), ⟨hx', mem_Ici.2 (by rcases hin with h | h <;> linarith)⟩, rfl⟩
      rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      exact (apply_mem_iff hb hN q).2 fun h => (h.2.trans_le hq).false
    · refine (isPreconnected_band hb.continuous x (J := Iic (-1)) isPreconnected_Iic
        ).subset_connectedComponentIn ⟨(x, -1), ⟨mem_connectedComponent, self_mem_Iic⟩, rfl⟩ ?_
        ⟨(x', t'), ⟨hx', mem_Iic.2 (by rcases hin with h | h <;> linarith)⟩, rfl⟩
      rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      exact (apply_mem_iff hb hN q).2 fun h => (h.1.trans_le hq).false
  · left
    obtain ⟨V, hVK, hV, hyV, hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
      (inferInstance : LocallyConnectedSpace E) y _ (hcl.isOpen_compl.mem_nhds hyb)
    refine mem_of_superset (hV.mem_nhds hyV)
      (hVc.isPreconnected.subset_connectedComponentIn hyV (hVK.trans ?_))
    rw [hN]
    exact compl_subset_compl.2 (image_mono fun q hq => Ioo_subset_Icc_self hq)

include hb hN in
/-- The open band over a component lies in one side of a piece. -/
theorem openBand_subset_side (w : E) (s : B) :
    b '' (connectedComponent s ×ˢ Ioo (-1 : ℝ) 1) ⊆
      connectedComponentIn (connectedComponentIn N w)ᶜ (b (s, 0)) :=
  (isPreconnected_band hb.continuous s isPreconnected_Ioo).subset_connectedComponentIn
    ⟨(s, 0), ⟨mem_connectedComponent, by norm_num⟩, rfl⟩
    fun _ hv hvW => openBand_subset_compl hN s hv (connectedComponentIn_subset _ _ hvW)

include hb hN in
/-- The closed band over a component lies in the closure of one side of a piece. -/
theorem band_subset_closure (w : E) (s : B) :
    b '' (connectedComponent s ×ˢ Icc (-1 : ℝ) 1) ⊆
      closure (connectedComponentIn (connectedComponentIn N w)ᶜ (b (s, 0))) := by
  refine Subset.trans ?_ (closure_mono (openBand_subset_side hb hN w s))
  refine Subset.trans (image_mono ?_) (image_closure_subset_closure_image hb.continuous)
  rw [closure_prod_eq, isClosed_connectedComponent.closure_eq,
    closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

include hb hN in
/-- The middle of a band is off every piece. -/
theorem middle_notMem (w : E) (s : B) : b (s, 0) ∉ connectedComponentIn N w := fun h =>
  (apply_mem_iff hb hN (s, 0)).1 (connectedComponentIn_subset _ _ h) (by norm_num)

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

include hb hcl hN in
/-- **One end for each side.** If the ends of two bands are in a piece and their open bands are
on one side of it, they are the same end. -/
theorem end_unique {w : E} {s s' : B} {σ σ' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (h : b (s, σ) ∈ connectedComponentIn N w) (h' : b (s', σ') ∈ connectedComponentIn N w)
    (hside : connectedComponentIn (connectedComponentIn N w)ᶜ (b (s, 0)) =
      connectedComponentIn (connectedComponentIn N w)ᶜ (b (s', 0))) :
    connectedComponent s = connectedComponent s' ∧ σ = σ' := by
  set W := connectedComponentIn N w with hWdef
  have hB := locallyPathConnectedSpace_base hb
  have hne : Nonempty (B × ℝ) := ⟨(s, 0)⟩
  let β := hb.toOpenPartialHomeomorph b
  let coord : E → ℝ := fun y => (β.symm y).2
  have hcoord : ∀ q, coord (b q) = q.2 := fun q =>
    congrArg Prod.snd (hb.toOpenPartialHomeomorph_left_inv b)
  set L := b '' (connectedComponent s ×ˢ {(0 : ℝ)}) with hLdef
  have hL : IsClosed L := isClosed_image_band hb hcl
    (isClosed_connectedComponent.prod isClosed_singleton) fun q hq => by
      rw [show q.2 = 0 from hq.2]; norm_num
  have hpc : IsPathConnected (connectedComponent s ×ˢ (univ : Set ℝ)) :=
    (isOpen_connectedComponent.prod isOpen_univ).isConnected_iff_isPathConnected.1
      (isConnected_connectedComponent.prod isConnected_univ)
  obtain ⟨f, hf, hfp, hfn⟩ := Separation.exists_side_function (L := L)
    (N := b '' (connectedComponent s ×ˢ univ)) (c := coord) hL
    (hb.isOpenMap _ (isOpen_connectedComponent.prod isOpen_univ))
    (image_mono (prod_mono_right (subset_univ _))) (hpc.image hb.continuous)
    (by
      rintro _ ⟨q, -, rfl⟩
      refine (continuous_snd.continuousAt.comp (β.continuousAt_symm ?_)).continuousWithinAt
      simp [β]) (by
      rintro _ ⟨q, hq, rfl⟩
      rw [hcoord, hLdef, hb.injective.mem_set_image]
      exact ⟨fun h0 => ⟨hq.1, h0⟩, fun h0 => h0.2⟩)
  have hLW : Disjoint W L := disjoint_left.2 fun v hv hvL =>
    openBand_subset_compl hN s (image_mono (prod_mono_right (by simp)) hvL)
      (connectedComponentIn_subset _ _ hv)
  have hfW : ∀ v ∈ W, f v = f (b (s, σ)) := fun v hv =>
    Separation.eq_of_isPreconnected_of_disjoint hf isPreconnected_connectedComponentIn hLW hv h
  -- beyond the band the other sign
  have hopp : ∀ x ∈ connectedComponent s, f (b (x, -σ)) ≠ f (b (s, σ)) := fun x hx => by
    have hm : ∀ x ∈ connectedComponent s, ∀ t : ℝ, b (x, t) ∈ b '' (connectedComponent s ×ˢ univ) :=
      fun x hx t => ⟨(x, t), ⟨hx, mem_univ t⟩, rfl⟩
    rcases hσ with rfl | rfl
    · rw [hfp _ (hm s mem_connectedComponent 1) (by rw [hcoord]; norm_num),
        hfn _ (hm x hx (-1)) (by rw [hcoord]; norm_num)]
      decide
    · rw [hfn _ (hm s mem_connectedComponent (-1)) (by rw [hcoord]; norm_num),
        hfp _ (hm x hx (- -1)) (by rw [hcoord]; norm_num)]
      decide
  -- the part beyond the end, and the rest
  set U := b '' (connectedComponent s ×ˢ Ioo (-1 : ℝ) 1) with hUdef
  have hU : IsOpen U := hb.isOpenMap _ (isOpen_connectedComponent.prod isOpen_Ioo)
  let A : Set E := U ∪ {v | v ∉ L ∧ f v ≠ f (b (s, σ))}
  let A' : Set E := {v | v ∉ b '' (connectedComponent s ×ˢ Icc (-1 : ℝ) 1) ∧ f v = f (b (s, σ))}
  have hLU : L ⊆ U := image_mono (prod_mono_right (by simp))
  have hA : IsOpen A := hU.union <| isOpen_iff_mem_nhds.2 fun v hv => by
    filter_upwards [hL.isOpen_compl.mem_nhds hv.1, hf v hv.1] with u hu hu'
    exact ⟨hu, hu' ▸ hv.2⟩
  have hCc : IsClosed (b '' (connectedComponent s ×ˢ Icc (-1 : ℝ) 1)) :=
    isClosed_image_band hb hcl (isClosed_connectedComponent.prod isClosed_Icc) fun q hq => hq.2
  have hA' : IsOpen A' := isOpen_iff_mem_nhds.2 fun v hv => by
    filter_upwards [hCc.isOpen_compl.mem_nhds hv.1,
      hf v fun hvL => hv.1 (image_mono (prod_mono_right Ioo_subset_Icc_self) (hLU hvL))]
      with u hu hu'
    exact ⟨hu, hu'.trans hv.2⟩
  have hAA' : Disjoint A A' := disjoint_left.2 fun v hv hv' => by
    rcases hv with hv | hv
    · exact hv'.1 (image_mono (prod_mono_right Ioo_subset_Icc_self) hv)
    · exact hv.2 hv'.2
  have hcover : Wᶜ ⊆ A ∪ A' := fun v hv => by
    by_cases hvU : v ∈ U
    · exact Or.inl (Or.inl hvU)
    by_cases hvf : f v = f (b (s, σ))
    · refine Or.inr ⟨?_, hvf⟩
      rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht' : t = σ ∨ t = -σ := by
        have : t ∉ Ioo (-1 : ℝ) 1 := fun hin => hvU ⟨(x, t), ⟨hx, hin⟩, rfl⟩
        simp only [mem_Ioo, not_and_or, not_lt] at this
        simp only [mem_Icc] at ht
        rcases hσ with rfl | rfl <;> rcases this with h1 | h1
        · exact Or.inr (le_antisymm h1 ht.1)
        · exact Or.inl (le_antisymm ht.2 h1)
        · exact Or.inl (le_antisymm h1 ht.1)
        · exact Or.inr (by linarith [le_antisymm ht.2 h1])
      rcases ht' with rfl | rfl
      · exact hv (end_subset hb hN hσ h ⟨(x, t), ⟨hx, rfl⟩, rfl⟩)
      · exact hopp x hx hvf
    · exact Or.inl (Or.inr ⟨fun hvL => hvU (hLU hvL), hvf⟩)
  have hΩA : connectedComponentIn Wᶜ (b (s, 0)) ⊆ A := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hA hA' hAA'
      ((connectedComponentIn_subset _ _).trans hcover)
      ⟨_, mem_connectedComponentIn (middle_notMem hb hN w s), Or.inl ?_⟩
    exact ⟨(s, 0), ⟨mem_connectedComponent, by norm_num⟩, rfl⟩
  have hmid : b (s', 0) ∈ A := hΩA (hside ▸ mem_connectedComponentIn (middle_notMem hb hN w s'))
  have hcomp : connectedComponent s = connectedComponent s' := by
    by_contra hne
    have hs' : s' ∉ connectedComponent s := fun hm => hne (connectedComponent_eq hm)
    rcases hmid with ⟨q, hq, hqe⟩ | hmid
    · have hq1 : q.1 = s' := congrArg Prod.fst (hb.injective hqe)
      exact hs' (hq1 ▸ hq.1)
    · refine hmid.2 ((Separation.eq_of_isPreconnected_of_disjoint hf
        (isPreconnected_band hb.continuous s' (J := Icc (-1 : ℝ) 1) isPreconnected_Icc) ?_
        ⟨(s', 0), ⟨mem_connectedComponent, by norm_num⟩, rfl⟩
        ⟨(s', σ'), ⟨mem_connectedComponent, by rcases hσ' with rfl | rfl <;> norm_num⟩, rfl⟩
        ).trans (hfW _ h'))
      refine (disjoint_image_iff hb.injective).2 (disjoint_left.2 fun q hq hq' => hne ?_)
      exact (connectedComponent_eq hq'.1).trans (connectedComponent_eq hq.1).symm
  refine ⟨hcomp, ?_⟩
  by_contra hne
  have hop : σ' = -σ := by
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;>
      first | exact absurd rfl hne | norm_num
  exact hopp s' (hcomp ▸ mem_connectedComponent) (hop ▸ hfW _ h')

include hb hcl hN in
/-- **The end of a side.** A side of a piece is beyond one end of one band, and its closure adds
that end alone. -/
theorem exists_end {w z : E} (hw : w ∈ N) (hz : z ∉ connectedComponentIn N w) :
    ∃ s : B, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ b (s, σ) ∈ connectedComponentIn N w ∧
      connectedComponentIn (connectedComponentIn N w)ᶜ (b (s, 0)) =
        connectedComponentIn (connectedComponentIn N w)ᶜ z ∧
      closure (connectedComponentIn (connectedComponentIn N w)ᶜ z) =
        connectedComponentIn (connectedComponentIn N w)ᶜ z ∪
          b '' (connectedComponent s ×ˢ {σ}) := by
  set W := connectedComponentIn N w with hWdef
  set Ω := connectedComponentIn Wᶜ z with hΩdef
  have hW : IsClosed W := isClosed_piece hb hN w
  have key : ∀ y ∈ closure Ω, y ∈ W → ∃ x : B, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ b (x, σ) = y ∧
      connectedComponentIn Wᶜ (b (x, 0)) = Ω := fun y hy hyW => by
    rcases mem_nhds_or_exists_end hb hcl hN hyW with hn | ⟨x, σ, hσ, hxy, hn⟩
    · obtain ⟨v, hv, hv'⟩ := mem_closure_iff_nhds.1 hy _ hn
      exact absurd hv (connectedComponentIn_subset _ _ hv')
    · obtain ⟨v, hv, hv'⟩ := mem_closure_iff_nhds.1 hy _ hn
      refine ⟨x, σ, hσ, hxy, ?_⟩
      rw [connectedComponentIn_eq (openBand_subset_side hb hN w x
        (hv.resolve_left fun hvW => connectedComponentIn_subset _ _ hv' hvW))]
      exact (connectedComponentIn_eq hv').symm
  obtain ⟨y, hy, hyW⟩ := closure_component_inter_nonempty hW ⟨w, mem_connectedComponentIn hw⟩ hz
  obtain ⟨s, σ, hσ, rfl, hsΩ⟩ := key y hy hyW
  refine ⟨s, σ, hσ, hyW, hsΩ, Subset.antisymm (fun v hv => ?_) (union_subset subset_closure ?_)⟩
  · rcases closure_component_subset hW z hv with hvΩ | hvW
    · exact Or.inl hvΩ
    · obtain ⟨x, τ, hτ, rfl, hxΩ⟩ := key v hv hvW
      obtain ⟨hc, rfl⟩ := end_unique hb hcl hN hσ hτ hyW hvW (hsΩ.trans hxΩ.symm)
      exact Or.inr ⟨(x, σ), ⟨hc ▸ mem_connectedComponent, rfl⟩, rfl⟩
  · rw [← hsΩ]
    refine Subset.trans (image_mono (prod_mono_right (singleton_subset_iff.2 ?_)))
      (band_subset_closure hb hN w s)
    rcases hσ with rfl | rfl <;> norm_num

include hb hcl hN in
/-- **The closures of two sides of a piece are disjoint.** -/
theorem disjoint_closure {w z z' : E} (hw : w ∈ N) (hz : z ∉ connectedComponentIn N w)
    (hz' : z' ∉ connectedComponentIn N w)
    (hne : connectedComponentIn (connectedComponentIn N w)ᶜ z ≠
      connectedComponentIn (connectedComponentIn N w)ᶜ z') :
    Disjoint (closure (connectedComponentIn (connectedComponentIn N w)ᶜ z))
      (closure (connectedComponentIn (connectedComponentIn N w)ᶜ z')) := by
  obtain ⟨s, σ, hσ, hs, hsz, hc⟩ := exists_end hb hcl hN hw hz
  obtain ⟨s', σ', hσ', hs', hsz', hc'⟩ := exists_end hb hcl hN hw hz'
  rw [hc, hc', disjoint_left]
  rintro v (hv | hv) (hv' | hv')
  · exact hne ((connectedComponentIn_eq hv).trans (connectedComponentIn_eq hv').symm)
  · exact connectedComponentIn_subset _ _ hv (end_subset hb hN hσ' hs' hv')
  · exact connectedComponentIn_subset _ _ hv' (end_subset hb hN hσ hs hv)
  · obtain ⟨q, ⟨hq, hq2⟩, rfl⟩ := hv
    obtain ⟨q', ⟨hq', hq2'⟩, he⟩ := hv'
    obtain rfl := hb.injective he
    obtain rfl : σ' = σ := hq2'.symm.trans hq2
    have hcc : connectedComponent s = connectedComponent s' :=
      (connectedComponent_eq hq).trans (connectedComponent_eq hq').symm
    refine hne ?_
    rw [← hsz, ← hsz']
    exact (connectedComponentIn_eq (openBand_subset_side hb hN w s
      ⟨(s', 0), ⟨hcc ▸ mem_connectedComponent, by norm_num⟩, rfl⟩))

include hb hcl hN in
/-- **A piece is a retract.** It is enough that the components of the set cut along be absolute
extensors. -/
theorem isRetractOf [NormalSpace E]
    (hext : ∀ s : B, TietzeExtension.{u} ↥(connectedComponent s)) {w : E} (hw : w ∈ N) :
    (connectedComponentIn N w).IsRetractOf univ := by
  classical
  set W := connectedComponentIn N w with hWdef
  choose s σ hσ hsW hsz hcl' using
    fun K : {K : Set E // ∃ z, z ∉ W ∧ connectedComponentIn Wᶜ z = K} =>
      exists_end hb hcl hN hw K.2.choose_spec.1
  have hsK : ∀ K, connectedComponentIn Wᶜ (b (s K, 0)) = K.1 := fun K =>
    (hsz K).trans K.2.choose_spec.2
  have hg : ∀ K, ∃ g : C(E, ↥(connectedComponent (s K))),
      ∀ x : ↥(connectedComponent (s K)), g (b (x, σ K)) = x := fun K => by
    have := hext (s K)
    have he : IsClosedEmbedding fun x : ↥(connectedComponent (s K)) => b ((x : B), σ K) := by
      refine ⟨(hb.isEmbedding.comp (isEmbedding_prodMkLeft (σ K))).comp IsEmbedding.subtypeVal, ?_⟩
      convert isClosed_image_band hb hcl
        ((isClosed_connectedComponent (x := s K)).prod (isClosed_singleton (x := σ K)))
        (fun q hq => by
          rw [show q.2 = σ K from hq.2]
          rcases hσ K with h | h <;> rw [h] <;> norm_num) using 1
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(x, σ K), ⟨x.2, rfl⟩, rfl⟩
      · rintro ⟨⟨x, t⟩, ⟨hx, rfl⟩, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨g, hg⟩ := (ContinuousMap.id _).exists_extension' he
    exact ⟨g, congrFun hg⟩
  choose g hg using hg
  let side : ∀ y, y ∉ W → {K : Set E // ∃ z, z ∉ W ∧ connectedComponentIn Wᶜ z = K} :=
    fun y hy => ⟨_, y, hy, rfl⟩
  let push : {K : Set E // ∃ z, z ∉ W ∧ connectedComponentIn Wᶜ z = K} → E → E :=
    fun K y => b ((g K y : B), σ K)
  have hpush : ∀ K, Continuous (push K) := fun K => hb.continuous.comp (by fun_prop)
  let r : E → E := fun y => if h : y ∈ W then y else push (side y h) y
  have hside : ∀ {K y} (hy : y ∈ K.1), ∀ h : y ∉ W, side y h = K := fun {K y} hy h => by
    obtain ⟨z, -, hK⟩ := K.2
    exact Subtype.ext ((connectedComponentIn_eq (hK.symm ▸ hy)).symm.trans hK)
  refine ⟨subset_univ _, r, continuousOn_univ.2 (continuous_iff_continuousAt.2 fun y => ?_),
    fun y _ => ?_, fun y hy => dif_pos hy⟩
  · by_cases hy : y ∈ W
    · rcases mem_nhds_or_exists_end hb hcl hN hy with hn | ⟨x, τ, hτ, hxy, hn⟩
      · exact continuousAt_id.congr
          (by filter_upwards [hn] with v hv
              exact (show r v = v from dif_pos hv).symm)
      · let K₀ : {K : Set E // ∃ z, z ∉ W ∧ connectedComponentIn Wᶜ z = K} :=
          side _ (middle_notMem hb hN w x)
        obtain ⟨hc, hτ'⟩ := end_unique hb hcl hN hτ (hσ K₀) (hxy ▸ hy) (hsW K₀)
          (hsK K₀).symm
        have hfix : push K₀ y = y := by
          have h1 := hg K₀ ⟨x, hc ▸ mem_connectedComponent⟩
          rw [← hτ', hxy] at h1
          show b ((g K₀ y : B), σ K₀) = y
          rw [h1, ← hτ', hxy]
        have hry : r y = y := dif_pos hy
        rw [ContinuousAt, hry]
        intro V hV
        rw [mem_map]
        have ht : Tendsto (push K₀) (𝓝 y) (𝓝 y) := by
          simpa only [hfix] using (hpush K₀).tendsto y
        filter_upwards [hn, hV, ht hV] with v hv hvV hvV'
        by_cases hvW : v ∈ W
        · rwa [mem_preimage, show r v = v from dif_pos hvW]
        · rw [mem_preimage, show r v = push (side v hvW) v from dif_neg hvW,
            hside (K := K₀) (openBand_subset_side hb hN w x (hv.resolve_left hvW)) hvW]
          exact hvV'
    · refine (hpush (side y hy)).continuousAt.congr ?_
      filter_upwards [(isClosed_piece hb hN w).isOpen_compl.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn hy)] with v hv
      have hvW : v ∉ W := connectedComponentIn_subset _ _ hv
      rw [show r v = push (side v hvW) v from dif_neg hvW, hside (K := side y hy) hv hvW]
  · by_cases h : y ∈ W
    · rwa [show r y = y from dif_pos h]
    · rw [show r y = push (side y h) y from dif_neg h]
      exact end_subset hb hN (hσ _) (hsW _) ⟨(_, σ _), ⟨(g _ y).2, rfl⟩, rfl⟩

end Manifold3.CutSides
